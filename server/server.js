'use strict';
// =====================================================================================
// Outpost Raid — serveur multijoueur en ligne (protocole 2)
//
// Modèle « lockstep piloté par le serveur » :
//  - chaque appareil simule la même partie à partir de la même graine (seed) ;
//  - le serveur donne le rythme : toutes les 50 ms il diffuse un « tour » contenant
//    les dernières commandes de chaque joueur (3 images de simulation par tour) ;
//  - un joueur lent ou en arrière-plan ne bloque plus les autres : sans commande
//    récente, son personnage reste simplement immobile ;
//  - les bots sont simulés par chaque appareil : ils ne coûtent rien en réseau.
//
// Fonctions : partie rapide (matchmaking automatique, 12 participants, bots pour
// compléter), salons privés avec code (l'hôte lance), reconnexion automatique,
// départ d'un joueur = un bot reprend son personnage, détection de désynchronisation.
// =====================================================================================

const http = require('node:http');
const crypto = require('node:crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = Number(process.env.PORT || 8080);
const PROTOCOL = 2;
const MAX_HUMANS = 12;            // 12 participants maximum : les bots complètent
const TURN_MS = 50;               // 20 tours par seconde
const TICKS_PER_TURN = 3;         // simulation à 60 Hz sur chaque appareil
const START_DELAY_MS = 1200;      // laisse le temps aux appareils de générer la carte
const IDLE_MS = 450;              // sans commande depuis 450 ms : personnage immobile
const REJOIN_GRACE_MS = 120000;   // 2 min pour revenir après une coupure
const QUICK_FIRST_WAIT_MS = 30000;
const QUICK_JOIN_EXTEND_MS = 10000;
const QUICK_MAX_WAIT_MS = 60000;
const QUICK_SOON_MS = 2500;       // départ rapide quand tout le monde est prêt / salon plein
const LOBBY_MAX_AGE_MS = 30 * 60000;
const MATCH_MAX_MS = 40 * 60000;
const MAX_ROOMS = 300;
const HISTORY_CHUNK = 600;
const ALPHABET = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const DIFFS = ['calm', 'normal', 'hard', 'hunt'];
const AIM_KEEP = 7000;            // visée « inchangée » (avant la première commande)
const LOOT_ACTIONS = new Set(['take', 'takeeq', 'all', 'eqbag', 'drop', 'close']);

const rooms = new Map();          // code -> salon
const bindings = new Map();       // ws -> { room, player }
let quickCode = null;             // salon public en cours de remplissage
const startedAt = Date.now();
let matchesStarted = 0;

// ------------------------------------------------------------------ utilitaires
function send(ws, data) {
  if (ws && ws.readyState === WebSocket.OPEN) ws.send(typeof data === 'string' ? data : JSON.stringify(data));
}
function roomCode() {
  let code;
  do {
    code = '';
    for (let i = 0; i < 6; i++) code += ALPHABET[crypto.randomInt(ALPHABET.length)];
  } while (rooms.has(code));
  return code;
}
function cleanName(value, fallback) {
  return String(value || fallback).replace(/[<>&"'`\u0000-\u001f]/g, '').trim().slice(0, 18) || fallback;
}
function cleanProfile(value, fallbackName) {
  if (!value || typeof value !== 'object' || Array.isArray(value)) return null;
  let safe;
  try { safe = JSON.parse(JSON.stringify(value)); } catch { return null; }
  safe.name = cleanName(safe.name, fallbackName);
  safe.cls = typeof safe.cls === 'string' ? safe.cls.slice(0, 24) : 'assault';
  if (JSON.stringify(safe).length > 12000) return null;
  return safe;
}
function int(v, lo, hi, d) {
  return Number.isInteger(v) ? Math.max(lo, Math.min(hi, v)) : d;
}
// Commande compacte : [mx*100, my*100, visée*1000, distance grenade*10, boutons (bits), arme demandée]
function cleanInput(a) {
  if (!Array.isArray(a) || a.length < 6) return null;
  return [int(a[0], -100, 100, 0), int(a[1], -100, 100, 0), int(a[2], -7000, 7000, 0),
    int(a[3], 0, 400, 110), int(a[4], 0, 0x3ffff, 0), int(a[5], -1, 2, -1)];
}
function cleanActions(list) {
  if (!Array.isArray(list)) return [];
  const out = [];
  for (const a of list.slice(0, 6)) {
    if (Array.isArray(a) && LOOT_ACTIONS.has(a[0])) out.push([a[0], int(a[1], 0, 500, 0)]);
  }
  return out;
}
function humansConnected(room) {
  return room.players.filter(p => p.connected && !p.left).length;
}

// ------------------------------------------------------------------ salons
function createRoom(kind, opts) {
  const room = {
    code: roomCode(), kind, state: 'lobby', createdAt: Date.now(),
    mode: kind === 'quick' ? 'ffa' : (opts.mode === 'ffa' ? 'ffa' : 'team'),
    diff: DIFFS.includes(opts.diff) ? opts.diff : 'normal',
    theme: typeof opts.theme === 'string' ? opts.theme.slice(0, 40) : 'random',
    players: [], hostId: null, startAt: 0,
    seed: 0, t0: 0, turn: 0, history: [], events: [], hashes: new Map(), desyncs: 0, matchStr: ''
  };
  rooms.set(room.code, room);
  return room;
}
function addPlayer(room, ws, profile) {
  const player = {
    id: crypto.randomBytes(6).toString('hex'), token: crypto.randomBytes(12).toString('hex'),
    slot: room.players.length, profile, ws, connected: true, left: false, ready: false,
    discAt: 0, lastInputAt: 0, inp: [0, 0, AIM_KEEP, 110, 0, -1], orBits: 0, slotReq: -1, actions: [], lastStr: null, simTurn: -1
  };
  room.players.push(player);
  if (!room.hostId) room.hostId = player.id;
  bindings.set(ws, { room: room.code, player });
  return player;
}
function lobbyFor(room, p, now) {
  return {
    type: 'lobby', code: room.code, kind: room.kind, you: p.slot, token: p.token,
    host: room.players.find(q => q.id === room.hostId)?.slot ?? 0,
    mode: room.mode, diff: room.diff, max: MAX_HUMANS,
    startsIn: room.startAt ? Math.max(0, room.startAt - now) : null,
    players: room.players.map(q => ({ s: q.slot, n: q.profile.name, c: q.profile.cls, r: q.ready }))
  };
}
function broadcastLobby(room) {
  const now = Date.now();
  for (const p of room.players) send(p.ws, lobbyFor(room, p, now));
}
function closeRoom(room, message) {
  for (const p of room.players) {
    if (p.ws) { send(p.ws, { type: 'closed', message }); bindings.delete(p.ws); }
  }
  rooms.delete(room.code);
  if (quickCode === room.code) quickCode = null;
}
function removeFromLobby(room, p) {
  room.players = room.players.filter(q => q !== p);
  room.players.forEach((q, i) => { q.slot = i; });
  if (!room.players.length) { closeRoom(room, 'Salon vide.'); return; }
  if (room.hostId === p.id) room.hostId = room.players[0].id;
  if (room.kind === 'quick') checkAllReady(room);
  broadcastLobby(room);
}
function checkAllReady(room) {
  if (room.players.length && room.players.every(q => q.ready)) {
    room.startAt = Math.min(room.startAt || Infinity, Date.now() + QUICK_SOON_MS);
  }
}
function startMatch(room) {
  if (room.state !== 'lobby') return;
  room.state = 'playing';
  if (quickCode === room.code) quickCode = null;
  room.seed = crypto.randomInt(1, 0x7fffffff);
  room.players.forEach((q, i) => { q.slot = i; q.lastInputAt = 0; });
  const match = {
    seed: room.seed, theme: room.theme, dung: 0, diff: room.diff, mode: room.mode,
    tpt: TICKS_PER_TURN, turnMs: TURN_MS, cap: MAX_HUMANS, code: room.code,
    players: room.players.map(q => Object.assign({}, q.profile, { slot: q.slot }))
  };
  room.matchStr = JSON.stringify(match);
  room.t0 = Date.now() + START_DELAY_MS;
  room.turn = 0;
  matchesStarted++;
  for (const p of room.players) send(p.ws, startMsg(room, p));
  console.log(`[${room.code}] partie ${room.kind} lancée : ${room.players.length} joueur(s) + ${MAX_HUMANS - room.players.length} bot(s), mode ${room.mode}`);
}
function startMsg(room, p) {
  return `{"type":"start","you":${p.slot},"token":"${p.token}","code":"${room.code}","turn":${room.turn},"match":${room.matchStr}}`;
}

// ------------------------------------------------------------------ tours de jeu
function emitTurn(room, now) {
  const n = room.turn;
  const inputs = new Array(room.players.length).fill(null);
  let acts = null;
  for (const p of room.players) {
    let arr;
    if (p.left || !p.connected || now - p.lastInputAt > IDLE_MS) {
      arr = [0, 0, p.inp[2], p.inp[3], 0, -1];   // immobile, garde son orientation
      p.orBits = 0;
      p.slotReq = -1;
      p.actions.length = 0;
    } else {
      arr = [p.inp[0], p.inp[1], p.inp[2], p.inp[3], (p.inp[4] | p.orBits) >>> 0, p.slotReq];
      p.orBits = 0;
      p.slotReq = -1;                             // changement d'arme : une seule fois
      if (p.actions.length) {
        acts = acts || [];
        for (const a of p.actions) acts.push([p.slot, a[0], a[1]]);
        p.actions.length = 0;
      }
    }
    const s = arr.join(',');
    if (s !== p.lastStr) { inputs[p.slot] = arr; p.lastStr = s; }   // null = inchangé
  }
  let str = `{"type":"t","n":${n},"i":${JSON.stringify(inputs)}`;
  if (acts) str += `,"a":${JSON.stringify(acts)}`;
  if (room.events.length) { str += `,"e":${JSON.stringify(room.events)}`; room.events = []; }
  str += '}';
  room.history.push(str);
  room.turn++;
  for (const p of room.players) if (p.connected && p.ws) send(p.ws, str);
}
function markLeft(room, p) {
  if (p.left) return;
  p.left = true;
  p.connected = false;
  if (p.ws) bindings.delete(p.ws);
  p.ws = null;
  if (room.state === 'playing') room.events.push(['left', p.slot]);
}
function sendHistory(ws, room, from) {
  from = Math.max(0, Math.min(room.history.length, from | 0));
  for (let i = from; i < room.history.length; i += HISTORY_CHUNK) {
    const part = room.history.slice(i, i + HISTORY_CHUNK);
    send(ws, `{"type":"turns","from":${i},"list":[${part.join(',')}]}`);
  }
}

// ------------------------------------------------------------------ messages
function handle(ws, msg) {
  const b = bindings.get(ws);
  const type = msg.type;

  if (type === 'ping') return send(ws, { type: 'pong', c: msg.c, n: b ? rooms.get(b.room)?.turn ?? 0 : 0 });

  if (type === 'quick' || type === 'create' || type === 'join' || type === 'rejoin') {
    if (msg.v !== PROTOCOL) return send(ws, { type: 'error', code: 'proto', message: 'Version du jeu différente du serveur : recharge la page du jeu.' });
    if (b) return send(ws, { type: 'error', code: 'bad', message: 'Tu es déjà dans un salon.' });

    if (type === 'rejoin') {
      const room = rooms.get(String(msg.code || '').toUpperCase());
      const p = room && room.players.find(q => q.token === msg.token);
      if (!room || !p || p.left) return send(ws, { type: 'error', code: 'gone', message: 'Cette partie n’existe plus.' });
      if (p.ws && p.ws !== ws) { bindings.delete(p.ws); try { p.ws.close(4000, 'remplacé'); } catch {} }
      p.ws = ws; p.connected = true; p.discAt = 0; p.lastInputAt = 0;
      bindings.set(ws, { room: room.code, player: p });
      if (room.state === 'lobby') return send(ws, lobbyFor(room, p, Date.now()));
      send(ws, startMsg(room, p));
      sendHistory(ws, room, Number.isInteger(msg.from) ? msg.from : 0);
      console.log(`[${room.code}] ${p.profile.name} revient (tour ${msg.from} → ${room.turn})`);
      return;
    }

    if (rooms.size >= MAX_ROOMS) return send(ws, { type: 'error', code: 'busy', message: 'Serveur plein, réessaie dans un instant.' });
    const profile = cleanProfile(msg.profile, 'Joueur');
    if (!profile) return send(ws, { type: 'error', code: 'bad', message: 'Profil joueur invalide.' });

    let room;
    if (type === 'quick') {
      room = quickCode && rooms.get(quickCode);
      if (!room || room.state !== 'lobby' || room.players.length >= MAX_HUMANS) {
        room = createRoom('quick', {});
        quickCode = room.code;
      }
    } else if (type === 'create') {
      room = createRoom('private', msg.match || {});
    } else {
      room = rooms.get(String(msg.code || '').trim().toUpperCase());
      if (!room || room.kind !== 'private') return send(ws, { type: 'error', code: 'notfound', message: 'Code de salon introuvable.' });
      if (room.state !== 'lobby') return send(ws, { type: 'error', code: 'started', message: 'Cette partie a déjà commencé.' });
      if (room.players.length >= MAX_HUMANS) return send(ws, { type: 'error', code: 'full', message: `Ce salon est complet (${MAX_HUMANS} joueurs maximum).` });
    }
    const p = addPlayer(room, ws, profile);
    if (room.kind === 'quick') {
      const now = Date.now();
      if (room.players.length === 1) room.startAt = now + QUICK_FIRST_WAIT_MS;
      else room.startAt = Math.min(room.createdAt + QUICK_MAX_WAIT_MS, Math.max(room.startAt, now + QUICK_JOIN_EXTEND_MS));
      if (room.players.length >= MAX_HUMANS) room.startAt = Math.min(room.startAt, now + QUICK_SOON_MS);
    }
    console.log(`[${room.code}] ${p.profile.name} rejoint (${room.kind}, ${room.players.length}/${MAX_HUMANS})`);
    broadcastLobby(room);
    return;
  }

  if (!b) return send(ws, { type: 'error', code: 'bad', message: 'Rejoins un salon avant.' });
  const room = rooms.get(b.room);
  const p = b.player;
  if (!room) { bindings.delete(ws); return send(ws, { type: 'error', code: 'gone', message: 'Salon fermé.' }); }

  switch (type) {
    case 'in':
      if (room.state !== 'playing' || p.left) return;
      {
        const v = cleanInput(msg.i);
        if (!v) return;
        p.inp = v;
        p.orBits = (p.orBits | v[4]) >>> 0;
        if (v[5] !== -1) p.slotReq = v[5];
        p.lastInputAt = Date.now();
        if (msg.a) for (const a of cleanActions(msg.a)) if (p.actions.length < 12) p.actions.push(a);
      }
      return;
    case 'hash':
      if (room.state !== 'playing' || !Number.isInteger(msg.n) || typeof msg.h !== 'string') return;
      p.simTurn = msg.n;
      {
        const rec = room.hashes.get(msg.n);
        if (!rec) {
          room.hashes.set(msg.n, { h: msg.h.slice(0, 40), slot: p.slot, bad: false });
          if (room.hashes.size > 80) room.hashes.delete(room.hashes.keys().next().value);
        } else if (rec.h !== msg.h && !rec.bad) {
          rec.bad = true;
          room.desyncs++;
          console.warn(`[${room.code}] DÉSYNCHRONISATION au tour ${msg.n} entre les joueurs ${rec.slot} et ${p.slot}`);
          for (const q of room.players) send(q.ws, { type: 'desync', n: msg.n, slots: [rec.slot, p.slot] });
        }
      }
      return;
    case 'ready':
      if (room.state !== 'lobby') return;
      p.ready = !!msg.on;
      if (room.kind === 'quick') checkAllReady(room);
      broadcastLobby(room);
      return;
    case 'opts':
      if (room.state !== 'lobby' || room.kind !== 'private' || room.hostId !== p.id) return;
      if (msg.mode === 'ffa' || msg.mode === 'team') room.mode = msg.mode;
      if (DIFFS.includes(msg.diff)) room.diff = msg.diff;
      broadcastLobby(room);
      return;
    case 'start':
      if (room.state !== 'lobby') return;
      if (room.kind === 'private' && room.hostId !== p.id) return send(ws, { type: 'error', code: 'bad', message: 'Seul l’hôte peut lancer la partie.' });
      startMatch(room);
      return;
    case 'leave':
      leave(ws, true);
      return;
  }
}

function leave(ws, voluntary) {
  const b = bindings.get(ws);
  if (!b) return;
  bindings.delete(ws);
  const room = rooms.get(b.room);
  const p = b.player;
  if (!room || p.ws !== ws) return;
  if (room.state === 'lobby') { p.ws = null; removeFromLobby(room, p); return; }
  if (voluntary) { markLeft(room, p); console.log(`[${room.code}] ${p.profile.name} quitte la partie`); }
  else { p.connected = false; p.ws = null; p.discAt = Date.now(); console.log(`[${room.code}] ${p.profile.name} déconnecté (peut revenir)`); }
}

// ------------------------------------------------------------------ horloge
setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    if (room.state === 'lobby') {
      if (room.kind === 'quick' && room.startAt && now >= room.startAt) startMatch(room);
      else if (now - room.createdAt > LOBBY_MAX_AGE_MS) closeRoom(room, 'Salon expiré.');
      continue;
    }
    // tours dus depuis le début de la partie (rattrape un léger retard du minuteur)
    let k = 0;
    while (now >= room.t0 + room.turn * TURN_MS && k++ < 10) emitTurn(room, now);
    if (now > room.t0 + (room.turn + 10) * TURN_MS) room.t0 = now - room.turn * TURN_MS;
    for (const p of room.players) {
      if (!p.left && !p.connected && p.discAt && now - p.discAt > REJOIN_GRACE_MS) {
        markLeft(room, p);
        console.log(`[${room.code}] ${p.profile.name} n’est pas revenu : un bot reprend son personnage`);
      }
    }
    const anyone = room.players.some(p => !p.left);
    if (!anyone || now - room.t0 > MATCH_MAX_MS) closeRoom(room, 'Partie terminée.');
  }
}, 15);

// ------------------------------------------------------------------ HTTP + WebSocket
const server = http.createServer((req, res) => {
  const url = (req.url || '/').split('?')[0];
  const headers = {
    'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store',
    'access-control-allow-origin': '*', 'access-control-allow-methods': 'GET, OPTIONS'
  };
  if (req.method === 'OPTIONS') { res.writeHead(204, headers); return res.end(); }
  if (url === '/' || url === '/health') {
    let players = 0, playing = 0;
    for (const r of rooms.values()) { players += humansConnected(r); if (r.state === 'playing') playing++; }
    const q = quickCode && rooms.get(quickCode);
    res.writeHead(200, headers);
    return res.end(JSON.stringify({
      ok: true, service: 'outpost-raid-ws', protocol: PROTOCOL, rooms: rooms.size, playing, players,
      quick: q ? { waiting: q.players.length, startsIn: Math.max(0, q.startAt - Date.now()) } : null,
      maxPlayers: MAX_HUMANS, matches: matchesStarted, uptime: Math.round((Date.now() - startedAt) / 1000)
    }));
  }
  res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8', 'access-control-allow-origin': '*' });
  res.end('Not found');
});

const wss = new WebSocketServer({ server, maxPayload: 32 * 1024, perMessageDeflate: false });
wss.on('connection', ws => {
  ws.isAlive = true;
  ws.budget = 200;
  ws.budgetAt = Date.now();
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', raw => {
    // limite anti-abus : ~120 messages par seconde
    const now = Date.now();
    ws.budget = Math.min(240, ws.budget + (now - ws.budgetAt) * 0.12);
    ws.budgetAt = now;
    if (ws.budget < 1) return;
    ws.budget--;
    let msg;
    try { msg = JSON.parse(raw.toString()); } catch { return send(ws, { type: 'error', code: 'bad', message: 'Message invalide.' }); }
    if (!msg || typeof msg.type !== 'string') return;
    try { handle(ws, msg); } catch (e) { console.error('Erreur message', e); }
  });
  ws.on('close', () => leave(ws, false));
  ws.on('error', () => leave(ws, false));
});

// détecte les connexions mortes (téléphone hors réseau)
setInterval(() => {
  for (const ws of wss.clients) {
    if (!ws.isAlive) { ws.terminate(); continue; }
    ws.isAlive = false;
    try { ws.ping(); } catch {}
  }
}, 20000);

server.listen(PORT, '0.0.0.0', () => console.log(`Outpost Raid — serveur multijoueur (protocole ${PROTOCOL}) sur le port ${PORT}`));
