'use strict';

const http = require('node:http');
const crypto = require('node:crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = Number(process.env.PORT || 8080);
const rooms = new Map();
const clients = new Map();
const alphabet = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const MAX_FRAME_INPUTS = 2;

function send(ws, data) {
  if (ws.readyState === WebSocket.OPEN) ws.send(JSON.stringify(data));
}
function roomCode() {
  let code = '';
  for (let i = 0; i < 6; i++) code += alphabet[crypto.randomInt(alphabet.length)];
  return code;
}
function cleanName(value, fallback) {
  return String(value || fallback).replace(/[<>\u0000-\u001f]/g, '').slice(0, 18) || fallback;
}
function cleanProfile(value, fallbackName) {
  if (!value || typeof value !== 'object' || Array.isArray(value)) return null;
  const safe = JSON.parse(JSON.stringify(value));
  safe.name = cleanName(safe.name, fallbackName);
  safe.cls = typeof safe.cls === 'string' ? safe.cls.slice(0, 24) : 'assault';
  // Limit message size and reject unexpected deep/large profile data.
  if (JSON.stringify(safe).length > 12000) return null;
  return safe;
}
function safeNumber(v, fallback = 0) {
  return typeof v === 'number' && Number.isFinite(v) ? Math.max(-10000, Math.min(10000, v)) : fallback;
}
function cleanInput(value) {
  if (!value || typeof value !== 'object' || Array.isArray(value)) return null;
  const input = {};
  for (const k of ['mx', 'my', 'aim', 'fd']) input[k] = safeNumber(value[k]);
  for (const k of ['sprint', 'fire', 'zoom', 'crouch', 'roll', 'frag', 'melee', 'wall', 'reload', 'a', 'b', 'flash', 'use', 'med', 'cell', 'smoke', 'swap']) input[k] = value[k] === true;
  input.slot = Number.isInteger(value.slot) && value.slot >= -1 && value.slot <= 2 ? value.slot : -1;
  return input;
}
function cleanActions(value) {
  if (!Array.isArray(value)) return [];
  const allowed = new Set(['take', 'takeeq', 'all', 'eqbag', 'drop', 'close']);
  return value.slice(0, 6).filter(a => a && a.type === 'loot' && allowed.has(a.action)).map(a => ({
    type: 'loot', action: a.action,
    index: Number.isInteger(a.index) ? Math.max(0, Math.min(500, a.index)) : 0
  }));
}
function roomPlayers(room) {
  return room.players.filter(Boolean).map(p => ({ slot: p.slot, name: p.profile.name }));
}
function leave(ws) {
  const p = clients.get(ws);
  if (!p) return;
  clients.delete(ws);
  const room = rooms.get(p.room);
  if (!room) return;
  room.closed = true;
  for (const other of room.players) {
    if (other && other.ws !== ws) send(other.ws, { type: 'peer-left' });
    if (other) clients.delete(other.ws);
  }
  rooms.delete(room.code);
}
function maybeStart(room) {
  if (room.started || !room.players[0] || !room.players[1]) return;
  room.started = true;
  const match = {
    seed: room.match.seed,
    theme: room.match.theme,
    dung: room.match.dung,
    diff: room.match.diff,
    players: [room.players[0].profile, room.players[1].profile]
  };
  for (const p of room.players) send(p.ws, { type: 'start', match });
}
function processInput(room, player, msg) {
  if (!room.started || room.closed) return;
  if (!Number.isInteger(msg.tick) || msg.tick < room.nextTick || msg.tick > room.nextTick + 2) return;
  const input = cleanInput(msg.input);
  if (!input) return;
  let row = room.pending.get(msg.tick);
  if (!row) {
    row = new Array(MAX_FRAME_INPUTS).fill(null);
    room.pending.set(msg.tick, row);
  }
  if (row[player.slot]) return;
  row[player.slot] = { input, actions: cleanActions(msg.actions) };
  while (true) {
    const current = room.pending.get(room.nextTick);
    if (!current || !current[0] || !current[1]) break;
    room.pending.delete(room.nextTick);
    const packet = { type: 'tick', tick: room.nextTick, inputs: current };
    for (const p of room.players) send(p.ws, packet);
    room.nextTick++;
  }
}

const server = http.createServer((req, res) => {
  if (req.url === '/' || req.url === '/health') {
    res.writeHead(200, { 'content-type': 'application/json; charset=utf-8', 'cache-control': 'no-store' });
    return res.end(JSON.stringify({ ok: true, service: 'outpost-raid-ws', rooms: rooms.size, protocol: 1 }));
  }
  res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
  res.end('Not found');
});

const wss = new WebSocketServer({ server, maxPayload: 24 * 1024, perMessageDeflate: false });
wss.on('connection', ws => {
  ws.on('message', raw => {
    let msg;
    try { msg = JSON.parse(raw.toString()); }
    catch { return send(ws, { type: 'error', message: 'Message invalide.' }); }
    if (!msg || typeof msg.type !== 'string') return send(ws, { type: 'error', message: 'Type de message manquant.' });

    if (msg.type === 'create' || msg.type === 'join') {
      if (clients.has(ws)) return send(ws, { type: 'error', message: 'Tu es déjà dans un salon.' });
      const profile = cleanProfile(msg.profile, msg.type === 'create' ? 'Joueur 1' : 'Joueur 2');
      if (!profile) return send(ws, { type: 'error', message: 'Profil joueur invalide.' });
      let room;
      if (msg.type === 'create') {
        if (!msg.match || !Number.isInteger(msg.match.seed)) return send(ws, { type: 'error', message: 'Paramètres de partie invalides.' });
        let code;
        do { code = roomCode(); } while (rooms.has(code));
        room = {
          code, players: [null, null], started: false, closed: false,
          match: {
            seed: msg.match.seed >>> 0,
            theme: typeof msg.match.theme === 'string' ? msg.match.theme.slice(0, 40) : 'random',
            dung: 0,
            diff: ['calm', 'normal', 'hard', 'hunt'].includes(msg.match.diff) ? msg.match.diff : 'normal'
          }, pending: new Map(), nextTick: 0, createdAt: Date.now()
        };
        rooms.set(code, room);
      } else {
        const code = String(msg.code || '').trim().toUpperCase();
        room = rooms.get(code);
        if (!room || room.closed) return send(ws, { type: 'error', message: 'Code de salon introuvable.' });
        if (room.started) return send(ws, { type: 'error', message: 'Cette partie a déjà commencé.' });
      }
      if (room.players.filter(Boolean).length >= 2) return send(ws, { type: 'error', message: 'Ce salon est complet (2 joueurs maximum).' });
      const slot = room.players[0] ? 1 : 0;
      profile.name = cleanName(profile.name, `Joueur ${slot + 1}`);
      const player = { id: crypto.randomBytes(8).toString('hex'), slot, profile, ws, room: room.code };
      room.players[slot] = player;
      clients.set(ws, player);
      send(ws, { type: msg.type === 'create' ? 'created' : 'joined', slot, code: room.code });
      if (slot === 1) send(room.players[0].ws, { type: 'peer-joined', name: profile.name });
      maybeStart(room);
      return;
    }

    const player = clients.get(ws);
    if (!player) return send(ws, { type: 'error', message: 'Crée ou rejoins un salon avant.' });
    const room = rooms.get(player.room);
    if (!room || room.closed) return send(ws, { type: 'error', message: 'Salon fermé.' });

    if (msg.type === 'input') return processInput(room, player, msg);
    if (msg.type === 'leave') { leave(ws); return; }
    if (msg.type === 'ping') return send(ws, { type: 'pong', at: Date.now() });
  });
  ws.on('close', () => leave(ws));
  ws.on('error', () => leave(ws));
});

server.listen(PORT, '0.0.0.0', () => console.log(`Outpost Raid WebSocket server listening on ${PORT}`));
