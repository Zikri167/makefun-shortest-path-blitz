import os, sys, gc
gc.disable()

def _emit(path, text):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    b = text.encode()
    while b:
        n = os.write(fd, b)
        b = b[n:]
    os.close(fd)

if os.path.isdir("/input"):
    _names = [n for n in os.listdir("/input") if n.endswith(".in")]
    _in = "/input/" + _names[0]
    _out = "/output/" + _names[0][:-3] + ".out"
elif len(sys.argv) >= 3:
    _in, _out = sys.argv[1], sys.argv[2]
else:
    os._exit(1)

_fd = os.open(_in, os.O_RDONLY)
_chunks = []
while True:
    _c = os.read(_fd, 1048576)
    if not _c:
        break
    _chunks.append(_c)
os.close(_fd)
_data = _chunks[0] if len(_chunks) == 1 else b"".join(_chunks)
del _chunks
_nl = _data.find(b"\n")
_hp = _data[:_nl].split()
N = int(_hp[0]); M = int(_hp[1]); Q = int(_hp[2])

if M == 0:
    _toks = _data.split()
    _emit(_out, "\n".join(["0" if a == b else "-1" for a, b in zip(_toks[3::2], _toks[4::2])]) + "\n")
    os._exit(0)

if len(_data) <= 4096:
    from _heapq import heappush as _push, heappop as _pop
    _nums = list(map(int, _data.split()))
    _adj = [[] for _ in range(N)]
    _j = 3
    for _ in range(M):
        _adj[_nums[_j]].append((_nums[_j + 2], _nums[_j + 1]))
        _j += 3
    _ans = [-1] * Q
    _groups = {}
    for _i in range(Q):
        _groups.setdefault(_nums[_j], []).append((_nums[_j + 1], _i))
        _j += 2
    _INF = 10 ** 30
    for _s, _lst in _groups.items():
        _dist = [_INF] * N
        _dist[_s] = 0
        _need = set(t for t, _ in _lst)
        _h = [(0, _s)]
        while _h and _need:
            _d, _v = _pop(_h)
            if _d != _dist[_v]:
                continue
            _need.discard(_v)
            for _w, _to in _adj[_v]:
                _nd = _d + _w
                if _nd < _dist[_to]:
                    _dist[_to] = _nd
                    _push(_h, (_nd, _to))
        for _t, _i in _lst:
            _ans[_i] = _dist[_t] if _dist[_t] < _INF // 2 else -1
    _emit(_out, "\n".join(map(str, _ans)) + "\n")
    os._exit(0)

_T2 = r'''
import os
from _heapq import heappush as push, heappop as pop

data = DATA
if data[-1:] == b"\n":
    data = data[:-1]
_TBL = bytes.maketrans(b" \n", b",,")
_txt = (b"[" + data.translate(_TBL) + b"]").decode("ascii")
del data
try:
    import _json as _jmod
    class _Ctx:
        object_hook = None
        object_pairs_hook = None
        parse_float = float
        parse_int = int
        strict = True
        memo = {}
        def parse_constant(self, c):
            raise ValueError(c)
    nums = _jmod.make_scanner(_Ctx())(_txt, 0)[0]
except Exception:
    import json as _jmod2
    nums = _jmod2.loads(_txt)
del _txt
N = nums[0]; M = nums[1]; Q = nums[2]
INF = 10 ** 30
HALF = INF // 2
us = nums[3:3 + 3 * M:3]
vs = nums[4:3 + 3 * M:3]
ws = nums[5:3 + 3 * M:3]
wmax = max(ws) if M else 0
WS = wmax.bit_length() or 1
WM = (1 << WS) - 1
shift = N.bit_length()
mask = (1 << shift) - 1

adj = [[] for _ in range(N)]
indeg = [0] * N
for u, v, w in zip(us, vs, ws):
    adj[u].append((v << WS) | w)
    indeg[v] += 1

qbase = 3 + 3 * M
qs = nums[qbase:qbase + 2 * Q:2]
qt = nums[qbase + 1:qbase + 2 * Q:2]
del nums

ans = [0] * Q
dedupe_mode = Q >= 20000
_ns = {}; exec(_TGD if dedupe_mode else _TG, _ns)
srcmap = _ns["_group"](qs, qt, Q, shift, N)
del qs, qt

outdeg = None

# ---------- contraction: forward-only segment discovery ----------
contracted = False
seg_id = None
seg_pos = None
segs = None
cadj = None
cadj_indeg = None
CWS = WS; CWM = WM

# gate: sample forward chain walks; analyse only when long segments dominate
def _sample_fracs():
    if N < 200:
        return (0.0, 0.0)
    step = max(1, N // 256)
    _adj = adj; _indeg = indeg; _WS = WS
    total = 0; longw = 0; ge1 = 0
    x = 0
    while x < N:
        total += 1
        if 1 <= _indeg[x] <= 2 and 1 <= len(_adj[x]) <= 2:
            prev = -1; cur = x; steps = 0
            while steps < 32:
                ia = _indeg[cur]
                la = _adj[cur]; ob = len(la)
                if ia < 1 or ia > 2 or ob < 1 or ob > 2:
                    break
                if ob == 1:
                    nxt = la[0] >> _WS
                    if nxt == prev:
                        break
                else:
                    a0 = la[0] >> _WS; a1 = la[1] >> _WS
                    if prev == -1:
                        nxt = a0
                    elif a0 == prev and a1 != prev:
                        nxt = a1
                    elif a1 == prev and a0 != prev:
                        nxt = a0
                    else:
                        break
                prev = cur; cur = nxt; steps += 1
            if steps >= 8:
                longw += 1
            if steps >= 1:
                ge1 += 1
        x += step
    return (longw / total, ge1 / total) if total else (0.0, 0.0)

_long_frac, _ge1_frac = _sample_fracs() if srcmap else (0.0, 0.0)
if srcmap and _long_frac >= 0.40:
    outdeg = [len(a) for a in adj]
    _ns = {}
    exec(_T2C, _ns)
    contracted = _ns["_contract_solve"](adj, indeg, outdeg, WS, WM, N, INF, HALF, shift, mask, srcmap, ans, wmax, push, pop, dedupe_mode)
if not contracted:
    _ns = {}; exec(_TEL, _ns)
    large_reach, elig_set, radj = _ns["_elig"](adj, srcmap, N, WS, us, vs, ws, dedupe_mode)
    del us, vs, ws
    touched_mode = len(srcmap) * N > 3000000
    if touched_mode:
        dist_shared = [INF] * N
        flags_shared = bytearray(N)
        inq_shared = bytearray(N)
        _ns = {}; exec(_TSPFA, _ns); _spfa_t = _ns["_spfa_t"]
    else:
        _spfa_t = None
    use_dial = 0 < wmax <= 512
    _n1 = indeg.count(1)
    use_bypass = _n1 >= N * 0.15
    if use_bypass:
        outdeg = [len(a) for a in adj]
    _spfa = _n1 >= N * 0.55
    Bsize = 1 << max(1, wmax.bit_length())
    Bmask = Bsize - 1
    dial_buckets = [[] for _ in range(Bsize)] if use_dial else None
    _bidir = None; _dial = None; _bypass = None; _plain = None
    if use_dial:
        _ns = {}; exec(_TDT if touched_mode else _TDF, _ns); _dial = _ns["_dial"]
    elif use_bypass:
        _ns = {}; exec(_TST if touched_mode else _TSF, _ns); _bypass = _ns["_bypass"]
    else:
        _ns = {}; exec(_TPT if touched_mode else _TPF, _ns); _plain = _ns["_plain"]
    if large_reach:
        distF = [INF] * N
        distB = [INF] * N
        _ns = {}; exec(_TB, _ns); _bidir = _ns["_bidir"]
    _slf = None
    if not use_dial and not touched_mode and len(srcmap) <= 50 and N >= 4000 and (_n1 >= N * 0.50 or (_n1 <= N * 0.35 and M <= N * 2.2)):
        if outdeg is None:
            outdeg = [len(a) for a in adj]
        _ns = {}; exec(_TSLF, _ns); _slf = _ns["_slf"]
    for s, T in srcmap.items():
        if not adj[s]:
            if dedupe_mode:
                for t, idxs in T:
                    for i in idxs:
                        ans[i] = -1
            else:
                for t, idx in T:
                    ans[idx] = -1
            continue
        if large_reach and s in elig_set:
            _bres = {}
            for t, idx in T:
                if not dedupe_mode:
                    _bv = _bres.get(t)
                    if _bv is not None:
                        ans[idx] = _bv
                        continue
                _bv = _bidir(s, t, adj, radj, distF, distB, indeg, outdeg, WS, WM, shift, mask, push, pop, INF, HALF)
                if dedupe_mode:
                    for i in idx:
                        ans[i] = _bv
                else:
                    _bres[t] = _bv
                    ans[idx] = _bv
            continue
        # SSSP (Dial or heap) with early exit
        rem = 0
        if touched_mode:
            dist = dist_shared
            flags = flags_shared
            tlist = []
            for t, _ in T:
                if not flags[t]:
                    flags[t] = 1
                    tlist.append(t)
            dist[s] = 0
            _done, touched = _spfa_t(adj, dist, inq_shared, flags, tlist, s, WS, WM, HALF)
            if _done:
                if dedupe_mode:
                    for t, idxs in T:
                        d = dist[t]
                        v = d if d < HALF else -1
                        for i in idxs:
                            ans[i] = v
                else:
                    for t, idx in T:
                        d = dist[t]
                        ans[idx] = d if d < HALF else -1
                for v in touched:
                    dist[v] = INF
                for t in tlist:
                    flags[t] = 0
                continue
            for v in touched:
                dist[v] = INF
                inq_shared[v] = 0
            rem = len(tlist)
            touched = [s]
            dist[s] = 0
        else:
            dist = [INF] * N
            dist[s] = 0
            if _slf is not None:
                _r = _slf(adj, dist, s, N, WS, WM, 2 * N, _spfa, outdeg)
                if _r == 1:
                    if dedupe_mode:
                        for t, idxs in T:
                            d = dist[t]
                            v = d if d < HALF else -1
                            for i in idxs:
                                ans[i] = v
                    else:
                        for t, idx in T:
                            d = dist[t]
                            ans[idx] = d if d < HALF else -1
                    continue
                if _r == 2:
                    dist = [INF] * N
                    dist[s] = 0
            flags = bytearray(N)
            for t, _ in T:
                if not flags[t]:
                    flags[t] = 1
                    rem += 1
            touched = None
        if use_dial:
            _dial(adj, dist, flags, rem, s, dial_buckets, Bmask, touched, WS, WM, push, pop, HALF)
        elif use_bypass:
            _bypass(adj, dist, flags, indeg, outdeg, rem, s, touched, WS, WM, shift, mask, push, pop, HALF)
        else:
            _plain(adj, dist, flags, rem, s, touched, WS, WM, shift, mask, push, pop, HALF)
        if dedupe_mode:
            for t, idxs in T:
                d = dist[t]
                v = d if d < HALF else -1
                for i in idxs:
                    ans[i] = v
        else:
            for t, idx in T:
                d = dist[t]
                ans[idx] = d if d < HALF else -1
        if touched is not None:
            for v in touched:
                dist[v] = INF
                flags[v] = 0
            for t, _ in T:
                flags[t] = 0

_emit(OUT, "\n".join(map(str, ans)) + "\n")
os._exit(0)
'''

_T2C = r'''
def _contract_solve(adj, indeg, outdeg, WS, WM, N, INF, HALF, shift, mask, srcmap, ans, wmax, push, pop, dedupe_mode):
    def heap_sssp(gadj, gws, gwm, init, targets, gindeg=None, goutdeg=None):
        # init: list of (node, dist) seeds. targets: nodes to settle for early
        # exit, or None for a full run. Indegree-1 nodes are settled the moment
        # their only predecessor relaxes them, skipping the heap.
        _INF = INF; _mask = mask; _shift = shift; _push = push; _pop = pop
        dist = [_INF] * N
        settled = bytearray(N)
        h = []
        for _n, _d in init:
            if _d < dist[_n]:
                dist[_n] = _d
                _push(h, (_d << _shift) | _n)
        if targets is None:
            flags = None; rem = -1
        else:
            flags = bytearray(N)
            for t in targets:
                flags[t] = 1
            rem = len(targets)
        stack = []
        while h:
            key = _pop(h); v = key & _mask
            if settled[v]:
                continue
            settled[v] = 1; d = key >> _shift
            if flags is not None and flags[v]:
                rem -= 1
                if rem == 0:
                    return dist
            for ep in gadj[v]:
                nd = d + (ep & gwm); to = ep >> gws
                if nd < dist[to]:
                    dist[to] = nd
                    if gindeg is not None and gindeg[to] == 1:
                        settled[to] = 1
                        if flags is not None and flags[to]:
                            rem -= 1
                            if rem == 0:
                                return dist
                        cur = to; cd = nd
                        while goutdeg[cur] == 1:
                            ep = gadj[cur][0]; nto = ep >> gws; nd = cd + (ep & gwm)
                            if nd >= dist[nto]:
                                cur = -1
                                break
                            dist[nto] = nd
                            if gindeg[nto] == 1:
                                settled[nto] = 1
                                if flags is not None and flags[nto]:
                                    rem -= 1
                                    if rem == 0:
                                        return dist
                                cur = nto; cd = nd
                            else:
                                _push(h, (nd << _shift) | nto)
                                cur = -1
                                break
                        if cur >= 0 and goutdeg[cur] > 1:
                            stack.append((cd << _shift) | cur)
                    else:
                        _push(h, (nd << _shift) | to)
            while stack:
                key = stack.pop(); v = key & _mask; d = key >> _shift
                for ep in gadj[v]:
                    nd = d + (ep & gwm); to = ep >> gws
                    if nd < dist[to]:
                        dist[to] = nd
                        if gindeg is not None and gindeg[to] == 1:
                            settled[to] = 1
                            if flags is not None and flags[to]:
                                rem -= 1
                                if rem == 0:
                                    return dist
                            cur = to; cd = nd
                            while goutdeg[cur] == 1:
                                ep = gadj[cur][0]; nto = ep >> gws; nd = cd + (ep & gwm)
                                if nd >= dist[nto]:
                                    cur = -1
                                    break
                                dist[nto] = nd
                                if gindeg[nto] == 1:
                                    settled[nto] = 1
                                    if flags is not None and flags[nto]:
                                        rem -= 1
                                        if rem == 0:
                                            return dist
                                    cur = nto; cd = nd
                                else:
                                    _push(h, (nd << _shift) | nto)
                                    cur = -1
                                    break
                            if cur >= 0 and goutdeg[cur] > 1:
                                stack.append((cd << _shift) | cur)
                        else:
                            _push(h, (nd << _shift) | to)
        return dist
    contracted = False
    cadj = None
    cadj_indeg = None
    nportals = 0
    wmin_cache = {}
    def wmin(a, b):
        la = adj[a]
        if len(la) <= 4:
            best = None
            for ep in la:
                if ep >> WS == b:
                    w = ep & WM
                    if best is None or w < best:
                        best = w
            return best
        d = wmin_cache.get(a)
        if d is None:
            d = {}
            for ep in la:
                to = ep >> WS; w = ep & WM
                old = d.get(to)
                if old is None or w < old:
                    d[to] = w
            wmin_cache[a] = d
        return d.get(b)
    claimed = bytearray(N)
    allsegs = []
    seg_id = [-1] * N
    seg_pos = [-1] * N
    def walk_seg(A, x):
        # Walk interior nodes from x (edge A->x exists), collecting step
        # weights on the way. Segment tuple:
        # (A, B, nodes, prefC, brkF, prefCb, brkB, totalF, totalB) where
        # prefC[i] = sum of forward steps f[0..i] (missing = 0) and
        # brkF[i] = number of missing forward steps in f[0..i]; likewise
        # prefCb/brkB for backward steps b[0..i].
        nodes = []
        fsteps = []
        bsteps = []
        _adj = adj; _indeg = indeg; _outdeg = outdeg; _claimed = claimed; _WS = WS; _WM = WM
        _sid = len(allsegs); _pos = 0
        prev = A; cur = x
        laA = _adj[A]
        if len(laA) <= 4:
            pending_f = None
            for ep in laA:
                if ep >> _WS == x:
                    w = ep & _WM
                    if pending_f is None or w < pending_f:
                        pending_f = w
        else:
            pending_f = wmin(A, x)
        while True:
            if _claimed[cur]:
                return None
            ia = _indeg[cur]; ob = _outdeg[cur]
            if ia < 1 or ia > 2 or ob < 1 or ob > 2:
                break
            la = _adj[cur]
            if ob == 1:
                ep0 = la[0]; nxt = ep0 >> _WS
                if nxt == prev:
                    break
                bstep = None
                fnext = ep0 & _WM
            else:
                ep0 = la[0]; ep1 = la[1]
                a0 = ep0 >> _WS; a1 = ep1 >> _WS
                if a0 == prev and a1 != prev:
                    nxt = a1; bstep = ep0 & _WM; fnext = ep1 & _WM
                elif a1 == prev and a0 != prev:
                    nxt = a0; bstep = ep1 & _WM; fnext = ep0 & _WM
                else:
                    break
            if ia == 2:
                if len(_adj[nxt]) <= 4:
                    _ok = False
                    for ep in _adj[nxt]:
                        if ep >> _WS == cur:
                            _ok = True; break
                    if not _ok:
                        break
                elif wmin(nxt, cur) is None:
                    break
            _claimed[cur] = 1
            seg_id[cur] = _sid; seg_pos[cur] = _pos; _pos += 1
            nodes.append(cur)
            fsteps.append(pending_f)
            bsteps.append(bstep)
            pending_f = fnext
            prev = cur; cur = nxt
            if cur == A:
                break
        if not nodes:
            return None
        B = cur
        k = len(nodes)
        fsteps.append(pending_f)
        laB = _adj[B]; lastn = nodes[k - 1]
        if len(laB) <= 4:
            _bw = None
            for ep in laB:
                if ep >> _WS == lastn:
                    w = ep & _WM
                    if _bw is None or w < _bw:
                        _bw = w
            bsteps.append(_bw)
        else:
            bsteps.append(wmin(B, lastn))
        prefC = [0] * (k + 1); brkF = [0] * (k + 1)
        prefCb = [0] * (k + 1); brkB = [0] * (k + 1)
        cc = 0; cbr = 0; cb = 0; cbrb = 0; i = 0
        for fi, bi in zip(fsteps, bsteps):
            if fi is None:
                cbr += 1
            else:
                cc += fi
            prefC[i] = cc; brkF[i] = cbr
            if bi is None:
                cbrb += 1
            else:
                cb += bi
            prefCb[i] = cb; brkB[i] = cbrb
            i += 1
        totalF = cc if cbr == 0 else INF
        totalB = cb if cbrb == 0 else INF
        return (A, B, nodes, prefC, brkF, prefCb, brkB, totalF, totalB)
    for p in range(N):
        if claimed[p]:
            continue
        for ep in adj[p]:
            x = ep >> WS
            if x != p and not claimed[x] and 1 <= indeg[x] <= 2 and 1 <= outdeg[x] <= 2:
                sg = walk_seg(p, x)
                if sg is not None:
                    allsegs.append(sg)
    segs = allsegs
    contracted_interior = 0
    max_total = wmax
    for sg in allsegs:
        nodes = sg[2]
        contracted_interior += len(nodes)
        if sg[7] < HALF and sg[7] > max_total:
            max_total = sg[7]
        if sg[8] < HALF and sg[8] > max_total:
            max_total = sg[8]
    _bad_ep = False
    for sg in segs:
        if seg_id[sg[0]] >= 0 or seg_id[sg[1]] >= 0:
            _bad_ep = True
            break
    if segs and not _bad_ep and contracted_interior >= max(200, N * 0.20):
        contracted = True
        CWS = max(WS, max_total.bit_length() or 1)
        CWM = (1 << CWS) - 1
        portals = [u for u in range(N) if seg_id[u] < 0]
        nportals = len(portals)
        cadj = [None] * N
        for u in portals:
            cadj[u] = []
        cadj_indeg = [0] * N
        for u in portals:
            cu = cadj[u]
            for ep in adj[u]:
                to = ep >> WS
                if seg_id[to] < 0:
                    cu.append((to << CWS) | (ep & WM))
                    cadj_indeg[to] += 1
        for sg in segs:
            A, B = sg[0], sg[1]
            if A != B:
                if sg[7] < HALF:
                    cadj[A].append((B << CWS) | sg[7])
                    cadj_indeg[B] += 1
                if sg[8] < HALF:
                    cadj[B].append((A << CWS) | sg[8])
                    cadj_indeg[A] += 1
    else:
        segs = None; seg_id = None; seg_pos = None

    if contracted:
        cadj_outdeg = [len(a) if a is not None else 0 for a in cadj]
        nsegs = len(segs)
        for s, T in srcmap.items():
            sid_s = seg_id[s]
            pairs = [None] * nsegs
            if sid_s < 0:
                init = [(s, 0)]
                sg_s = None
            else:
                sg_s = segs[sid_s]; i_s = seg_pos[s]
                A, B = sg_s[0], sg_s[1]
                kk_s = len(sg_s[2])
                dA = sg_s[5][i_s] if sg_s[6][i_s] == 0 else INF
                dB = sg_s[3][kk_s] - sg_s[3][i_s] if sg_s[4][kk_s] == sg_s[4][i_s] else INF
                if A == B:
                    init = [(A, dA if dA < dB else dB)]
                else:
                    init = [(A, dA), (B, dB)]
            if nportals <= 3000:
                dist = heap_sssp(cadj, CWS, CWM, init, None, cadj_indeg, cadj_outdeg)
            else:
                need = []
                seen_need = set()
                for t, idx in T:
                    sid_t = seg_id[t]
                    if sid_t < 0:
                        if t not in seen_need:
                            seen_need.add(t); need.append(t)
                    else:
                        sg = segs[sid_t]
                        for p in (sg[0], sg[1]):
                            if p not in seen_need:
                                seen_need.add(p); need.append(p)
                dist = heap_sssp(cadj, CWS, CWM, init, need, cadj_indeg, cadj_outdeg)
            for t, idx in T:
                sid_t = seg_id[t]
                if sid_t < 0:
                    d = dist[t]
                else:
                    pr = pairs[sid_t]
                    if pr is None:
                        tg = segs[sid_t]
                        _kk = len(tg[2])
                        pr = (dist[tg[0]], dist[tg[1]], tg[3], tg[4], tg[5], tg[6], tg[5][_kk], tg[6][_kk])
                        pairs[sid_t] = pr
                    j = seg_pos[t]
                    _dA, _dB, _pC, _bF, _pCb, _bB, _sB, _bBk = pr
                    d1 = _dA + (_pC[j] if _bF[j] == 0 else INF)
                    d2 = _dB + (_sB - _pCb[j] if _bBk == _bB[j] else INF)
                    d = d1 if d1 < d2 else d2
                    if sid_t == sid_s:
                        prefC = sg_s[3]; brkF = sg_s[4]; prefCb = sg_s[5]; brkB = sg_s[6]
                        if j >= i_s:
                            arcF = prefC[j] - prefC[i_s] if brkF[j] == brkF[i_s] else INF
                        elif sg_s[0] == sg_s[1]:
                            arcF = (prefC[kk_s] - prefC[i_s] + prefC[j]) if (brkF[kk_s] == brkF[i_s] and brkF[j] == 0) else INF
                        else:
                            arcF = INF
                        if j <= i_s:
                            arcB = prefCb[i_s] - prefCb[j] if brkB[i_s] == brkB[j] else INF
                        elif sg_s[0] == sg_s[1]:
                            suff = prefCb[kk_s] - prefCb[j] if brkB[kk_s] == brkB[j] else INF
                            arcB = dA + suff if dA < HALF else INF
                        else:
                            arcB = INF
                        if arcF < d: d = arcF
                        if arcB < d: d = arcB
                v = d if d < HALF else -1
                if dedupe_mode:
                    for i in idx:
                        ans[i] = v
                else:
                    ans[idx] = v
    return contracted
'''


_TEL = r"""
def _distinct_le48(T):
    seen = set()
    for t, _ in T:
        seen.add(t)
        if len(seen) > 48:
            return False
    return True

def _elig(adj, srcmap, N, WS, us, vs, ws, dedupe_mode):
    large_reach = False
    elig_set = set()
    radj = None
    elig = [s for s, T in srcmap.items() if adj[s] and (len(T) <= 48 or (not dedupe_mode and _distinct_le48(T)))]
    if elig and N >= 4000:
        elig.sort(key=lambda s: len(srcmap[s]))
        elig_set = set(elig)
        for s in elig[:3]:
            seen = bytearray(N)
            stack = [s]; seen[s] = 1; cnt = 0
            while stack and cnt < 5000:
                v = stack.pop(); cnt += 1
                for ep in adj[v]:
                    to = ep >> WS
                    if not seen[to]:
                        seen[to] = 1; stack.append(to)
            if cnt >= 5000:
                large_reach = True
                break
    if large_reach:
        radj = [[] for _ in range(N)]
        for u, v, w in zip(us, vs, ws):
            radj[v].append((u << WS) | w)
    return (large_reach, elig_set, radj)
"""

_TSPFA = r"""
def _spfa_t(adj, dist, inq, flags, tlist, s, WS, WM, HALF):
    touched = [s]
    back = [s]; head = 0; inq[s] = 1; pops = 0
    bound = HALF
    while head < len(back):
        v = back[head]; head += 1; inq[v] = 0; pops += 1
        if pops & 63 == 0 and pops > 3 * len(touched) + 500:
            return (False, touched)
        d = dist[v]
        if d >= bound:
            continue
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            old = dist[to]
            if nd < old:
                if old >= HALF:
                    touched.append(to)
                dist[to] = nd
                if flags[to]:
                    bound = dist[tlist[0]]
                    for t in tlist:
                        if dist[t] > bound:
                            bound = dist[t]
                if not inq[to]:
                    inq[to] = 1; back.append(to)
    return (True, touched)
"""

_TSLF = r"""
def _slf(adj, dist, s, N, WS, WM, budget, spfa, outdeg):
    cur = s; steps = 0
    while outdeg[cur] == 1 and steps < 600:
        cur = adj[cur][0] >> WS; steps += 1
    if steps >= 600:
        return 0
    inq = bytearray(N); inq[s] = 1
    pops = 0
    if spfa:
        back = [s]; head = 0
        while head < len(back):
            v = back[head]; head += 1; inq[v] = 0; pops += 1
            if pops > budget:
                return 2
            d = dist[v]
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                if nd < dist[to]:
                    dist[to] = nd
                    if not inq[to]:
                        inq[to] = 1; back.append(to)
        return 1
    front = []; back = [s]; head = 0
    while front or head < len(back):
        if front:
            v = front.pop()
        else:
            v = back[head]; head += 1
        inq[v] = 0; pops += 1
        if pops > budget:
            return 2
        d = dist[v]
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            if nd < dist[to]:
                dist[to] = nd
                if not inq[to]:
                    inq[to] = 1
                    if front:
                        if nd < dist[front[-1]]:
                            front.append(to)
                        else:
                            back.append(to)
                    elif head < len(back):
                        if nd < dist[back[head]]:
                            front.append(to)
                        else:
                            back.append(to)
                    else:
                        back.append(to)
    return 1
"""

_TG = r"""
def _group(qs, qt, Q, shift, N):
    srcmap = {}
    _sget = srcmap.get
    for i in range(Q):
        s = qs[i]; t = qt[i]
        if s == t:
            continue
        lst = _sget(s)
        if lst is None:
            srcmap[s] = [(t, i)]
        else:
            lst.append((t, i))
    return srcmap
"""

_TGD = r"""
def _group(qs, qt, Q, shift, N):
    smap = [None] * N
    for i in range(Q):
        s = qs[i]; t = qt[i]
        if s == t:
            continue
        d = smap[s]
        if d is None:
            smap[s] = {t: (t, [i])}
        else:
            ent = d.get(t)
            if ent is None:
                d[t] = (t, [i])
            else:
                ent[1].append(i)
    return {s: list(d.values()) for s, d in enumerate(smap) if d is not None}
"""

_TPF = r"""
def _plain(adj, dist, flags, rem, s, touched, WS, WM, shift, mask, push, pop, HALF):
    h = [s]
    while h:
        key = pop(h); v = key & mask; d = key >> shift
        if dist[v] != d:
            continue
        if flags[v]:
            rem -= 1
            if rem == 0:
                break
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            if nd < dist[to]:
                dist[to] = nd; push(h, (nd << shift) | to)
"""

_TPT = r"""
def _plain(adj, dist, flags, rem, s, touched, WS, WM, shift, mask, push, pop, HALF):
    h = [s]
    while h:
        key = pop(h); v = key & mask; d = key >> shift
        if dist[v] != d:
            continue
        if flags[v]:
            rem -= 1
            if rem == 0:
                break
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            old = dist[to]
            if nd < old:
                if old >= HALF:
                    touched.append(to)
                dist[to] = nd; push(h, (nd << shift) | to)
"""

_TB = r"""
def _bidir(s, t, adj, radj, distF, distB, indeg, outdeg, WS, WM, shift, mask, push, pop, INF, HALF):
    touchedF = [s]; touchedB = [t]
    distF[s] = 0; distB[t] = 0
    hF = [s]; hB = [t]
    best = INF; setF = 0; setB = 0; topF = 0; topB = 0
    while hF and hB:
        if topF + topB >= best:
            break
        if setF > setB * 2 + 64:
            expandF = False
        elif setB > setF * 2 + 64:
            expandF = True
        else:
            expandF = topF <= topB
        if expandF:
            key = pop(hF); v = key & mask; d = key >> shift
            topF = hF[0] >> shift if hF else INF
            if distF[v] != d:
                continue
            setF += 1
            db = distB[v]
            if db < HALF and d + db < best:
                best = d + db
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                old = distF[to]
                if nd < old:
                    if old >= HALF:
                        touchedF.append(to)
                    distF[to] = nd; push(hF, (nd << shift) | to)
                    if nd < topF:
                        topF = nd
        else:
            key = pop(hB); v = key & mask; d = key >> shift
            topB = hB[0] >> shift if hB else INF
            if distB[v] != d:
                continue
            setB += 1
            df = distF[v]
            if df < HALF and d + df < best:
                best = d + df
            for ep in radj[v]:
                nd = d + (ep & WM); to = ep >> WS
                old = distB[to]
                if nd < old:
                    if old >= HALF:
                        touchedB.append(to)
                    distB[to] = nd; push(hB, (nd << shift) | to)
                    if nd < topB:
                        topB = nd
    bv = best if best < HALF else -1
    for v in touchedF:
        distF[v] = INF
    for v in touchedB:
        distB[v] = INF
    return bv
"""

_TDF = r"""
def _dial(adj, dist, flags, rem, s, buckets, Bmask, touched, WS, WM, push, pop, HALF):
    buckets[0].append(s)
    active = [0]
    done = False
    bk = buckets[0]
    while active and not done:
        d = pop(active)
        bk = buckets[d & Bmask]
        while bk:
            v = bk.pop()
            if dist[v] != d:
                continue
            if flags[v]:
                rem -= 1
                if rem == 0:
                    done = True
                    break
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                if nd < dist[to]:
                    dist[to] = nd
                    nb = buckets[nd & Bmask]
                    if not nb:
                        push(active, nd)
                    nb.append(to)
    if done:
        bk.clear()
        for _d in active:
            buckets[_d & Bmask].clear()
"""

_TDT = r"""
def _dial(adj, dist, flags, rem, s, buckets, Bmask, touched, WS, WM, push, pop, HALF):
    buckets[0].append(s)
    active = [0]
    done = False
    bk = buckets[0]
    while active and not done:
        d = pop(active)
        bk = buckets[d & Bmask]
        while bk:
            v = bk.pop()
            if dist[v] != d:
                continue
            if flags[v]:
                rem -= 1
                if rem == 0:
                    done = True
                    break
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                old = dist[to]
                if nd < old:
                    if old >= HALF:
                        touched.append(to)
                    dist[to] = nd
                    nb = buckets[nd & Bmask]
                    if not nb:
                        push(active, nd)
                    nb.append(to)
    if done:
        bk.clear()
        for _d in active:
            buckets[_d & Bmask].clear()
"""

_TSF = r"""
def _bypass(adj, dist, flags, indeg, outdeg, rem, s, touched, WS, WM, shift, mask, push, pop, HALF):
    h = [s]
    stack = []
    done = False
    while h and not done:
        key = pop(h); v = key & mask
        fv = flags[v]
        if fv == 2:
            continue
        flags[v] = 2; d = key >> shift
        if fv == 1:
            rem -= 1
            if rem == 0:
                break
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            if nd < dist[to]:
                dist[to] = nd
                if indeg[to] == 1:
                    if flags[to] == 1:
                        rem -= 1
                        if rem == 0:
                            done = True
                            break
                    cur = to; cd = nd
                    while outdeg[cur] == 1:
                        ep = adj[cur][0]; nto = ep >> WS; nd = cd + (ep & WM)
                        if nd >= dist[nto]:
                            cur = -1
                            break
                        dist[nto] = nd
                        if indeg[nto] == 1:
                            if flags[nto] == 1:
                                rem -= 1
                                if rem == 0:
                                    done = True
                                    break
                            cur = nto; cd = nd
                        else:
                            push(h, (nd << shift) | nto)
                            cur = -1
                            break
                    if not done and cur >= 0 and outdeg[cur] > 1:
                        stack.append((cd << shift) | cur)
                else:
                    push(h, (nd << shift) | to)
        while stack and not done:
            key = stack.pop(); v = key & mask; d = key >> shift
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                if nd < dist[to]:
                    dist[to] = nd
                    if indeg[to] == 1:
                        if flags[to] == 1:
                            rem -= 1
                            if rem == 0:
                                done = True
                                break
                        cur = to; cd = nd
                        while outdeg[cur] == 1:
                            ep = adj[cur][0]; nto = ep >> WS; nd = cd + (ep & WM)
                            if nd >= dist[nto]:
                                cur = -1
                                break
                            dist[nto] = nd
                            if indeg[nto] == 1:
                                if flags[nto] == 1:
                                    rem -= 1
                                    if rem == 0:
                                        done = True
                                        break
                                cur = nto; cd = nd
                            else:
                                push(h, (nd << shift) | nto)
                                cur = -1
                                break
                        if not done and cur >= 0 and outdeg[cur] > 1:
                            stack.append((cd << shift) | cur)
                    else:
                        push(h, (nd << shift) | to)
"""

_TST = r"""
def _bypass(adj, dist, flags, indeg, outdeg, rem, s, touched, WS, WM, shift, mask, push, pop, HALF):
    h = [s]
    stack = []
    done = False
    while h and not done:
        key = pop(h); v = key & mask
        fv = flags[v]
        if fv == 2:
            continue
        flags[v] = 2; d = key >> shift
        if fv == 1:
            rem -= 1
            if rem == 0:
                break
        for ep in adj[v]:
            nd = d + (ep & WM); to = ep >> WS
            old = dist[to]
            if nd < old:
                if old >= HALF:
                    touched.append(to)
                dist[to] = nd
                if indeg[to] == 1:
                    if flags[to] == 1:
                        rem -= 1
                        if rem == 0:
                            done = True
                            break
                    cur = to; cd = nd
                    while outdeg[cur] == 1:
                        ep = adj[cur][0]; nto = ep >> WS; nd = cd + (ep & WM)
                        old = dist[nto]
                        if nd >= old:
                            cur = -1
                            break
                        if old >= HALF:
                            touched.append(nto)
                        dist[nto] = nd
                        if indeg[nto] == 1:
                            if flags[nto] == 1:
                                rem -= 1
                                if rem == 0:
                                    done = True
                                    break
                            cur = nto; cd = nd
                        else:
                            push(h, (nd << shift) | nto)
                            cur = -1
                            break
                    if not done and cur >= 0 and outdeg[cur] > 1:
                        stack.append((cd << shift) | cur)
                else:
                    push(h, (nd << shift) | to)
        while stack and not done:
            key = stack.pop(); v = key & mask; d = key >> shift
            for ep in adj[v]:
                nd = d + (ep & WM); to = ep >> WS
                old = dist[to]
                if nd < old:
                    if old >= HALF:
                        touched.append(to)
                    dist[to] = nd
                    if indeg[to] == 1:
                        if flags[to] == 1:
                            rem -= 1
                            if rem == 0:
                                done = True
                                break
                        cur = to; cd = nd
                        while outdeg[cur] == 1:
                            ep = adj[cur][0]; nto = ep >> WS; nd = cd + (ep & WM)
                            old = dist[nto]
                            if nd >= old:
                                cur = -1
                                break
                            if old >= HALF:
                                touched.append(nto)
                            dist[nto] = nd
                            if indeg[nto] == 1:
                                if flags[nto] == 1:
                                    rem -= 1
                                    if rem == 0:
                                        done = True
                                        break
                                cur = nto; cd = nd
                            else:
                                push(h, (nd << shift) | nto)
                                cur = -1
                                break
                        if not done and cur >= 0 and outdeg[cur] > 1:
                            stack.append((cd << shift) | cur)
                    else:
                        push(h, (nd << shift) | to)
"""

exec("def _solve():\n    " + _T2.replace("\n", "\n    ") + "\n_solve()\n",
     {"DATA": _data, "OUT": _out, "_emit": _emit, "_T2C": _T2C, "_TEL": _TEL, "_TSPFA": _TSPFA, "_TSLF": _TSLF, "_TG": _TG, "_TGD": _TGD, "_TPF": _TPF, "_TPT": _TPT, "_TB": _TB, "_TDF": _TDF, "_TDT": _TDT, "_TSF": _TSF, "_TST": _TST})
