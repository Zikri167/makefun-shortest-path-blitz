import os
import sys
import gc
from _heapq import heappush, heappop

gc.disable()

INFKEY = 1 << 200
INF = 1 << 200


def parse_ints(data):
    if len(data) < 8192:
        return list(map(int, data.split()))
    try:
        from _json import make_scanner

        class Ctx:
            pass

        c = Ctx()
        c.object_hook = None
        c.parse_int = int
        c.parse_float = float
        c.strict = True
        c.object_pairs_hook = None
        c.memo = {}
        c.parse_constant = lambda x: None
        sc = make_scanner(c)
        t = data.translate(_BT).decode("ascii").strip(",")
        return sc("[" + t + "]", 0)[0]
    except Exception:
        return list(map(int, data.split()))


_BT = bytes.maketrans(b" \t\r\n\v\f", b",,,,,,")


_PATH_SRC = '''
def path_solve(n, us, vs, ws, pairs, ans, S, MASK):
    # Returns True if every weakly-connected component is a simple path or
    # cycle (distinct-neighbour degree <= 2); answers all pairs then.
    outw = [None] * n
    nbr = [None] * n
    for u, v, w in zip(us, vs, ws):
        if u == v:
            continue
        d = outw[u]
        if d is None:
            d = outw[u] = {}
        ov = d.get(v)
        if ov is None or w < ov:
            d[v] = w
        nu = nbr[u]
        if nu is None:
            nu = nbr[u] = [v]
        elif v not in nu:
            nu.append(v)
            if len(nu) > 2:
                return False
        nv = nbr[v]
        if nv is None:
            nv = nbr[v] = [u]
        elif u not in nv:
            nv.append(u)
            if len(nv) > 2:
                return False
    comp = [-1] * n
    pos = [0] * n
    comps = []
    for start in range(n):
        if comp[start] != -1:
            continue
        stack = [start]
        comp[start] = len(comps)
        nodes = []
        while stack:
            x = stack.pop()
            nodes.append(x)
            nx = nbr[x]
            if nx:
                for y in nx:
                    if comp[y] == -1:
                        comp[y] = comp[start]
                        stack.append(y)
        ep = start
        for x in nodes:
            nx = nbr[x]
            if not nx or len(nx) < 2:
                ep = x
                break
        order = []
        prev = -1
        cur = ep
        while True:
            pos[cur] = len(order)
            order.append(cur)
            nx = nbr[cur]
            nxt = -1
            if nx:
                for y in nx:
                    if y != prev:
                        nxt = y
                        break
            if nxt == -1:
                break
            prev, cur = cur, nxt
            if cur == ep:
                break
        k = len(order)
        is_cycle = k > 2 and nbr[order[-1]] and ep in nbr[order[-1]]
        reps = 2 if is_cycle else 1
        m = k * reps
        F = [0] * (m + 1)
        B = [0] * (m + 1)
        mF = [0] * (m + 1)
        mB = [0] * (m + 1)
        for i in range(m):
            a = order[i % k]
            b = order[(i + 1) % k]
            da = outw[a]
            w = da.get(b) if da else None
            F[i + 1] = F[i] + (w if w is not None else 0)
            mF[i + 1] = mF[i] + (1 if w is None else 0)
            db = outw[b]
            w2 = db.get(a) if db else None
            B[i + 1] = B[i] + (w2 if w2 is not None else 0)
            mB[i + 1] = mB[i] + (1 if w2 is None else 0)
        comps.append((order, F, B, mF, mB, is_cycle, k))
    for pk in pairs:
        if pk in ans:
            continue
        s = pk >> S
        t = pk & MASK
        cs = comp[s]
        if cs != comp[t]:
            ans[pk] = -1
            continue
        order, F, B, mF, mB, is_cycle, k = comps[cs]
        ps = pos[s]
        pt = pos[t]
        if not is_cycle:
            if ps < pt:
                ans[pk] = F[pt] - F[ps] if mF[pt] == mF[ps] else -1
            elif ps > pt:
                ans[pk] = B[ps] - B[pt] if mB[ps] == mB[pt] else -1
            else:
                ans[pk] = 0
        else:
            best = -1
            q = pt if pt >= ps else pt + k
            if mF[q] == mF[ps]:
                best = F[q] - F[ps]
            ps2 = ps + k
            q2 = pt + k if pt <= ps else pt
            if mB[ps2] == mB[q2]:
                c = B[ps2] - B[q2]
                if best == -1 or c < best:
                    best = c
            ans[pk] = best
    return True

'''
_DIAL_EPOCH_SRC = '''
def dial_epoch(adj, s, remaining, S, MASK, C, dist, ep, cur, mark, mcur,
               buckets, apps, _pop=heappop, _push=heappush):
    jh = [0]
    ep[s] = cur
    dist[s] = 0
    buckets[0].append(s)
    cmask = C - 1
    while jh:
        d = _pop(jh)
        b = buckets[d & cmask]
        while b:
            u = b.pop()
            if dist[u] != d:
                continue
            dist[u] = ~d
            if mark[u] == mcur:
                remaining -= 1
                if remaining == 0:
                    return [d & cmask] + [x & cmask for x in jh]
            for e in adj[u]:
                v = e & MASK
                nd = d + (e >> S)
                if ep[v] != cur:
                    ep[v] = cur
                    dist[v] = nd
                    bi = nd & cmask
                    if not buckets[bi]:
                        _push(jh, nd)
                    apps[bi](v)
                elif nd < dist[v]:
                    dist[v] = nd
                    bi = nd & cmask
                    if not buckets[bi]:
                        _push(jh, nd)
                    apps[bi](v)
    return []

'''
_DIAL_FRESH_SRC = '''
def dial_fresh(adj, s, remaining, n, S, MASK, C, mark, mcur,
               buckets, apps, _pop=heappop, _push=heappush):
    dist = [INF] * n
    jh = [0]
    dist[s] = 0
    buckets[0].append(s)
    cmask = C - 1
    while jh:
        d = _pop(jh)
        b = buckets[d & cmask]
        while b:
            u = b.pop()
            if dist[u] != d:
                continue
            dist[u] = ~d
            if mark[u] == mcur:
                remaining -= 1
                if remaining == 0:
                    return dist, [d & cmask] + [x & cmask for x in jh]
            for e in adj[u]:
                v = e & MASK
                nd = d + (e >> S)
                if nd < dist[v]:
                    dist[v] = nd
                    bi = nd & cmask
                    if not buckets[bi]:
                        _push(jh, nd)
                    apps[bi](v)
    return dist, []

'''
_HEAP_FRESH_SRC = '''
def heap_fresh(adj, s, remaining, n, S, MASK, mark, mcur,
               _pop=heappop, _push=heappush):
    dk = [INFKEY] * n
    dk[s] = s
    heap = [s]
    while heap:
        k = _pop(heap)
        u = k & MASK
        if k != dk[u]:
            continue
        if mark[u] == mcur:
            remaining -= 1
            if remaining == 0:
                break
        for e in adj[u]:
            nk = k + e
            v = nk & MASK
            if nk < dk[v]:
                dk[v] = nk
                _push(heap, nk)
    return dk

'''
_HEAP_EPOCH_SRC = '''
def heap_epoch(adj, s, remaining, S, MASK, dk, ep, cur, mark, mcur,
               _pop=heappop, _push=heappush):
    ep[s] = cur
    dk[s] = s
    heap = [s]
    while heap:
        k = _pop(heap)
        u = k & MASK
        if k != dk[u]:
            continue
        if mark[u] == mcur:
            remaining -= 1
            if remaining == 0:
                return
        for e in adj[u]:
            nk = k + e
            v = nk & MASK
            if ep[v] != cur:
                ep[v] = cur
                dk[v] = nk
                _push(heap, nk)
            elif nk < dk[v]:
                dk[v] = nk
                _push(heap, nk)

'''
_BIDIR_SRC = '''
def bidir(adj, radj, s, t, n, S, MASK, dF, dB, epF, epB, cur):
    epF[s] = cur
    epB[t] = cur
    dF[s] = 0
    dB[t] = 0
    hF = [s]
    hB = [t]
    mu = INF
    budget = n + 64
    pops = 0
    while hF and hB:
        topF = hF[0] >> S
        topB = hB[0] >> S
        if topF + topB >= mu:
            break
        if topF <= topB:
            k = heappop(hF)
            u = k & MASK
            du = k >> S
            if du != dF[u]:
                continue
            pops += 1
            if pops > budget:
                return None
            if epB[u] == cur and du + dB[u] < mu:
                mu = du + dB[u]
            for e in adj[u]:
                nk = k + e
                v = nk & MASK
                nd = nk >> S
                if epF[v] != cur or nd < dF[v]:
                    epF[v] = cur
                    dF[v] = nd
                    heappush(hF, nk)
                    if epB[v] == cur and nd + dB[v] < mu:
                        mu = nd + dB[v]
        else:
            k = heappop(hB)
            u = k & MASK
            du = k >> S
            if du != dB[u]:
                continue
            pops += 1
            if pops > budget:
                return None
            if epF[u] == cur and du + dF[u] < mu:
                mu = du + dF[u]
            for e in radj[u]:
                nk = k + e
                v = nk & MASK
                nd = nk >> S
                if epB[v] != cur or nd < dB[v]:
                    epB[v] = cur
                    dB[v] = nd
                    heappush(hB, nk)
                    if epF[v] == cur and nd + dF[v] < mu:
                        mu = nd + dF[v]
    return mu if mu != INF else -1

'''
def solve(data):
    ints = parse_ints(data)
    if len(ints) < 3:
        return b""
    n, m, q = ints[0], ints[1], ints[2]
    if q == 0:
        return b""
    e = ints[3:3 + 3 * m]
    qs = ints[3 + 3 * m:3 + 3 * m + 2 * q]
    S = max(1, (n - 1).bit_length()) if n > 1 else 1
    MASK = (1 << S) - 1
    qit = iter(qs)
    pairs = [(s << S) | t for s, t in zip(qit, qit)]
    ans = dict.fromkeys(pairs, "-1")
    groups = {}
    gget = groups.get
    for pk in ans:
        s = pk >> S
        t = pk & MASK
        if s == t:
            ans[pk] = "0"
        else:
            g = gget(s)
            if g is None:
                groups[s] = [t]
            else:
                g.append(t)
    if m == 0 or not groups:
        return ("\n".join(map(ans.__getitem__, pairs)) + "\n").encode()
    cmax = max(e[2::3])
    dial_mode = cmax <= 256
    nsrc = len(groups)
    max_tgts = 0
    for g in groups.values():
        if len(g) > max_tgts:
            max_tgts = len(g)
    use_bidir = (not dial_mode) and nsrc <= 16 and max_tgts <= 8 and n >= 1000
    adj = [[] for _ in range(n)]
    apps = [a.append for a in adj]
    radj = [[] for _ in range(n)] if use_bidir else None
    rapps = [a.append for a in radj] if use_bidir else None
    path_possible = m <= 2 * n
    indeg = [0] * n if path_possible else [0]
    outdeg = [0] * n if path_possible else [0]
    eit = iter(e)
    if dial_mode:
        for u, v, w in zip(eit, eit, eit):
            if u == v:
                continue
            apps[u]((w << S) | v)
            if path_possible:
                indeg[v] += 1
                outdeg[u] += 1
                if indeg[v] > 2 or outdeg[u] > 2:
                    path_possible = False
    elif use_bidir:
        for u, v, w in zip(eit, eit, eit):
            if u == v:
                continue
            apps[u]((w << S) + v - u)
            rapps[v]((w << S) + u - v)
            if path_possible:
                indeg[v] += 1
                outdeg[u] += 1
                if indeg[v] > 2 or outdeg[u] > 2:
                    path_possible = False
    else:
        for u, v, w in zip(eit, eit, eit):
            if u == v:
                continue
            apps[u]((w << S) + v - u)
            if path_possible:
                indeg[v] += 1
                outdeg[u] += 1
                if indeg[v] > 2 or outdeg[u] > 2:
                    path_possible = False
    if path_possible:
        pans = {}
        exec(_PATH_SRC, globals())
        if path_solve(n, e[0::3], e[1::3], e[2::3], list(ans), pans, S, MASK):
            for pk, val in pans.items():
                ans[pk] = str(val)
            return ("\n".join(map(ans.__getitem__, pairs)) + "\n").encode()
    mark = [0] * n
    mcur = 0
    fresh = nsrc <= 16
    if dial_mode:
        C = 1 << max(7, cmax.bit_length())
        buckets = [[] for _ in range(C)]
        bapps = [b.append for b in buckets]
        dist = [0] * n
        ep = [0] * n
        cur = 0
        for s, tgts in groups.items():
            base = s << S
            mcur += 1
            for t in tgts:
                mark[t] = mcur
            if fresh:
                if mcur == 1:
                    exec(_DIAL_FRESH_SRC, globals())
                dist, leftover = dial_fresh(adj, s, len(tgts), n, S, MASK, C,
                                            mark, mcur, buckets, bapps)
                for t in tgts:
                    dv = dist[t]
                    if dv < 0:
                        ans[base | t] = str(~dv)
            else:
                if cur == 0:
                    exec(_DIAL_EPOCH_SRC, globals())
                cur += 1
                leftover = dial_epoch(adj, s, len(tgts), S, MASK, C, dist, ep,
                                      cur, mark, mcur, buckets, bapps)
                for t in tgts:
                    if ep[t] == cur and dist[t] < 0:
                        ans[base | t] = str(~dist[t])
            for bi in leftover:
                buckets[bi].clear()
    elif use_bidir:
        exec(_BIDIR_SRC, globals())
        dF = [0] * n
        dB = [0] * n
        epF = [0] * n
        epB = [0] * n
        bcur = 0
        for s, tgts in groups.items():
            base = s << S
            done = True
            for t in tgts:
                bcur += 1
                r = bidir(adj, radj, s, t, n, S, MASK, dF, dB, epF, epB, bcur)
                if r is None:
                    done = False
                    break
                if r >= 0:
                    ans[base | t] = str(r)
            if not done:
                mcur += 1
                for t in tgts:
                    mark[t] = mcur
                if mcur == 1:
                    exec(_HEAP_FRESH_SRC, globals())
                dk = heap_fresh(adj, s, len(tgts), n, S, MASK, mark, mcur)
                for t in tgts:
                    kv = dk[t]
                    if kv != INFKEY:
                        ans[base | t] = str(kv >> S)
    else:
        dk = [INFKEY] * n
        ep = [0] * n
        cur = 0
        for s, tgts in groups.items():
            base = s << S
            mcur += 1
            for t in tgts:
                mark[t] = mcur
            if fresh:
                if mcur == 1:
                    exec(_HEAP_FRESH_SRC, globals())
                dk = heap_fresh(adj, s, len(tgts), n, S, MASK, mark, mcur)
                for t in tgts:
                    kv = dk[t]
                    if kv != INFKEY:
                        ans[base | t] = str(kv >> S)
            else:
                if cur == 0:
                    exec(_HEAP_EPOCH_SRC, globals())
                cur += 1
                heap_epoch(adj, s, len(tgts), S, MASK, dk, ep, cur, mark, mcur)
                for t in tgts:
                    if ep[t] == cur:
                        ans[base | t] = str(dk[t] >> S)
    return ("\n".join(map(ans.__getitem__, pairs)) + "\n").encode()


def main():
    names = []
    try:
        names = sorted(os.listdir("/input"))
    except Exception:
        names = []
    infiles = [x for x in names if x.endswith(".in")]
    if infiles:
        try:
            os.makedirs("/output", exist_ok=True)
        except Exception:
            pass
        for name in infiles:
            with open(os.path.join("/input", name), "rb") as fh:
                data = fh.read()
            out = solve(data)
            with open(os.path.join("/output", name[:-3] + ".out"), "wb") as fh:
                fh.write(out)
    else:
        data = sys.stdin.buffer.read()
        sys.stdout.buffer.write(solve(data))
    sys.stdout.flush()
    os._exit(0)


main()
