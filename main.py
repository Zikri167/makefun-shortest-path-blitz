import os
import gc
from _heapq import heappush, heappop
try:
    from _json import make_scanner
except ImportError:
    make_scanner = None

gc.disable()

SH = 15
MASK = 32767
INF = 1 << 70
TBL = bytes.maketrans(b" \n", b",,")
_SCANNER = None


class _Ctx:
    object_hook = None
    object_pairs_hook = None
    parse_float = float
    parse_int = int
    parse_constant = float
    strict = True
    memo = {}

def parse_nums(data):
    global _SCANNER
    if len(data) < 20000:
        return list(map(int, data.split()))
    text = (b"[" + data.rstrip().translate(TBL) + b"]").decode("latin1")
    if make_scanner is not None:
        if _SCANNER is None:
            _SCANNER = make_scanner(_Ctx())
        return _SCANNER(text, 0)[0]
    import json

    return json.loads(text)

def run_heap_fresh(adj, dist, src, mark, rem):
    mask, sh = MASK, SH
    push, pop = heappush, heappop
    dist[src] = 0
    h = [src]
    while h:
        k = pop(h)
        u = k & mask
        d = k >> sh
        if d != dist[u]:
            continue
        if mark[u]:
            rem -= 1
            if rem == 0:
                return
        for e in adj[u]:
            nk = k + e
            v = nk & mask
            nd = nk >> sh
            if nd < dist[v]:
                dist[v] = nd
                push(h, nk)

def run_dial(adj, dist, tappend, src, mark, rem, buckets, apps, bmask):
    mask, sh = MASK, SH
    inf = INF
    dist[src] = 0
    if tappend is not None:
        tappend(src)
    apps[0](src)
    queued = 1
    cur = 0
    while queued:
        b = buckets[cur & bmask]
        if b:
            pop = b.pop
            while b:
                u = pop()
                queued -= 1
                if dist[u] != cur:
                    continue
                if mark[u]:
                    rem -= 1
                    if rem == 0:
                        return
                for e in adj[u]:
                    v = e & mask
                    nd = cur + (e >> sh)
                    dv = dist[v]
                    if nd < dv:
                        dist[v] = nd
                        apps[nd & bmask](v)
                        queued += 1
                        if dv == inf and tappend is not None:
                            tappend(v)
        cur += 1

def run_bidir(adj, radj, dist_f, dist_b, touch_f, touch_b, s, t, budget):
    if s == t:
        return 0
    mask, sh = MASK, SH
    inf = INF
    push, pop = heappush, heappop
    dist_f[s] = 0
    touch_f.append(s)
    dist_b[t] = 0
    touch_b.append(t)
    hf = [s]
    hb = [t]
    mu = inf
    pops = 0

    def expand(h, adjx, distx, disty, touchx):
        nonlocal mu
        k = pop(h)
        u = k & mask
        d = k >> sh
        dy = disty[u]
        if dy != inf and d + dy < mu:
            mu = d + dy
        for e in adjx[u]:
            nk = k + e
            v = nk & mask
            nd = nk >> sh
            dv = distx[v]
            if nd < dv:
                if dv == inf:
                    touchx.append(v)
                distx[v] = nd
                push(h, nk)
                dy = disty[v]
                if dy != inf and nd + dy < mu:
                    mu = nd + dy

    while hf and hb:
        while hf and (hf[0] >> sh) != dist_f[hf[0] & mask]:
            pop(hf)
        while hb and (hb[0] >> sh) != dist_b[hb[0] & mask]:
            pop(hb)
        if not hf or not hb:
            break
        if (hf[0] >> sh) + (hb[0] >> sh) >= mu:
            break
        pops += 1
        if pops > budget:
            return -2
        if hf[0] <= hb[0]:
            expand(hf, adj, dist_f, dist_b, touch_f)
        else:
            expand(hb, radj, dist_b, dist_f, touch_b)
    return mu if mu != inf else -1

def main():
    sh = SH
    mask = MASK
    name = os.listdir("/input")[0]
    with open("/input/" + name, "rb") as fh:
        data = fh.read()
    nums = parse_nums(data)
    n = nums[0]
    m = nums[1]
    e_end = 3 + 3 * m

    qp = [(s << sh) | t for s, t in zip(nums[e_end::2], nums[e_end + 1::2])]
    pair_ans = {}
    if m == 0:
        for p in dict.fromkeys(qp):
            pair_ans[p] = "0" if (p >> sh) == (p & mask) else "-1"
        write_out(name, qp, pair_ans)
        return

    groups = {}
    gget = groups.get
    for p in dict.fromkeys(qp):
        s = p >> sh
        lst = gget(s)
        if lst is None:
            groups[s] = [p & mask]
        else:
            lst.append(p & mask)
    nsrc = len(groups)
    fresh = nsrc <= 8

    us = nums[3:e_end:3]
    vs = nums[4:e_end:3]
    ws = nums[5:e_end:3]
    cmax = max(ws)
    dial_mode = cmax <= 256
    adj = [[] for _ in range(n)]
    elim = None
    head_of = None
    pref = None
    buckets = None
    apps = None
    bmask = 0
    if dial_mode:
        for u, v, w in zip(us, vs, ws):
            adj[u].append((w << sh) | v)
        size = 128
        while size <= cmax:
            size <<= 1
        bmask = size - 1
        buckets = [[] for _ in range(size)]
        apps = [b.append for b in buckets]
    elif nsrc >= 50:
        for u, v, w in zip(us, vs, ws):
            adj[u].append((w << sh) + v - u)
    else:
        indeg = [0] * n
        for v in vs:
            indeg[v] += 1
        srcmark = bytearray(n)
        for s in groups:
            srcmark[s] = 1
        flags = bytearray(n)
        n_elim = 0
        for x in range(n):
            if indeg[x] == 1 and not srcmark[x]:
                flags[x] = 1
                n_elim += 1
        if n_elim >= 1000 and n_elim * 2 >= n and nsrc <= 8:
            elim = flags
            head_of = [-1] * n
            pref = [0] * n
            eadj = [[] for _ in range(n)]
            starts = []
            for u, v, w in zip(us, vs, ws):
                if flags[u]:
                    eadj[u].append((v, w))
                elif flags[v]:
                    starts.append((u, v, w))
                else:
                    adj[u].append((w << sh) + v - u)
            for u, v, w in starts:
                stack = [(v, w)]
                while stack:
                    cur, cum = stack.pop()
                    head_of[cur] = u
                    pref[cur] = cum
                    for nv, nw in eadj[cur]:
                        if flags[nv]:
                            stack.append((nv, cum + nw))
                        else:
                            adj[u].append(((cum + nw) << sh) + nv - u)
        else:
            for u, v, w in zip(us, vs, ws):
                adj[u].append((w << sh) + v - u)

    if nsrc < 50:
        for u in [x for x, lst in enumerate(adj) if len(lst) > 64]:
            lst = adj[u]
            best = {}
            if dial_mode:
                for e in lst:
                    v = e & mask
                    old = best.get(v)
                    if old is None or e < old:
                        best[v] = e
            else:
                for e in lst:
                    v = (e + u) & mask
                    old = best.get(v)
                    if old is None or e < old:
                        best[v] = e
            adj[u] = list(best.values())

    radj = None
    dist_b = None
    dist = [INF] * n
    epoch = [0] * n
    ep = 0
    push, pop = heappush, heappop
    mark = bytearray(n)
    touched = []

    for s, targets in groups.items():
        base_p = s << sh
        if (
            not dial_mode
            and elim is None
            and nsrc <= 8
            and len(targets) <= 8
            and n >= 500
        ):
            if radj is None:
                radj = [[] for _ in range(n)]
                for u, v, w in zip(us, vs, ws):
                    radj[v].append((w << sh) + u - v)
                for u in [x for x, lst in enumerate(radj) if len(lst) > 64]:
                    lst = radj[u]
                    best = {}
                    for e in lst:
                        v = (e + u) & mask
                        old = best.get(v)
                        if old is None or e < old:
                            best[v] = e
                    radj[u] = list(best.values())
                dist_b = [INF] * n
            touch_b = []
            aborted = False
            for t in targets:
                r = run_bidir(adj, radj, dist, dist_b, touched, touch_b, s, t, n + 64)
                for v in touched:
                    dist[v] = INF
                touched.clear()
                for v in touch_b:
                    dist_b[v] = INF
                touch_b.clear()
                if r == -2:
                    aborted = True
                    break
                pair_ans[base_p | t] = str(r) if r >= 0 else "-1"
            if not aborted:
                continue
        for t in targets:
            mark[t] = 1
        rem = len(targets)
        if mark[s]:
            rem -= 1
            mark[s] = 0
        if fresh:
            dist = [INF] * n
        else:
            touched.append(s)
        dist[s] = 0
        if elim is not None:
            eff = []
            for t in targets:
                if elim[t]:
                    h = head_of[t]
                    if h >= 0 and not mark[h]:
                        mark[h] = 1
                        eff.append(h)
                else:
                    eff.append(t)
            rem = len(eff)
            if mark[s]:
                rem -= 1
                mark[s] = 0
            if rem > 0:
                run_heap_fresh(adj, dist, s, mark, rem)
            for t in targets:
                if t == s:
                    pair_ans[base_p | t] = "0"
                elif elim[t]:
                    h = head_of[t]
                    if h < 0 or dist[h] == INF:
                        pair_ans[base_p | t] = "-1"
                    else:
                        pair_ans[base_p | t] = str(dist[h] + pref[t])
                else:
                    pair_ans[base_p | t] = str(dist[t]) if dist[t] != INF else "-1"
                mark[t] = 0
            for h in eff:
                mark[h] = 0
        elif dial_mode:
            if rem > 0:
                run_dial(
                    adj,
                    dist,
                    None if fresh else touched.append,
                    s,
                    mark,
                    rem,
                    buckets,
                    apps,
                    bmask,
                )
                for b in buckets:
                    if b:
                        b.clear()
            for t in targets:
                pair_ans[base_p | t] = str(dist[t]) if dist[t] != INF else "-1"
                mark[t] = 0
        elif fresh:
            if rem > 0:
                run_heap_fresh(adj, dist, s, mark, rem)
            for t in targets:
                pair_ans[base_p | t] = str(dist[t]) if dist[t] != INF else "-1"
                mark[t] = 0
        else:
            ep += 1
            epoch[s] = ep
            if rem > 0:
                h = [s]
                while h:
                    k = pop(h)
                    u = k & mask
                    d = k >> sh
                    if d != dist[u]:
                        continue
                    if mark[u]:
                        rem -= 1
                        if rem == 0:
                            break
                    for e in adj[u]:
                        nk = k + e
                        v = nk & mask
                        nd = nk >> sh
                        if epoch[v] != ep:
                            epoch[v] = ep
                            dist[v] = nd
                            push(h, nk)
                        elif nd < dist[v]:
                            dist[v] = nd
                            push(h, nk)
            for t in targets:
                pair_ans[base_p | t] = str(dist[t]) if epoch[t] == ep else "-1"
                mark[t] = 0
        if not fresh:
            for v in touched:
                dist[v] = INF
            touched.clear()

    write_out(name, qp, pair_ans)

def write_out(name, qp, pair_ans):
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open("/output/" + out_name, "w") as fh:
        fh.write("\n".join(map(pair_ans.__getitem__, qp)))
        fh.write("\n")


if __name__ == "__main__":
    main()
