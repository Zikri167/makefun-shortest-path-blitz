import gc
import os
from bisect import insort

try:
    from _heapq import heappush, heappop, heapify
except ImportError:
    from heapq import heappush, heappop, heapify

INF = 1 << 62
_TBL = bytes.maketrans(b" \n\t", b",,,")


def _raise_float(x):
    raise ValueError(x)


class _Ctx:
    object_hook = None
    object_pairs_hook = None
    parse_float = _raise_float
    parse_int = int
    parse_constant = _raise_float
    strict = True
    memo = {}


def _parse(data):
    if len(data) >= 8192:
        try:
            import _json

            ctx = _Ctx()
            ctx.memo = {}
            scan = _json.make_scanner(ctx)
            s = "[" + data.translate(_TBL).strip(b",").decode("ascii") + "]"
            obj, end = scan(s, 0)
            if end == len(s):
                return obj
        except Exception:
            pass
    return list(map(int, data.split()))


def solve(data):
    gc.disable()
    a = _parse(data)
    n = a[0]
    m = a[1]
    q = a[2]
    ans = [-1] * q
    if q == 0:
        return b""
    base = 3 + 3 * m
    groups = {}
    gget = groups.get
    distinct = 0
    i = 0
    for s, t in zip(a[base::2], a[base + 1::2]):
        if s == t:
            ans[i] = 0
        else:
            g = gget(s)
            if g is None:
                groups[s] = {t: i}
                distinct += 1
            else:
                lst = g.get(t)
                if lst is None:
                    g[t] = i
                    distinct += 1
                else:
                    try:
                        lst.append(i)
                    except AttributeError:
                        g[t] = [lst, i]
        i += 1
    if not groups or m == 0:
        return ("\n".join([str(x) for x in ans]) + "\n").encode("ascii")

    us = a[3:base:3]
    vs = a[4:base:3]
    ws = a[5:base:3]
    maxw = max(ws)
    adj = [[] for _ in range(n)]
    for u, v, w in zip(us, vs, ws):
        adj[u].append((v, w))
    maxdeg = max(map(len, adj))

    dist = [INF] * n
    nsources = len(groups)
    many_targets = distinct > 16 * nsources
    use_bucket = maxw <= 64 and many_targets and maxdeg > 3
    use_tuple = not many_targets or maxdeg <= 3 or n > 32767
    fresh = nsources * n <= 300000
    if use_bucket:
        bsize = 1
        while bsize <= maxw:
            bsize <<= 1
        bmask = bsize - 1

    def search_ti_fresh(s, targets):
        dist = [INF] * n
        dist[s] = 0
        heap = [s]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        tdisc = targets.discard
        while heap:
            key = pop(heap)
            d = key >> 15
            u = key & 32767
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    break
            for v, w in adjl[u]:
                nd = d + w
                if nd < dist[v]:
                    dist[v] = nd
                    push(heap, (nd << 15) | v)
        return dist, None

    def search_ti_touched(s, targets):
        touched = [s]
        dist[s] = 0
        heap = [s]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        tdisc = targets.discard
        while heap:
            key = pop(heap)
            d = key >> 15
            u = key & 32767
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    break
            for v, w in adjl[u]:
                nd = d + w
                dv = dist[v]
                if nd < dv:
                    if dv == INF:
                        touched.append(v)
                    dist[v] = nd
                    push(heap, (nd << 15) | v)
        return dist, touched

    def search_tt_fresh(s, targets):
        dist = [INF] * n
        dist[s] = 0
        heap = [(0, s)]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        ins = insort
        hpop = heap.pop
        tdisc = targets.discard
        while heap:
            d, u = hpop(0)
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    return dist, None
            for v, w in adjl[u]:
                nd = d + w
                if nd < dist[v]:
                    dist[v] = nd
                    ins(heap, (nd, v))
            if len(heap) > 128:
                break
        else:
            return dist, None
        heapify(heap)
        while heap:
            d, u = pop(heap)
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    break
            for v, w in adjl[u]:
                nd = d + w
                if nd < dist[v]:
                    dist[v] = nd
                    push(heap, (nd, v))
        return dist, None

    def search_tt_touched(s, targets):
        touched = [s]
        dist[s] = 0
        heap = [(0, s)]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        ins = insort
        hpop = heap.pop
        tdisc = targets.discard
        while heap:
            d, u = hpop(0)
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    return dist, touched
            for v, w in adjl[u]:
                nd = d + w
                dv = dist[v]
                if nd < dv:
                    if dv == INF:
                        touched.append(v)
                    dist[v] = nd
                    ins(heap, (nd, v))
            if len(heap) > 128:
                break
        else:
            return dist, touched
        heapify(heap)
        while heap:
            d, u = pop(heap)
            if d != dist[u]:
                continue
            if u in targets:
                tdisc(u)
                rem -= 1
                if rem == 0:
                    break
            for v, w in adjl[u]:
                nd = d + w
                dv = dist[v]
                if nd < dv:
                    if dv == INF:
                        touched.append(v)
                    dist[v] = nd
                    push(heap, (nd, v))
        return dist, touched

    def search_bucket_fresh(s, targets):
        dist = [INF] * n
        dist[s] = 0
        buckets = [[] for _ in range(bsize)]
        bd = [-1] * bsize
        buckets[0].append(s)
        bd[0] = 0
        bheap = [0]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        bm = bmask
        bapp = [b.append for b in buckets]
        tdisc = targets.discard
        while bheap:
            d = pop(bheap)
            b = buckets[d & bm]
            bpop = b.pop
            while b:
                u = bpop()
                if dist[u] != d:
                    continue
                if u in targets:
                    tdisc(u)
                    rem -= 1
                    if rem == 0:
                        return dist, None
                for v, w in adjl[u]:
                    nd = d + w
                    if nd < dist[v]:
                        dist[v] = nd
                        j = nd & bm
                        if bd[j] != nd:
                            bd[j] = nd
                            push(bheap, nd)
                        bapp[j](v)
        return dist, None

    def search_bucket_touched(s, targets):
        touched = [s]
        dist[s] = 0
        buckets = [[] for _ in range(bsize)]
        bd = [-1] * bsize
        buckets[0].append(s)
        bd[0] = 0
        bheap = [0]
        rem = len(targets)
        push = heappush
        pop = heappop
        adjl = adj
        bm = bmask
        bapp = [b.append for b in buckets]
        tdisc = targets.discard
        while bheap:
            d = pop(bheap)
            b = buckets[d & bm]
            bpop = b.pop
            while b:
                u = bpop()
                if dist[u] != d:
                    continue
                if u in targets:
                    tdisc(u)
                    rem -= 1
                    if rem == 0:
                        return dist, touched
                for v, w in adjl[u]:
                    nd = d + w
                    dv = dist[v]
                    if nd < dv:
                        if dv == INF:
                            touched.append(v)
                        dist[v] = nd
                        j = nd & bm
                        if bd[j] != nd:
                            bd[j] = nd
                            push(bheap, nd)
                        bapp[j](v)
        return dist, touched

    if use_bucket:
        search = search_bucket_fresh if fresh else search_bucket_touched
    elif use_tuple:
        search = search_tt_fresh if fresh else search_tt_touched
    else:
        search = search_ti_fresh if fresh else search_ti_touched

    for s, g in groups.items():
        if not adj[s]:
            continue
        dist, touched = search(s, set(g))
        for t, lst in g.items():
            d = dist[t]
            if d != INF:
                if type(lst) is int:
                    ans[lst] = d
                else:
                    for i in lst:
                        ans[i] = d
        if touched is not None:
            for v in touched:
                dist[v] = INF
    return ("\n".join([str(x) for x in ans]) + "\n").encode("ascii")


def main():
    names = os.listdir("/input")
    name = names[0]
    for cand in names:
        if cand.endswith(".in"):
            name = cand
            break
    with open("/input/" + name, "rb") as f:
        data = f.read()
    out = solve(data)
    stem = name[:-3] if name.endswith(".in") else name
    with open("/output/" + stem + ".out", "wb") as f:
        f.write(out)


if __name__ == "__main__":
    main()
