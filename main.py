import os

def main():
    name = os.listdir('/input')[0]
    stem = name[:-3] if name.endswith('.in') else name
    with open('/input/' + name, 'rb') as f:
        data = f.read()
    if len(data) >= 1000000:
        from json import loads
        a = loads(b'[' + data.translate(bytes.maketrans(b' \n', b',,')).rstrip(b',') + b']')
    else:
        a = list(map(int, data.split()))
    n = a[0]
    m = a[1]
    q = a[2]
    ans = ['-1'] * q
    maxw = 0
    adj = [[] for _ in range(n)]
    if m:
        end = 3 + 3 * m
        ws = a[5:end:3]
        maxw = max(ws)
        for u, v, w in zip(a[3:end:3], a[4:end:3], ws):
            adj[u].append((v, w))
    groups = {}
    gget = groups.get
    qb = 3 + 3 * m
    for i in range(q):
        s = a[qb + 2 * i]
        t = a[qb + 2 * i + 1]
        if s == t:
            ans[i] = '0'
        else:
            d = gget(s)
            if d is None:
                groups[s] = {t: [i]}
            else:
                lst = d.get(t)
                if lst is None:
                    d[t] = [i]
                else:
                    lst.append(i)
    if groups:
        from heapq import heappush, heappop
        INF = 1 << 62
        reuse = len(groups) * n > 1500000
        dist = [INF] * n
        touched = []
        bucket_mode = maxw <= 64 and (len(groups) <= 16 or maxw <= 8)
        tuple_mode = not bucket_mode and (len(groups) >= 32 or 2 * m < 3 * n)
        for s, tdict in groups.items():
            if not adj[s]:
                continue
            if not reuse:
                dist = [INF] * n
            remaining = set(tdict)
            dist[s] = 0
            touched.append(s)
            if bucket_mode:
                buckets = {0: [s]}
                dheap = [0]
                done = False
                while dheap and not done:
                    d = heappop(dheap)
                    b = buckets.get(d)
                    if b is None:
                        continue
                    for u in b:
                        if dist[u] != d:
                            continue
                        if u in remaining:
                            remaining.discard(u)
                            if not remaining:
                                done = True
                                break
                        for v, w in adj[u]:
                            nd = d + w
                            old = dist[v]
                            if nd < old:
                                if old == INF:
                                    touched.append(v)
                                dist[v] = nd
                                bb = buckets.get(nd)
                                if bb is None:
                                    buckets[nd] = [v]
                                    heappush(dheap, nd)
                                else:
                                    bb.append(v)
                    del buckets[d]
            elif tuple_mode:
                heap = [(0, s)]
                push = heappush
                pop = heappop
                while heap:
                    d, u = pop(heap)
                    if d != dist[u]:
                        continue
                    if u in remaining:
                        remaining.discard(u)
                        if not remaining:
                            break
                    for v, w in adj[u]:
                        nd = d + w
                        old = dist[v]
                        if nd < old:
                            if old == INF:
                                touched.append(v)
                            dist[v] = nd
                            push(heap, (nd, v))
            else:
                heap = [s]
                push = heappush
                pop = heappop
                while heap:
                    key = pop(heap)
                    u = key & 32767
                    d = key >> 15
                    if d != dist[u]:
                        continue
                    if u in remaining:
                        remaining.discard(u)
                        if not remaining:
                            break
                    for v, w in adj[u]:
                        nd = d + w
                        old = dist[v]
                        if nd < old:
                            if old == INF:
                                touched.append(v)
                            dist[v] = nd
                            push(heap, (nd << 15) | v)
            for t, idxs in tdict.items():
                d = dist[t]
                if d != INF:
                    ds = str(d)
                    for i in idxs:
                        ans[i] = ds
            if reuse:
                for v in touched:
                    dist[v] = INF
            touched.clear()
    out = '\n'.join(ans)
    if q:
        out += '\n'
    with open('/output/' + stem + '.out', 'w') as f:
        f.write(out)

main()
