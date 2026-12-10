import sys, os, gc
gc.disable()
from _heapq import heappush, heappop

INF = 1 << 62
_TAB = bytes.maketrans(b' \t\r\n\x0b\x0c', b',,,,,,')

def parse(data):
    if len(data) < 8192:
        return list(map(int, data.split()))
    try:
        from _json import make_scanner
        class C:
            pass
        c = C()
        c.object_hook = None
        c.object_pairs_hook = None
        c.parse_int = int
        c.parse_float = float
        c.parse_constant = None
        c.memo = {}
        c.strict = True
        scan = make_scanner(c)
        t = data.translate(_TAB)
        # trailing separator becomes ",0]": one phantom tail int, ignored
        # because every slice below is bounded by the header counts
        return scan('[' + t.decode() + '0]', 0)[0]
    except Exception:
        return list(map(int, data.split()))

def main():
    names = []
    try:
        names = [n for n in os.listdir('/input') if not n.startswith('.')]
    except Exception:
        names = []
    outname = None
    if names:
        name = names[0]
        for n in names:
            if n.endswith('.in'):
                name = n
                break
        with open('/input/' + name, 'rb') as f:
            data = f.read()
        outname = name[:-3] + '.out' if name.endswith('.in') else name + '.out'
    else:
        data = sys.stdin.buffer.read()
    if not data:
        return
    ints = parse(data)
    N, M, Q = ints[0], ints[1], ints[2]
    base = 3 + 3 * M
    edges = ints[3:base]
    ew = ints[5:base:3]
    S = (N - 1).bit_length() if N > 1 else 1
    if S < 1:
        S = 1
    MASK = (1 << S) - 1
    INFKEY = INF << S
    _qit = iter(ints[base:base + 2 * Q])
    qp = [(s << S) | t for s, t in zip(_qit, _qit)]
    ans = dict.fromkeys(qp, '-1')
    g2 = {}
    for k in ans:
        s = k >> S
        t = k & MASK
        if s == t:
            ans[k] = '0'
        else:
            hd = g2.get(s)
            if hd is None:
                g2[s] = {t: k}
            else:
                hd[t] = k
    cmax = max(ew) if M else 0
    use_dial = cmax <= 256
    nsrc = len(g2)
    bidir_ok = (not use_dial) and nsrc <= 16 and N >= 1000 and M > 0 \
        and any(len(hd) <= 8 for hd in g2.values())
    adj = [[] for _ in range(N)]
    indeg = [0] * N
    apps = [a.append for a in adj]
    radj = None
    need_indeg = nsrc < 50
    if use_dial:
        if need_indeg:
            _eit = iter(edges)
            for u, v, w in zip(_eit, _eit, _eit):
                apps[u]((w << S) | v)
                indeg[v] += 1
        else:
            _eit = iter(edges)
            for u, v, w in zip(_eit, _eit, _eit):
                apps[u]((w << S) | v)
    elif bidir_ok:
        radj = [[] for _ in range(N)]
        rapps = [a.append for a in radj]
        _eit = iter(edges)
        for u, v, w in zip(_eit, _eit, _eit):
            apps[u]((w << S) + v - u)
            rapps[v]((w << S) + u - v)
            indeg[v] += 1
    elif need_indeg:
        _eit = iter(edges)
        for u, v, w in zip(_eit, _eit, _eit):
            apps[u]((w << S) + v - u)
            indeg[v] += 1
    else:
        _eit = iter(edges)
        for u, v, w in zip(_eit, _eit, _eit):
            apps[u]((w << S) + v - u)
    mark = bytearray(N)
    push = heappush
    pop = heappop
    fresh = nsrc <= 16
    distk = [INFKEY] * N
    touched = []
    epoch = [0] * N
    epoch_cur = [0]

    def heap_plain(s, heads, S=S, MASK=MASK, INFKEY=INFKEY, push=push, pop=pop,
                   mark=mark, ans=ans, adj=adj, distk=distk, _str=str,
                   epoch=epoch, epoch_cur=epoch_cur, fresh=fresh, N=N):
        rem = len(heads)
        for h in heads:
            mark[h] = 1
        if fresh:
            dk = [INFKEY] * N
            dk[s] = s
            heap = [s]
            while True:
                try:
                    key = pop(heap)
                except IndexError:
                    break
                v = key & MASK
                if key != dk[v]:
                    continue
                if mark[v]:
                    mark[v] = 0
                    rem -= 1
                    if rem == 0:
                        break
                for e in adj[v]:
                    nk = key + e
                    to = nk & MASK
                    if nk < dk[to]:
                        dk[to] = nk
                        push(heap, nk)
            for h, k in heads.items():
                mark[h] = 0
                d = dk[h]
                if d != INFKEY:
                    ans[k] = _str(d >> S)
            return
        dk = distk
        ep = epoch
        cur = epoch_cur[0] + 1
        epoch_cur[0] = cur
        ep[s] = cur
        dk[s] = s
        heap = [s]
        while True:
            try:
                key = pop(heap)
            except IndexError:
                break
            v = key & MASK
            if key != dk[v]:
                continue
            if mark[v]:
                mark[v] = 0
                rem -= 1
                if rem == 0:
                    break
            for e in adj[v]:
                nk = key + e
                to = nk & MASK
                if ep[to] != cur:
                    ep[to] = cur
                    dk[to] = nk
                    push(heap, nk)
                elif nk < dk[to]:
                    dk[to] = nk
                    push(heap, nk)
        for h, k in heads.items():
            mark[h] = 0
            if ep[h] == cur:
                ans[k] = _str(dk[h] >> S)

    def heap_cascade(s, heads, S=S, MASK=MASK, INFKEY=INFKEY, push=push, pop=pop,
                     mark=mark, ans=ans, adj=adj, _str=str, N=N,
                     indeg=indeg):
        dk = [INFKEY] * N
        rem = len(heads)
        for h in heads:
            mark[h] = 1
        dk[s] = s
        heap = [s]
        pend = -1
        stack = []
        while rem:
            if pend >= 0 and (not heap or pend <= heap[0]):
                key = pend
                pend = -1
            elif heap:
                key = pop(heap)
                if key != dk[key & MASK]:
                    continue
            else:
                break
            stack.append(key)
            while stack:
                k = stack.pop()
                x = k & MASK
                if mark[x]:
                    mark[x] = 0
                    rem -= 1
                    if rem == 0:
                        break
                for e in adj[x]:
                    nk = k + e
                    to = nk & MASK
                    if nk < dk[to]:
                        dk[to] = nk
                        if indeg[to] == 1:
                            stack.append(nk)
                        elif pend < 0:
                            pend = nk
                        elif nk < pend:
                            push(heap, pend)
                            pend = nk
                        else:
                            push(heap, nk)
        for h, k in heads.items():
            mark[h] = 0
            d = dk[h]
            if d != INFKEY:
                ans[k] = _str(d >> S)

    if use_dial:
        dial_casc = need_indeg and indeg.count(1) * 10 >= N * 3
        bsize = 128
        limit = 2 * cmax if dial_casc else cmax
        while bsize <= limit:
            bsize <<= 1
        SM1 = bsize - 1
        buckets = [[] for _ in range(bsize)]
        done_shared = bytearray(N)
        dist_shared = [INF] * N

        def dial_run(s, heads, S=S, MASK=MASK, INF=INF, mark=mark,
                     ans=ans, adj=adj, indeg=indeg, buckets=buckets, _str=str,
                     SM1=SM1, cmax=cmax, fresh=fresh, N=N,
                     dist_shared=dist_shared, done_shared=done_shared,
                     epoch=epoch, epoch_cur=epoch_cur, casc=dial_casc):
            if fresh:
                dist = [INF] * N
                done = bytearray(N)
                ep = None
                cur = 0
            else:
                dist = dist_shared
                done = done_shared
                ep = epoch
                cur = epoch_cur[0] + 1
                epoch_cur[0] = cur
            rem = len(heads)
            for h in heads:
                mark[h] = 1
            dist[s] = 0
            if ep is not None:
                ep[s] = cur
                done[s] = 0
            buckets[0].append(s)
            dmax = 0
            d = 0
            stack = []
            while rem and d <= dmax:
                b = buckets[d & SM1]
                if not b:
                    d += 1
                    continue
                bpop = b.pop
                while True:
                    try:
                        v = bpop()
                    except IndexError:
                        break
                    if done[v]:
                        continue
                    done[v] = 1
                    if mark[v]:
                        mark[v] = 0
                        rem -= 1
                        if rem == 0:
                            break
                    dx = dist[v]
                    if ep is None:
                        for e in adj[v]:
                            to = e & MASK
                            nd = dx + (e >> S)
                            if nd < dist[to]:
                                dist[to] = nd
                                if casc and indeg[to] == 1 and nd - d <= cmax:
                                    stack.append(to)
                                else:
                                    buckets[nd & SM1].append(to)
                                    if nd > dmax:
                                        dmax = nd
                    else:
                        for e in adj[v]:
                            to = e & MASK
                            nd = dx + (e >> S)
                            if ep[to] != cur:
                                ep[to] = cur
                                done[to] = 0
                                dist[to] = nd
                                if casc and indeg[to] == 1 and nd - d <= cmax:
                                    stack.append(to)
                                else:
                                    buckets[nd & SM1].append(to)
                                    if nd > dmax:
                                        dmax = nd
                            elif nd < dist[to]:
                                dist[to] = nd
                                if casc and indeg[to] == 1 and nd - d <= cmax:
                                    stack.append(to)
                                else:
                                    buckets[nd & SM1].append(to)
                                    if nd > dmax:
                                        dmax = nd
                    while stack:
                        x = stack.pop()
                        if done[x]:
                            continue
                        done[x] = 1
                        dx = dist[x]
                        if mark[x]:
                            mark[x] = 0
                            rem -= 1
                            if rem == 0:
                                break
                        if ep is None:
                            for e in adj[x]:
                                to = e & MASK
                                nd = dx + (e >> S)
                                if nd < dist[to]:
                                    dist[to] = nd
                                    if casc and indeg[to] == 1 and nd - d <= cmax:
                                        stack.append(to)
                                    else:
                                        buckets[nd & SM1].append(to)
                                        if nd > dmax:
                                            dmax = nd
                        else:
                            for e in adj[x]:
                                to = e & MASK
                                nd = dx + (e >> S)
                                if ep[to] != cur:
                                    ep[to] = cur
                                    done[to] = 0
                                    dist[to] = nd
                                    if casc and indeg[to] == 1 and nd - d <= cmax:
                                        stack.append(to)
                                    else:
                                        buckets[nd & SM1].append(to)
                                        if nd > dmax:
                                            dmax = nd
                                elif nd < dist[to]:
                                    dist[to] = nd
                                    if casc and indeg[to] == 1 and nd - d <= cmax:
                                        stack.append(to)
                                    else:
                                        buckets[nd & SM1].append(to)
                                        if nd > dmax:
                                            dmax = nd
                d += 1
            for h, k in heads.items():
                mark[h] = 0
                if ep is not None:
                    if ep[h] == cur:
                        ans[k] = _str(dist[h])
                else:
                    dd = dist[h]
                    if dd != INF:
                        ans[k] = _str(dd)
            for b in buckets:
                if b:
                    b.clear()

    # bidirectional for few-source few-target heap cases
    distkB = [INFKEY] * N if bidir_ok else None
    touchedB = []

    def bidir(s, t, S=S, MASK=MASK, INFKEY=INFKEY, INF=INF, push=push, pop=pop,
              adj=adj, radj=radj, distk=distk, distkB=distkB,
              touched=touched, touchedB=touchedB, N=N):
        dk = distk
        dkB = distkB
        tc = touched
        tcB = touchedB
        dk[s] = s
        tc.append(s)
        dkB[t] = t
        tcB.append(t)
        hF = [s]
        hB = [t]
        mu = INF
        pops = 0
        budget = N + 64
        adjL = adj
        radjL = radj
        aborted = False
        while hF and hB:
            topF = hF[0] >> S
            topB = hB[0] >> S
            if topF + topB >= mu:
                break
            pops += 1
            if pops > budget:
                aborted = True
                break
            if topF <= topB:
                key = pop(hF)
                v = key & MASK
                if key != dk[v]:
                    continue
                dbk = dkB[v]
                if dbk != INFKEY:
                    cand = (key >> S) + (dbk >> S)
                    if cand < mu:
                        mu = cand
                for e in adjL[v]:
                    nk = key + e
                    to = nk & MASK
                    if nk < dk[to]:
                        if dk[to] == INFKEY:
                            tc.append(to)
                        dk[to] = nk
                        push(hF, nk)
                        dbk = dkB[to]
                        if dbk != INFKEY:
                            cand = (nk >> S) + (dbk >> S)
                            if cand < mu:
                                mu = cand
            else:
                key = pop(hB)
                v = key & MASK
                if key != dkB[v]:
                    continue
                dfk = dk[v]
                if dfk != INFKEY:
                    cand = (key >> S) + (dfk >> S)
                    if cand < mu:
                        mu = cand
                for e in radjL[v]:
                    nk = key + e
                    to = nk & MASK
                    if nk < dkB[to]:
                        if dkB[to] == INFKEY:
                            tcB.append(to)
                        dkB[to] = nk
                        push(hB, nk)
                        dfk = dk[to]
                        if dfk != INFKEY:
                            cand = (nk >> S) + (dfk >> S)
                            if cand < mu:
                                mu = cand
        for v in tc:
            dk[v] = INFKEY
        tc.clear()
        for v in tcB:
            dkB[v] = INFKEY
        tcB.clear()
        if aborted:
            return None
        return mu

    if M == 0:
        pass
    elif use_dial:
        for s, heads in g2.items():
            dial_run(s, heads)
    else:
        frac1 = indeg.count(1) / N if (N and need_indeg) else 0.0
        if frac1 >= 0.55 and fresh:
            heap_run = heap_cascade
        else:
            heap_run = heap_plain
        for s, heads in g2.items():
            if bidir_ok and len(heads) <= 8:
                fell_back = False
                for h, k in heads.items():
                    d = bidir(s, h)
                    if d is None:
                        fell_back = True
                        break
                    if d != INF:
                        ans[k] = str(d)
                if fell_back:
                    heap_run(s, heads)
            else:
                heap_run(s, heads)
    out = '\n'.join(map(ans.__getitem__, qp))
    if Q:
        out += '\n'
    if outname:
        try:
            with open('/output/' + outname, 'w') as f:
                f.write(out)
        except OSError:
            os.makedirs('/output', exist_ok=True)
            with open('/output/' + outname, 'w') as f:
                f.write(out)
    else:
        sys.stdout.write(out)
        sys.stdout.flush()

main()
os._exit(0)
