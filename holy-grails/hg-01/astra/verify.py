#!/usr/bin/env python3
"""Finite regression checks for SOLUTION.md. Run with Python 3, without -O."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import ceil, comb, exp, expm1, log, log2
from random import Random

rng = Random(260116)


def subset(a, b):
    return not (Counter(a) - Counter(b))


def repl(a, b):
    return len(a) == len(b) and sum((Counter(a) - Counter(b)).values()) <= 1


def score(xs, z):
    return min(sum(x <= z for x in xs), sum(x >= z for x in xs))


def tree(xs, size):
    """Return all branching scores and the heavy path. Leaves start at zero."""
    H = (size - 1).bit_length()
    w = Counter((d, x >> (H-d)) for x in xs for d in range(H+1))
    qs = {(d, v): min(w[d+1, 2*v], w[d+1, 2*v+1])
          for d, v in w if d < H}
    path, depths = [], []
    v = 0
    for d in range(H):
        path.append(v)
        depths.extend([d]*qs[d, v])
        v = 2*v + int(w[d+1, 2*v+1] > w[d+1, 2*v])
    path.append(v)
    depths.extend([H]*w[H, v])
    assert len(depths) == len(xs)
    assert sum(q > 0 for q in qs.values()) < len(xs)
    return qs, path, depths


def cand(size, d, v):
    width = 1 << ((size-1).bit_length()-d)
    lo = v*width
    a = [lo, lo+width-1]
    if width > 1:
        a.append(lo+width//2-1)
    return [min(size-1, x) for x in a]


def depth_tests():
    checked = 0
    broken_without_deletion = False
    for size, n, t in [(3, 5, 2), (5, 6, 2), (8, 6, 2), (6, 8, 3), (8, 5, 2), (8, 7, 3)]:
        @lru_cache(None)
        def info(xs):
            qs, path, raw = tree(xs, size)
            for (d, v), q in qs.items():
                if q:
                    assert score(xs, cand(size, d, v)[2]) >= q
            ret = raw[:-2*t]
            for d in range(ret[0], ret[-1]+1):
                assert max(score(xs, z) for z in cand(size, d, path[d])) > 0
            return qs, path, raw, ret
        for a in multisets(range(size), n):
            qa, pa, ra, da = info(a)
            for x in range(size):
                b = tuple(sorted(a + (x,)))
                qb, pb, rb, db = info(b)
                for key in qa.keys() | qb.keys():
                    assert qb.get(key, 0) - qa.get(key, 0) in (0, 1)
                ga, gb = max(qa.values()), max(qb.values())
                assert gb-ga in (0, 1)
                if gb < t:
                    checked += 1
                    assert subset(da, db) and len(da)+1 == len(db)
                    for d in range(max(da[-1], db[-1])+1):
                        assert pa[d] == pb[d]
                    broken_without_deletion |= not subset(ra, rb)
    xs = [0,0,0,2,2,3,7,7,7]
    old, new = tree(xs,8), tree(xs+[3],8)
    assert max(new[0].values()) < 4
    broken_without_deletion |= not subset(old[2],new[2])
    assert subset(old[2][:-8],new[2][:-8])
    assert checked > 100 and broken_without_deletion
    print("tree adjacency and reconstruction:", checked, "low-score pairs, untrimmed control failed as expected")


def cut_pair(a, b, t, j):
    """Return slices, tails and target jitter given source jitter."""
    assert abs(len(a)-len(b)) <= 1
    assert a == b or (len(a) != len(b) and subset(min([a,b], key=len), max([a,b], key=len)))
    # If tied boundary records yield identical blocks, synchronization can be deferred.
    shift = (len(b)-len(a)) if a[:t] != b[:t] else 0
    jj = j+shift
    assert 0 <= jj <= 2*t
    ra, rb = a[t+j:], b[t+jj:]
    assert repl(a[:t], b[:t])
    if shift:
        assert ra == rb
    else:
        assert a[:t] == b[:t]
        assert subset(ra, rb) or subset(rb, ra)
    return a[:t], b[:t], ra, rb, jj


def buffer_tests():
    for t in (1, 2, 3):
        for xs in multisets(range(4), 3*t+1):
            for x in range(4):
                ys = tuple(sorted(xs+(x,)))
                for a, b in ((xs, ys), (ys, xs), (xs[::-1], ys[::-1]), (ys[::-1], xs[::-1])):
                    image = set()
                    for j in range(1, 2*t):
                        _, _, _, _, jj = cut_pair(a, b, t, j)
                        assert jj not in image
                        image.add(jj)
                        assert abs(abs(j-t)-abs(jj-t)) <= 1
    # Insertion after the core changes an enlarged scoring block.
    a, b = [0, 2, 3, 4], [0, 1, 2, 3, 4]
    assert a[:1] == b[:1] and score(a[:2], 2) != score(b[:2], 2)
    assert b[2:] != a[2:] and b[3:] == a[2:]
    print("fixed blocks, shifted buffer injection, negative controls passed")


def rounds(M):
    D = 0
    while M > 8:
        M = 1+(M-1).bit_length()
        D += 1
    return D


def paired_run(a, b, M, t, R, Z, J, out, level=0):
    """Check descent, synchronization, copied terminal/return indices on good tapes."""
    if M <= 8:
        out["base"] += 1
        z = sorted(a)[len(a)//2]
        assert score(a, z) >= t and abs(score(a,z)-score(b,z)) <= 1
        return z
    ca, cb = [], []
    for side in range(2):
        j = J[2*level+side]
        aa, bb, a, b, jj = cut_pair(sorted(a, reverse=bool(side)),
                                    sorted(b, reverse=bool(side)), t, j)
        ca += aa
        cb += bb
        out["shifts"] += int(jj != j)
    qa, pa, da = tree(a,M)
    qb, pb, db = tree(b,M)
    g, h = max(qa.values()), max(qb.values())
    assert abs(g-h) <= 1
    stop = g + Z[level] >= 3*t/4 + R
    assert stop == (h + Z[level] + 2*stop >= 3*t/4 + R + 1)
    if stop:
        out["heavy"] += 1
        d, v = max(qa, key=qa.get)
        assert qb[d,v] >= 1 and qa[d,v] >= 2
        z = cand(M,d,v)[2]
        assert score(a,z)
        return z
    assert g < t and h < t
    da, db = da[:-2*t], db[:-2*t]
    assert subset(da, db) or subset(db, da)
    d = paired_run(da, db, len(pa), t, R, Z, J, out, level+1)
    assert da[0] <= d <= da[-1] and pa[d] == pb[d]
    options = cand(M,d,pa[d])
    assert repl(ca,cb)
    assert all(abs(score(ca,z)-score(cb,z)) <= 1 for z in options)
    assert max(score(ca,z) for z in options) >= t
    out["return"] += 1
    return max(options, key=lambda z: score(ca,z))


def joint_tests():
    total = Counter()
    for M in [9, 257, 2**17+1, 2**70-3]:
        t = 16
        D = rounds(M)
        n = (8*D+2)*t
        for i in range(32):
            a = [rng.randrange(M) for _ in range(n)] if i%2 else [rng.randrange(M)]*n
            b = a + [rng.choice([0, M-1, rng.randrange(M)])]
            if i%4 >= 2:
                a,b = b,a
            out = Counter()
            R = rng.uniform(-1,1)
            Z = [rng.uniform(-1,1) for _ in range(D)]
            J = [rng.randrange(1,2*t) for _ in range(2*D)]
            z = paired_run(a,b,M,t,R,Z,J,out)
            assert min(a) <= z <= max(a) and out["shifts"] <= 1
            total.update(out)
    assert min(total[k] for k in ("heavy","base","return","shifts")) > 0
    # All endpoints of the sparse comparison inequalities, including exact ties.
    for delta, gap in product((-1,0,1), (-1,-1e-8,0,1e-8,1)):
        stop = gap >= 0
        assert stop == (gap+delta+2*stop-1 >= 0)
    print("coupled IP trajectories:", dict(total))


def numerical_tests():
    for eps, delta, beta, D in product((1.,.04,1e-12), (1e-1,1e-9,1e-50),
                                       (.9,.1,1e-30), (0,1,7,10000)):
        b = eps/40
        B = 1e6*(D+1)/(beta*min(delta,eps))
        t = ceil(64*log(B)/b)
        n = (8*D+2)*t
        assert 1/b <= B and t <= 65*B**2 and n+4 <= 700*B**3
        assert log(n+4) + b*(1-5*t/8) < -2*log(B)
        assert (D+1)*exp(-b*t/16) + (7*D+8)*exp(-b*t) + (n+4)*exp(b*(1-5*t/8)) < B**-2
        assert B**-2 <= b and 36*b <= eps*(1+1e-14)
        assert 4*exp(36*b)*B**-2 < delta and 2/B+4*exp(2*b)*B**-2 < delta
        assert expm1(b)/4 + expm1(-b) <= -b/4
    for M in range(1, 30000):
        x,k = M,0
        while x > 1:
            x,k = (x-1).bit_length(),k+1
        assert rounds(M) <= k+1
    for r in (65536, 10**6, 10**12):
        assert 1+(r**.5+1)*log2(r) <= r
    assert .5-exp(-1) > 1/8
    print("parameter grid, depth, tower, Laplace and composition inequalities passed")


def pac_tests():
    N = 4
    def select(data, r):
        pos = sorted([0]*r + [x for x,y in data if y])[-r:]
        neg = sorted([N]*r + [x-1 for x,y in data if not y])[:r]
        return pos, neg
    rows = list(product(range(1,N+1),range(2)))
    for r in (1,2,3):
        for data in multisets(rows,5):
            p,q = select(data,r)
            for row in rows:
                a,b = select(data[:-1]+(row,),r)
                assert repl(a,p) and repl(b,q)
            for target in range(N+1):
                if all(y == (x <= target) for x,y in data):
                    for z in range(min(p+q),max(p+q)+1):
                        assert sum(y != (x <= z) for x,y in data) < r
        for data in multisets(range(6), 2*r+1):
            for x in range(6):
                a = sorted(data[:-1]+(x,))
                assert repl(data[r:2*r],a[r:2*r])
                assert repl(data[:r],a[:r])
    print("PAC ranked windows, empty sides, inconsistent inputs and ties passed")


def group_tests():
    for m, n, alpha, eps in product((2,4,8),(1,3,6),(.02,.25),(0.,1e-10,.3,1.)):
        p = 8*alpha/m
        U = (1+p*expm1(eps))**n
        weights = [comb(n,a)*p**a*(1-p)**(n-a) for a in range(n+1)]
        assert abs(sum(w*exp(eps*a) for a,w in enumerate(weights))-U) < 1e-10
        V = sum(w*sum(exp(eps*j) for j in range(a)) for a,w in enumerate(weights))
        assert abs(V-p*sum((1+p*expm1(eps))**j for j in range(n))) < 1e-9
        assert (m-1)*V <= 8*alpha*n*U + 1e-10
        for bits in product(range(2),repeat=m):
            err = sum(y != (i < m//2) for i,y in enumerate(bits))*4*alpha/m
            if err <= alpha:
                assert any(x != y for x,y in zip(bits,bits[1:]))
    m,K,n = 4,5,4
    for i in range(m-1):
        for w in product(range(m+1),repeat=n):
            erased = set()
            for u,v in combinations(range(i+1,i+1+K),2):
                xs = [0]+list(range(1,i+1))+[u,v]+list(range(i+K+1,K+m-1))
                assert len(xs) == m+1
                erased.add(tuple(0 if j in (i+1,i+2) else xs[j] for j in w))
            assert len(erased) == 1
    # Exhaustive two-color Ramsey R(3,3)=6 and the pentagon control.
    for N in (5,6):
        edges = list(combinations(range(N),2))
        tris = [[edges.index(e) for e in combinations(t,2)] for t in combinations(range(N),3)]
        def mono(w):
            return any(w[a] == w[b] == w[c] for a,b,c in tris)
        if N == 6:
            assert all(mono(w) for w in product(range(2),repeat=len(edges)))
        else:
            assert not mono([int((i-j)%5 in (1,4)) for i,j in edges])
    # Product fair bits have maximal pairwise packing even on a single input.
    words = list(product(range(2),repeat=6))
    assert all(sum(h[i] != h[j] for h in words)*2 == len(words)
               for i,j in combinations(range(6),2))
    for eps in (.001,.3,1):
        for a,b in product(range(-4,5),repeat=2):
            def prob(x,y,h):
                return 1/(1+exp((1-2*h[0])*eps*x/2))/(1+exp((1-2*h[1])*eps*y/2))
            for dx,dy in product(range(-2,3),repeat=2):
                if abs(dx)+abs(dy) <= 2:
                    for h in product(range(2),repeat=2):
                        assert prob(a,b,h) <= exp(eps)*prob(a+dx,b+dy,h)+1e-14
    print("erasure moment, fixed witness, Ramsey and unrestricted-output controls passed")


def vc(fam, n):
    for k in range(n,-1,-1):
        for cols in combinations(range(n),k):
            mask = sum(1<<j for j in cols)
            if len({x & mask for x in fam}) == 1<<k:
                return k


@lru_cache(None)
def litt(fam, n):
    if not fam:
        return -1
    best = 0
    for j in range(n):
        pos = frozenset(h for h in fam if h & (1<<j))
        if pos and pos != fam:
            best = max(best,1+min(litt(pos,n),litt(fam-pos,n)))
    return best


def vc_tests():
    for n in range(1,18):
        cuts = frozenset((1<<j)-1 for j in range(n+1))
        assert litt(cuts,n) == (n+1).bit_length()-1
    checked = 0
    n = 4
    for size in range(1,7):
        for hs in combinations(range(1<<n),size):
            v = vc(hs,n)
            assert size <= sum(comb(n,j) for j in range(v+1))
            cols = [sum(bool(h & (1<<j))<<i for i,h in enumerate(hs)) for j in range(n)]
            assert vc(cols,size) < 2**(v+1)
            assert len(set(cols)) <= (size+1)**(2**(v+1))
            if v > 1:
                continue
            checked += 1
            F = frozenset(h ^ hs[0] for h in hs)
            nodes = {frozenset(x for x in F if x & 1<<j) for j in range(n)} - {frozenset()}
            assert all(not a&b or a<=b or b<=a for a,b in combinations(nodes,2))
            d = litt(F,n)
            assert d == litt(frozenset(hs),n)
            for root in nodes | {F}:
                assert sum(root <= a for a in nodes) < 2**(d+1)
                def candidates(V,u):
                    ch = sorted((a for a in nodes if a<V and not any(a<b<V for b in nodes)),
                                key=lambda a:tuple(sorted(a)))
                    term = V.difference(*ch)
                    assert len(term) <= 1
                    if term:
                        return list(term)
                    assert len(ch) >= 2
                    if u == 0:
                        return [min(V)]
                    if len(ch) > u+1:
                        return [min(a) for a in ch[:u+1]]
                    return [x for a in ch for x in candidates(a,u-len(ch)+1)]
                for J in range(1,5):
                    H = candidates(root,J)
                    assert 1 <= len(H) <= 2**J and set(H) <= root
                    for target in root:
                        # Some representative has no FP, or J of their FP masks are disjoint.
                        fp = [x & ~target for x in H]
                        assert 0 in fp or any(all(not a&b for a,b in combinations(group,2))
                                              for group in combinations(fp,J))
    assert checked > 100
    print("Sauer, dual VC, exact Littlestone and laminar extension tests:",checked,"VC<=1 families")



def weights(scores, b):
    high = max(scores)
    raw = [exp(b*(s-high)) for s in scores]
    z = sum(raw)
    return [w/z for w in raw]


def tiny_ip_law(xs, M, t, b):
    """Integrate both real noises and sum all discrete choices for a one-round tree."""
    assert rounds(M) == 1 and len(xs) >= 10*t
    out = [0.]*M
    bad = 0.
    buf = weights([-abs(j-t) for j in range(2*t+1)], b)
    C = xs[:t]+xs[-t:]
    for i,pi in enumerate(buf):
        for j,pj in enumerate(buf):
            A = xs[t+i:len(xs)-t-j]
            q, path, raw = tree(A,M)
            # P[Z-R >= u] for two independent Laplace variables of rate b.
            u = 3*t/4-max(q.values())
            tail = (2+b*abs(u))*exp(-b*abs(u))/4
            stop = tail if u >= 0 else 1-tail
            # Cover all paths where synchronization might fail. For a heavy
            # stop we check the exact normalizer ratio using the worst possible
            # additional mass of one new branching node per insertion.
            nodes = [node for node in q if q[node]]
            edge = min(i,j) == 0 or max(i,j) == 2*t
            total = sum(exp(b*q[node]) for node in nodes)
            unsafe = total*expm1(b) < 1
            norecurse = edge or max(q.values())+1 >= t
            if not nodes:
                out[0] += pi*pj*stop
                bad += pi*pj*stop
            else:
                for (d,v),p in zip(nodes,weights([q[node] for node in nodes],b)):
                    out[cand(M,d,v)[2]] += pi*pj*stop*p
                    if edge or unsafe or q[d,v] < 2:
                        bad += pi*pj*stop*p
            ds = raw[:-2*t]
            for d,p in enumerate(weights([score(ds,d) for d in range(len(path))],b)):
                options = cand(M,d,path[d])
                for z,w in zip(options,weights([score(C,z) for z in options],b)):
                    mass = pi*pj*(1-stop)*p*w
                    out[z] += mass
                    if norecurse or not score(ds,d) or not score(C,z):
                        bad += mass
    assert min(out) >= 0 and abs(sum(out)-1) < 1e-11
    return out,bad


def law_tests():
    # Deliberately undersized examples exercise all branches without allocating
    # the theorem's very large sufficient t. These checks are instance-specific.
    t,M,b = 8,9,.35
    pairs = 0
    bounds = []
    for xs in ([1]*20,[3]*10+[6]*10,sorted([j%9 for j in range(20)]),
               [0]*5+[3]*9+[7]*6,[4]*4+[5]*12+[8]*4):
        xs = sorted(xs*4)
        P,bp = tiny_ip_law(xs,M,t,b)
        for x in range(M):
            Q,bq = tiny_ip_law(sorted(xs+[x]),M,t,b)
            for a,c,bad in ((P,Q,bp),(Q,P,bq)):
                # Sum of positive differences maximizes over every output event.
                divergence = sum(max(0,p-exp(9*b)*q) for p,q in zip(a,c))
                assert divergence <= bad + 1e-12
                bounds.append(bad)
                pairs += 1
    assert min(bounds) < .5
    # Deliberately too small a buffer. Constant slack .1 at loss 9b fails.
    xs = [3]*10+[6]*10
    P,_ = tiny_ip_law(xs,9,2,.12)
    Q,_ = tiny_ip_law(sorted(xs+[4]),9,2,.12)
    div = sum(max(0,q-exp(1.08)*p) for p,q in zip(P,Q))
    assert .209 < div < .210
    # For common support the normalized exponential weights cost at most 2b.
    for scores in product(range(3),repeat=3):
        for diffs in product((-1,0,1),repeat=3):
            P = weights(scores,b)
            Q = weights([s+d for s,d in zip(scores,diffs)],b)
            assert all(p <= exp(2*b)*q+1e-14 for p,q in zip(P,Q))
    print("full one-round output laws:",pairs,"directed pairs, common-list normalization passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    numerical_tests()
    buffer_tests()
    depth_tests()
    joint_tests()
    law_tests()
    pac_tests()
    group_tests()
    vc_tests()
    print("All checks passed.")

