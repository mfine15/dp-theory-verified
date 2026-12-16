#!/usr/bin/env python3
"""Finite checks for SOLUTION.md. Real-valued privacy follows from the proof.
No file I/O, network or nonstandard libraries. Run with python3 verify.py.
"""
from collections import Counter
from itertools import product
from math import ceil, sqrt, log, exp, expm1, log1p, e, isclose
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active")
rng = Random(1700526)


def close(x, y):
    assert isclose(x, y, rel_tol=2e-9, abs_tol=2e-9), (x, y)


def presence(x, nz):
    return int(x != 0 if nz else x > 0)


def depth(T):
    return (T - 1).bit_length() + 1


def params(T, eps, delta, beta, fixed=None):
    D = depth(T)
    B = 2 * (2 * T).bit_length()
    w = ceil(sqrt(T * eps))
    n = fixed if fixed is not None else T // w
    M = ceil(n * eps) + 1
    K = D * (2 * M if fixed is not None else 8 * M + 2 * (w + 1))
    a = 2 * log(1 / delta) / eps
    lam = min(1 / (16 * a), sqrt(eps / (128 * a * K)))
    A = B * sqrt(n / eps)
    L = log(2 * T * D / beta)
    h, h0 = 8 * B * L / lam, 4 * L / lam
    assert a >= 1 and a * lam <= 1 / 16 + 1e-14
    assert 64 * a*a * lam*lam * K - a * eps <= log(delta) + 1e-10
    if fixed is None:
        assert K <= D * (10 * sqrt(T * eps) + 20) * (1 + 1e-14)
        assert A <= B * T**0.25 * eps**(-0.75) + 1e-8
    return w, n, M, K, A, lam, h, h0


class Space:
    def __init__(self, T, nz):
        self.H = H = (2 * T).bit_length()
        self.N = N = 1 << H
        self.B = 2 * H
        self.zero = (0.,) * (N * H)
        self.weights, self.v = [], []
        F = set(range(1, N if nz else T + 1))
        for k in range(H):
            r = 1 << k
            for s in range(N):
                def inside(i, length):
                    return all((i + a) % N in F for a in range(length))
                missing = int(not inside(s, 2*r)) + int(not inside(s-r, 2*r))
                self.v.append(H * missing / 2 if inside(s, r) else 0.)
                self.weights.append(1 / (H * r))
        self.wv = [w * v for w, v in zip(self.weights, self.v)]
        assert self.norm2(self.v) <= self.B**2
        self.truth = {}

    def point(self, c):
        if c not in self.truth:
            self.truth[c] = tuple(float((c-s) % self.N < (1 << k))
                                  for k in range(self.H) for s in range(self.N))
        return self.truth[c]

    def move(self, x, z):
        if not z:
            return x
        N = self.N
        return tuple(x[i + (s-z) % N] for i in range(0, len(x), N) for s in range(N))

    def norm2(self, x):
        return sum(a*a*w for a, w in zip(x, self.weights))

    def read(self, x):
        return sum(a*b for a, b in zip(self.wv, x))

    def step(self, x, scale):
        raw = tuple(a + scale*b for a, b in zip(x, self.v))
        size = sqrt(self.norm2(raw))
        return raw if size <= 1 else tuple(a/size for a in raw)

    def dist(self, xs, ys):
        return sum(sum((a-b)**2*w for a, b, w in zip(x, y, self.weights))
                   for x, y in zip(xs, ys))


def embedding_test():
    for T, nz in product((1, 2, 3, 5, 8, 15, 16, 23), (False, True)):
        S = Space(T, nz)
        for c in range(-T, T+1):
            x = S.point(c)
            close(S.norm2(x), 1)
            close(S.read(x), presence(c, nz))
            for z in (-T, -1, 0, 1, T):
                assert S.move(x, z) == S.point(c+z)
        for _ in range(15):
            x, y = [tuple(rng.uniform(-1, 1) for _ in S.zero) for i in range(2)]
            d = S.dist([x], [y])
            close(d, S.dist([S.move(x, 3)], [S.move(y, 3)]))
            a = rng.uniform(-5, 5)
            assert S.dist([S.step(x, a)], [S.step(y, a)]) <= d + 1e-8
    print("PASS  cyclic readout, isometries, projection for both predicates")


# Stream events are signed integer names. Zero means no-op.
def split(stream, w, nz):
    T, n = len(stream), len(stream)//w
    counts, freq, slots = Counter(), Counter(), {}
    state = [0]*n
    light, vectors, named, true = [0], [], [], []
    for event in stream:
        jumps = [0]*n
        token = None
        if event:
            i, sign = abs(event), 1 if event > 0 else -1
            counts[i] += sign
            freq[i] += 1
            if freq[i] == w:
                slots[i] = len(slots)
            if i in slots:
                index = slots[i]
                z = counts[i] if freq[i] == w else sign
                jumps[index] = z
                state[index] += z
                if z:
                    token = (i, z)
        light.append(sum(presence(x, nz) for u, x in counts.items() if freq[u] < w))
        true.append(sum(presence(x, nz) for x in counts.values()))
        assert light[-1] + sum(presence(x, nz) for x in state) == true[-1]
        assert all(state[s] == counts[i] for i, s in slots.items())
        vectors.append(tuple(jumps))
        named.append(token)
    nodes = {}
    for j in range(depth(T)):
        r = 1 << j
        for t in range(r, T+1, r):
            nodes[t, r] = light[t] - light[t-r]
    return vectors, named, nodes, true, slots


def check_split(x, y, w):
    D = depth(len(x[0]))
    changed = {t for t, (a, b) in enumerate(zip(x[1], y[1])) if a != b}
    assert len(changed) <= 4
    a, b = x[4], y[4]
    pairs = [(a[i], b[i]) for i in a.keys() & b.keys()]
    n = len(x[0][0])
    left = sorted(set(range(n)) - {i for i, _ in pairs}, key=lambda i: i >= len(a))
    right = sorted(set(range(n)) - {j for _, j in pairs}, key=lambda j: j >= len(b))
    pairs.extend(zip(left, right))
    bad = set()
    for t, (p, q) in enumerate(zip(x[0], y[0])):
        for i, j in pairs:
            if p[i] != q[j]:
                assert t in changed
                bad.add(i)
    assert len(bad) <= 2
    diffs = [abs(v-y[2][key]) for key, v in x[2].items()]
    assert max(diffs) <= 4
    num = sum(d > 0 for d in diffs)
    assert num <= 2 * (w+1) * D
    return changed, num


def exhaustive():
    alphabet = (-2, -1, 0, 1, 2)
    total = 0
    for T in (1, 2, 3, 4):
        for w, nz in product(range(1, T+1), (False, True)):
            table = {s: split(s, w, nz) for s in product(alphabet, repeat=T)}
            for s, x in table.items():
                for j, val in enumerate(s):
                    for z in alphabet:
                        if z > val:
                            check_split(x, table[s[:j]+(z,)+s[j+1:]], w)
                            total += 1
    print("PASS ", total, "exhaustive split and dyadic sensitivity comparisons")


def lap(scale):
    return rng.choice((-1, 1)) * -scale * log1p(-rng.random())


def learner(S, vectors, M, A, h, lam, forced=None, audit=False, tail_ratios=None):
    """Common signs replay a possible transcript. lam=None uses zero noises."""
    T = len(vectors)
    n, D = len(vectors[0]), depth(T)
    eta = A/(n*S.B**2)
    levels = [[S.zero]*n for _ in range(D+1)]
    counters = [0]*(D+1)
    c = [0]*n
    centers, signs, results = {}, {}, []
    caps = 0
    for t, z in enumerate(vectors):
        c = [i+j for i, j in zip(c, z)]
        levels[0] = [S.point(i) for i in c]
        for j in range(1, D+1):
            if t % (1 << (D-j)) == 0:
                levels[j] = [S.zero]*n
                counters[j] = 0
            levels[j] = [S.move(x, k) for x, k in zip(levels[j], z)]
        before = [sum(map(S.read, level)) for level in levels]
        close(before[D], 0)
        out = 0.
        for j in range(D, 0, -1):
            d = sum(map(S.read, levels[j-1])) - sum(map(S.read, levels[j]))
            close(d, before[j-1] - before[j])
            centers[t, j] = d
            if counters[j] >= M:
                caps += 1
                sign = 0
            elif forced is not None:
                sign = forced[t, j]
            else:
                noise = lap(8*S.B/lam) if lam else 0.
                if tail_ratios is not None:
                    tail_ratios.append(abs(noise)*lam/(8*S.B))
                assert abs(noise) <= h  # good-path check at beta=1e-5
                Y = d + noise
                sign = (1 if Y > 0 else -1) if abs(Y) >= A+h else 0
                if sign:
                    assert sign*d >= A-1e-8
                    out += Y
            signs[t, j] = sign
            if sign:
                counters[j] += 1
                if audit:
                    old = {k: S.dist(levels[k-1], levels[k]) for k in range(j, D+1)}
                for k in range(j, D+1):
                    levels[k] = [S.step(x, sign*eta) for x in levels[k]]
                if audit:
                    for k in range(j, D+1):
                        new = S.dist(levels[k-1], levels[k])
                        if k > j:
                            assert new <= old[k] + 1e-7
                        elif forced is None:
                            assert new <= old[k]-A*A/(n*S.B*S.B) + 1e-7
        close(sum(centers[t, j] for j in range(1, D+1)), before[0])
        if forced is None:
            assert abs(out-before[0]) <= D*(A+2*h)+1e-7
            assert not caps
        results.append(out)
    return centers, signs, results, caps


def compare_paths(s, u, w, nz, M):
    T, D = len(s), depth(len(s))
    S = Space(T, nz)
    x, y = split(s, w, nz), split(u, w, nz)
    changed, charges = check_split(x, y, w)
    forced = {(t, j): rng.choice((-1, 0, 1, 1)) for t in range(T)
              for j in range(1, D+1)}
    A = S.B * sqrt(T//w)
    p, q = [learner(S, a[0], M, A, 0, None, forced, True) for a in (x, y)]
    assert p[1] == q[1]
    for (t, j), val in p[0].items():
        diff = abs(val-q[0][t, j])
        assert diff <= 8*S.B+1e-8
        length = 1 << (D-max(1, j-1))
        start = t - t % length
        if not any(start <= pos <= t for pos in changed):
            close(diff, 0)
        elif p[1][t, j]:
            charges += 1
    assert charges <= D*(8*M+2*(w+1))
    return p[3]


def replay_test():
    caps = 0
    # Moving one occurrence can reorder many assignments.
    for nz in (False, True):
        s = (1, 2, 3, 4, 1, 2, 3, 4, -1, -3, 2, -4)
        u = s[:4]+(0,)+s[5:]
        caps += compare_paths(s, u, 2, nz, 2)
        for T in (5, 7, 9, 10, 12, 14):
            s = tuple(rng.randint(-3, 3) for _ in range(T))
            i = rng.randrange(T)
            v = rng.choice([k for k in range(-3, 4) if k != s[i]])
            u = s[:i]+(v,)+s[i+1:]
            caps += compare_paths(s, u, rng.randint(1, 3), nz, 2)
    assert caps > 0
    print("PASS  common transcript, sensitivity, locality, contraction,", caps, "capped tests")


def utility_test():
    misses = 0
    for T, nz in product((1, 4, 7, 13, 17), (False, True)):
        eps = rng.choice((0.2, 1.))
        w, n, M, K, A, lam, h, h0 = params(T, eps, 1e-6, 1e-5)
        s = tuple(rng.randint(-3, 3) for _ in range(T))
        x = split(s, w, nz)
        S = Space(T, nz)
        ratios = []
        answers = learner(S, x[0], M, A, h, lam, audit=True, tail_ratios=ratios)[2]
        nodes = {key: value+lap(4/lam) for key, value in x[2].items()}
        ratios.extend(abs(nodes[key]-x[2][key])*lam/4 for key in nodes)
        assert max(ratios) <= log(2*T*depth(T)/1e-5)
        misses += int(max(ratios) > log(2*T*depth(T)/.05))
        for t in range(1, T+1):
            r = t
            estimate = answers[t-1]
            while r:
                length = r & -r
                estimate += nodes[r, length]
                r -= length
            assert abs(estimate-x[3][t-1]) <= depth(T)*(A+2*h+h0)
    print("INFO  beta=.05 noise-margin exceedances among 10 runs:", misses)
    # Synthetic multi-slot batch stress tests (outside the single-event model):
    # lower A and turn off noise to exercise the deterministic potential lemma
    # only, with no DP claim.
    T, n = 12, 12
    S = Space(T, True)
    vec = [(1,)*n]+[(0,)*n]*(T-1)
    A = .3
    M = ceil((n*S.B/A)**2)+1
    centers, signs, _, caps = learner(S, vec, M, A, 0, None, audit=True)
    live = {j for (t, j), sign in signs.items() if sign}
    assert len(live) >= 2 and not caps
    # Synthetic batch test with stated fixed-universe A and M (noise disabled).
    T, n = 2, 100
    S = Space(T, False)
    _, _, M, _, A, _, _, _ = params(T, 1, .1, .1, n)
    assert learner(S, [(1,)*n, (0,)*n], M, A, 0, None, audit=True)[1][0, 1] == 1
    # Legal single-update-per-step toggle stress test (noise disabled, no DP claim).
    T, n = 24, 4
    S = Space(T, True)
    vec1 = [tuple((1 if t < n else (-1 if t % 2 == 0 else 1))
                  if i == (t if t < n else 0) else 0 for i in range(n))
            for t in range(T)]
    assert all(sum(abs(z) for z in row) == 1 for row in vec1)
    A = .25
    M = ceil((n*S.B/A)**2)+1
    _, signs1, _, caps1 = learner(S, vec1, M, A, 0, None, audit=True)
    live1 = {j for (t, j), sign in signs1.items() if sign}
    assert len(live1) >= 2 and not caps1
    print("PASS  sampled calibrated algorithm and deterministic stress at levels",
          sorted(live), "single-update", sorted(live1))


def accounting_test():
    for T, eps, delta in product([1, 2, 15, 128, 10**4, 10**8, 10**16],
                                 [1., .01, 1e-5], [.5, .01, 1e-12]):
        params(T, eps, delta, .01)
        params(T, eps, delta, .01, max(1, ceil(T**(1/3))))
    # Formula only. Never allocate a stream at this horizon.
    T = 1 << 768
    w, n, M, K, A, lam, h, h0 = params(T, 1, 1/T, .05)
    assert w == n == (1 << 384) and K == depth(T)*(10*w+10)
    ratio = depth(T)*(A+2*h+h0)/(1 << 256)
    assert 1.80e-5 < ratio < 1.81e-5
    print("PASS  formula only at T=2^768, bound divided by cube root:", ratio)
    # Extremal binary conditional ratios, including small non-null probabilities.
    # Convexity isn't needed for the proof. This is simply a grid test.
    tests = 0
    for a in (1., 2., 10., 50., 1000.):
        for factor in (1, .5, .05):
            lam = factor/(16*a)
            b = 64*a*a*lam*lam
            for p in (1e-10, 1e-6, .001, .01, .1, .4, .5, .7, .99):
                for sign in (-1, 1):
                    q = p*exp(sign*lam)
                    if q >= 1 or abs(log1p(-p)-log1p(-q)) > lam+1e-12:
                        continue
                    L0 = log1p(-p)-log1p(-q)
                    L1 = -sign*lam
                    # Compute E[exp(aL-bI)]-1 with expm1 to avoid cancellation.
                    slack = (1-p)*expm1(a*L0) + p*expm1(a*L1-b)
                    assert slack <= 1e-12, (a, lam, p, q, slack)
                    tests += 1
    # Censored Laplace: exact null event plus binned non-null outputs.
    def cdf(x):
        return .5*exp(x) if x < 0 else 1-.5*exp(-x)

    for threshold in (.1, 1., 4., 9.):
        cuts = [-float("inf"), -threshold-2, -threshold, threshold,
                threshold+2, float("inf")]
        for mu in (-4., -1., 0., 1., 5.):
            for shift in (-.01, .01):
                def probabilities(theta):
                    return [cdf(v-theta)-cdf(u-theta) for u, v in zip(cuts, cuts[1:])]
                p, q = probabilities(mu), probabilities(mu+shift)
                ratios = [log(x/y) for x, y in zip(p, q)]
                assert max(map(abs, ratios)) <= .01000001
                mgf = sum(x*exp(5*z - 64*.05**2*(j != 2))
                          for j, (x, z) in enumerate(zip(p, ratios)))
                assert mgf <= 1+1e-12
    print("PASS  calibration, censored Laplace bins and", tests, "conditional MGF checks")


def lower_test():
    # Coordinates are group-major. Public suffixes never use the secret bits.
    for m, k in product((16, 32, 64), (1, 2, 5)):
        W = [[1]]
        while len(W) < m:
            W = [v+v for v in W]+[v+[-a for a in v] for v in W]
        for i, j in product(range(m), repeat=2):
            assert sum(v[i]*v[j] for v in W) == m*(i == j)
        bits = [rng.randrange(2) for _ in range(m)]

        def secret(b):
            return [i+1 if b[i//k] else 0 for i in range(k*m)]

        flip = bits[:]
        flip[m//2] ^= 1
        assert sum(x != y for x, y in zip(secret(bits), secret(flip))) == k
        c = [int(x != 0) for x in secret(bits)]
        steps, alpha, obs = k*m, k*sqrt(m)/16, []
        assert 16*alpha**2/k**2 <= m/16 + 1e-12
        for row in W:
            answers = []
            for sign in (1, -1):
                public = [int(row[i//k] != sign) for i in range(k*m)]
                c = [x+y for x, y in zip(c, public)]
                val = sum(v > 0 for v in c)
                offset = k*(m-row.count(sign))
                assert val == offset+k*sum(b for b, a in zip(bits, row) if a == sign)
                answers.append(val-offset+rng.choice((-alpha, alpha)))
                c = [x-y for x, y in zip(c, public)]
                assert min(c) >= 0
                steps += 2*k*m
            obs.append(answers[0]-answers[1])
        assert steps == k*m + 4*k*m*m <= 5*k*m*m
        rec = [sum(w[i]*a for w, a in zip(W, obs))/(k*m) for i in range(m)]
        assert sum((x-y)**2 for x, y in zip(rec, bits)) <= 4*alpha**2/k**2 + 1e-8
        assert sum((x >= .5) != y for x, y in zip(rec, bits)) <= m//16
        # Deterministic worst-case row errors |delta_y|_inf = 2*alpha (realized
        # as +alpha*u on plus and -alpha*u on minus), including exact tie-boundary
        # vectors u1 = W[:,0] (tight at m=16) and u4 = (W[:,0]+W[:,1]+W[:,2]-W[:,3])/2
        # (tight at m=64), checked under adversarial tie-breaking.
        u1 = [row[0] for row in W]
        u4 = [(row[0]+row[1]+row[2]-row[3])//2 for row in W]
        for u in (u1, u4):
            assert all(val in (-1, 1) for val in u)
            proj = [sum(w[i]*a for w, a in zip(W, u))/m for i in range(m)]
            adv_bits = [1 if p < 0 else 0 for p in proj]
            adv_obs = [k*sum(a*b for a, b in zip(row, adv_bits)) + 2*alpha*err
                       for row, err in zip(W, u)]
            adv_rec = [sum(w[i]*a for w, a in zip(W, adv_obs))/(k*m)
                       for i in range(m)]
            close(sum((x-y)**2 for x, y in zip(adv_rec, adv_bits)),
                  4*alpha**2/k**2)
            assert sum(abs(x-y) >= .5 - 1e-12
                       for x, y in zip(adv_rec, adv_bits)) <= m//16
        if m == 16:
            # Confirm the old k*sqrt(m)/8 threshold fails under worst-case u4.
            old_alpha = k*sqrt(m)/8
            adv_bits = [0, 0, 0, 1] + [0]*(m-4)
            adv_obs = [k*sum(a*b for a, b in zip(row, adv_bits)) + 2*old_alpha*err
                       for row, err in zip(W, u4)]
            adv_rec = [sum(w[i]*a for w, a in zip(W, adv_obs))/(k*m)
                       for i in range(m)]
            assert sum((x >= .5) != y for x, y in zip(adv_rec, adv_bits)) == 3 > m//16
            assert sum(abs(x-y) >= .5 - 1e-12
                       for x, y in zip(adv_rec, adv_bits)) == 4 > m//16
        assert (e*(m/16+1)+m*e/100)/(m-m/16) < 2/3
    print("PASS  strict Hadamard streams, worst-case noise, event distance and decoding bounds")


def negatives():
    # No projection: two histories can diverge arbitrarily under rotations.
    S = Space(4, False)
    x = [100*v for v in S.v]
    assert abs(S.read(x)-S.read(S.move(x, 4))) > 8*S.B
    # Updating a parent alone increases a zero descendant potential.
    assert S.dist([S.step(S.zero, .1)], [S.zero]) > 0
    # Two distinct null symbols would permit information to escape uncharged.
    # Even with one null, b=0 in the exponential moment bound is false.
    p, q = .5, .501
    assert p*(p/q)**2+(1-p)*((1-p)/(1-q))**2 > 1
    assert log((1-p)/(1-q)) > 0
    # Using literal slot indices without permutation can change >4 timestamps.
    s = (1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4)
    u = s[:4]+(0,)+s[5:]
    x, y = split(s, 2, False), split(u, 2, False)
    assert sum(a != b for a, b in zip(x[0], y[0])) > 4
    assert len(check_split(x, y, 2)[0]) <= 2
    # Directly publishing a threshold crossing would have disjoint support.
    assert bool(split((1, 1), 2, False)[4]) != bool(split((1, 0), 2, False)[4])
    # An assignment can occur with a zero jump and no change to the heavy path.
    assert split((1, -1), 2, True)[1] == split((1, 0), 2, True)[1]
    # The same two streams differ in their true final counts.
    assert split((1, -1), 2, True)[3] != split((1, 0), 2, True)[3]
    print("PASS  negative controls: projection, joint correction, nulls, slot order, disclosure")


if __name__ == "__main__":
    embedding_test()
    exhaustive()
    replay_test()
    utility_test()
    accounting_test()
    lower_test()
    negatives()
    print("ALL CHECKS PASSED")
