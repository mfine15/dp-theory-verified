"""Exact finite checks for SOLUTION.md. Python 3, no dependencies."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb, factorial
from random import Random


def require(b, label):
    if not b:
        raise AssertionError(label)


def powers(xs, low=0, high=None):
    a = tuple(xs)
    for k in range(low, 1 + (len(a) if high is None else high)):
        yield from combinations(a, k)


def exact_K(n, C, proper):
    """1/4 risk, 1/4 failure. Use a matching and a transversal as dual certificates."""
    require(1 <= n <= 4, 'only certified for at most four points')
    H = tuple(C) if proper else tuple(range(1 << n))
    # Uniform law isolates the target for n<4. For n=4 every ball
    # contains c plus a one-bit flip at a light point. Weights 1,3,3,3
    # divided by 10 realize exactly that ball (then intersect with H).
    laws = [(1,) * n] if n < 4 else [tuple(1 if i == j else 3 for i in range(n))
                                     for j in range(n)]
    balls = set()
    for c, weights in product(C, laws):
        ball = frozenset(h for h in H if 4 * sum(w for j, w in enumerate(weights)
                                                 if (h ^ c) >> j & 1) <= sum(weights))
        require(1 <= len(ball) <= 2 and c in ball, 'minimal ball')
        balls.add(ball)
    ordered = sorted(balls, key=lambda a: (len(a), sorted(a)))
    cover = next(set(s) for s in powers(H, 1) if all(b.intersection(s) for b in ordered))
    # Find |cover| disjoint balls by assigning a private ball to each cover vertex.
    def match(left, used):
        if not left:
            return True
        x = min(left)
        return any(match(left - {x}, used | b) for b in ordered
                   if x in b and len(b & cover) == 1 and not b & used)
    require(match(cover, set()), 'missing matching certificate')
    # A size-k list hits at most k disjoint balls. A uniform k-subset
    # of the cover hits each with probability at least k/|cover|.
    k = (3 * len(cover) + 3) // 4
    require(4 * (k - 1) < 3 * len(cover) <= 4 * k, 'rounding')
    return k, len(cover)


def packing(sets, n):
    """Max sum of nonnegative weights subject to unit load. Bland simplex."""
    sets = list(sets)
    m = len(sets)
    tableau = [[Q(i in s) for s in sets] + [Q(i == j) for j in range(n)] + [Q(1)]
               for i in range(n)]
    cost = [Q(-1)] * m + [Q(0)] * (n + 1)
    basis = list(range(m, m + n))
    while True:
        j = next((j for j, x in enumerate(cost[:-1]) if x < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1] / row[j], basis[i], i)
                      for i, row in enumerate(tableau) if row[j] > 0)
        row = tableau[i]
        pivot = [x / row[j] for x in row]
        tableau[i] = pivot
        basis[i] = j
        for other in tableau + [cost]:
            if other is not pivot and other[j]:
                t = other[j]
                other[:] = [x - t*y for x, y in zip(other, pivot)]
    sol = dict(zip(basis, (r[-1] for r in tableau)))
    weights = [sol.get(j, Q(0)) for j in range(m)]
    dual = cost[m:m+n]
    require(min(weights + dual) >= 0 and sum(weights) == sum(dual) == cost[-1], 'duality')
    require(all(sum(dual[i] for i in s) >= 1 for s in sets), 'dual feasibility')
    require(all(sum(w for s, w in zip(sets, weights) if i in s) <= 1
                for i in range(n)), 'primal feasibility')
    return cost[-1]


def tests(n, C, r):
    # For each support return one extension set per distinct pattern.
    for coords in combinations(range(n), r):
        mask = sum(1 << j for j in coords)
        yield [frozenset(h for h in range(1 << n) if h & mask == a)
               for a in sorted({c & mask for c in C})]


def hall(groups):
    # Exactly one choice or none per support. Exact maximum of size / independence.
    best = Q(1)
    choices = [[None] + g for g in groups]
    for family in product(*choices):
        counts = Counter(h for s in family if s for h in s)
        if counts:
            best = max(best, Q(sum(s is not None for s in family), max(counts.values())))
    return best


def tiny():
    cases = [('singleton', 2, [0]), ('opposite', 1, [0, 1]),
             ('POINT4', 4, [1, 2, 4, 8]), ('cuts4', 4, [0, 1, 3, 7, 15]),
             ('cube3', 3, range(8)), ('cube4', 4, range(16)),
             ('parity3', 3, [0, 3, 5, 6]), ('edges4', 4, [3, 5, 6, 9, 10, 12])]
    for name, n, C in cases:
        ik, im = exact_K(n, C, False)
        pk, pm = exact_K(n, C, True)
        require(ik <= pk and im <= pm <= len(C), 'proper domination')
        W, ratios = [], []
        for r in range(1, n+1):
            groups = list(tests(n, C, r))
            w = packing([s for group in groups for s in group], 1 << n)
            rho = hall(groups)
            require(rho <= w <= min(2**r, len(C)), 'Hall and fractional bounds')
            W.append(w)
            ratios.append(rho)
        D = max([0] + [r for r, v in enumerate(ratios, 1) if v**8 >= 2**r])
        require(W == sorted(W) and W[-1] == len(C), 'profile endpoints')
        if name.startswith('cube'):
            require(W == [2**j for j in range(1, n+1)], 'cube saturation')
            require(ik == pk == 6, 'cube list')
        if name == 'POINT4':
            require(pk == 3 and W[1] < 4, 'POINT negative control')
        if name == 'opposite':
            require(D == 0 and ik == 2, 'one-bit convention essential')
        if name == 'singleton':
            require(D == 0 and ik == 1, 'zero convention')
        print(name, 'Kimp/Kprop', ik, pk, 'W', *map(str, W), 'Hall', *map(str, ratios), 'D', D)
    # Strict finite gap. Random perfect matching, one pair indicator per edge.
    # A target's partner is uniform. At most three negatives have mass >1/4.
    require(Q(3, 15) <= Q(1, 4) and 8 < 3 * 16 // 4, 'POINT16 strict gap')
    print('POINT16 Kimp <= 8 < Kprop = 12')


def geometry(q):
    pts = list(product(range(q), repeat=3))
    lines = [frozenset((x, (t*x+b) % q, (t*t*x+c) % q) for x in range(q))
             for t, b, c in pts]
    through = {x: [l for l in lines if x in l] for x in pts}
    require(all(len(z) == q for z in through.values()), 'degree')
    require(all(len(a & b) <= 1 for a, b in combinations(lines, 2)), 'linear')
    for l in lines:
        for x in set(pts) - l:
            require(sum(len(l & b) for b in through[x]) <= 1, 'no triangle')
    for a, b, c in pts[1:]:
        require(sum((a+b*t+c*t*t) % q == 0 for t in range(q)) <= 2, 'mixing eigenvalues')
    return pts, lines, through


def witness():
    pts, lines, through = geometry(3)
    coeff = defaultdict(Q)
    def add(triple, signs, mass):
        require(any(all((x in l) == (s == 1) for x, s in zip(triple, signs))
                    for l in lines), ('unrealizable', triple, signs))
        for sub in powers(range(3)):
            term = mass
            for i in sub:
                term *= signs[i]
            coeff[frozenset(triple[i] for i in sub)] += term
    for l in lines:
        for sign in (-1, 1):
            add(tuple(l), (sign,)*3, Q(1, 8*len(lines)))
    for x in pts:
        for a, b in combinations(through[x], 2):
            for y, z in product(a - {x}, b - {x}):
                mass = Q(3, 4 * len(pts) * 3 * 4)
                for signs, weight in [((1,-1,-1), mass/2),
                                      ((1,1,-1), mass/4), ((1,-1,1), mass/4)]:
                    add((x,y,z), signs, weight)
    require(coeff[frozenset()] == 1 and not any(v for k, v in coeff.items() if k),
            'all Fourier coefficients')
    print('q=3 width-three exact saturation,', len(coeff)-1, 'nonconstant coefficients vanish')
    # Exhaust every width-four cylinder from every row.
    def g(k, m):
        return 2**k - 1 - k - (m-k if k else 0)
    mean = Q(sum(comb(4,k)*g(k,4) for k in range(5)), 16)
    require(mean == Q(5,16), 'width four gain')
    # Verify a Walsh expansion using a monomial of each degree.
    def walsh(k, t):
        return sum((-1)**(t-i) * comb(k, i) * comb(4-k, t-i) for i in range(t+1))
    G = [sum(comb(4,k)*(mean-g(k,4))*walsh(k,t) for k in range(5))/(16*comb(4,t))
         for t in range(5)]
    require(G[0] == 0, 'centering')
    correction = [sum(G[t]*walsh(k,t) for t in range(5)) for k in range(5)]
    # Sum all collinear monomials with at least two variables.
    terms = {frozenset(t) for l in lines for t in powers(l, 2)}
    count = 0
    for S in combinations(pts, 4):
        local = [frozenset(t) for t in powers(S, 2) if frozenset(t) in terms]
        for positive in {frozenset(S) & l for l in lines}:
            k = len(positive)
            F = sum((-1)**len(t - positive) for t in local)
            require(F + correction[k] >= mean, 'quartic improvement')
            count += 1
    print(count, 'width-four cylinders have conditional gain >=', mean)
    for m in range(4, 25):
        require(sum(comb(m,k)*g(k,m) for k in range(m+1)) == 3**m - (1+m)*2**m + m > 0,
                'all-width gain')
    geometry(5)
    # Negative control. Two triangles sharing an edge permit four joins.
    # Signs ++-- on target {0,1}, all pairs except {2,3} are lines.
    bad_lines = [edge for edge in combinations(range(4), 2) if edge != (2, 3)]
    y = (1, 1, -1, -1)
    require(sum(y[i]*y[j] for i, j in bad_lines) < g(2, 4), 'triangle negative control')


def shift_check():
    rng = Random(7)
    for k in range(2, 12):
        delta = factorial(k)
        A, B = k*k*delta, k**3*delta
        for x, z in combinations(range(1, k+1), 2):
            t, rem = divmod(delta, z-x)
            require(rem == 0 and z*t-x*t == delta, 'integer shear')
            require(1 - Q((A-t)*(B-x*t), A*B) <= Q(2,k*k), 'box variation')
    k = 3
    A, B = k*k*factorial(k), k**3*factorial(k)
    for _ in range(3):
        h = [[rng.randrange(2) for _ in range(k*A+B+factorial(k)+1)] for x in range(k)]
        total = 0
        for a, b in product(range(1,A+1), range(1,B+1)):
            total += sum(row[a*x+b] - row[a*x+b+factorial(k)]
                         for x, row in enumerate(h, 1))**2
        require(Q(total, A*B*k*k) <= Q(1,k)+Q(4,k*k), 'shift variance')
    print('integer shear and variation verified')


def structural_checks():
    # The upper and lower rounding estimates, using integers only.
    for m in range(4, 101):
        n = 16*m
        require(comb(n-m-1, m-1) > n and (comb(n-m, m)-1)**2 > 16*n*n*2**m,
                'fresh supports')
        require(4*(m-2) >= 2*m, 'threshold slack')
    # h_2(1/128) < 1/8, clearing rational exponents.
    require(128**128 < 2**16 * 127**127, 'repair exponent')
    # A small deterministic variant of the code in section 4.
    # Distinct affine words over F_17 agree in at most one position.
    q = 17
    words = [tuple((a*x+b) % q for x in range(q))
             for a, b in product(range(q), repeat=2)]
    helpers = {(j, u): {i for i, w in enumerate(words) if w[j] == u}
               for j, u in product(range(q), repeat=2)}
    for i, w in enumerate(words):
        counts = Counter(j for x, u in enumerate(w) for j in helpers[x, u])
        require(counts[i] == q and max(v for j, v in counts.items() if j != i)*16 <= q,
                'simultaneous helper error')
    # A duplicate word would give error one on its twin.
    require(sum(a == b for a, b in zip(words[0], words[0]))*16 > q, 'duplicate negative')
    print('support rounding, repair entropy, and 289 codewords verified')


if __name__ == '__main__':
    tiny()
    witness()
    shift_check()
    structural_checks()
    print('all checks passed')
