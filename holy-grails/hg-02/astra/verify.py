#!/usr/bin/env python3
"""Offline deterministic checks. No external dependencies or generated files."""
from itertools import permutations, product
from math import (comb, exp, expm1, log, log1p, sqrt, fsum, erfc, pi, prod,
                  isclose, tanh, factorial)
from random import Random
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
rng = Random(260216)
def close(a, b, rel=2e-10, ab=1e-13):
    assert isclose(a, b, rel_tol=rel, abs_tol=ab), (a,b)
def phi(z):
    return exp(-z*z/2)/sqrt(2*pi)
def cdf(z):
    return erfc(-z/sqrt(2))/2
def normal_grid(step=.1, end=10):
    k=round(end/step)
    return [(i*step,phi(i*step)*step) for i in range(-k,k+1)]
def gaussian(w,t):
    if w==0: return max(0.,1-t)
    z=log(t)/w
    return cdf(w/2-z)-t*cdf(-w/2-z)
def hinge(l,t):
    return max(0.,1-t/l)
def lr(mean,y):
    return exp(mean*y-mean*mean/2)
def lf(d,u,n,z):
    if d=="-": return u*z+u*u/2-log(n)
    if d=="R": return 2*u*z+2*u*u-log(n)
    a=u*z+1.5*u*u
    if n==1: return u*z+u*u/2
    b=log(n-1)
    return 2*u*z+2*u*u-max(a,b)-log1p(exp(-abs(a-b)))
def tilted_logJ(d,u,n,alpha):
    # Exact log J_d = log E[F_d^(alpha-1)] for all alpha > 1, u > 0, n >= 2.
    # For d="+", g(z) = -z^2/2 - p*log(1 - 1/n + exp(a(z))) is strictly concave
    # with g''(z) <= -1 and unique saddle z* in (-p*u, 0). Centering the log-space
    # quadrature grid around z* prevents clipping and underflow for all alpha > 1,
    # including orders well above the critical threshold alpha = log(n)/(2*u^2).
    p=alpha-1
    if d!="+": return p*((u if d=="-" else 2*u)**2*alpha/2-log(n))
    if n==1: return alpha*p*u*u/2
    ell=log(n)
    b=log1p(-1/n)
    shift=2*u*u*alpha-u*u/2-ell
    def g(z):
        a=u*z+shift
        return -0.5*z*z-p*(max(a,b)+log1p(exp(-abs(a-b))))
    def gp(z):
        x=u*z+shift-b
        s=1/(1+exp(-x)) if x>=0 else exp(x)/(1+exp(x))
        return -z-p*u*s
    lo,hi=-p*u,0.0
    for _ in range(70):
        mid=0.5*(lo+hi)
        if gp(mid)>0: lo=mid
        else: hi=mid
    z0=0.5*(lo+hi)
    g0=g(z0)
    x0=u*z0+shift-b
    s0=1/(1+exp(-x0)) if x0>=0 else exp(x0)/(1+exp(x0))
    curv=1.0+p*u*u*s0*(1.0-s0)
    def find_bound(sign):
        r=max(0.5/sqrt(curv),1e-4)
        while r<24.0 and g(z0+sign*r)-g0>-100.0:
            r=min(24.0,2.0*r)
        return z0+sign*r
    zl,zh=find_bound(-1.0),find_bound(1.0)
    step=min(0.04,0.2/sqrt(curv))
    nsteps=max(400,int((zh-zl)/step)+1)
    step=(zh-zl)/nsteps
    log_pref=log(step)-0.5*log(2*pi)
    vals=[log_pref+g(zl+i*step) for i in range(nsteps+1)]
    m=max(vals)
    return p*(2*u*u*alpha-ell)+m+log(fsum(exp(v-m) for v in vals))
def check_scalars():
    for u in (.08,.65,2.4,6.):
        for d in ("+","R","-"):
            w=2*u if d=="R" else u
            for z in (-3.,0.,1.5):
                close(lf(d,u,1,z),w*z+w*w/2)
            for t in (1.,1.4,10.):
                approx=fsum(p*hinge(exp(lf(d,u,1,z)),t) for z,p in normal_grid(.004))
                close(approx,gaussian(w,t),ab=4e-6)
    for n in (2,7,1300):
        for u in (.12,.8,1.3):
            for alpha in (1.3,2.,4.,6.5):
                vals=[]
                for d in ("-","+","R"):
                    val=tilted_logJ(d,u,n,alpha)
                    direct=log(fsum(w*exp((alpha-1)*lf(d,u,n,z))
                                     for z,w in normal_grid(.04,26)))
                    close(val,direct,ab=2e-11)
                    vals.append(val)
                assert vals[0]<=vals[1]+1e-12 and vals[1]<=vals[2]+1e-12
    # At the critical order the replacement large-slot term equals 1.
    for power in (10,30,80,150):
        n=2**power
        alpha=log(n)/2
        close(tilted_logJ("R",1,n,alpha),0)
        val=tilted_logJ("+",1,n,alpha)
        assert val<0
        print("critical log n=%.2f log J+=%.6f log JR=0"%(log(n),val))
    print("ok scalar Gaussian, lognormal tilt, critical denominator")
def exact_R_excess(n,u,k):
    # exponential generating function of sum of n iid lognormals / n
    # binary polynomial exponentiation, normalized by number of slots
    def merge(a,b):
        s,A=a
        t,B=b
        return s+t,[fsum(comb(i,j)*(s/(s+t))**j*(t/(s+t))**(i-j)*
                     A[j]*B[i-j] for j in range(i+1)) for i in range(k+1)]
    block=(1,[exp(2*u*u*i*(i-1)) for i in range(k+1)])
    ans=None
    while n:
        if n&1: ans=block if ans is None else merge(ans,block)
        n//=2
        if n: block=merge(block,block)
    return ans[1][k]-1
def poisson_excess(n,u,k):
    return fsum(comb(k,i)*(1/n)**i*(1-1/n)**(k-i)*
                expm1(i*(i-1)*u*u/2) for i in range(2,k+1))
def check_moments():
    for n in (1,2,3,5):
        for k in (2,3,4,5):
            u=.65
            brute=fsum(expm1(2*u*u*sum(j*(j-1) for j in Counter(a).values()))
                       for a in product(range(n),repeat=k))/n**k
            close(brute,exact_R_excess(n,u,k))
            direct=fsum(w*((1+(lr(u,z)-1)/n)**k-1) for z,w in normal_grid(.05,16))
            close(direct,poisson_excess(n,u,k))
    for n in (64,1024,65536,2**24):
        u=.625
        for model in ("R","P"):
            w=2*u if model=="R" else u
            crit=2*log(n)/w**2
            # Keep raw degree exponents below floating-point overflow.
            for k in set([4,round(crit),round(1.2*crit)]):
                if k*(k-1)*w*w/2>650: continue
                actual=(exact_R_excess if model=="R" else poisson_excess)(n,u,k)
                c=comb(k,2)*expm1(w*w)/n
                j=exp((k-1)*(k*w*w/2-log(n)))
                approx=(c+j)/(1 if model=="R" else n)
                assert actual>0 and approx>0
                if n>=65536:
                    assert abs(actual/approx-1)<.06,(model,n,k,actual/approx)
                if k==round(crit):
                    print("%s n=%d k=%d exact/predicted excess %.7f"%(model,n,k,actual/approx))
    # Revealed position, Poisson, and random allocation are different.
    assert exact_R_excess(3,.8,4)<expm1(2*.8**2*4*3)
    assert abs(log1p(exact_R_excess(5,.6,4))-5*log1p(poisson_excess(5,1.2,4)))>.01
    print("ok exact replacement moments by occupancy enumeration and Poisson moments")

def check_assignment():
    # Adaptive, heterogeneous scalar queries. Densities relative to N(0,1).
    # All checks are pointwise before integrating. Deliberately include extreme y.
    counts=Counter()
    for n in (2,3,4,5):
        m=n-1
        for trial in range(75):
            y=[rng.uniform(-5,5) for i in range(n)]
            target=[.87-.12*tanh(sum(y[:j])) for j in range(n)]
            alt=[0. if trial%2 else -.55+.15*tanh(sum(y[:j])) for j in range(n)]
            a=[lr(x,t) for x,t in zip(target,y)]
            b=[lr(x,t) for x,t in zip(alt,y)]
            p={i:[lr((-.95+1.65*(i-1)/m)*(.85+.15*tanh(sum(y[:j]))),y[j])
                  for j in range(n)] for i in range(1,n)}
            delta,gamma,h=.48,.12,2.
            rows={}
            allocated=Counter()
            for perm in permutations(range(n)):
                r=perm.index(0)
                off=[i for i in range(n) if i!=r]
                den={j:p[perm[j]][j] for j in off}
                base=prod(den.values())
                A=fsum(a[j]/den[j] for j in off)/m
                B=fsum(b[j]/den[j] for j in off)/m
                huge=sum(a[j]/den[j]>h for j in off)
                # time-ordered remainder under Q
                H=m*(B-1)
                D=(a[0]/b[0]-1)*H if r==0 else 0
                for j in range(r+1,n):
                    g=p[perm[j]][r]/b[r]
                    D+=(a[j]-b[j])/den[j]/j*(g*(H-(b[j]/den[j]-1))+1-g)
                rows[perm]=(r,a[r]*base,b[r]*base,A,B,huge,D/m)
            P,Q,PB,QA,SD=(fsum(f(row) for row in rows.values()) for f in (
                lambda x:x[1],lambda x:x[2],lambda x:x[1]*x[4],
                lambda x:x[2]*x[3],lambda x:x[2]*(x[3]-x[4]-x[6])))
            close(PB,QA)
            assert abs(P-Q-SD)<1e-9*(P+Q)
            costs=[]
            for perm,(r,num,den,A,B,k,D) in rows.items():
                if B<1-delta:
                    counts["bad"]+=1
                    allocated[perm]+=gamma
                    costs.append((num,gamma*den))
                    continue
                for j in range(n):
                    if j==r: continue
                    i=perm[j]
                    sw=list(perm)
                    sw[r],sw[j]=sw[j],sw[r]
                    sw=tuple(sw)
                    X=a[r]/p[i][r]
                    beta=b[j]/p[i][j]/(m*B)
                    if X<=h:
                        counts["small"]+=1
                        allocated[sw]+=gamma/m
                        part=gamma/m*rows[sw][2]
                        assert num*beta/part<=h/(gamma*(1-delta))*(1+1e-11)
                    else:
                        kp=rows[sw][5]
                        counts["multi" if k else "unique"]+=1
                        if kp==k: counts["lost_mark"]+=1
                        assert 1<=kp<=k+1
                        e=gamma if k else 1-2*gamma
                        allocated[perm]+=e*beta
                        allocated[sw]+=(1-2*gamma)/kp
                        part=e*beta*den+(1-2*gamma)/kp*rows[sw][2]
                        c=(1-delta)*min(e,(1-2*gamma)/(k+1))
                        assert part/(num*beta)>=c*(b[r]+m*p[i][r])/a[r]*(1-1e-11)
                    costs.append((num*beta,part))
            assert max(allocated.values())<=1+1e-12
            close(fsum(x for x,q in costs),P)
            for t in (1,4,40):
                assert max(P-t*Q,0)<=fsum(max(x-t*q,0) for x,q in costs)+1e-10*P
            assert P**2/Q<=fsum(x*x/q for x,q in costs)*(1+1e-10)
    assert all(counts[s] for s in ("bad","small","unique","multi","lost_mark"))
    print("ok adaptive marked-swap, covariance remainder, disjoint budget",dict(counts))

def pair_grid(u,step):
    # All-ordinary law, target +u vs 0, ordinary -u. Scalar likelihood factors.
    grid=[(w,lr(2*u,z),lr(u,z)) for z,w in normal_grid(step,9)]
    return [(p*q*(y+Y)/2,(x+X)/(y+Y)) for p,x,y in grid for q,X,Y in grid]
def pair_hockey(table,t,E):
    if E==1: return fsum(q*max(l-t,0.) for q,l in table)
    assert E==2
    from bisect import bisect_right
    rows=sorted((l,q) for q,l in table)
    ls=[l for l,q in rows]
    P,Q=[0.]*(len(ls)+1),[0.]*(len(ls)+1)
    for i in reversed(range(len(ls))):
        l,q=rows[i]
        Q[i]=Q[i+1]+q
        P[i]=P[i+1]+q*l
    def tail(l):
        j=bisect_right(ls,t/l)
        return l*P[j]-t*Q[j]
    return fsum(q*tail(l) for q,l in table)
def one_pass_integral(u,t):
    # X=e^-u^2 Y^2, Y=exp(uZ-u^2/2). Condition on first normal.
    # Integrate the positive quadratic on the remaining half-lines analytically.
    a=exp(-u*u)
    def inner(z):
        y=lr(u,z)
        c=a*y*y-t*y
        disc=t*t-4*a*c
        def primitive(root):
            if root<=0: return 0.
            s=(log(root)+u*u/2)/u
            return cdf(s-2*u)-t*cdf(s-u)+c*cdf(s)
        val=1-t+c
        if disc>0:
            val-=primitive((t+sqrt(disc))/(2*a))-primitive((t-sqrt(disc))/(2*a))
        return val/2
    return fsum(p*inner(z) for z,p in normal_grid(.002,11))
def check_hockey_training():
    u=.8
    t=exp(.55)
    tables=[pair_grid(u,h) for h in (.14,.075)]
    vals=[]
    for table in tables:
        close(fsum(q for q,l in table),1)
        close(fsum(q*l for q,l in table),1,ab=1e-10)
        m2=fsum(q*l*l for q,l in table)
        vals.append((pair_hockey(table,t,1),pair_hockey(table,t,2),log(m2)))
    for x,y in zip(*vals): close(x,y,ab=.0005)
    h1,h2,rdp=vals[-1]
    close(h1,one_pass_integral(u,t),ab=.00015)
    assert h1<=gaussian(u,t) and h2<=gaussian(sqrt(2)*u,t)
    # A deliberately incorrect composition multiplies deltas at a fixed threshold.
    assert abs(h1*h1-h2)>.05
    # Draw two full fresh epochs from P. Noisy gradients reconstructible from iterates.
    N=50000
    hs=[]; inv=[]; moments=[]; final=[]
    for _ in range(N):
        w=0.; L=1.
        for epoch in range(2):
            gradients=[1.,-1.]
            rng.shuffle(gradients)
            row=[]
            for g in gradients:
                old=w
                w-=.2*(g+rng.gauss(0,1)/u)
                row.append((old-w)*u/.2+u)
            L*=fsum(lr(2*u,z) for z in row)/fsum(lr(u,z) for z in row)
        hs.append(hinge(L,t))
        inv.append(1/L)
        moments.append(L)
        final.append(w)
    def sample_check(samples,expected):
        avg=fsum(samples)/len(samples)
        se=sqrt(fsum((x-avg)**2 for x in samples))/len(samples)
        assert abs(avg-expected)<6*se+.0001,(avg,expected,se)
        return avg
    est=sample_check(hs,h2)
    sample_check(inv,1.)
    sample_check(moments,exp(2*rdp))
    sample_check(final,0.)
    # For linear losses the final sum alone has mean separation E, SD sqrt(2E)/u.
    assert gaussian(u,t)<h2
    print("ok n=2 linear RR one/two epoch hockey %.7f %.7f, MC %.7f, D2(2)=%.7f"%(h1,h2,est,2*rdp))

def check_adaptive_training():
    # log cosh(w-x) gradient is bounded and 1-Lipschitz. None is the zero loss.
    n,E,u=3,3,.9
    datasets=((-1.2,.25,1.8),(None,.25,1.8))
    def grad(w,x):
        return tanh(w-x) if x is not None else 0.
    perms=list(permutations(range(n)))
    def likelihood(rows,data):
        return fsum(prod(lr(u*grad(w,data[i]),z) for (w,z),i in zip(rows,p))
                    for p in perms)/factorial(n)
    t=1.25
    N=10000
    stats=[]
    for true in range(2):
        sample=[]
        for _ in range(N):
            w=.4
            L=1.
            for e in range(E):
                rows=[]
                for i in rng.choice(perms):
                    z=u*grad(w,datasets[true][i])+rng.gauss(0,1)
                    rows.append((w,z))
                    w-=.18*z/u
                L*=likelihood(rows,datasets[0])/likelihood(rows,datasets[1])
            sample.append(L)
        stats.append(sample)
    p,q=stats
    a=fsum(hinge(l,t) for l in p)/N
    b=(sum(l>t for l in p)-t*sum(l>t for l in q))/N
    close(a,b,ab=.034)
    assert 0<a<gaussian(u*sqrt(E),t)+.01
    close(fsum(q)/N,1,ab=.055)
    close(fsum(1/l for l in p)/N,1,ab=.055)
    print("ok adaptive convex RR (n=3,E=3), two hockey estimates %.5f %.5f"%(a,b))

def check_large_hinges():
    # Closed-form integration of the final extreme normal, checked independently
    # by direct quadrature. Conditional likelihood threshold for F+ uses a quadratic.
    def g(n,u,t,cut):
        a=max(cut,t)
        # r=exp(uZ+1.5u^2), F=e^-u^2 r^2/(m+r)
        r=(a+sqrt(a*a+4*exp(-u*u)*a*(n-1)))*exp(u*u)/2
        z=(log(r)-1.5*u*u)/u
        return cdf(-z)-t*((n-1)*cdf(-z-2*u)+cdf(-z-u))
    for n,u,t in [(2,.8,1.3),(1100,1.5,50),(20,.3,1.1)]:
        val=fsum(p*hinge(exp(lf("+",u,n,z)),t) for z,p in normal_grid(.001,15))
        close(g(n,u,t,0),val,rel=.00003,ab=1e-48)
    # Compare one and two exceptional pass terms for epsilon=2 log n.
    u=3.
    for ell in (24.,36.,48.):
        n=round(exp(ell)); cut=exp(1.5*ell**.75); t=n*n
        one=g(n,u,t,cut)
        def two(step):
            return fsum(p*g(n,u,t/exp(lf("+",u,n,z)),cut)
                        for z,p in normal_grid(step,30) if lf("+",u,n,z)>log(cut))
        a,b=two(.01),two(.005)
        close(a,b,rel=.003,ab=0)
        assert b>2*one>0
        print("r=2 ell=%g -log I1/ell^2 %.6g, -log I2/ell^2 %.6g"%(ell,-log(one)/ell**2,-log(b)/ell**2))
    print("ok large-hinge integrals and multiple exceptional epochs")
def check_control():
    # Two records, one per batch, sign outputs, 3-point grid for each query.
    # Target is label 0. First solve by an explicitly enumerated adaptive tree.
    u=.9
    t=1.22
    actions=list(product((-u,0.,u),repeat=2))
    def prob(g,i,data,sign):
        return cdf(sign*(0. if data==1 and i==0 else g[i]))
    def brute(pay):
        def val(first,minus,plus):
            acc=0.
            for x,y in product((-1,1),repeat=2):
                second=minus if x==-1 else plus
                p,q=[.5*fsum(prob(first,i,d,x)*prob(second,1-i,d,y)
                               for i in (0,1)) for d in (0,1)]
                acc+=pay(p,q)
            return acc
        return max(val(*gs) for gs in product(actions,repeat=3))
    def solve(E,pay):
        def rec(left,mp,mq):
            if left==0: return pay(sum(mp),sum(mq))
            def cell(g,x):
                def advance(m,d):
                    if left%2==0:
                        # Two components indexed by the remaining label.
                        return tuple(.5*m[0]*prob(g,1-i,d,x) for i in (0,1))
                    return (sum(m[i]*prob(g,i,d,x) for i in (0,1)),)
                return rec(left-1,advance(mp,0),advance(mq,1))
            return max(cell(g,-1)+cell(g,1) for g in actions)
        return rec(2*E,(1.,),(1.,))
    hockey=lambda p,q:max(p-t*q,0.)
    renyi=lambda p,q:p*p/q
    for pay in (hockey,renyi):
        close(solve(1,pay),brute(pay))
    close(solve(2,renyi),solve(1,renyi)**2)
    x,y=solve(1,hockey),solve(2,hockey)
    assert 0<x<y<=gaussian(sqrt(2)*u,t)
    print("ok restricted finite control vs all 729 one-pass trees, hockey",x,y)

def negative_controls():
    # Reusing a permutation multiplies the signal per slot by sqrt(E).
    n,u,E=5,.55,4
    fresh=E*log1p(exact_R_excess(n,u,2))
    reused=log1p(exact_R_excess(n,u*sqrt(E),2))
    assert reused>fresh+.2
    # Revealing the position instead of hiding it increases RDP.
    assert fresh<2*(2*u)**2*E/2
    # Forward reference reversed is not uniformly worst in reverse.
    # Alternative has ordinary = real, with ghost in numerator.
    for step in (.10,.055):
        grid=normal_grid(step,10)
        reverse=fsum(q*max(1-100*l,0.) for q,l in pair_grid(1.,step))
        alt=fsum(p*q*max((lr(1.,z)+lr(1.,w))/2-100,0.)
                 for z,p in grid for w,q in grid)
        assert alt>15*reverse>0
    print("reverse reference %.5g versus alternative %.5g"%(reverse,alt))
    print("ok negative controls, fresh versus reused D2 %.5f %.5f"%(fresh,reused))

def check_hardened():
    # Additional referee-requested checks using an isolated RNG so earlier outputs stay unchanged.
    hrng=Random(261216)
    # 1. Saddle-centered tilted_logJ above alpha = ell/(2u^2) across all three phases of j_+(c).
    u=1.0
    ell=100.0
    n=round(exp(ell))
    def j_plus(c):
        if c<=1/(2*u*u): return 2*u*u*c*c-c
        if c<=1/(u*u): return c-1/(2*u*u)
        return 0.5*u*u*c*c
    for c in (0.25,0.5,0.75,1.0,1.5,2.0):
        alpha=c*ell
        val=tilted_logJ("+",u,n,alpha)
        # Independent direct log-space quadrature of E[F_+^(alpha-1)] centered at its own mode.
        def h(z): return -0.5*z*z+(alpha-1)*lf("+",u,n,z)
        lo,hi=0.0,2*u*alpha+5.0
        for _ in range(70):
            m1,m2=lo+(hi-lo)/3,hi-(hi-lo)/3
            if h(m1)<h(m2): lo=m1
            else: hi=m2
        zc=0.5*(lo+hi)
        step=0.02
        k=round(20.0/step)
        log_pref=log(step)-0.5*log(2*pi)
        dvals=[log_pref+h(zc+i*step) for i in range(-k,k+1)]
        dm=max(dvals)
        direct=dm+log(fsum(exp(v-dm) for v in dvals))
        close(val,direct,rel=1e-9,ab=1e-9)
        assert abs(val/(ell*ell)-j_plus(c))<0.04,(c,val/(ell*ell),j_plus(c))
    # Also verify asymptotic tightness at larger ell=400 across phases 2 and 3.
    ell_big=400.0
    n_big=round(exp(ell_big))
    for c in (0.75,1.5):
        val=tilted_logJ("+",1.0,n_big,c*ell_big)
        assert abs(val/(ell_big*ell_big)-j_plus(c))<0.01,(c,val/(ell_big*ell_big),j_plus(c))

    # 2. 3D variance ceiling (§2) covering all three replacement regimes (w<0, 0<=w<=2z, w>2z).
    def rand_ball3(rad):
        v=[hrng.gauss(0,1) for _ in range(3)]
        nm=sqrt(sum(x*x for x in v))
        r=rad*(1.0 if hrng.random()<0.35 else hrng.random()**(1/3))
        return tuple(r*x/nm for x in v)
    regimes=Counter()
    for uu in (0.2,0.8,1.5):
        vp=exp(4*uu*uu)+exp(uu*uu)-2*exp(2*uu*uu)
        vr=exp(4*uu*uu)-1.0
        U=4*uu*uu
        for _ in range(1500):
            a=rand_ball3(uu); x=rand_ball3(uu)
            # Zero-out (b'=0)
            A=sum((ai-xi)**2 for ai,xi in zip(a,x))
            B=sum(xi*xi for xi in x)
            C=sum((ai-xi)*(-xi) for ai,xi in zip(a,x))
            assert exp(A)+exp(B)-2*exp(C)<=vp+1e-10
            # Replacement
            bp=rand_ball3(uu)
            B=sum((bi-xi)**2 for bi,xi in zip(bp,x))
            C=sum((ai-xi)*(bi-xi) for ai,bi,xi in zip(a,bp,x))
            s=max(0.0,U-A); tp=max(0.0,U-B); w=U-s-tp; z=sqrt(s*tp)
            lhs=expm1(s)*expm1(tp)
            rhs=1.0+exp(-w)-2.0*exp(C-w)
            if w>=2*z:
                regimes["w>=2z"]+=1
                assert rhs<=(1.0-exp(-z))**2+1e-11 and (1.0-exp(-z))**2<=s*tp+1e-11
            elif w>=0:
                regimes["0<=w<2z"]+=1
                assert rhs<=(1.0-exp(-w/2))**2+1e-11 and (1.0-exp(-w/2))**2<=s*tp+1e-11
            else:
                regimes["w<0"]+=1
                assert rhs<=(exp(-w/2)-1.0)**2+1e-11 and (exp(-w/2)-1.0)**2<=lhs+1e-11
            assert exp(A)+exp(B)-2*exp(C)<=vr+1e-10
    assert all(regimes[k]>50 for k in ("w>=2z","0<=w<2z","w<0")),regimes

    # 3. 2D target-slot log-covariance optimization (§3) on hinge and power tests.
    u2=0.7; n2=4; m2=n2-1; t2_h=1.8
    g2=normal_grid(0.08,7.2)
    gfine=normal_grid(0.02,10.0)
    def psi_h(l): return hinge(l,t2_h)
    def psi_p(l): return ((l-1.2)**3.0)/l if l>1.2 else 0.0
    def rand_ball2(rad):
        v=[hrng.gauss(0,1),hrng.gauss(0,1)]
        nm=sqrt(v[0]*v[0]+v[1]*v[1])
        r=rad*(1.0 if hrng.random()<0.5 else sqrt(hrng.random()))
        return (r*v[0]/nm,r*v[1]/nm)
    for d in ("+","-","R"):
        opt_h=fsum(w*psi_h(exp(lf(d,u2,n2,z))) for z,w in gfine)
        opt_p=fsum(w*psi_p(exp(lf(d,u2,n2,z))) for z,w in gfine)
        triples=[]
        for _ in range(8):
            a=(0.0,0.0) if d=="-" else rand_ball2(u2)
            bp=(0.0,0.0) if d=="+" else rand_ball2(u2)
            x=rand_ball2(u2)
            triples.append((a,bp,x))
        # Add explicit near-antipodal and orthogonal boundary cases.
        if d=="+": triples+=[((u2,0.),(0.,0.),(-u2,0.)),((u2,0.),(0.,0.),(0.,u2))]
        elif d=="-": triples+=[((0.,0.),(-u2,0.),(-u2,0.)),((0.,0.),(u2,0.),(0.,u2))]
        else: triples+=[((u2,0.),(-u2,0.),(-u2,0.)),((u2,0.),(0.,u2),(-u2,0.))]
        for a,bp,x in triples:
            d1=(bp[0]-a[0],bp[1]-a[1]); d2=(x[0]-a[0],x[1]-a[1])
            n1sq=d1[0]*d1[0]+d1[1]*d1[1]; n2sq=d2[0]*d2[0]+d2[1]*d2[1]
            r1=sqrt(n1sq)
            if r1>1e-12:
                c1=(d1[0]*d2[0]+d1[1]*d2[1])/r1
                c2=sqrt(max(0.0,n2sq-c1*c1))
            else:
                c1,c2=0.0,sqrt(n2sq)
            if c2<1e-12:
                # Collinear (1D) case: integrate on the same fine grid as opt_h, opt_p.
                eh=fsum(w*psi_h(1.0/(exp(r1*z-0.5*n1sq)+m2*exp(c1*z-0.5*n2sq))) for z,w in gfine)
                ep=fsum(w*psi_p(1.0/(exp(r1*z-0.5*n1sq)+m2*exp(c1*z-0.5*n2sq))) for z,w in gfine)
            else:
                # Exact inner Gaussian integral over Z_2 for hinge; 2D C^2 quadrature for power.
                eh=0.0
                for z1,w1 in gfine:
                    b_a=exp(r1*z1-0.5*n1sq)
                    rem=1.0-t2_h*b_a
                    if rem>0.0:
                        z2star=(log(rem/(t2_h*m2))-c1*z1+0.5*n2sq)/c2
                        eh+=w1*(rem*cdf(z2star)-t2_h*m2*exp(c1*z1-0.5*c1*c1)*cdf(z2star-c2))
                ep=0.0
                for z1,w1 in g2:
                    b_a=exp(r1*z1-0.5*n1sq)
                    for z2,w2 in g2:
                        l=1.0/(b_a+m2*exp(c1*z1+c2*z2-0.5*n2sq))
                        if l>1.2: ep+=w1*w2*((l-1.2)**3.0)/l
            assert eh<=opt_h+1e-7 and ep<=opt_p+1e-7,(d,eh,opt_h,ep,opt_p)

    # 4. Integrated Eq. (10) (§3) via exact n! permutation marginalization at n=3.
    n3=3; m3=2; u3=0.6
    g3=normal_grid(0.45,5.4)
    perms3=list(permutations(range(n3)))
    h3,gam3,del3=3.0,0.15,0.45
    v3=2*u3; M3=exp(v3*v3)
    pB3=exp(-m3*del3*del3/(2*M3))
    ph3=exp(-(max(0.0,log(h3)-0.5*v3*v3)**2)/(2*v3*v3))
    c3=[(1-2*gam3)*(1-del3)]+[(1-del3)*min(gam3,(1-2*gam3)/(k+1)) for k in range(1,m3+1)]
    q3=[comb(m3,k)*(ph3**k) for k in range(m3+1)]
    s0_3=h3/(gam3*(1-del3))
    for d in ("+","R"):
        w3=u3 if d=="+" else 2*u3
        massP=massQ=inv_chk=0.0
        emp_h2=emp_h5=emp_pow=0.0
        for y0,w0 in g3:
            a0=lr(u3*0.9,y0)
            b0=1.0 if d=="+" else lr(-u3*0.85,y0)
            p1_0=lr(-u3*0.95,y0); p2_0=lr(u3*0.4,y0)
            t1=tanh(y0)
            for y1,w1 in g3:
                a1=lr(u3*(0.9-0.1*t1),y1)
                b1=1.0 if d=="+" else lr(-u3*(0.85+0.15*t1),y1)
                p1_1=lr(-u3*(0.95-0.05*t1),y1); p2_1=lr(u3*(0.4+0.3*t1),y1)
                t2=tanh(y0+y1)
                for y2,w2 in g3:
                    a2=lr(u3*(0.9-0.1*t2),y2)
                    b2=1.0 if d=="+" else lr(-u3*(0.85+0.15*t2),y2)
                    p1_2=lr(-u3*(0.95-0.05*t2),y2); p2_2=lr(u3*(0.4+0.3*t2),y2)
                    aa=(a0,a1,a2); bb=(b0,b1,b2)
                    pp=(None,(p1_0,p1_1,p1_2),(p2_0,p2_1,p2_2))
                    Pval=Qval=0.0
                    for pm in perms3:
                        pv=qv=1.0
                        for j in range(n3):
                            lab=pm[j]
                            if lab==0: pv*=aa[j]; qv*=bb[j]
                            else: pv*=pp[lab][j]; qv*=pp[lab][j]
                        Pval+=pv; Qval+=qv
                    Pval/=6.0; Qval/=6.0
                    L=Pval/Qval
                    ww=w0*w1*w2
                    massP+=ww*Pval; massQ+=ww*Qval; inv_chk+=ww*Pval/L
                    emp_h2+=ww*Pval*hinge(L,2.0)
                    emp_h5+=ww*Pval*hinge(L,5.0)
                    if L>2.0: emp_pow+=ww*Pval*((L-2.0)**2.5)/L
        close(massP,1.0,ab=2e-4); close(massQ,1.0,ab=2e-4); close(inv_chk,1.0,ab=2e-4)
        def rhs10(psi):
            u_term=pB3*fsum(w*psi(exp(w3*z+0.5*w3*w3)/gam3) for z,w in gfine)
            f_sum=fsum(q3[k]*fsum(w*psi(exp(lf(d,u3,n3,z))/c3[k]) for z,w in gfine)
                       for k in range(m3+1))
            return u_term+psi(s0_3)+f_sum/(1-del3)
        assert emp_h2<=rhs10(lambda l: hinge(l,2.0))
        assert emp_h5<=rhs10(lambda l: hinge(l,5.0))
        assert emp_pow<=rhs10(lambda l: ((l-2.0)**2.5)/l if l>2.0 else 0.0)

    # 5. n=3, b=1 Bellman DP (§6) vs exhaustive enumeration of all 3^7=2187 adaptive trees.
    u6=0.8; t6=1.15
    acts3=[(-u6,u6,0.0),(u6,-u6,0.5*u6),(0.0,0.6*u6,-u6)]
    def prob3(g,i,data,sign):
        return cdf(sign*(0.0 if data==1 and i==0 else g[i]))
    def brute3(pay):
        best=0.0
        for g0 in acts3:
            for gm in acts3:
                for gp in acts3:
                    for gmm,gmp,gpm,gpp in product(acts3,repeat=4):
                        acc=0.0
                        for x0,x1,x2 in product((-1,1),repeat=3):
                            g1=gm if x0==-1 else gp
                            g2=(gmm if x1==-1 else gmp) if x0==-1 else (gpm if x1==-1 else gpp)
                            p=q=0.0
                            for pm in perms3:
                                p+=prob3(g0,pm[0],0,x0)*prob3(g1,pm[1],0,x1)*prob3(g2,pm[2],0,x2)
                                q+=prob3(g0,pm[0],1,x0)*prob3(g1,pm[1],1,x1)*prob3(g2,pm[2],1,x2)
                            acc+=pay(p/6.0,q/6.0)
                        if acc>best: best=acc
        return best
    def bellman3(E,pay):
        # State: mass arrays indexed by remaining-subset bitmask U in 0..7.
        def rec(left,mp,mq):
            if left==0: return pay(sum(mp),sum(mq))
            rem=left%3
            if rem==0: rem=3
            def step_cell(g,sign):
                def adv(m,data):
                    nxt=[0.0]*8
                    for U in range(8):
                        mu=m[U]
                        if mu==0.0: continue
                        if U==0:
                            # Start of a new epoch: move empty-set mass back to full set 7.
                            U=7
                        for i in range(3):
                            if U&(1<<i):
                                nxt[U^(1<<i)]+=mu/rem*prob3(g,i,data,sign)
                    return tuple(nxt)
                return rec(left-1,adv(mp,0),adv(mq,1))
            return max(step_cell(g,-1)+step_cell(g,1) for g in acts3)
        init=[0.0]*8; init[7]=1.0
        return rec(3*E,tuple(init),tuple(init))
    hk=lambda p,q: max(p-t6*q,0.0)
    r2=lambda p,q: p*p/q if q>0 else 0.0
    for pay in (hk,r2):
        close(bellman3(1,pay),brute3(pay),rel=1e-11,ab=1e-12)
    close(bellman3(2,r2),bellman3(1,r2)**2,rel=1e-11,ab=1e-12)
    print("ok hardened checks (3-phase tilt, 3D var, 2D target-slot, integrated Eq.10, n=3 Bellman)")

if __name__=="__main__":
    check_scalars()
    check_moments()
    check_assignment()
    check_large_hinges()
    check_hockey_training()
    check_adaptive_training()
    check_control()
    negative_controls()
    check_hardened()
    print("PASS")

