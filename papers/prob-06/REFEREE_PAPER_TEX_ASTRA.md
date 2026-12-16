# Referee report on the accelerated proof

**Verdict.** The acceleration works. I would keep the arithmetic bound and revise the bit-model proof before submission. I read both files in full. Line numbers below refer to the reviewed version of [paper.tex](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-06/paper.tex).

## What survives

**Lemma 2 and the sample bound (202–231, 314–382, 605–647).** Write $a=\alpha_{\rm emp}$ and $S_0=n\sqrt{\rho/R}$. The identities $h=q^2$ and $q(\gamma-t)-\psi=\gamma q^2/2$ hold on all three pieces, including ties. They imply the sandwich. For a fixed transcript, one replacement changes $H$ by at most $1/n$ and the gradient by at most $2/n$.

Both projections use the same noisy gradient. The mirror penalty becomes $A_k\|x-v\|^2/(2\alpha_k\tau_k)$, with $1/(2\alpha_k\tau_k)>1/\gamma$. The gradient projection therefore pays for smoothness and Young's inequality with half the penalty each. The sign of the comparator term and the cancellation at line 373 are correct. Bound the noise inner product uniformly before choosing $u=p/\|p\|$.

The raw weighted noise has coordinate standard deviation $\Theta(\gamma K^{3/2}\sigma_g)$. Dividing by $A_{K-1}$ leaves $O(\sigma_g/\sqrt K)$. In fact $\sum w_k^2=2(2K+1)/(3K(K+1))$ and $\sigma_g^2=16K/(3S_0^2)$, giving variance at most $64/(9S_0^2)$. For E3, iterate the conditional MGF with predictable $z_k$ and $\|z_k\|\le1$. Ordinary bounded-increment Azuma does not apply. The comparator may depend on future noise because E2 bounds the whole vector.

The quadratic cost really grows as $O(\gamma K^2D/S_0^2)$ in expectation. The chosen $K$ fits. In E1, $128\cdot13120=1,679,360<1300^2$ and $128\cdot243D\le2(1300D)^2$. This even bounds the unweighted sum by $a/24$. E2–E5 check numerically and algebraically. The deterministic and three noise terms use at most $(1/3+3/6)\xi$. There is no extra sample factor at this $K$. The arithmetic exponents in lines 662–686 follow. Basis products still cost $\tilde O(d^{8.5}/(\alpha\varepsilon))$ up to the privacy logarithm.

**Lemma 3 (404–443).** Rejection gives $Z>3a/16$, $\tilde Z>5a/32$, and spectral error below $5/(96D)$. Clipping is inactive. Line 435 needs $\ge$ in place of $=$ before the numerator 2. The resulting lower bound is $2e^{-3/8}=1.37457855\ldots$. Scaling fixes the largest entry before rounding, so the induction uses only the previous condition number. Both $\sqrt7$ and $3.03$ times $1.0001$ are below $3.2$. The $2^{-42}/D$ bound follows. The notes' $4.012\times$ compares leading coefficients $9520.67/2373.05$ only. Ceilings and $M_0(R)$ change, so this ratio is not uniform in the inputs.

## What needs repair

1. **Exact bit sampling (245, 299–303, 600).** The prescribed lattice variance generally involves an irrational $\rho$. [CKS, NeurIPS version](https://proceedings.neurips.cc/paper_files/paper/2020/file/b53b3a3d6ab90ce0268229151c9bde11-Paper.pdf) proves exact sampling for rational variance in Theorem 13. Round each lattice variance upward by a factor at most $1.001$ using certified rational bounds. This preserves privacy and fits even E1 since $1.001\cdot1,679,360<1300^2$. State public input encoding costs and **expected** bit time. Cite CKS Lemma 8 for the MGF and Theorem 4 with independent-coordinate Rényi additivity for privacy. The [extended version](https://arxiv.org/pdf/2004.00010) uses Lemma 16 and Theorems 14 and 32.

2. **Grid sensitivity and public operations (269, 301, 534–540).** Pairwise evaluation can push a local dual average above one. Clip both scalars to $[0,1]$ before grid rounding. Specify how the matrix retains Frobenius norm at most one. One simple rule computes products exactly from clipped dyadics and rounds every entry toward zero. This costs at most $D\mathbf u$ in Frobenius norm and $\sqrt D\mathbf u$ for vectors. Allow sign and carry bits. Symmetrize the released matrix exactly before converting to floating point. Publishing $E$ itself would reveal the query. Bounding only $E$ also leaves arbitrarily large skew noise before symmetrization.

3. **Floating point and exact output (249–260, 477–509, 549–555).** A $p$-bit significand does not imply membership in $2^{-p}\mathbb Z$. Even $2^{-p-1}$ is representable. Snap the final candidate toward zero on that grid **before** testing it. Charge $\sqrt D\mathbf u$ to the last update and allow carry bits in the output. Likewise grid-round the computed inverse factor before the exact basis product and absorb $D\mathbf u$ in its error. Specify exponent limits, tiny-coordinate handling and a public fallback on overflow or eigensolver failure. Scaling the largest coordinate alone does not prevent underflow. Give a solver-specific justification for the claimed $D^{3/2}\mathbf u$ backward bounds or allow polynomial losses and increase $C_{\rm fp}$.

4. **Local inequalities (496–538).** The claimed implication $4\sqrt D\mathbf u\le2D\mathbf u$ fails for $D=2,3$. Drop the requirement on the rounded $x$ and use $\|x\|\le1+O(D\mathbf u)$ with adjusted constants. Keep $y,z$ feasible by certified inward rounding. The $52D^2$ derivative estimate follows given the stated dot-product bound. The three substitutions and the order of $\mathcal R_{\rm fp}$ check out. The displayed sufficient roundoff at 527 controls that term. For the crude matrix estimate at 534 also impose $\mathbf u\lesssim a/[D^2(\log n+\log K)]$. This leaves the precision order unchanged. The spectral sum is exactly $59/(960D)$. The Frobenius Lipschitz proof works, and $1.3564\cdot0.997(1-3\cdot2^{-42})>1.35233$.

5. **Theorem scope (577–585).** Runtime must include $n$. Arbitrary real rows require a real-arithmetic model or an explicit input representation. The bit proof uses integer rows. To obtain the absolute violation bound, choose accuracy proportional to the target count divided by $n$, with a trivial fallback for small $n$.

## Discrete concentration can keep 1300

Hubbard–Stratonovich gives the claimed upper tails for E1 and for the independent coordinates of the weighted sum in E2. Conditional MGFs give E3 and scalar tails give E4. The two-net estimate also works. Its failure bound is $2\cdot9^{2D}\exp[-(3\sqrt D+\sqrt{2\ell})^2/2]\le\beta_0$ for $\ell=\ln(1/\beta_0)\ge\ln20$. The 3000 constant suffices since $24/(3000\sqrt3)<5/1024$.

**A sharper proof uses one net.** For symmetric $E$, take a unit eigenvector for the largest absolute eigenvalue. A $1/4$-net point $v$ within $1/4$ has squared orthogonal component at most $1/16$. Thus $|v^TEv|\ge(7/8)\|E\|_{\rm op}$. Each fixed $v^TEv=v^TE_0v$ is $\sigma_M$-subgaussian since $\|vv^T\|_F=1$. Union bounding over at most $9^D$ points gives

$$
\|E\|_{\rm op}\le\tfrac87\sigma_M\sqrt{2(D\ln9+\ln2+\ell)}
\le2.58\sigma_M M_0.
$$

Here $(8/7)\sqrt{2\ln9+\ln2}<2.58$ for the coefficient of $\sqrt D$ when $D\ge2$. Even with upward variance rounding, $2.58\sqrt{1.001}\cdot4/(1300\sqrt3)<5/1024$. This proves E5 at the original threshold for both noise laws.
