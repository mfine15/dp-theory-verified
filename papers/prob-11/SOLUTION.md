# Open Problem #11: Optimal Streaming-Friendly Matrix Factorizations for Continual Workloads

**Verdict:** `PARTIALLY RESOLVED (Sharp Dichotomy; Low-State Workloads and Sharp Constants Open)`

---

## Executive Summary & Main Results

We establish a sharp negative-versus-positive dichotomy for streaming-constrained matrix factorizations in continual differential privacy (DP-MF):

1. **Universal Toeplitz / Lower-Triangular Question — Answered Negatively (for Linear and Continuous Streaming Noise Correlators):** Even for explicit $0/1$ lower-triangular **Toeplitz** workloads with $\gamma_2(A) = \Theta(\log T)$, every causal $s$-state linear (or continuous nonlinear, via Andersson–Yehudayoff) noise correlator $L$ — even with unconstrained non-causal $R$, multi-channel $L$, and bias — suffers a polynomial blowup $\Omega(\sqrt{T/s})$ in both $\ell_\infty$ and Frobenius error (Theorems 2 & 3).
2. **Universal Positive Resolution for Completely Monotone Toeplitz Workloads:** Every completely monotone (hence non-negative, non-increasing) Toeplitz workload satisfies the two-sided characterization $\gamma_2(A_T) \asymp \gamma_F(A_T) \asymp \sum_{k=0}^{T-1}\frac{a_k}{k+1}$ and admits an explicit Mode-II BLT noise correlator with $s(L_T) \le 2\lceil\log_2 T\rceil$ real poles achieving $O(1)\cdot\gamma_2(A_T)$ (Theorem 6A).
3. **What Remains Open (Explicit Scope Boundaries):**
   - **Streamable / low-state workloads ($s(A) = O(\mathrm{polylog}\,T)$):** Our negative counterexample $A^{(r)}$ has quasiseparable rank $\operatorname{qrank}(A^{(r)}) = r \gg \mathrm{polylog}\,T$, so computing $A^{(r)}x$ noiselessly in linear state already requires $r$ numbers of state. Our lower bound is non-trivial because Mode II charges *only* the noise correlator $L$ (allowing arbitrary external computation of $Ax$ and unconstrained non-causal $R$). However, the natural practical question of whether every *low-state* workload with $s(A) = O(\mathrm{polylog}\,T)$ admits an $O(1)$-optimal $O(\mathrm{polylog}\,T)$-state factorization remains **open**; our general HODLR construction (Theorem 7) loses a $\sqrt{q}\log T$ factor.
   - **Sharp asymptotic constants:** Theorem 6A proves $O(1)$-optimality (with an explicit analytic constant $C' \le 1600$, and empirical ratios $1.00\text{–}1.19\times$), **not** the sharp constant $\frac{1}{\pi}\ln T + O(1)$. In particular, Conjecture 9.1 of Dvijotham et al. (`arXiv:2404.16706`) and Question 5.10 of the DP-MF survey (`arXiv:2506.08201`) remain **open**.
   - **Non-linear / distributional samplers:** Our lower bounds govern linear state-space operators $z \mapsto Lz$ (and, via Andersson–Yehudayoff, continuous nonlinear online maps computing $z \mapsto Lz$); they do not rule out arbitrary nonlinear/cryptographic samplers of $\mathcal{N}(0, LL^\top)$ (e.g., PRG replay in $O(1)$ space and $\Omega(T^2)$ time).

### Before vs. After Comparison

| Dimension | Prior State of the Art | Contribution of This Work |
| :--- | :--- | :--- |
| **Streaming space formalization** | Classical minimal realization theory; $b$-buffer Streaming Linear Operators (SLOs; `arXiv:2405.15913`, Def. D.1); Andersson–Yehudayoff (`arXiv:2505.00181`, Lemmas 1 & 7) proving the Hankel-rank space lower bound (for all *continuous* online algorithms) and the Mode-I inequality $\operatorname{qrank}(A) \le s(L)+s(R)$. | Unifies MIMO minimal realization (Theorem 1) with **quantitative error lower bounds under a state budget $s$** (Theorem 2), cleanly separating **Mode I** ($s(L), s(R) \le s$) from **Mode II** (noise-correlator state $s(L) \le s$, unconstrained non-causal $R$). |
| **Universal Toeplitz / LT Question:** Does every lower-triangular (or Toeplitz) workload admit an $O(1)$-optimal $O(\mathrm{polylog}\,T)$-state noise correlator? | **Open** (Andersson–Yehudayoff bound exact computation of a fixed operator, not the minimum DP-MF error over all $s$-state factorizations). | **NO — Sharp Polynomial Separation (Theorems 2 & 3):** Explicit $0/1$ lower-triangular **Toeplitz** workload $A^{(r)}$ with $\gamma_2(A^{(r)}) = \Theta(\log(T/r))$ yet every Mode-II $s$-state causal factorization (unconstrained non-causal $R$, multi-channel $L$, bias allowed) suffers $\Omega(\min(1,\sigma_{\varepsilon,\delta})\sqrt{T/s})$ ($\ell_\infty$ and Frobenius). One fixed $0/1$ Toeplitz matrix defeats all $s = O(\mathrm{polylog}\,T)$ with $T^{1/2-o(1)}$ error; one universal $0/1$ matrix $A_{\text{univ}} \in \{0,1\}^{T\times T}$ with $\gamma_2 = 1$ forces $\Omega(\sqrt{T/(s\log T)})$ simultaneously for all $1 \le s \le 2^{K-1} = \Theta(T/\log T)$. *(Restricted case $s(A) = \mathrm{polylog}\,T$ remains open.)* |
| **Banded vs. Rational ($s$-state)** | Banded Toeplitz $\sqrt{T/b}$-type upper bounds and BMF vs. BLT comparisons (McKenna 2024; Kalinin–Lampert 2024; Dvijotham et al. `arXiv:2404.16706`; survey `arXiv:2506.08201`, §2). | **Unconditional Non-Toeplitz Lower Bound (Theorem 4A):** On prefix sums $P_T$, *any* (even non-Toeplitz) exact factorization with $b$-banded $L$ **or** $b$-banded $R$ incurs $\ge \sqrt{\lfloor T/b \rfloor}$ ($\ell_\infty$) and $\ge \frac{1}{\sqrt{2}}(1-\frac{b-1}{T})\sqrt{T/b}$ (Frobenius), whereas closed-form $s \le 2\lceil\log_2 T\rceil$ BLT achieves $O(\log T)$. Clarifies exact inclusion relations among banded, Mode-I, and Mode-II classes. |
| **Sliding Windows $W^{(w)}$** | Known $\gamma_2(W^{(w)}) = \Theta(\log w)$ (`arXiv:2307.08970`); exact computation requires $w-1$ stored inputs ($\operatorname{qrank}(W^{(w)})=w-1$). | **End-to-End vs. Noise-Correlator State Separation (Theorems 4B & 6C):** Mode I requires $s(L)+s(R) \ge w-1$ (and suffers $\Omega(\sqrt{w/(s+1)})$ bias for $s \le (w-1)/2$). In Mode II, generating $O(1)$-optimal correlated noise $Lz$ requires only **$s(L) \le 2\lceil\log_2 w\rceil$** noise state (independent of $T$), while end-to-end exact evaluation of $W^{(w)}x + Lz$ still requires $w - 1$ stored inputs for $W^{(w)}x$. |
| **Positive Bounds (Toeplitz)** | Henzinger–Upadhyay–Upadhyay (`arXiv:2307.08970`) proved $\gamma_2$ bounds for monotone Toeplitz workloads (with a constant general lower bound); for prefix sums, binary trees give $O(1)\cdot\gamma_2$ in $O(\log T)$ state and Dvijotham et al. (`arXiv:2404.16706`) get additive error in $O(\log^2 T)$ or $(1+o(1))$ in $\tilde{O}(\log T)$ non-Toeplitz state. | **Two-Sided Characterization & $O(\log T)$-State BLT for All Completely Monotone Workloads (Theorem 6A):** $\gamma_2(A_T) \asymp \gamma_F(A_T) \asymp \sum_{k=0}^{T-1}\frac{a_k}{k+1}$ and explicit **Mode-II** positive-pole Stieltjes BLT with $s(L_T) \le 2\lceil\log_2 T\rceil$ achieving $O(1)\cdot\gamma_2(A_T)$ (Mode I when $s(A_T)$ is small). Extends via spectral factorization to **$K$-frequency modulated** workloads with upper bound $O(\sum_j |c_j| H_j)$ in $O(K\log T)$ state (Theorem 6B; $O(1)$-optimal under no-cancellation $\sum |c_j| H_j = O(\gamma_2(A_T))$). *(Does not cover increasing DP-SGD momentum workloads or sharp constants.)* |
| **Positive Bounds (Non-Toeplitz)** | Few general bounds for arbitrary time-varying workloads with small quasiseparable rank. | **Mode-I HODLR Upper Bound (Theorem 7):** Incremental dyadic decomposition combining causal scheduling with $\gamma_2(B) \le \sqrt{\operatorname{rank}(B)}\|B\|_{1\to\infty}$ yields exact Mode-I factorization with $s(L), s(R) \le q\lceil\log_2 T\rceil$ and cost $\le (1+\sqrt{q}\lceil\log_2 T\rceil)\gamma_2(A)$ (not $O(1)$-optimal). |

---

## 1. Rigorous Formalization of Streaming Space

Let $A \in \mathbb{R}^{T \times T}$ be a lower-triangular continual-observation workload matrix. For any factorization $A = LR$ (or biased approximation $\widetilde{A} = LR$ with residual $\Delta = A - LR$) where $L \in \mathbb{R}^{T \times m}$ and $R \in \mathbb{R}^{m \times T}$, define the standard continual-release matrix-factorization error norms:
$$
\mathcal{E}_\infty(L, R) := \|L\|_{2 \to \infty} \|R\|_{1 \to 2}, \qquad
\mathcal{E}_F(L, R) := \frac{1}{\sqrt{T}} \|L\|_F \|R\|_{1 \to 2},
$$
where $\|L\|_{2\to\infty} = \max_{1 \le i \le T} \|L_{i,:}\|_2$ and $\|R\|_{1\to 2} = \max_{1 \le j \le T} \|R_{:,j}\|_2$. Their unconstrained minima are $\gamma_2(A) := \inf_{LR=A} \mathcal{E}_\infty(L, R)$ and $\gamma_F(A) := \inf_{LR=A} \mathcal{E}_F(L, R)$.

### Definition 1.1 (Causal MIMO Linear State-Space Operator)
Let $M \in \mathbb{R}^{m_{\text{out}} \times m_{\text{in}}}$ be a linear operator equipped with an input time partition $C_1^{\text{in}} \sqcup \dots \sqcup C_T^{\text{in}} = \{1, \dots, m_{\text{in}}\}$ and an output time partition $C_1^{\text{out}} \sqcup \dots \sqcup C_T^{\text{out}} = \{1, \dots, m_{\text{out}}\}$. The operator $M$ is **causal** if $M_{r, c} = 0$ whenever $r \in C_i^{\text{out}}$ and $c \in C_t^{\text{in}}$ with $t > i$ (inputs $u_t \in \mathbb{R}^{|C_t^{\text{in}}|}$ arriving at step $t$ cannot affect outputs $y_i \in \mathbb{R}^{|C_i^{\text{out}}|}$ at steps $i < t$). It has a **time-varying causal state-space realization of state dimension $\le s$** if there exist dimensions $0 = s_1, s_2, \dots, s_T, s_{T+1} = 0$ with $\max_t s_t \le s$ and matrices
$$
F_t \in \mathbb{R}^{s_{t+1} \times s_t}, \quad G_t \in \mathbb{R}^{s_{t+1} \times |C_t^{\text{in}}|}, \quad H_t \in \mathbb{R}^{|C_t^{\text{out}}| \times s_t}, \quad D_t \in \mathbb{R}^{|C_t^{\text{out}}| \times |C_t^{\text{in}}|}
$$
such that $y = M u$ is computed online by:
$$
h_1 = 0, \qquad y_t = H_t h_t + D_t u_t, \qquad h_{t+1} = F_t h_t + G_t u_t \qquad (t = 1, \dots, T).
$$
Let $s(M)$ denote the minimum such $s$. This MIMO definition covers both the multi-channel noise correlator $L \in \mathbb{R}^{T \times m}$ ($|C_t^{\text{out}}| = 1, |C_t^{\text{in}}| = |C_t|$) and the multi-output encoder $R \in \mathbb{R}^{m \times T}$ ($|C_t^{\text{in}}| = 1, |C_t^{\text{out}}| = |C_t|$), as well as standard SISO workloads $A \in \mathbb{R}^{T\times T}$ ($|C_t^{\text{in}}| = |C_t^{\text{out}}| = 1$). It strictly subsumes:
- **$b$-banded lower-triangular matrices:** $s(M) \le b - 1$ (shift-register delay line of length $b-1$);
- **$d$-buffer BLT / rational LTI filters** $M(z) = c_\infty + \sum_{j=1}^d \frac{w_j}{1-\lambda_j z}$ (and $d$-buffer Streaming Linear Operators of `arXiv:2405.15913`, Def. D.1): $s(M) \le d$;
- **Binary tree / Honaker mechanisms:** $s(M) \le \lceil \log_2 T \rceil$;
- **Arbitrary time-varying linear streaming machines** with $s$ floating-point state variables per step (and unbounded fresh noise channels $|C_t|$ per step).

### Theorem 1 (Minimal Realization Equivalence — Classical; cf. Andersson–Yehudayoff `arXiv:2505.00181`)
For every causal MIMO matrix $M \in \mathbb{R}^{m_{\text{out}} \times m_{\text{in}}}$ with time partitions $\{C_t^{\text{in}}\}, \{C_t^{\text{out}}\}$,
$$
s(M) \;=\; \operatorname{qrank}(M) \;:=\; \max_{1 \le k \le T-1} \operatorname{rank}\!\left(M_{\left[\bigcup_{i=k+1}^T C_i^{\text{out}}, \;\; \bigcup_{j=1}^k C_j^{\text{in}}\right]}\right).
$$

**Proof.**
*Lower bound ($s(M) \ge \operatorname{qrank}(M)$).* Fix any cut $k \in \{1, \dots, T-1\}$. Setting future inputs $u_{k+1} = \dots = u_T = 0$, induction on $\tau \ge k+1$ yields $y_\tau = H_\tau F_{\tau-1} \cdots F_{k+1} h_{k+1}$, where $h_{k+1} \in \mathbb{R}^{s_{k+1}}$ is a linear function of $(u_1, \dots, u_k)$. Thus the past-to-future submatrix $B_k := M_{[\bigcup_{i>k} C_i^{\text{out}}, \, \bigcup_{j \le k} C_j^{\text{in}}]}$ factors through $\mathbb{R}^{s_{k+1}}$, so $\operatorname{rank}(B_k) \le s_{k+1} \le s(M)$.

*Upper bound ($s(M) \le \operatorname{qrank}(M)$).* For each $k \in \{1, \dots, T-1\}$, let $r_k := \operatorname{rank}(B_k)$ and take a rank-revealing factorization $B_k = U_k V_k$ with $U_k$ of full column rank $r_k$ and $V_k$ of full row rank $r_k$ (setting $r_0 = r_T = 0$). Maintain the invariant $h_{k+1} = V_k u_{1:k} \in \mathbb{R}^{r_k}$. At step $t = k+1$:
1. Let $H_{k+1}$ be the top $|C_{k+1}^{\text{out}}|$ rows of $U_k$ (corresponding to $C_{k+1}^{\text{out}}$) and $D_{k+1} := M_{[C_{k+1}^{\text{out}}, C_{k+1}^{\text{in}}]}$. Then $y_{k+1} = H_{k+1} h_{k+1} + D_{k+1} u_{k+1}$.
2. Let $(U_k)_{\text{tail}}$ denote $U_k$ with its top $|C_{k+1}^{\text{out}}|$ rows removed. Because the columns of $B_{k+1}$ indexed by $\bigcup_{j=1}^k C_j^{\text{in}}$ coincide with the rows of $B_k$ indexed by $\bigcup_{i=k+2}^T C_i^{\text{out}}$, we have $U_{k+1} (V_{k+1})_{:, \, \text{past}} = (U_k)_{\text{tail}} V_k$. Since $U_{k+1}$ has full column rank $r_{k+1}$, it admits a left inverse $U_{k+1}^+$, yielding $(V_{k+1})_{:, \, \text{past}} = F_{k+1} V_k$ with $F_{k+1} := U_{k+1}^+ (U_k)_{\text{tail}}$. Setting $G_{k+1} := (V_{k+1})_{:, \, C_{k+1}^{\text{in}}}$ gives $h_{k+2} = V_{k+1} u_{1:k+1} = F_{k+1} h_{k+1} + G_{k+1} u_{k+1}$.

Hence $s(M) \le \max_k r_k = \operatorname{qrank}(M)$. $\blacksquare$

> **Remark 1.2 (Extension to Continuous Nonlinear Algorithms via Andersson–Yehudayoff).** While Theorem 1 is classical for linear realizations, Andersson and Yehudayoff (`arXiv:2505.00181`, Lemma 7) proved via the Borsuk–Ulam theorem that *any* online algorithm with **continuous** state transition and output maps computing a linear operator $u \mapsto Mu$ using $s$ real numbers of state must satisfy $s \ge \operatorname{qrank}(M)$ (noting that the proof extends directly from Toeplitz convolutions to arbitrary causal lower-triangular matrices). Combining their Lemma 7 with Theorem 2 below extends our negative lower bounds (Theorems 2 & 3) verbatim to all continuous (possibly nonlinear) streaming machines computing $z \mapsto Lz$.

### Operational Streaming Modes in DP-MF
A continual mechanism outputs $\hat{y} = Ax + Lz = L(Rx + z)$. There are two distinct operational streaming regimes:
- **Mode I (End-to-End Streaming):** Both $R$ (mapping $x_t \in \mathbb{R}$ to $(Rx)_{C_t} \in \mathbb{R}^{|C_t|}$) and $L$ (mapping $(Rx+z)_{C_t} \in \mathbb{R}^{|C_t|}$ to $\hat{y}_t \in \mathbb{R}$) are causal with $s(L), s(R) \le s$. As shown in Andersson–Yehudayoff (`arXiv:2505.00181`, Lemma 1), for any exact Mode-I factorization $A = LR$, block multiplication at cut $k$ gives $A_{[k+1:T, 1:k]} = L_{[k+1:T, P_k]} R_{[P_k, 1:k]} + L_{[k+1:T, F_k]} R_{[F_k, 1:k]}$, hence
  $$
  \operatorname{qrank}(A) \;\le\; s(L) + s(R).
  $$
- **Mode II (Streaming Noise Correlator):** Only $L$ is causal with $s(L) \le s$, while $R$ is **completely unconstrained** (need not be low-state or even causal — e.g., $Ax$ is computed directly by a separate data pipeline while correlated noise $\eta = Lz$ is generated in $s$ state, and $R$ enters only the privacy accounting). Importantly, Mode II measures **noise-correlator state only**; total end-to-end memory to output $Ax + Lz$ still includes whatever state is needed to compute $Ax$ online (at least $\operatorname{qrank}(A)$ for linear/continuous exact computation). Any lower bound in Mode II automatically applies to Mode I, BLT, and causal $b$-banded $L$.

Define the Mode-II streaming factorization costs:
$$
\gamma_2^{(s)}(A) := \inf_{\substack{LR = A \\ L \text{ causal},\; s(L) \le s}} \|L\|_{2\to\infty}\|R\|_{1\to 2}, \qquad
\gamma_F^{(s)}(A) := \inf_{\substack{LR = A \\ L \text{ causal},\; s(L) \le s}} \frac{1}{\sqrt{T}}\|L\|_F\|R\|_{1\to 2}.
$$

---

## 2. Main Negative Results: Polynomial Separation Even for $0/1$ Toeplitz Workloads

### Theorem 2 (General Block-Hankel Tail-Nuclear-Norm Lower Bound)
Let $A \in \mathbb{R}^{T \times T}$ be any matrix and let $s \ge 0$. Fix any collection of $B$ strictly ordered row blocks $I_1 < I_2 < \dots < I_B \subseteq \{1, \dots, T\}$ (i.e., $\max I_b < \min I_{b+1}$ for all $b < B$) and any nonempty column set $J \subseteq \{1, \dots, T\}$. Set $M_b := A_{I_b, J}$, $N_{\text{row}} := \sum_{b=1}^B |I_b|$, and $N_{\text{col}} := |J|$.

Then for **every** causal multi-channel matrix $L \in \mathbb{R}^{T \times m}$ with $s(L) \le s$, **every** matrix $R \in \mathbb{R}^{m \times T}$ (not required to be causal), and **every** privacy noise multiplier $\sigma_{\varepsilon,\delta} > 0$, writing $\Delta := A - LR$:
$$
\|L\|_{2\to\infty}\|R\|_{1\to 2} + \frac{1}{\sqrt{N_{\text{col}}}} \|\Delta_{\cup_b I_b, \, J}\|_F \;\ge\; \frac{1}{\sqrt{N_{\text{row}} N_{\text{col}}}} \sum_{b=1}^B \sum_{i = s + 1}^{\min(|I_b|, |J|)} \sigma_i(M_b),
$$
and for the Frobenius objective:
$$
\frac{1}{\sqrt{T}}\|L\|_F\|R\|_{1\to 2} + \sqrt{\frac{N_{\text{row}}}{T N_{\text{col}}}} \|\Delta_{\cup_b I_b, \, J}\|_F \;\ge\; \frac{1}{\sqrt{T N_{\text{col}}}} \sum_{b=1}^B \sum_{i = s + 1}^{\min(|I_b|, |J|)} \sigma_i(M_b).
$$
Incorporating a privacy noise multiplier $\sigma_{\varepsilon,\delta} > 0$ (so the mechanism outputs $L(Rx + z)$ with $z \sim \mathcal{N}(0, \sigma_{\varepsilon,\delta}^2 \|R\|_{1\to 2}^2 I)$, whose worst-case coordinate error scales as $\sigma_{\varepsilon,\delta}\mathcal{E}_\infty(L, R)$ plus bias $\|\Delta x\|_\infty$), both inequalities yield:
$$
\sigma_{\varepsilon,\delta}\|L\|_{2\to\infty}\|R\|_{1\to 2} + \frac{1}{\sqrt{N_{\text{col}}}} \|\Delta_{\cup_b I_b, \, J}\|_F \;\ge\; \min(1, \sigma_{\varepsilon,\delta}) \cdot \frac{1}{\sqrt{N_{\text{row}} N_{\text{col}}}} \sum_{b=1}^B \sum_{i = s + 1}^{\min(|I_b|, |J|)} \sigma_i(M_b),
$$
and identically with $\min(1, \sigma_{\varepsilon,\delta})$ multiplying the right-hand side of the Frobenius bound. In particular, for exact factorizations ($\Delta = 0$), the $\Delta$ term vanishes; for biased factorizations, $\frac{1}{\sqrt{N_{\text{col}}}}\|\Delta_{\cup I_b, J}\|_F \le \|\Delta\|_{1\to 2}$, and whenever $N_{\text{row}} \le N_{\text{col}}$, $\frac{1}{\sqrt{N_{\text{col}}}}\|\Delta_{\cup I_b, J}\|_F \le \|\Delta\|_{\infty\to\infty} \le 2 \max_{x \in \{0,1\}^T} \|\Delta x\|_\infty$.

**Proof.**
Let $C_1, \dots, C_T$ be the input channel time partition of $L$. For each block $b \in \{1, \dots, B\}$, let $t_b := \min I_b - 1$ and $t'_b := \max I_b$, and partition the columns of $L$ into:
$$
P_b := \bigcup_{t=1}^{t_b} C_t, \qquad W_b := \bigcup_{t=t_b+1}^{t'_b} C_t, \qquad F_b := \bigcup_{t=t'_b+1}^T C_t.
$$
By causality of $L$, $L_{I_b, F_b} = 0$ (independently of $J$). Therefore,
$$
M_b = (LR)_{I_b, J} + \Delta_{I_b, J} = \underbrace{L_{I_b, P_b} R_{P_b, J}}_{=: E_b} + L_{I_b, W_b} R_{W_b, J} + \Delta_{I_b, J}.
$$
Since every index in $I_b$ exceeds $t_b$, $L_{I_b, P_b}$ is a submatrix of $L_{[t_b+1:T, \, P_b]}$. By Theorem 1,
$$
\operatorname{rank}(E_b) \le \operatorname{rank}(L_{I_b, P_b}) \le \operatorname{rank}(L_{[t_b+1:T, \, P_b]}) \le s(L) \le s.
$$
By Weyl's / Mirsky's singular-value inequality, $\sigma_j(M_b - E_b) \ge \sigma_{j+s}(M_b)$ for all $j \ge 1$. Summing over $j$ and applying the triangle inequality for the nuclear norm $\|\cdot\|_*$:
$$
\sum_{i = s + 1}^{\min(|I_b|, |J|)} \sigma_i(M_b) \;\le\; \|M_b - E_b\|_* \;\le\; \|L_{I_b, W_b} R_{W_b, J}\|_* + \|\Delta_{I_b, J}\|_*.
$$
We bound the two right-hand terms:
1. By trace duality, $\|UV\|_* = \max_{\|Z\|_{\text{op}}\le 1} \operatorname{tr}(Z^\top UV) = \max_{\|Z\|_{\text{op}}\le 1} \langle U^\top Z, V\rangle_F \le \|U\|_F \|V\|_F$. Hence $\|L_{I_b, W_b} R_{W_b, J}\|_* \le \|L_{I_b, W_b}\|_F \|R_{W_b, J}\|_F$.
2. Since $\operatorname{rank}(\Delta_{I_b, J}) \le |I_b|$, Cauchy–Schwarz yields $\|\Delta_{I_b, J}\|_* \le \sqrt{|I_b|}\,\|\Delta_{I_b, J}\|_F$.

Because the intervals $[\min I_b, \max I_b]$ ($b = 1, \dots, B$) are strictly pairwise disjoint, BOTH the row subsets $I_1, \dots, I_B$ AND the channel subsets $W_1, \dots, W_B$ are pairwise disjoint. Summing over $b = 1, \dots, B$ and applying Cauchy–Schwarz to each sum:
$$
\begin{aligned}
\sum_{b=1}^B \sum_{i > s} \sigma_i(M_b)
&\le \left(\sum_{b=1}^B \|L_{I_b, W_b}\|_F^2\right)^{1/2} \left(\sum_{b=1}^B \|R_{W_b, J}\|_F^2\right)^{1/2}
   + \left(\sum_{b=1}^B |I_b|\right)^{1/2} \left(\sum_{b=1}^B \|\Delta_{I_b, J}\|_F^2\right)^{1/2} \\
&\le \|L_{\cup_b I_b, \, :}\|_F \, \|R_{:, J}\|_F + \sqrt{N_{\text{row}}} \, \|\Delta_{\cup_b I_b, \, J}\|_F.
\end{aligned}
$$
Using $\|L_{\cup_b I_b, :}\|_F \le \sqrt{N_{\text{row}}}\|L\|_{2\to\infty}$ (or $\le \|L\|_F$) and $\|R_{:, J}\|_F \le \sqrt{N_{\text{col}}}\|R\|_{1\to 2}$, dividing by $\sqrt{N_{\text{row}} N_{\text{col}}}$ (resp. $\sqrt{T N_{\text{col}}}$) yields the unweighted inequalities. For any $\sigma_{\varepsilon,\delta} > 0$, $\sigma_{\varepsilon,\delta} \mathcal{E} + \mathcal{B} \ge \min(1, \sigma_{\varepsilon,\delta})(\mathcal{E} + \mathcal{B})$ gives the $\sigma_{\varepsilon,\delta}$-weighted bounds. Finally, $\|\Delta_{\cup I_b, J}\|_F^2 = \sum_{j \in J} \|\Delta_{\cup I_b, j}\|_2^2 \le N_{\text{col}}\|\Delta\|_{1\to 2}^2$, and $\|\Delta_{\cup I_b, J}\|_F^2 = \sum_{i \in \cup I_b} \|\Delta_{i, J}\|_2^2 \le \sum_{i \in \cup I_b} \|\Delta_{i, J}\|_1^2 \le N_{\text{row}}\|\Delta\|_{\infty\to\infty}^2$; splitting each row of $\Delta$ into positive and negative entries gives $\max_{x \in \{0,1\}^T} \|\Delta x\|_\infty \ge \frac{1}{2}\|\Delta\|_{\infty\to\infty}$. $\blacksquare$

> **Remark 2.1 (Extension to Continuous Nonlinear Streaming Noise Generators).** By Remark 1.2 (Andersson–Yehudayoff `arXiv:2505.00181`, Lemma 7), if *any* online algorithm with continuous state transition and readout maps computes the linear noise vector $z \mapsto Lz$ using $s$ real numbers of state, then $\operatorname{qrank}(L) \le s$, so Theorem 2 and Theorem 3 apply directly to all such continuous nonlinear implementations of $z \mapsto Lz$.

---

### Theorem 3 (Explicit Polynomial Separations: $0/1$ Toeplitz and Universal $\gamma_2 = 1$ Workloads)

#### Part A ($0/1$ Lower-Triangular Toeplitz Workload — $r$-Interleaved Prefix Sums)
Let $T = 2 B r$ with positive integers $B, r$, and define the $0/1$ lower-triangular Toeplitz matrix $A^{(r)} \in \{0, 1\}^{T \times T}$ by
$$
A^{(r)}_{i, j} := \mathbf{1}\!\left[i \ge j \text{ and } i \equiv j \pmod{r}\right].
$$
1. **Unconstrained & causal Toeplitz $\gamma_2$:** $A^{(r)}$ is simultaneously row/column permutation-equivalent to $I_r \otimes P_{2B}$ ($r$ independent prefix-sum streams of length $2B$). Therefore,
   $$
   \gamma_2(A^{(r)}) = \gamma_2(P_{2B}) = \Theta(\log(T/r)), \qquad \gamma_F(A^{(r)}) = \gamma_F(P_{2B}) = \Theta(\log(T/r)),
   $$
   both achieved **up to an additive $O(1)$ constant** (and asymptotically $1 + o(1)$, though not attained exactly at finite $B$: e.g., at $2B = 2$, $P_2^{1/2}$ has cost $1.25$ versus exact $\gamma_2(P_2) = 2/\sqrt{3} \approx 1.1547$) by the causal lower-triangular Toeplitz square-root factorization $L^* = R^* = (A^{(r)})^{1/2}$.
2. **Mode-II streaming lower bound (even with unconstrained non-causal $R$, multi-channel $L$, bias $\Delta = A^{(r)} - LR$, and noise multiplier $\sigma_{\varepsilon,\delta} > 0$):** For every $s \ge 0$,
   $$
   \sigma_{\varepsilon,\delta}\|L\|_{2\to\infty}\|R\|_{1\to 2} + \min\!\left(\|\Delta\|_{1\to 2}, \; 2\max_{x \in \{0,1\}^T}\|\Delta x\|_\infty\right) \;\ge\; \min(1, \sigma_{\varepsilon,\delta}) \left(1 - \frac{s}{r}\right)_+ \sqrt{\frac{T}{2r}},
   $$
   and
   $$
   \frac{\sigma_{\varepsilon,\delta}}{\sqrt{T}}\|L\|_F\|R\|_{1\to 2} + \frac{1}{\sqrt{2}}\min\!\left(\|\Delta\|_{1\to 2}, \; 2\max_{x \in \{0,1\}^T}\|\Delta x\|_\infty\right) \;\ge\; \frac{\min(1, \sigma_{\varepsilon,\delta})}{\sqrt{2}}\left(1 - \frac{s}{r}\right)_+ \sqrt{\frac{T}{2r}}.
   $$
   In particular, for exact factorizations ($\Delta = 0$), $\gamma_2^{(s)}(A^{(r)}) \ge (1 - s/r)_+ \sqrt{T/(2r)}$ and $\gamma_F^{(s)}(A^{(r)}) \ge \frac{1}{\sqrt{2}}(1 - s/r)_+ \sqrt{T/(2r)}$.
3. **Corollaries (for arbitrary $T$, via principal-submatrix truncation):** When $2r \nmid T$ and $r \le T/4$, restricting any $s$-state causal factorization of $A_T^{(r)}$ to its leading $T_0 \times T_0$ principal submatrix with $T_0 := 2r\lfloor T/(2r)\rfloor \ge T/2$ preserves $s(L) \le s$ and cannot increase any factor or residual norm, so Part A(2) holds with $T$ replaced by $T_0 \ge T/2$:
   - *Sharp tradeoff for any $s \in [1, T/8]$:* Choosing $r = 2s$ gives $\gamma_2^{(s)}(A_T^{(2s)}) = \Omega(\sqrt{T/s})$ (explicitly $\ge \frac{1}{4}\sqrt{T/s}$ when $4s \mid T$) and $\gamma_F^{(s)}(A_T^{(2s)}) = \Omega(\sqrt{T/s})$, while $\gamma_2(A_T^{(2s)}) = O(\log(T/s))$ (tight up to constants since $L=I, R=A_T^{(2s)}$ achieves $\sqrt{\lceil T/(2s)\rceil}$).
   - *Single fixed $0/1$ Toeplitz matrix defeating ALL $s = O(\mathrm{polylog}\,T)$:* Choosing $r = \lfloor T^{\varepsilon} \rfloor$ ($\varepsilon \in (0,1/2)$) yields $\gamma_2(A_T^{(r)}) = \Theta(\log T)$ yet $\gamma_2^{(s)}(A_T^{(r)}), \gamma_F^{(s)}(A_T^{(r)}) = \Omega(T^{(1-\varepsilon)/2})$ for every $s \le \frac{1}{2}T^{\varepsilon}$. Choosing $r = \lfloor 2^{\sqrt{\log_2 T}} \rfloor$ yields a single $0/1$ Toeplitz matrix with $\gamma_2(A_T^{(r)}) = \Theta(\log T)$ yet $\gamma_2^{(s)}(A_T^{(r)}), \gamma_F^{(s)}(A_T^{(r)}) = T^{1/2 - o(1)}$ for **every** $s = O(\mathrm{polylog}\,T)$ simultaneously.

#### Part B (Exact $\gamma_2 = 1$ Block-LT Workload and Universal All-$s$ Matrix)
1. Let $T = 2Br$, $k = Br = T/2$, and define $A_{\text{block}}^{(r)} := \begin{pmatrix} 0 & 0 \\ \mathbf{1}_{B \times B} \otimes I_r & 0 \end{pmatrix} \in \{0,1\}^{T\times T}$. Then:
   - $\gamma_2(A_{\text{block}}^{(r)}) = 1$ and $\gamma_F(A_{\text{block}}^{(r)}) = 1/\sqrt{2}$ **exactly**, achieved by causal lower-triangular factors ($R^*$ maps column $j \in [k]$ to row $k + ((j-1)\bmod r) + 1$, and $L^*$ copies that row to all congruent rows in $[k+1, 2k]$).
   - Every $s$-state Mode-II factorization satisfies the exact same lower bounds as Part A: $\gamma_2^{(s)}(A_{\text{block}}^{(r)}) \ge (1 - s/r)_+ \sqrt{B}$ and $\gamma_F^{(s)}(A_{\text{block}}^{(r)}) \ge \frac{1}{\sqrt{2}}(1 - s/r)_+ \sqrt{B}$.
   - *Tightness:* Choosing a rank-$s$ orthogonal projection $P = Q^\top Q \in \mathbb{R}^{r \times r}$ with constant diagonal $s/r$, handling $P$ in state $s$ and $I_r - P$ via $L_{\text{id}} = I$, yields an exact $s$-state causal factorization with cost $\sqrt{(1 - s/r)B} + O(B^{1/4})$, matching the lower bound up to $\sqrt{1 - s/r}$ (a factor of $\sqrt{2}$ for $s = r/2$).
2. *Single Universal $\gamma_2 = 1$ Workload Defeating All $1 \le s \le 2^{K-1} = \Theta(T/\log T)$ Simultaneously:* For any integer $T \ge 32$, let
   $$
   K := \left\lfloor \log_2\!\left(\frac{T}{4 \log_2 T}\right) \right\rfloor \ge 1, \qquad
   B_m := \left\lfloor \frac{T}{K \cdot 2^{m+1}} \right\rfloor, \qquad
   T'_m := 2^{m+1} B_m \qquad (m = 1, \dots, K).
   $$
   Since $K < \log_2 T$ and $2^K \le T/(4\log_2 T)$, we have $K \cdot 2^{K+1} < T/2$, so $B_m \ge 2$ and $2^{m+1} \mid T'_m$ for every $m \in \{1, \dots, K\}$, and $\sum_{m=1}^K T'_m \le \sum_{m=1}^K \frac{T}{K} = T$. Define the exact $T \times T$ block-diagonal $0/1$ lower-triangular matrix (zero-padded by $T - \sum_{m=1}^K T'_m$ trailing rows/columns):
   $$
   A_{\text{univ}} := \operatorname{diag}\!\left(A_{\text{block}}^{(2^1)}(T'_1),\; A_{\text{block}}^{(2^2)}(T'_2),\; \dots,\; A_{\text{block}}^{(2^K)}(T'_K),\; 0_{T - \sum_{m=1}^K T'_m}\right) \in \{0,1\}^{T \times T}.
   $$
   Then $\gamma_2(A_{\text{univ}}) = 1$, yet for **every** $s \in \{1, \dots, 2^{K-1}\}$ (covering all $1 \le s \le \Theta(T/\log T)$) simultaneously,
   $$
   \gamma_2^{(s)}(A_{\text{univ}}) = \Omega\!\left(\sqrt{\frac{T}{s \log T}}\right), \qquad \gamma_F^{(s)}(A_{\text{univ}}) = \Omega\!\left(\frac{1}{\log T}\sqrt{\frac{T}{s}}\right).
   $$

**Proof of Theorem 3.**
Set $k = Br = T/2$. In both $A^{(r)}$ and $A_{\text{block}}^{(r)}$, the strictly lower-left $k \times k$ submatrix $A_{[k+1:2k, \, 1:k]}$ is **identically** $M := \mathbf{1}_{B \times B} \otimes I_r$ (in $A^{(r)}$, every $(i, j) \in [k+1, 2k] \times [1, k]$ satisfies $i > j$, so $A^{(r)}_{i,j} = \mathbf{1}[i \equiv j \pmod r] = (\mathbf{1}_{B \times B}\otimes I_r)_{i-k, j}$).

Apply Theorem 2 with $J := \{1, \dots, k\}$ ($N_{\text{col}} = k$) and the $B$ consecutive row blocks $I_b := \{k + (b-1)r + 1, \dots, k + br\}$ of size $r$ ($N_{\text{row}} = Br = k$). For every $b \in \{1, \dots, B\}$,
$$
M_b = A_{I_b, J} = \mathbf{1}_B^\top \otimes I_r \in \mathbb{R}^{r \times k}.
$$
Since $M_b M_b^\top = B \cdot I_r$, all $r$ singular values of $M_b$ equal $\sqrt{B}$:
$$
\sigma_1(M_b) = \sigma_2(M_b) = \dots = \sigma_r(M_b) = \sqrt{B}.
$$
Hence $\sum_{b=1}^B \sum_{i = s+1}^r \sigma_i(M_b) = B \cdot (r - s)_+ \sqrt{B} = (r - s)_+ B^{3/2}$. Dividing by $\sqrt{N_{\text{row}} N_{\text{col}}} = k = Br$ gives $(1 - s/r)_+ \sqrt{B}$, and dividing by $\sqrt{T N_{\text{col}}} = \sqrt{2} k$ gives $\frac{1}{\sqrt{2}}(1 - s/r)_+ \sqrt{B}$.

For $A_{\text{univ}}$, block-diagonality gives $\gamma_2(A_{\text{univ}}) = \max_m \gamma_2(A_{\text{block}}^{(2^m)}(T'_m)) = 1$. Given any $s \in [1, 2^{K-1}]$, pick the unique $m^* \in \{1, \dots, K\}$ with $2s \le 2^{m^*} < 4s$. Since $T/(K \cdot 2^{m^*+1}) > 2$, we have
$$
B_{m^*} = \left\lfloor \frac{T}{K \cdot 2^{m^*+1}} \right\rfloor \ge \frac{2}{3} \cdot \frac{T}{K \cdot 2^{m^*+1}} > \frac{T}{12 K s} = \Omega\!\left(\frac{T}{s \log T}\right),
$$
and $k_{m^*} := T'_{m^*} / 2 = B_{m^*} 2^{m^*} \ge \frac{T}{3K}$. Applying Theorem 2 directly to the row blocks $I_1, \dots, I_{B_{m^*}}$ and column set $J$ of block $m^*$ inside $A_{\text{univ}} \in \{0,1\}^{T\times T}$ gives
$$
\gamma_2^{(s)}(A_{\text{univ}}) \ge \left(1 - \frac{s}{2^{m^*}}\right)\sqrt{B_{m^*}} \ge \frac{1}{2}\sqrt{B_{m^*}} = \Omega\!\left(\sqrt{\frac{T}{s\log T}}\right),
$$
and
$$
\gamma_F^{(s)}(A_{\text{univ}}) \ge \sqrt{\frac{k_{m^*}}{T}}\left(1 - \frac{s}{2^{m^*}}\right)\sqrt{B_{m^*}} \ge \frac{1}{2\sqrt{3K}}\sqrt{B_{m^*}} = \Omega\!\left(\frac{1}{\log T}\sqrt{\frac{T}{s}}\right). \qquad \blacksquare
$$

---

## 3. Hierarchy of Streaming Models (Banded vs. $s$-State; Mode I vs. Mode II)

### Theorem 4 (Exact Inclusion Relations and Strict Separations)
Among streaming matrix-factorization classes for a workload $A \in \mathbb{R}^{T\times T}$:
1. **Strict inclusions:**
   $$
   \text{Causal } b\text{-Banded } L \;\subsetneq\; \text{Mode-II } (b-1)\text{-State} \;\subsetneq\; \text{Unconstrained } \gamma_2,
   $$
   $$
   \text{Mode-I } s\text{-State} \;\subsetneq\; \text{Mode-II } s\text{-State} \;\subsetneq\; \text{Unconstrained } \gamma_2.
   $$
2. **Non-inclusion of Banded in Mode I (and of Banded $R$ in Mode II) for general workloads:** For general workloads with large $\operatorname{qrank}(A)$, $b$-banded $L$ is **not** contained in small-state Mode I, and $b$-banded $R$ is **not** even contained in small-state Mode II: on sliding windows $A = W^{(w)}$ ($\operatorname{qrank}(W^{(w)}) = w - 1$), $L = I, R = W^{(w)}$ has $1$-banded $L$ ($s(L) = 0$) yet $s(R) = w - 1$, while $R = I, L = W^{(w)}$ has $1$-banded $R$ yet $s(L) = w - 1$.
3. **Conditional Mode-I embedding for square invertible banded factors:** If $L$ (resp. $R$) is square, invertible, causal lower-triangular, and $b$-banded, then $s(L^{-1}) = s(L) \le b - 1$ (resp. $s(R^{-1}) = s(R) \le b - 1$), so the complementary factor $R = L^{-1}A$ (resp. $L = A R^{-1}$) satisfies $s(R) \le (b-1) + s(A)$ (resp. $s(L) \le (b-1) + s(A)$). Thus square invertible $b$-banded factorizations embed into Mode-I $((b-1) + s(A))$-state — which is small precisely for low-state workloads such as prefix sums ($s(P_T) = 1$).

**Proof of (1)–(3).**
A causal $b$-banded matrix $L$ has $L_{[k+1:T, 1:k]}$ supported in columns $\{k-b+2, \dots, k\}$, so $s(L) = \operatorname{qrank}(L) \le b - 1$, giving $\text{Causal } b\text{-Banded } L \subseteq \text{Mode-II } (b-1)\text{-State}$; strictness follows from Part A below. $\text{Mode-I } s\text{-State} \subseteq \text{Mode-II } s\text{-State}$ is immediate by dropping the constraint on $R$; strictness follows from Part B below. Strictness of Mode II $\subsetneq$ Unconstrained follows from Theorem 3. For (3), partitioning any square invertible lower-triangular $M = \begin{pmatrix} M_{11} & 0 \\ M_{21} & M_{22} \end{pmatrix}$ at cut $k$ gives $(M^{-1})_{21} = -M_{22}^{-1} M_{21} M_{11}^{-1}$, so $\operatorname{rank}((M^{-1})_{21}) = \operatorname{rank}(M_{21})$ and hence $s(M^{-1}) = s(M)$. By block multiplication, $s(PQ) \le s(P) + s(Q)$ for causal lower-triangular $P, Q$, yielding $s(L^{-1}A) \le s(L) + s(A) \le (b-1) + s(A)$ and $s(A R^{-1}) \le s(A) + s(R) \le (b-1) + s(A)$. $\blacksquare$

#### Part A (Unconditional Banded vs. $s$-State Separation on Prefix Sums $P_T$)
Let $P_T \in \{0,1\}^{T\times T}$ be the prefix-sum matrix ($P_{i,j} = \mathbf{1}[i \ge j]$), which has $\gamma_2(P_T) = \Theta(\log T)$ achieved up to $O(1)$ by an explicit $s \le 2\lceil\log_2 T\rceil$ Mode-I rational factorization (Theorem 6A). While $\sqrt{T/b}$-type behavior for banded Toeplitz BMF was previously observed (McKenna 2024; Kalinin–Lampert 2024; survey `arXiv:2506.08201`, §2), the following lower bound holds unconditionally for **any** (even non-Toeplitz) exact factorization $P_T = LR$:
1. If $L$ is lower-triangular **$b$-banded** ($L_{i,k} = 0$ for $i - k \ge b$), then:
   $$\|L\|_{2\to\infty}\|R\|_{1\to 2} \ge \sqrt{\left\lfloor \frac{T}{b}\right\rfloor}, \qquad \frac{1}{\sqrt{T}}\|L\|_F\|R\|_{1\to 2} \ge \left(1 - \frac{b-1}{T}\right)\sqrt{\frac{T}{b}}.$$
2. If $R$ is lower-triangular **$b$-banded** ($R_{k,j} = 0$ for $k - j \ge b$, as in Banded Matrix Factorization / BMF), then:
   $$\|L\|_{2\to\infty}\|R\|_{1\to 2} \ge \sqrt{\left\lfloor \frac{T}{b}\right\rfloor}, \qquad \frac{1}{\sqrt{T}}\|L\|_F\|R\|_{1\to 2} \ge \frac{1}{\sqrt{2}}\left(1 - \frac{b-1}{T}\right)\sqrt{\frac{T}{b}}.$$

**Proof.**
1. ($b$-banded $L$.) For every $i \ge b$, let $S_i := \{i-b+1, \dots, i\}$. From column $1$ of $LR = P_T$, $1 = \sum_{k \in S_i} L_{i,k} R_{k,1} \le \|L_{i,:}\|_2 \|R_{S_i, 1}\|_2$. For the $\ell_\infty$ bound, take the $\lfloor T/b \rfloor$ disjoint intervals $S_{mb}$ ($m = 1, \dots, \lfloor T/b \rfloor$), square, and sum: $\lfloor T/b \rfloor \le \|L\|_{2\to\infty}^2 \|R_{:,1}\|_2^2 \le \|L\|_{2\to\infty}^2 \|R\|_{1\to 2}^2$. For the Frobenius bound, sum $1 \le \|L_{i,:}\|_2 \|R_{S_i,1}\|_2$ over all $i = b, \dots, T$ and apply Cauchy–Schwarz: since each $k$ belongs to at most $b$ intervals $S_i$, $T - b + 1 \le \|L\|_F \cdot \sqrt{b}\|R_{:,1}\|_2 \le \sqrt{b}\|L\|_F\|R\|_{1\to 2}$.
2. ($b$-banded $R$.) For every $i \ge b$ and $j \in \{1, \dots, i - b + 1\}$, column $j$ of $R$ is supported in $T_j := \{j, \dots, j+b-1\} \subseteq \{1, \dots, i\}$, so $1 = (P_T)_{i,j} = \sum_{k \in T_j} L_{i,k} R_{k,j} \le \|L_{i, T_j}\|_2 \|R\|_{1\to 2}$. For the $\ell_\infty$ bound, fix $i = T$ and take the $\lfloor T/b \rfloor$ disjoint intervals $T_{mb+1}$ ($m = 0, \dots, \lfloor T/b\rfloor - 1$), squaring and summing to get $\lfloor T/b \rfloor \le \|L_{T,:}\|_2^2 \|R\|_{1\to 2}^2$. For the Frobenius bound, fix each $i \in \{b, \dots, T\}$ and square-sum over all $j = 1, \dots, i-b+1$: each $k$ appears in at most $b$ intervals $T_j$, so $i - b + 1 \le b \|R\|_{1\to 2}^2 \|L_{i,:}\|_2^2$. Summing over $i = b, \dots, T$ gives $\frac{(T-b+1)(T-b+2)}{2} \le b\|R\|_{1\to 2}^2 \|L\|_F^2$. $\blacksquare$

#### Part B (End-to-End Mode I vs. Noise-Correlator Mode II on Sliding Windows $W^{(w)}$)
Let $W^{(w)} \in \{0,1\}^{T\times T}$ ($T \ge 2w$) be the sliding-window workload $W^{(w)}_{i,j} = \mathbf{1}[0 \le i - j < w]$, which has $\gamma_2(W^{(w)}) = \Theta(\log w)$ (`arXiv:2307.08970`).
1. **Mode I barrier (even with bias and zero noise constraint):** For any causal $L, R$ with $s(L) + s(R) \le s$:
   - Exact factorization requires $s(L) + s(R) \ge \operatorname{qrank}(W^{(w)}) = w - 1$ (Andersson–Yehudayoff `arXiv:2505.00181`, Lemma 1).
   - For **every** integer $0 \le s \le (w-1)/2$, the bias $\Delta = W^{(w)} - LR$ satisfies
     $$
     \min\!\left(\|\Delta\|_{1\to 2}, \; \|\Delta\|_{\infty\to\infty}\right) \;\ge\; \frac{1}{\sqrt{w-1}}\|\Delta_{[w+1:2w-1, \, 2:w]}\|_F \;\ge\; \frac{1}{\pi\sqrt{2}}\sqrt{\frac{w - 1}{s + 1}}.
     $$
2. **Mode II noise-correlator tractability (proved in Theorem 6C below):** There exists an explicit closed-form causal BLT noise correlator $L$ with noise state dimension $s(L) \le 2\lceil\log_2 w\rceil$ (independent of $T$) and $R = L^{-1} W^{(w)}$ achieving exact zero bias and $\mathcal{E}_\infty(L, R) = O(\log w) = O(\gamma_2(W^{(w)}))$.
   *(End-to-end accounting: computing $W^{(w)}x$ noiselessly still requires $w - 1$ stored inputs; Theorem 6C shows that the correlated privacy noise $Lz$ alone needs only $O(\log w)$ state rather than $O(w)$.)*

**Proof of Part B(1).**
At cut $k = w$, causal block multiplication gives $\operatorname{rank}((LR)_{[w+1:T, 1:w]}) \le s(L) + s(R) \le s$. The submatrix $W^{(w)}_{[w+1:2w-1, \, 2:w]}$ is the $n \times n$ upper-triangular all-ones matrix $U_n$ ($n = w - 1$), whose exact singular values are $\sigma_m(U_n) = \frac{1}{2\sin\left(\frac{(2m-1)\pi}{2(2n+1)}\right)}$ ($m = 1, \dots, n$). Using $\sin x \le x$ for $x > 0$ gives $\sigma_m(U_n) \ge \frac{2n+1}{(2m-1)\pi}$. By Eckart–Young and monotonicity of $x \mapsto (2x-1)^{-2}$, for **every** integer $0 \le s \le n/2$:
$$
\begin{aligned}
\|\Delta_{[w+1:2w-1, \, 2:w]}\|_F^2
&\ge \sum_{m=s+1}^n \sigma_m(U_n)^2
 \ge \frac{(2n+1)^2}{\pi^2}\sum_{m=s+1}^n \frac{1}{(2m-1)^2} \\
&\ge \frac{(2n+1)^2}{\pi^2}\int_{s+1}^{n+1} \frac{dx}{(2x-1)^2}
 = \frac{(2n+1)^2}{2\pi^2}\left(\frac{1}{2s+1} - \frac{1}{2n+1}\right)
 = \frac{(2n+1)(n - s)}{\pi^2(2s+1)}.
\end{aligned}
$$
For $0 \le s \le n/2$, we have $n - s \ge n/2$ and $(2n+1)(s+1) - n(2s+1) = n + s + 1 > 0$, i.e., $\frac{2n+1}{2s+1} > \frac{n}{s+1}$. Multiplying these two inequalities yields
$$
\|\Delta_{[w+1:2w-1, \, 2:w]}\|_F^2 \;>\; \frac{n^2}{2\pi^2(s+1)}.
$$
Dividing by $n = w - 1$ and taking square roots completes the proof for all $n \ge 1$ and all $0 \le s \le n/2$. $\blacksquare$

---

## 4. Positive Upper Bounds and Structural Results

### Theorem 5 (Spectral Envelope & Minimum-Phase Rational Upper-Bound Principle)
Let $A_T \in \mathbb{R}^{T\times T}$ (or $\mathbb{C}^{T\times T}$) be lower-triangular Toeplitz with symbol $A_T(z) = \sum_{k=0}^{T-1} a_k z^k$. Suppose there exist a measurable upper envelope $M : [-\pi, \pi] \to (0, \infty)$ and a causal **minimum-phase** rational function $L(z) = p(z)/q(z)$ of McMillan degree $\le s$ (no poles or zeros in $\{|z| \le 1\}$) such that:
1. $|A_T(e^{i\theta})| \le C_0 M(\theta)$ for all $\theta \in [-\pi, \pi]$, and
2. $\kappa^{-1} M(\theta)^{1/2} \le |L(e^{i\theta})| \le \kappa M(\theta)^{1/2}$ for all $\theta \in [-\pi, \pi]$.

Let $L_T \in \mathbb{C}^{T\times T}$ be the $T \times T$ lower-triangular Toeplitz truncation of $L(z)$ (real if $L(z)$ has real Taylor coefficients), and $R_T := L_T^{-1} A_T$. Then $s(L_T) \le s$, $L_T R_T = A_T$ is exact and causal, and:
$$
\|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} \;\le\; \|L\|_{H^2} \|A_T / L\|_{H^2} \;\le\; C_0 \kappa^2 \cdot \frac{1}{2\pi}\int_{-\pi}^\pi M(\theta)\, d\theta.
$$
Moreover, if $A_T$ is the truncation of a rational function $A(z)$ of McMillan degree $s_A$, then $R_T$ is the truncation of $A(z)/L(z)$ and hence satisfies $s(R_T) \le s + s_A$ (Mode I). *(Theorem 5 is a sufficient upper-bound principle, not a characterization of $\gamma_2$.)*

**Proof.**
Because $L(z)$ has McMillan degree $\le s$, its Hankel operator has rank $\le s$, so $s(L_T) \le s$. Because $L(z)$ has no zeros or poles on $\{|z| \le 1\}$, both $L(z)$ and $R(z) := A_T(z)/L(z)$ are analytic in a neighborhood of the closed unit disk and belong to the Hardy space $H^2(\mathbb{D})$. The $T \times T$ lower-triangular Toeplitz inverse $R_T = L_T^{-1} A_T$ has first column equal to the first $T$ Taylor coefficients of $R(z)$, so by Parseval's identity:
$$
\|L_T\|_{2\to\infty}^2 = \sum_{k=0}^{T-1} |\ell_k|^2 \le \|L\|_{H^2}^2 = \frac{1}{2\pi}\int_{-\pi}^\pi |L(e^{i\theta})|^2 d\theta \le \kappa^2 \frac{1}{2\pi}\int_{-\pi}^\pi M(\theta)\,d\theta,
$$
$$
\|R_T\|_{1\to 2}^2 = \sum_{k=0}^{T-1} |r_k|^2 \le \|A_T / L\|_{H^2}^2 = \frac{1}{2\pi}\int_{-\pi}^\pi \frac{|A_T(e^{i\theta})|^2}{|L(e^{i\theta})|^2}\, d\theta \le C_0^2 \kappa^2 \frac{1}{2\pi}\int_{-\pi}^\pi M(\theta)\,d\theta.
$$
Taking the geometric mean completes the proof. $\blacksquare$

---

### Theorem 6 ($O(\log T)$-State Optimality for Completely Monotone Workloads, with Extensions to $K$-Frequency Modulations and Sliding Windows)

#### Part A (All Completely Monotone Toeplitz Workloads — Mode II in General)
Let $A_T \in \mathbb{R}^{T\times T}$ ($T \ge 4$) be any lower-triangular Toeplitz workload whose coefficients $(a_0, \dots, a_{T-1})$ are **completely monotone**, i.e., $a_k = \int_0^1 \lambda^k\,d\mu(\lambda)$ for a finite positive Borel measure $\mu$ on $[0, 1]$. Any such sequence is non-negative and non-increasing, subsuming prefix sums ($a_k = 1$), exponential decay / discounted prefix sums $\beta^k$ ($\beta \in [0, 1]$), multi-scale EMAs $\sum c_i \beta_i^k$ ($c_i \ge 0$), polynomial decay $(k+1)^{-\alpha}$ ($\alpha > 0$), and fractional integration $\binom{k+\alpha-1}{k}$ **for $0 < \alpha \le 1$**.
*(Scope restriction: increasing workloads — in particular, the cumulative DP-SGD momentum workload $a_k = \sum_{i=0}^k \alpha^i \beta^{k-i}$ of Kalinin–Lampert 2024 with e.g. $\alpha = 1, \beta = 0.9$, giving $1, 1.9, 2.71, \dots$, and $\binom{k+\alpha-1}{k}$ for $\alpha > 1$ — are **not** completely monotone and are **not** covered by Part A.)*

Then:
1. **Two-sided characterization of $\gamma_2$ and $\gamma_F$** (strengthening the one-sided / case-by-case monotone Toeplitz bounds of Henzinger–Upadhyay–Upadhyay `arXiv:2307.08970`):
   $$
   \frac{1}{1 + 3\pi} \sum_{k=0}^{T-1} \frac{a_k}{k + 1} \;\le\; \gamma_F(A_T) \;\le\; \gamma_2(A_T) \;\le\; C \sum_{k=0}^{T-1} \frac{a_k}{k + 1}.
   $$
2. **Universal $O(\log T)$-state Mode-II positive-pole BLT factorization:** There exists an explicit BLT rational filter
   $$
   L(z) = c_\infty + \sum_{j=1}^s \frac{v_j}{1 - \lambda_j z}, \qquad c_\infty \ge 0,\;\; v_j \ge 0,\;\; \lambda_j \in (0, 1 - 1/T),
   $$
   with $s \le 2\lceil\log_2 T\rceil$ real poles (so $\operatorname{Re} L(z) > 0$ on $|z| \le 1$, hence $L$ is strictly stable, minimum-phase, and well-conditioned with all poles at distance $\ge 1/T$ from the unit circle), such that $L_T R_T = A_T$ achieves:
   $$
   \|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} \;\le\; C' \cdot \gamma_F(A_T) \;\le\; C' \cdot \gamma_2(A_T)
   $$
   for an explicit universal constant $C' \le 1600$ independent of $T$ and $\mu$ (in numerical evaluation of the exact Stieltjes construction in §5, observed ratios are $1.00\text{–}1.19\times$, though this tightness is empirical rather than implied by the analytic bound).
   - *Mode II vs. Mode I:* Part A is a **Mode-II** result in general (e.g., polynomial decay $(k+1)^{-1/2}$ has large $\operatorname{qrank}$). When $A_T$ has small quasiseparable rank (e.g., prefix sums or exponential decay $\beta^k$, where $s(A_T) = 1$), $s(R_T) \le s(L_T) + s(A_T) = O(\log T)$, giving Mode I as well.
   - *Relation to sharp constants:* For prefix sums, $O(1)$-optimality in $O(\log T)$ state already follows from binary trees, while Dvijotham et al. (`arXiv:2404.16706`) obtain additive error in $O(\log^2 T)$ state and $(1+o(1))$ in $\tilde{O}(\log T)$ non-Toeplitz state; whether $O(\log T)$ buffers achieve the sharp constant $\frac{1}{\pi}\ln T + O(1)$ (Conjecture 9.1 of `arXiv:2404.16706`; Question 5.10 of `arXiv:2506.08201`) remains open.

#### Part B ($K$-Frequency Modulated Completely Monotone Workloads — Upper Bound)
Let $a_k = \sum_{j=1}^K c_j e^{i\omega_j k} a_k^{(j)}$ where $c_j \in \mathbb{C}$, $\omega_j \in [-\pi, \pi]$, and each $a_k^{(j)}$ is completely monotone with harmonic weight $H_j := \sum_{k=0}^{T-1} \frac{a_k^{(j)}}{k+1}$. Then there exists a minimum-phase rational filter $L(z)$ of McMillan degree $s \le 2K\lceil\log_2 T\rceil = O(K \log T)$ achieving exact factorization $L_T R_T = A_T$ with
$$
\|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} \;\le\; C'' \sum_{j=1}^K |c_j| H_j,
$$
where $C'' \le 150$ is a universal constant.
- *Real-valued workloads:* If $A_T$ is real and the frequency set is conjugate-closed (whenever $(c_j, \omega_j, a^{(j)})$ appears with $\omega_j \notin \{0, \pi\}$, $(\bar{c}_j, -\omega_j, a^{(j)})$ also appears), the resulting spectral factor $L(z)$ automatically has **real** Taylor coefficients (hence real $L_T, R_T$) of degree $s \le 2K\lceil\log_2 T\rceil$. For an arbitrary decomposition of a real $A_T$, symmetrizing $S_{\text{sym}}(e^{i\theta}) := \frac{1}{2}(S(e^{i\theta}) + S(e^{-i\theta}))$ produces real $L_T, R_T$ of degree $\le 4K\lceil\log_2 T\rceil$ with the same upper bound (up to a factor $\sqrt{2}$).
- *Important non-optimality caveat (why no general matching lower bound holds):* Because the Vandermonde matrix on $T$ distinct nodes in $[0, 1]$ is invertible, *every* real length-$T$ sequence can be written as a difference $a = a^+ - a^-$ of two completely monotone sequences — a $K = 2$ instance with $\omega_1 = \omega_2 = 0$ and $c = (1, -1)$ — where heavy cancellation makes $\sum |c_j| H_j \gg \gamma_2(A_T)$. Consequently, Part B is an **upper bound**, yielding $O(1)$-optimality **only under the no-cancellation condition $\sum_{j=1}^K |c_j| H_j = O(\gamma_2(A_T))$**.
- *Application to $r$-interleaved prefix sums $A^{(r)}$:* Part B gives $O(\log T)$ error in $O(r\log T)$ state (which is $O(1)$-optimal whenever $r \le T^{1-\Omega(1)}$). Moreover, directly substituting $z \mapsto z^r$ into the prefix-sum filter $L_{P_{2B}}(z)$ yields $L(z^r)$ with state $O(r\log(T/r))$ and cost $O(\log(T/r)) = O(\gamma_2(A^{(r)}))$ for **all** $r$, matching the $\Omega(r)$ state barrier of Theorem 3A up to a $\log(T/r)$ factor.

#### Part C (Sliding Windows $W^{(w)}$: $O(\log w)$ Noise-Correlator State, Independent of $T$)
For $W^{(w)}$ ($2 \le w \le T$), setting $\gamma := 1 - 1/w$ and taking the explicit closed-form arcsin quadrature of $(1 - \gamma z)^{-1/2} = \frac{1}{\pi}\int_0^\gamma \frac{\lambda^{-1/2}(\gamma-\lambda)^{-1/2}}{1-\lambda z}\,d\lambda$ on the clipped dyadic partition of $[0, \gamma]$ yields a Mode-II BLT noise correlator $L_T$ with $s(L_T) \le 2\lceil\log_2 w\rceil$ poles strictly in $(0, 1 - 1/w)$ (independent of $T$) and $\|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} = O(\log w) = O(\gamma_2(W^{(w)}))$. *(As noted in Theorem 4B, computing $W^{(w)}x$ exactly still uses $w - 1$ end-to-end state.)*

**Proof of Theorem 6.**

*Step 1 (Lower bound via discrete Hilbert transform).* Let $W \in \mathbb{R}^{T\times T}$ be the skew-symmetric discrete Hilbert matrix $W_{i,j} = \frac{1}{i-j}$ ($i \ne j$), $W_{i,i} = 0$. Its Toeplitz symbol is $W(e^{i\theta}) = i(\pi - \theta)$ on $(0, 2\pi)$, so $\|W\|_{\text{op}} \le \pi$. By nuclear-norm duality,
$$
\gamma_2(A_T) \ge \gamma_F(A_T) \ge \frac{\|A_T\|_*}{T} \ge \max\!\left(\frac{\langle A_T, I\rangle}{T}, \; \frac{\langle A_T, W\rangle}{\pi T}\right) = \max\!\left(a_0, \; \frac{1}{\pi}\sum_{k=1}^{T-1}\left(1 - \frac{k}{T}\right)\frac{a_k}{k}\right).
$$
Because $a_0 \ge a_1 \ge \dots \ge a_{T-1} \ge 0$ and $T \ge 4$, we have $\sum_{k=\lfloor T/2\rfloor+1}^{T-1}\frac{a_k}{k} \le a_{\lfloor T/2\rfloor}\ln 2 \le \frac{\ln 2}{3/2} a_{\lfloor T/2\rfloor} H_{\lfloor T/2\rfloor} \le \frac{1}{2}\sum_{k=1}^{\lfloor T/2\rfloor}\frac{a_k}{k}$, whence $\sum_{k=1}^{\lfloor T/2\rfloor}\frac{a_k}{k} \ge \frac{2}{3}\sum_{k=1}^{T-1}\frac{a_k}{k}$ and $\sum_{k=1}^{T-1}(1 - k/T)\frac{a_k}{k} \ge \frac{1}{2}\sum_{k=1}^{\lfloor T/2\rfloor}\frac{a_k}{k} \ge \frac{1}{3}\sum_{k=1}^{T-1}\frac{a_k}{k}$. Combining with $a_0$ yields $\gamma_F(A_T) \ge \frac{1}{1+3\pi}\sum_{k=0}^{T-1}\frac{a_k}{k+1}$.

*Step 2 (Dominant Stieltjes envelope $F(z)$).* Set $\delta := 1/T$ and $\tilde{\lambda} := \min(\lambda, 1 - \delta)$, and define the Stieltjes function $F(z) := \int_0^1 \frac{d\mu(\lambda)}{1 - \tilde{\lambda} z} = \int_0^{1-\delta}\frac{d\tilde{\mu}(\lambda)}{1-\lambda z}$. For all $\lambda \in [0, 1]$, $\theta \in [-\pi, \pi]$, and $T \ge 4$:
- If $\lambda \le 1 - \delta$: $\left|\frac{1 - (\lambda e^{i\theta})^T}{1 - \lambda e^{i\theta}}\right| \le \frac{2}{|1 - \tilde{\lambda} e^{i\theta}|}$.
- If $\lambda > 1 - \delta$: for $|\theta| \le \delta$, $|1 - \tilde{\lambda} e^{i\theta}| \le \delta + |\theta| \le 2\delta$ while $|\sum_{k=0}^{T-1} \lambda^k e^{ik\theta}| \le T = 1/\delta \le \frac{2}{|1-\tilde{\lambda} e^{i\theta}|}$. For $|\theta| > \delta$, $\lambda > 3/4$ gives $|1 - \lambda e^{i\theta}|^2 = (1-\lambda)^2 + 4\lambda\sin^2(\theta/2) \ge 3(\theta/\pi)^2$, while $|1-\tilde{\lambda} e^{i\theta}| \le \delta + |\theta| \le 2|\theta|$, so $\left|\frac{1-(\lambda e^{i\theta})^T}{1-\lambda e^{i\theta}}\right| \le \frac{2}{|1-\lambda e^{i\theta}|} \le \frac{4\pi/\sqrt{3}}{|1-\tilde{\lambda} e^{i\theta}|}$.

Next, for EVERY $\lambda \in [0, 1-\delta]$ and fixed $\theta$, $\operatorname{Re}\!\left(\frac{1}{1-\lambda e^{i\theta}}\right) = \frac{1-\lambda\cos\theta}{|1-\lambda e^{i\theta}|^2} > 0$ and $\operatorname{Im}\!\left(\frac{1}{1-\lambda e^{i\theta}}\right) = \frac{\lambda\sin\theta}{|1-\lambda e^{i\theta}|^2}$ shares the sign of $\sin\theta$. Since all complex numbers $\frac{1}{1-\lambda e^{i\theta}}$ lie in one closed quadrant, $\left|\int \frac{d\tilde{\mu}}{1-\lambda e^{i\theta}}\right| \ge \frac{1}{\sqrt{2}}\int \frac{d\tilde{\mu}}{|1-\lambda e^{i\theta}|}$, giving:
$$
|A_T(e^{i\theta})| \;\le\; \frac{4\pi\sqrt{2}}{\sqrt{3}} |F(e^{i\theta})| \qquad \forall \theta \in [-\pi, \pi].
$$
To bound $\frac{1}{2\pi}\int_{-\pi}^\pi |F(e^{i\theta})|\,d\theta$, observe that for every $r \in [0, 1)$: if $r \le 1/2$ then $|1-re^{i\theta}|^{-1} \le 2$; if $r > 1/2$, splitting $[0, \pi]$ at $\theta_0 = 1 - r$ yields $\frac{1}{\pi}\int_0^{1-r}\frac{d\theta}{1-r} + \frac{1}{\pi}\int_{1-r}^\pi \frac{d\theta}{\sqrt{2}\theta/\pi} = \frac{1}{\pi} + \frac{1}{\sqrt{2}}\ln\frac{\pi}{1-r} < 2 + \ln\frac{1}{1-r}$. Meanwhile, for every $\lambda \in [0, 1]$, $S(\lambda) := \sum_{k=0}^{T-1}\frac{\lambda^k}{k+1} \ge 1$ (from $k = 0$), and since $\tilde{\lambda}^T \le (1-1/T)^T \le e^{-1}$, grouping the infinite series in blocks of length $T$ gives
$$
\ln\frac{1}{1-\tilde{\lambda}} \;\le\; \frac{1}{\tilde{\lambda}}\ln\frac{1}{1-\tilde{\lambda}} = \sum_{k=0}^\infty \frac{\tilde{\lambda}^k}{k+1} \;\le\; \frac{1}{1-\tilde{\lambda}^T}\sum_{k=0}^{T-1}\frac{\tilde{\lambda}^k}{k+1} \;\le\; \frac{1}{1-e^{-1}} S(\lambda).
$$
Hence $\frac{1}{2\pi}\int_{-\pi}^\pi |1-\tilde{\lambda} e^{i\theta}|^{-1}\,d\theta \le 2 + \ln\frac{1}{1-\tilde{\lambda}} \le \left(2 + \frac{1}{1-e^{-1}}\right) S(\lambda) < 4 S(\lambda)$. Integrating over $d\mu(\lambda)$ yields
$$
\frac{1}{2\pi}\int_{-\pi}^\pi |F(e^{i\theta})|\,d\theta \;\le\; 4\sum_{k=0}^{T-1}\frac{a_k}{k+1}.
$$

*Step 3 (Herglotz–Nevanlinna representation of $G(z) := F(z)^{1/2}$).* On $\mathbb{C} \setminus [\frac{1}{1-\delta}, \infty)$, $F$ is analytic, real and positive on $(-\infty, \frac{1}{1-\delta})$, and maps the upper half-plane $\mathbb{H}_+$ into $\mathbb{H}_+$. Hence its principal square root $G(z) = F(z)^{1/2}$ maps $\mathbb{H}_+$ into $\{w : \operatorname{Re} w > 0, \operatorname{Im} w > 0\}$. Under $\zeta = 1/z$, $h(\zeta) := -G(1/\zeta)$ is a Herglotz function ($\operatorname{Im} h(\zeta) > 0$ on $\mathbb{H}_+$), analytic on $\mathbb{C} \setminus [0, 1-\delta]$ with finite limit $h(\infty) = -G(0)$. By the Nevanlinna–Herglotz representation theorem, there exists a finite positive Borel measure $\sigma$ on $[0, 1-\delta]$ such that:
$$
G(z) = G(1/\zeta) = G(0) + \int_0^{1-\delta} \frac{d\sigma(\lambda)}{\zeta - \lambda} = G(0) + \int_0^{1-\delta} \frac{z}{1 - \lambda z}\,d\sigma(\lambda).
$$
As $z = -R \to -\infty$, $G(-R) = F(-R)^{1/2} \downarrow c_\infty := \sqrt{\tilde{\mu}(\{0\})} \ge 0$, which forces $\sigma(\{0\}) = 0$ and, by Monotone Convergence applied to $\frac{R}{1+\lambda R} \uparrow \frac{1}{\lambda}$, $\int_{(0,1-\delta]} \frac{d\sigma(\lambda)}{\lambda} = G(0) - c_\infty < \infty$. Defining the finite positive measure $d\nu(\lambda) := \lambda^{-1} d\sigma(\lambda)$ on $(0, 1-\delta]$ yields the exact positive-kernel representation:
$$
G(z) = F(z)^{1/2} = c_\infty + \int_{(0, 1-\delta]} \frac{d\nu(\lambda)}{1 - \lambda z}, \qquad c_\infty \ge 0,\;\; \nu \ge 0.
$$

*Step 4 (Clipped dyadic pole discretization in $s \le 2\lceil\log_2 T\rceil$ poles).* Let $K_{\text{dy}} := \lceil\log_2 T\rceil$. Partition $[0, 1-\delta]$ by dividing $[0, 1/2]$ into $2$ equal subintervals and dividing each clipped dyadic shell $S_k := [1 - 2^{-k}, 1 - 2^{-k-1}] \cap [0, 1 - \delta]$ ($k = 1, \dots, K_{\text{dy}} - 1$) into $2$ equal subintervals $J_1, \dots, J_s$ ($s \le 2 K_{\text{dy}} = 2\lceil\log_2 T\rceil$), with midpoint $\lambda_j \in J_j$ and weight $v_j := \nu(J_j) \ge 0$. Because $2^{-(K_{\text{dy}}-1)} \ge \delta \ge 2^{-K_{\text{dy}}}$, even the clipped final shell $[1 - 2^{-(K_{\text{dy}}-1)}, 1 - \delta]$ has width $W \le 2^{-K_{\text{dy}}} \le \delta$, so its two halves have half-width $W/4 \le \delta/4 \le \frac{1}{4}(1 - \lambda)$ for every $\lambda \le 1 - \delta$. Thus on **every** subinterval $J_j$ (for all $T \ge 4$, power of $2$ or not), $\lambda_j \in (0, 1 - \delta)$ strictly, $|\lambda - \lambda_j| \le \frac{1}{4}(1 - \lambda)$, and hence $1 - \lambda_j \ge 1 - \lambda - |\lambda - \lambda_j| \ge \frac{3}{4}(1 - \lambda)$. Define $L(z) := c_\infty + \sum_{j=1}^s \frac{v_j}{1 - \lambda_j z}$. Since $c_\infty \ge 0, v_j \ge 0$, $\operatorname{Re} L(z) > 0$ on $\{|z| \le 1\}$, so $L$ is stable and minimum-phase. For every $|z| = 1$ and $\lambda \in J_j$,
$$
\left|\frac{1}{1-\lambda z} - \frac{1}{1-\lambda_j z}\right| = \frac{|\lambda - \lambda_j|}{|1-\lambda_j z|} \cdot \frac{1}{|1-\lambda z|} \le \frac{\frac{1}{4}(1-\lambda)}{\frac{3}{4}(1-\lambda)}\cdot\frac{1}{|1-\lambda z|} = \frac{1}{3|1-\lambda z|}.
$$
Integrating against $d\nu(\lambda)$ and applying the quadrant inequality (adding $c_\infty \ge 0$ can only increase $|\cdot|$ when $\operatorname{Re} \ge 0$):
$$
\left|L(e^{i\theta}) - G(e^{i\theta})\right| \le \frac{1}{3}\int_{(0,1-\delta]} \frac{d\nu(\lambda)}{|1-\lambda e^{i\theta}|} \le \frac{\sqrt{2}}{3} |G(e^{i\theta})| < 0.472\, |G(e^{i\theta})|.
$$
Thus $0.528\,|F(e^{i\theta})|^{1/2} \le |L(e^{i\theta})| \le 1.472\,|F(e^{i\theta})|^{1/2}$ on all of $\mathbb{T}$. Applying Theorem 5 with $M(\theta) = |F(e^{i\theta})|$, $C_0 = \frac{4\pi\sqrt{2}}{\sqrt{3}} \approx 10.260$, $\kappa = 1/(1 - \sqrt{2}/3) \approx 1.892$, and the Step 2 integral factor $4$ gives $\|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} \le 4 C_0 \kappa^2 \sum_{k=0}^{T-1}\frac{a_k}{k+1} < 147 \sum_{k=0}^{T-1}\frac{a_k}{k+1}$. Combining with Step 1's factor $(1 + 3\pi)$ proves Part A with explicit constant $C' = 4 C_0 \kappa^2 (1 + 3\pi) \approx 1532 < 1600$.

*Proof of Part B.* The symbol of $e^{i\omega_j k} a_k^{(j)}$ is $\sum_{k=0}^{T-1} a_k^{(j)} (e^{i\omega_j} z)^k = A_T^{(j)}(e^{i\omega_j} z)$, which at $z = e^{i\theta}$ equals $A_T^{(j)}(e^{i(\theta + \omega_j)})$. For each $j \in \{1, \dots, K\}$, Part A produces a degree-$s_j$ ($s_j \le 2\lceil\log_2 T\rceil$) rational filter $L_j(z)$ such that $\widetilde{L}_j(z) := L_j(e^{i\omega_j} z)$ satisfies $|A_T^{(j)}(e^{i(\theta + \omega_j)})| \le C_0 \kappa^2 |\widetilde{L}_j(e^{i\theta})|^2$ and $\|\widetilde{L}_j\|_{H^2}^2 = \|L_j\|_{H^2}^2 \le 4 \kappa^2 H_j$. Consider the strictly positive rational spectral density on $\mathbb{T}$:
$$
S(e^{i\theta}) := \sum_{j=1}^K |c_j| \, |\widetilde{L}_j(e^{i\theta})|^2 = \sum_{j=1}^K |c_j| \, |L_j(e^{i(\theta + \omega_j)})|^2.
$$
By the Fejér–Riesz rational spectral factorization theorem (equivalently, the stabilizing solution to the discrete algebraic Riccati equation for the stacked $K \times 1$ state-space realization of $\{\sqrt{|c_j|}\widetilde{L}_j\}$), $S(e^{i\theta}) = |L(e^{i\theta})|^2$ for a minimum-phase rational function $L(z)$ of McMillan degree $s \le \sum_{j=1}^K s_j \le 2K\lceil\log_2 T\rceil$. Then $\|L\|_{H^2}^2 = \sum_j |c_j| \|L_j\|_{H^2}^2 \le 4\kappa^2 \sum_j |c_j| H_j$, and by pointwise Cauchy–Schwarz:
$$
\frac{|A_T(e^{i\theta})|^2}{|L(e^{i\theta})|^2} = \frac{\left|\sum_{j=1}^K c_j A_T^{(j)}(e^{i(\theta + \omega_j)})\right|^2}{\sum_{j=1}^K |c_j| \, |L_j(e^{i(\theta + \omega_j)})|^2} \;\le\; \sum_{j=1}^K |c_j| \frac{|A_T^{(j)}(e^{i(\theta + \omega_j)})|^2}{|L_j(e^{i(\theta + \omega_j)})|^2},
$$
whose integral over $\mathbb{T}$ is at most $4 C_0^2 \kappa^2 \sum_j |c_j| H_j$, yielding $\|L_T\|_{2\to\infty}\|R_T\|_{1\to 2} \le 4 C_0 \kappa^2 \sum_{j=1}^K |c_j| H_j$ ($C'' = 4 C_0 \kappa^2 < 150$). For conjugate-closed real $A_T$, $S(e^{-i\theta}) = S(e^{i\theta})$ is even, so the unique outer/minimum-phase spectral factor $L(z)$ (normalized with $L(0) > 0$) satisfies $\overline{L(\bar{z})} = L(z)$ and hence has real Taylor coefficients. For an arbitrary decomposition of a real $A_T$, replacing $S$ by $S_{\text{sym}}(e^{i\theta}) = \frac{1}{2}(S(e^{i\theta}) + S(e^{-i\theta}))$ doubles the degree to $\le 4K\lceil\log_2 T\rceil$, preserves $\|L\|_{H^2}^2$, and increases $|A_T|^2 / S_{\text{sym}}$ by at most a factor of $2$ (contributing $\sqrt{2}$ to the cost bound).

*Proof of Part C.* For $W^{(w)}(z) = \frac{1 - z^w}{1 - z}$ and $\gamma = 1 - 1/w$, Step 2 (with $T$ replaced by $w$) gives $|W^{(w)}(e^{i\theta})| \le \frac{4\pi}{\sqrt{3}}|1 - \gamma e^{i\theta}|^{-1}$ for all $\theta \in [-\pi,\pi]$ (completely independent of $T$). Here $G(z) = (1 - \gamma z)^{-1/2}$ has explicit Euler/Beta density $d\nu(\lambda) = \frac{1}{\pi}\lambda^{-1/2}(\gamma-\lambda)^{-1/2} d\lambda$ on $(0, \gamma)$ with closed-form antiderivative $\frac{2}{\pi}\arcsin\sqrt{\lambda/\gamma}$, so Step 4 on the clipped dyadic partition of $[0, \gamma]$ yields $s \le 2\lceil\log_2 w\rceil$ poles strictly in $(0, \gamma)$ and cost $O(\int |1-\gamma e^{i\theta}|^{-1} d\theta) = O(\log w) = O(\gamma_2(W^{(w)}))$. $\blacksquare$

---

### Theorem 7 (Mode-I HODLR Upper Bound for Non-Toeplitz Low-State Workloads)
Let $A \in \mathbb{R}^{T\times T}$ be **any** (possibly non-Toeplitz) lower-triangular workload matrix of quasiseparable rank $q = \operatorname{qrank}(A)$ (for example, any time-varying DP-SGD workload with arbitrary learning-rate and momentum schedules). Combining dyadic HODLR decomposition with the standard $\gamma_2(B) \le \sqrt{\operatorname{rank}(B)}\|B\|_{1\to\infty}$ bound yields an **exact causal Mode-I multi-channel factorization** $A = LR$ with
$$
s(L) \le q \lceil \log_2 T \rceil, \qquad s(R) \le q \lceil \log_2 T \rceil,
$$
and factorization cost
$$
\|L\|_{2\to\infty}\|R\|_{1\to 2} \;\le\; \left(1 + \sqrt{q}\lceil \log_2 T \rceil\right) \|A\|_{1\to\infty} \;\le\; \left(1 + \sqrt{q}\lceil \log_2 T \rceil\right) \gamma_2(A).
$$
*(Note: Because of the $\sqrt{q}\log T$ factor, Theorem 7 is not $O(1)$-optimal; closing this gap for low-state workloads $q = O(\mathrm{polylog}\,T)$ remains open.)*

**Proof.**
Pad $T$ to the next power of $2$ (with zeros) and decompose $A$ into its diagonal $D = \operatorname{diag}(A)$ plus $\lceil\log_2 T\rceil$ dyadic HODLR levels: at level $\ell \in \{1, \dots, \lceil\log_2 T\rceil\}$, the strictly lower-triangular part partitions into $2^{\ell-1}$ disjoint square blocks $B_{\ell, m} = A_{[r_{\ell,m}, c_{\ell,m}]}$ of size $(T/2^\ell)\times(T/2^\ell)$. Each $B_{\ell,m}$ lies inside a strictly lower-left cut $A_{[k+1:T, 1:k]}$, so $\operatorname{rank}(B_{\ell,m}) \le q$.

*Lemma (Rank-$q$ John-Ellipsoid Factorization).* Every matrix $B \in \mathbb{R}^{n\times n}$ of rank $r \le q$ admits a rank-$r$ factorization $B = UV$ ($U \in \mathbb{R}^{n\times r}, V \in \mathbb{R}^{r\times n}$) with $\|U\|_{2\to\infty}\|V\|_{1\to 2} \le \sqrt{r}\|B\|_{1\to\infty}$. Indeed, write $B = XY$ ($X \in \mathbb{R}^{n\times r}, Y \in \mathbb{R}^{r\times n}$) and let $K_Y := \operatorname{conv}\{\pm y_j : j \in [n]\} \subset \mathbb{R}^r$. By John's theorem, there exists $G \in \mathrm{GL}_r(\mathbb{R})$ such that $B_2^r \subseteq G(K_Y) \subseteq \sqrt{r} B_2^r$. Setting $U := X G^{-1}, V := GY$ gives $\|V\|_{1\to 2} \le \sqrt{r}$ and, for every row $i$,
$$
\|u_i\|_2 = \sup_{\|w\|_2 \le 1} \langle x_i, G^{-1} w \rangle \le \sup_{w \in G(K_Y)} \langle x_i, G^{-1} w \rangle = \sup_{v \in K_Y} \langle x_i, v \rangle = \max_j |B_{i,j}| = \|B\|_{1\to\infty}.
$$

Rescale each block factor $(U_{\ell,m}, V_{\ell,m})$ so $\|U_{\ell,m}\|_{2\to\infty}, \|V_{\ell,m}\|_{1\to 2} \le q^{1/4} M^{1/2}$ where $M := \|A\|_{1\to\infty}$, and split the diagonal $D$ into $D_{L}, D_R$ with $\|D_L\|_{2\to\infty}, \|D_R\|_{1\to 2} \le M^{1/2}$. Assign the $r_{\ell,m} \le q$ intermediate channels of block $B_{\ell,m}$ to arrive at the boundary step $t_{\ell,m} := \max c_{\ell,m}$: during steps $c_{\ell,m}$, $R$ accumulates $V_{\ell,m} x_{c_{\ell,m}} \in \mathbb{R}^{r_{\ell,m}}$ (using $\le q$ state per level); at step $t_{\ell,m}$, noise $z_{\ell,m} \in \mathbb{R}^{r_{\ell,m}}$ is added; during steps $r_{\ell,m}$, $L$ holds $V_{\ell,m} x_{c_{\ell,m}} + z_{\ell,m} \in \mathbb{R}^{r_{\ell,m}}$ in state (using $\le q$ state per level) and outputs $U_{\ell,m}(\cdot)$. Across every cut $k \in \{1, \dots, T-1\}$, at most one block per level straddles $k$ in $R$ and at most one in $L$, so $s(L), s(R) \le q\lceil\log_2 T\rceil$. Each row of $L$ and column of $R$ participates in the diagonal plus at most one block per level, giving:
$$
\|L\|_{2\to\infty}^2 \le M + \lceil\log_2 T\rceil \sqrt{q} M, \qquad \|R\|_{1\to 2}^2 \le M + \lceil\log_2 T\rceil \sqrt{q} M.
$$
Since $M = \|A\|_{1\to\infty} \le \gamma_2(A)$, taking the product concludes the proof. $\blacksquare$

---

## 5. Numerical Verification Summary (`verify.py`)

All theorems and edge cases were verified numerically in [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-11/verify.py) (exit code 0, zero assertion failures):

1. **Test 1 (Theorem 1 — SISO & MIMO Minimal Realization):** Exact match $s_{\min} = \operatorname{qrank}(M)$ with online streaming reconstruction error $< 10^{-13}$ across Prefix ($s=1$), ExpDecay ($s=1$), SlidingWindow $w=8$ ($s=7$), BLT ($s=4$), random $q=3$ quasiseparable matrices ($s=3$), and a MIMO multi-output $R \in \mathbb{R}^{64\times 32}$ ($s=3$, reconstruction error $9.36\times 10^{-14}$).
2. **Test 2A (Theorem 3A — $0/1$ Toeplitz Separation $A^{(r)}$ & Analytic-Gradient L-BFGS-B Attack):**
   - Verified F3 on $P_2$: exact $\gamma_2(P_2) = 2/\sqrt{3} \approx 1.154701 < 1.2500$ (cost of $P_2^{1/2}$).
   - Verified exact permutation-reduction identity $\gamma_2(A_T^{(r)}) = \gamma_2(P_{T/r})$ to $<10^{-3}$.
   - Analytic-gradient L-BFGS-B over invertible $s$-state causal $L$ ($s = 2, r = 4$) strictly beats $L = I$ on every row while respecting the Mode-II lower bound across $T \in \{16, 32, 64, 128, 256\}$:
     - $T=64$: $\gamma_2 = 1.7045$, LB $= 1.4142$, L-BFGS-B $= 3.0630$ (vs. $L=I$ at $4.0000$);
     - $T=128$: $\gamma_2 = 1.9054$, LB $= 2.0000$, L-BFGS-B $= 4.2380$ (vs. $L=I$ at $5.6569$);
     - $T=256$: $\gamma_2 = 2.1114$, LB $= 2.8284$, L-BFGS-B $= 5.8693$ (vs. $L=I$ at $8.0000$).
   - **State threshold check:** On $A_{64}^{(4)}$, increasing $s$ from $2$ to $r = 4$ drops L-BFGS-B cost from $3.0630$ to **$1.7340$ ($1.017\times\gamma_2$)**, confirming the threshold at $s = r$ is sharp.
   - **Non-divisible $T$ check:** At $T = 100, r = 4, s = 2$ ($T_0 = 96$), LB $= 1.7321 \le$ L-BFGS-B $= 3.7559$.
   - Scaling $r \sim T^{1/3}, s = r/4$ up to $T = 16384$ ($r = 32, s = 8$): $\gamma_2 = 2.7465$ vs. proven LB $= 12.0000$ ($4.369\times$).
3. **Test 2B & 2B' (Theorem 3B — Exact $\gamma_2=1$ Block-LT & Repaired Universal $A_{\text{univ}}$):**
   - Certified $\gamma_2(A_{\text{block}}^{(r)}) = 1.0000$, $\gamma_F = 0.7071$ across $T \in \{16, \dots, 256\}$; at $T=128, r=8, s=4$: LB $= 1.4142$, explicit projection UB $= 2.5241$, L-BFGS-B $= 2.1275$ (vs. $L=I$ at $2.8284$).
   - Repaired exact-$T\times T$ $A_{\text{univ}}$ verified for $T \in \{128, 256, 300, 512\}$ (all divisibility assertions and $\gamma_2 = 1.0000$ certified); at $T = 256$ ($K = 3$, blocks $(r, B, T') \in \{(2,21,84),(4,10,80),(8,5,80)\}$), L-BFGS-B respects all simultaneous LBs across $s \in \{1, 2, 3, 4\}$ (e.g., $s=1$: LB $2.2913 \le 3.4051$; $s=4$: LB $1.1180 \le 1.9411$).
4. **Test 2C (Adversarial Biased Factorization Audit with $\sigma_{\varepsilon,\delta}$):** Analytic-gradient L-BFGS-B directly minimizing $\sigma\mathcal{E}_\infty(L, R) + \frac{1}{\sqrt{k}}\|\Delta_{21}\|_F$ over multi-channel causal $L$ ($s = 3$) and unconstrained non-causal $R$ on $A_{64}^{(8)}$ yielded zero violations:
   - $\sigma = 1.0$: LB $= 1.2500$, adversarial minimum $= 1.7304$ (margin $+0.4804$);
   - $\sigma = 0.5$: LB $= 0.6250$, adversarial minimum $= 0.9116$ (margin $+0.2866$).
5. **Test 3 (Theorem 4A — Banded vs. Clipped-Dyadic Stieltjes BLT on $P_T$ & Hierarchy Check):**
   - At $T = 256$: $\gamma_2 = 2.5327$; $b = 4$ LB $= 8.0000$; both $b$-banded $L$ and $b$-banded $R$ incur $8.9857$ ($3.55\times$); our closed-form clipped-dyadic Stieltjes BLT uses strictly **$s = 16 \le 2\lceil\log_2 256\rceil = 16$** poles in $(0, 1-1/T)$ and achieves **$2.9401$ ($1.161\times\gamma_2$)**.
   - Verified the Theorem 4(2) counterexample on $W_{32}^{(10)}$: $L=I$ ($s(L)=0$) has $s(R)=9$, and $R=I$ has $s(L)=9$.
6. **Test 4 (Theorem 6A — Actual Stieltjes Herglotz Contour Quadrature Construction, Zero Optimization):**
   - Exact contour-integrated Stieltjes weights $v_j = \nu(J_j)$ on the clipped dyadic partition ($s \le 2\lceil\log_2 T\rceil$ strictly, poles $< 1 - 1/T$) tested across $T \in \{16, 32, 64, 128, 200, 256\}$ (including non-power-of-2 $T = 200$):
     - At $T = 256$ ($s = 16 \le 16$): Prefix **$1.161\times$** ($\ell_\infty$), **$1.133\times$** (Frob); ExpDecay($0.95$) **$1.001\times$**, **$1.003\times$**; PolyDecay($0.5$) **$1.013\times$**, **$1.011\times$**; MultiScaleEMA **$1.013\times$**, **$1.008\times$**.
     - Across all 4 families and all $T$, $|L(e^{i\theta})|/|F(e^{i\theta})|^{1/2} \in [0.9553, 1.0238] \subset [0.528, 1.472]$ and $\gamma_2(A_T)/H_a \in [0.414, 0.583]$.
   - **100 random atomic completely monotone measures** (including atoms at $0$ and $1$, non-power-of-2 $T = 100$): $|L|/|F|^{1/2} \in [0.9215, 1.0905]$, $\max |A|/|F| = 2.063 \le 10.260$, $\max \text{cost}/H_a = 0.9845$ (zero violations).
   - Verified F6 scope exclusion: cumulative DP-SGD momentum ($\beta = 0.9$) has increasing weights $1, 1.9, 2.71, \dots$ and is not completely monotone.
7. **Test 5 (Theorem 6B — $K$-Frequency Modulated Workloads via Exact DARE Rational Spectral Factorization):**
   - Tested $K \in \{2, 3, 4\}$ real conjugate-closed workloads (cosine-modulated prefix, multi-component real, $A_{64}^{(4)}$) and random complex weights at $T = 64$: spectral match error $< 2\times 10^{-15}$, exact real factors for conjugate-closed inputs ($\text{imag} < 10^{-10}$), exact $\operatorname{qrank}(L_T) \le s_{\text{DARE}} \le 2K\lceil\log_2 T\rceil$, and $\text{cost}/\sum |c_j| H_j \in [0.442, 0.492]$.
   - Verified direct $L(z^r)$ construction on $A_{256}^{(8)}$: $\operatorname{qrank}(L) = 56 \le 80$, cost $2.2578$ ($1.185\times\gamma_2 = 1.9054$).
8. **Test 6 (Theorems 4B & 6C — Sliding Windows $W^{(w)}$ at $T = 256$):**
   - Exhaustively verified the repaired Theorem 4B(1) proof chain for **all** $1 \le n \le 200$ and **all** $0 \le s \le \lfloor n/2 \rfloor$.
   - At $w = 128$: $\gamma_2 = 2.7091$; Mode-II clipped-dyadic Stieltjes BLT uses strictly **$s(L) = 14 \le 2\lceil\log_2 128\rceil = 14$** noise state (independent of $T$; end-to-end exact state $w - 1 = 127$) and achieves **$3.2104$ ($1.185\times\gamma_2$)**, while Mode-I bias at $s = 4$ is $\ge 1.7950$ (theory LB $1.1344$).
9. **Test 7 (Theorem 7 — Non-Toeplitz Mode-I HODLR, Zero Slack):**
   - Converged Khachiyan ellipsoid rounding meets the exact Theorem 7 bound with zero $5\%$ slack across $T \in \{16, \dots, 256\}$: at $T = 256$, `CosineLR+VarMom` ($q=1$) achieves reconstruction error $1.95\times 10^{-14}$, $s(L)=s(R)=4 \le 8$, cost $5.0763 \le 9.9000$; `RandQuasisep(q=3)` achieves reconstruction error $1.57\times 10^{-13}$, $s(L)=11, s(R)=10 \le 24$, cost $14.3848 \le 47.2388$.

---

## 6. Self-Adversarial Audit & Open Directions

We stress-test our model, proofs, and assumptions for hidden loopholes and state precisely what remains open:

1. **Scope of the streaming model (linear & continuous nonlinear vs. arbitrary samplers):**
   - Every implemented streaming DP-MF noise correlator — BMF ($b$-banded $R$ or $L$), BLT / rational IIR filters (Dvijotham et al. `arXiv:2404.16706`; McKenna 2024; `arXiv:2405.15913`), Honaker / binary tree aggregation, and general time-varying linear recurrences — is an instance of Definition 1.1. By Remark 2.1 (Andersson–Yehudayoff `arXiv:2505.00181`, Lemma 7), Theorems 2 and 3 extend to all *continuous* (possibly nonlinear) online algorithms computing $z \mapsto Lz$ in $s$ real numbers of state.
   - **Boundary of model:** Our lower bounds are linear/continuous state-space bounds, **not** general information-theoretic lower bounds over arbitrary samplers of $\mathcal{N}(0, LL^\top)$. For example, storing a $128$-bit PRG seed and recomputing past Gaussian draws from scratch at step $t$ uses $O(1)$ space at the cost of $\Omega(T^2)$ time.
2. **Multi-channel noise ($m \gg T$) and non-causal $R$:**
   - Theorem 2 allows arbitrary multi-channel $L \in \mathbb{R}^{T\times m}$ (unbounded fresh Gaussian coordinates per step) and completely unconstrained (even non-causal) $R \in \mathbb{R}^{m\times T}$. Causality is used *solely* on $L$.
3. **Biased mechanisms ($\widetilde{A} = LR \ne A$) and privacy noise multiplier $\sigma_{\varepsilon,\delta}$:**
   - Theorem 2 yields $\sigma_{\varepsilon,\delta}\mathcal{E}_\infty(L, R) + 2\max_{x\in\{0,1\}^T}\|(A-LR)x\|_\infty \ge \min(1, \sigma_{\varepsilon,\delta})(1 - s/r)_+ \sqrt{T/(2r)}$. In the privacy-preserving regime $\sigma_{\varepsilon,\delta} = \Omega(1)$ (or generally with the $\min(1, \sigma_{\varepsilon,\delta})$ factor), biased mechanisms on binary streams cannot beat $\Omega(\min(1, \sigma_{\varepsilon,\delta})\sqrt{T/s})$.
4. **Streamability of the counterexample and open problems:**
   - **Low-state workloads ($s(A) = O(\mathrm{polylog}\,T)$):** Our counterexample $A^{(r)}$ has $\operatorname{qrank}(A^{(r)}) = r \gg \mathrm{polylog}\,T$. Whether every workload with $s(A) = O(\mathrm{polylog}\,T)$ (including arbitrary non-Toeplitz $q = 1$ workloads) admits an $O(1)$-optimal $O(\mathrm{polylog}\,T)$-state factorization remains **open** (Theorem 7 gives $O(\sqrt{q}\log T)\cdot\gamma_2(A)$).
   - **Sharp constant-factor BLT optimality:** Theorem 6A proves $O(1)\cdot\gamma_2(A_T)$ with explicit constant $C' \le 1600$ (empirically $\sim 1.0\text{–}1.2\times$). Resolving whether $O(\log T)$ buffers achieve the sharp constant $\frac{1}{\pi}\ln T + O(1)$ (Conjecture 9.1 of `arXiv:2404.16706`; Question 5.10 of `arXiv:2506.08201`) remains **open**.
   - **Increasing workloads (e.g., cumulative DP-SGD momentum) and algorithmic approximation:** Extending Theorem 6A beyond completely monotone (decreasing) Toeplitz weights to increasing rational workloads such as cumulative momentum, and designing polynomial-time $O(1)$-approximation algorithms for $\gamma_2^{(s)}(A)$ given an arbitrary input $A$ and state budget $s$, remain open algorithmic directions.

---

## References

- **Andersson, J. D., & Yehudayoff, A. (2025).** *On the Space Complexity of Online Convolution.* `arXiv:2505.00181`. (Lemmas 1 & 7: Mode-I rank inequality and Borsuk–Ulam Hankel-rank lower bound for continuous online algorithms.)
- **Dvijotham, K., McMahan, H. B., Pillutla, K., Steinke, T., & Thakurta, A. (2024).** *Efficient and Near-Optimal Noise Generation for Streaming Differential Privacy.* `arXiv:2404.16706`. (BLT mechanisms, $O(\log^2 T)$ additive-error and $\tilde{O}(\log T)$ non-Toeplitz $(1+o(1))$ bounds for prefix sums, and Conjecture 9.1.)
- **Streaming Linear Operators (2024).** `arXiv:2405.15913`, Definition D.1 ($b$-buffer Streaming Linear Operators).
- **Henzinger, M., Upadhyay, J., & Upadhyay, S. (2023).** *A Unifying Framework for Differentially Private Sums under Continual Observation.* `arXiv:2307.08970`. ($\gamma_2$ bounds for monotone Toeplitz workloads, exponential/polynomial decay, and sliding windows.)
- **DP-MF Survey (2025).** `arXiv:2506.08201` (§2: banded Toeplitz $\sqrt{T/b}$ behavior; Question 5.10: sharp constant-factor buffer complexity).
- **McKenna, R. (2024).** *Scaling up the Banded Matrix Factorization Mechanism for Differentially Private ML.* (Banded Matrix Factorization / BMF vs. BLT.)
- **Kalinin, N., & Lampert, C. H. (2024).** *Banded Square Root Matrix Factorization for Differentially Private Model Training.* (BMF and cumulative DP-SGD momentum workloads.)
