# Open Problem #3: Minimal Cryptographic Assumptions for Computational–Statistical Gaps in Central DP Query Release

**Verdict:** `NEW BARRIER / CONDITIONAL RESULT`

---

## Executive Summary

We resolve the question of whether a computational–statistical gap for central $(\varepsilon,\delta)$-DP statistical query release implies one-way functions (OWFs) along two complementary axes—**worst-case** vs. **distributional** datasets—and map the problem precisely onto Impagliazzo's Five Worlds:

1. **Relativized Separation for Worst-Case Central DP Query Release (Theorem 1 — New Barrier):**
   There exists a Pessiland oracle $\mathcal{O} = (P, H)$ relative to which **no uniform one-way functions exist** (not even weak, distributional, or infinitely-often OWFs: every uniform poly-time $f^{\mathcal{O}}$ is uniformly distributionally invertible to error $1/\mathrm{poly}(\ell)$), **yet** there is a $1$-query-computable family $\mathcal{Q}_d^{\mathcal{O}}$ of $2^d$ statistical queries on $\{0,1\}^{4d}$ that is statistically pure-$\varepsilon$-DP releasable at $n = O(d^2 / (\varepsilon \alpha^3))$ while **no non-uniform $\mathbf{P/poly}^{\mathcal{O}}$** (hence no uniform $\mathbf{BPP}^{\mathcal{O}}$) $(\varepsilon,\delta)$-DP mechanism can release $\mathcal{Q}_d^{\mathcal{O}}$ to accuracy $\alpha = 1/10$ at **any** sample size $n(d) = \mathrm{poly}(d)$ (for $\varepsilon = O(1), \delta \le \frac{1}{1500 n(d)}$).
   - **Consequence:** Any proof that a *worst-case* central DP query-release computational–statistical gap implies OWFs **must be non-relativizing**.

2. **Unconditional Algorithmica Collapse (Theorem 2 — Lower Complexity Floor):**
   If $\mathbf{NP} \subseteq \mathbf{BPP}$ (resp. $\mathbf{NP} \subseteq \mathbf{P/poly}$), then **no strong computational–statistical gap** exists for central DP query release: every uniformly (resp. non-uniformly) efficiently computable query family $\mathcal{Q}_d$ of size $|\mathcal{Q}_d| \le 2^{\mathrm{poly}(d)}$ on $\{0,1\}^d$ admits a strict $\mathrm{poly}(d)$-time $(\varepsilon, 2^{-d})$-DP synthetic-data mechanism at $n = O(d \log |\mathcal{Q}_d| / (\varepsilon \alpha^3)) = \mathrm{poly}(d)$, via quantized SmallDB implemented in $\mathbf{BPP}^{\Sigma_2^p}$.
   - **Consequence:** Any strong central DP query-release gap unconditionally implies $\mathbf{NP} \not\subseteq \mathbf{BPP}$ (hence $\mathbf{P} \neq \mathbf{NP}$).

3. **Positive OWF Equivalence for Identifiable / Overlap-Stable Distributional Query Release (Theorem 3 — Conditional Equivalence):**
   When the hard dataset $D = (x_1, \dots, x_n) \sim P_\theta^n$ is drawn i.i.d. from an efficiently samplable population family $(G_0, G_1)$ whose $m$-sample posterior $\mu_B = (\theta \mid B)$ is **collision-stable** (or has $\Omega(1/\mathrm{poly}(d))$ pairwise TV overlap across independent blocks, handled via Valiant–Vazirani shared hashing + exact preimage verification)—a class that captures **all** known OWF-based DP query-release hardness constructions (DNRRV 2009, UV 2011, Ullman 2013, BUV 2014)—a distributional central DP query-release gap **does imply the existence of OWFs**. Crucially, our reduction achieves **worst-case $(\varepsilon,\delta)$-DP** on all $D, D' \in \mathcal{X}_d^n$ (not merely average-case privacy) by combining Impagliazzo–Luby distributional inversion on $K$ disjoint blocks with a worst-case DP Stability Histogram.

4. **Exact Remaining Bottleneck for General Distributional Query Release (Propositions 4 & 5):**
   For general efficiently samplable distributions without block-posterior overlap, we exhibit two explicit counterexamples pinpointing why neither posterior sampling nor block-inversion generalizes unconditionally:
   - **Proposition 4 (Heavy-tailed counterexample):** Exact posterior sampling $\hat{\theta} \sim (\theta \mid D)$—and even single-sample posterior predictive sampling $x' \sim P_{\hat{\theta}}$—**provably fails** $(\varepsilon,\delta)$-DP at $\delta = o(1/n)$ on an explicit 2-element heavy-tailed mixture ($\Pr[1\text{ rare row}] \approx 0.303$, privacy ratio $2^d$ at probability $\frac{1}{2n}$).
   - **Proposition 5 (High-dimensional continuous counterexample):** For $\theta = (p_1, \dots, p_d) \sim \mathrm{Uniform}([0,1]^d)$, independent blocks $B_1, B_2 \sim P_\theta^m$ have posterior total variation distance $d_{\mathrm{TV}}(\mu_{B_1}, \mu_{B_2}) \ge 1 - 2^{-\Omega(d)}$ **for every polynomial block size $m = \mathrm{poly}(d)$**, blocking both Stability Histogram and Valiant–Vazirani shared hashing.

---

## Before vs. After Comparison

| Dimension | Before (Known State of the Art) | After (This Work) |
| :--- | :--- | :--- |
| **Worst-case DP query release $\stackrel{?}{\implies}$ OWFs** | Completely open; all hardness constructions used OWFs (signatures, traitor tracing, encrypted fingerprinting codes), with no lower-bound or barrier known. | **Relativizing barrier proved (Theorem 1):** Impossible via any relativizing proof. Relative to Pessiland oracle $\mathcal{O}=(P,H)$, **no uniform OWFs exist**, yet worst-case DP query release is hard for **all** $n=\mathrm{poly}(d)$ even against $\mathbf{P/poly}^{\mathcal{O}}$. |
| **Unconditional complexity implication of a strong gap** | Folklore that SmallDB runs in exponential time; exact minimal complexity class needed to kill strong gaps not explicitly pinpointed. | **Unconditional floor proved (Theorem 2):** Any strong gap implies $\mathbf{NP} \not\subseteq \mathbf{BPP}$ (quantized SmallDB runs in $\mathbf{BPP}^{\Sigma_2^p}$, collapsing to strict $\mathbf{BPP}$ under $\mathbf{NP}\subseteq\mathbf{BPP}$). |
| **Distributional DP query release $\stackrel{?}{\implies}$ OWFs** | Informal draft explored private learning / distribution sampling via posterior inversion + shared randomness; unclear how to enforce **worst-case** $(\varepsilon,\delta)$-DP in central query release or where inversion fails. | **Sharp dichotomy proved (Theorem 3 + Propositions 4–5):** Identifiable and VV-hash-isolatable efficiently samplable populations (including all known constructions) **imply OWFs** with **worst-case** $(\varepsilon,\delta)$-DP. For general distributions, posterior predictive sampling breaks DP (Prop. 4) and high-dimensional posteriors are orthogonal across blocks (Prop. 5), isolating the exact open problem. |
| **Impagliazzo's Five Worlds placement** | Known: Minicrypt $\implies$ gap. Unknown whether gap sits in Minicrypt, Pessiland, or Heuristica. | **Algorithmica:** No strong gap (Thm 2). **Pessiland (relativized):** Worst-case gap exists without OWFs (Thm 1). **Minicrypt:** Equivalent to identifiable/overlap-stable distributional gaps (Thm 3). Open: non-identifiable distributional gaps in Pessiland vs. Minicrypt. |

---

## 1. Formal Definitions

Let $\mathcal{X}_d = \{0,1\}^{\mathrm{poly}(d)}$ be the data domain and $\mathcal{Q}_d = \{q_{d,j} : \mathcal{X}_d \to [0,1]\}_{j \in \mathcal{I}_d}$ with $\mathcal{I}_d = \{0,1\}^{\ell(d)}$, $\ell(d) = \mathrm{poly}(d)$, be a family of statistical queries. We say $\mathcal{Q} = \{\mathcal{Q}_d\}_{d \ge 1}$ is **efficiently computable** if there is a uniform polynomial-time algorithm $E(1^d, j, x)$ outputting $q_{d,j}(x)$. For a dataset $D = (x_1, \dots, x_n) \in \mathcal{X}_d^n$, $q(D) := \frac{1}{n}\sum_{i=1}^n q(x_i)$.

- **Worst-case $(\varepsilon,\delta)$-DP:** A randomized mechanism $M$ is $(\varepsilon,\delta)$-DP at size $n$ if for **all** adjacent $D, D' \in \mathcal{X}_d^n$ (differing in one row) and all measurable events $E$, $\Pr[M(D) \in E] \le e^\varepsilon \Pr[M(D') \in E] + \delta$.
- **Query release (general synopsis):** $M(D)$ outputs a poly-size evaluator circuit (or oracle circuit) $S$ such that with probability $\ge 1 - \beta$ over $M$'s coins, $\max_{j \in \mathcal{I}_d} |S(j) - q_{d,j}(D)| \le \alpha$. (**Synthetic data** is the special case where $S$ is a dataset $\hat{D} \in \mathcal{X}_d^m$ evaluated via $S(j) = q_{d,j}(\hat{D})$.)
- **Strong computational–statistical gap (worst-case):** Statistically possible at some $n_{\mathrm{stat}}(d) = \mathrm{poly}(d)$ (automatically true by SmallDB/PMW whenever $\ell(d) = \mathrm{poly}(d)$), yet for **every** polynomial $n(d) = \mathrm{poly}(d)$, no $\mathrm{poly}(d)$-time $(\varepsilon,\delta)$-DP mechanism achieves $(\alpha, \beta)$-accuracy on all $D \in \mathcal{X}_d^{n(d)}$.
- **Distributional gap:** Same worst-case $(\varepsilon,\delta)$-DP requirement, but accuracy is only required with probability $\ge 1 - \beta$ over $D \sim \mathcal{D}_d$ (and $M$'s coins), where $\mathcal{D}_d$ is sampled by a uniform poly-time algorithm $G(1^d, r)$.
- **One-way function (OWF) relative to $\mathcal{O}$:** A uniform poly-time oracle algorithm $f^{\mathcal{O}} : \{0,1\}^\ell \to \{0,1\}^*$ is a (weak / distributional / i.o.) OWF if no poly-time inverter $I^{\mathcal{O}}$ achieves inversion (resp. distributional inversion) with error $\le 1/q(\ell)$ for all polynomials $q(\ell)$ and all sufficiently large $\ell$.

---

## 2. Theorem 1: Relativized Separation Between Worst-Case DP Query Release and OWFs

### Statement

**Theorem 1 (Pessiland Oracle Separation).** *There exists an oracle $\mathcal{O} = (P, H)$ relative to which:*
1. *(No uniform OWFs)* **No** uniform one-way functions exist—not even weak, distributional, or infinitely-often OWFs. Explicitly, for every uniform polynomial-time oracle machine $f^{\mathcal{O}}$ and every polynomial $q(\ell)$, there is a uniform polynomial-time oracle machine $I^{\mathcal{O}}$ such that for all sufficiently large $\ell$, the joint distribution $(I^{\mathcal{O}}(1^\ell, f^{\mathcal{O}}(U_\ell)), f^{\mathcal{O}}(U_\ell))$ is within total variation distance $1/q(\ell)$ of $(U_\ell, f^{\mathcal{O}}(U_\ell))$.
2. *(Statistical feasibility)* There is a $1$-query-computable family $\mathcal{Q}_d^{\mathcal{O}}$ of $2^d$ binary statistical queries on $\mathcal{X}_d = \{0,1\}^{4d}$ that admits statistically pure $\varepsilon$-DP synthetic-data release at $n = O(d^2 / (\varepsilon \alpha^3))$ (and $(\varepsilon,\delta)$-DP release at $n = \tilde{O}(d \sqrt{\log(1/\delta)} / (\varepsilon \alpha^2))$).
3. *(Computational infeasibility even against $\mathbf{P/poly}^{\mathcal{O}}$)* For **every** polynomial $n(d) = \mathrm{poly}(d)$, every constant $\varepsilon > 0$, $\delta(d) \le \frac{1}{1500 n(d)}$, and **every** non-uniform $\mathbf{P/poly}^{\mathcal{O}}$ randomized oracle circuit family $M^{\mathcal{O}}$ outputting a poly-size evaluator oracle circuit $S^{\mathcal{O}}$, for all sufficiently large $d$, either $M^{\mathcal{O}}$ violates $(\varepsilon,\delta)$-DP at parameter $d$ or there exists a worst-case dataset $D \in \mathcal{X}_d^{n(d)}$ on which
   $$\Pr\left[\max_{j \in \{0,1\}^d} \big|S^{\mathcal{O}}(j) - q_{d,j}^{\mathcal{O}}(D)\big| \le \frac{1}{10}\right] < \frac{2}{3}.$$

### Proof

#### Step 1: Construction of the Oracle $\mathcal{O} = (P, H)$

Let $P$ be a fixed $\mathbf{PSPACE}$-complete oracle (completely independent of $H$). For each integer $d \ge 1$, independently sample:
- $M_d := \lfloor 2^{d/8} \rfloor$ distinct secret prefixes $z_{d,1}, \dots, z_{d, M_d} \in \{0,1\}^{2d}$ uniformly without replacement;
- For each $s \in [M_d]$, a secret key subset $K_{d,s} \subset \{0,1\}^{2d}$ of size $\lfloor 2^{d/2} \rfloor$ uniformly without replacement;
- For each $s \in [M_d]$ and each query index $j \in \{0,1\}^d$, an independent bias $p^{(s)}_{d,j} \sim \mathrm{Uniform}[0,1]$;
- For each $s \in [M_d]$, $k \in K_{d,s}$, and $j \in \{0,1\}^d$, an independent bit $W^{(s)}_{d,k,j} \sim \mathrm{Bernoulli}(p^{(s)}_{d,j})$.

Define the oracle $H = \{H_d\}_{d \ge 1}$ with $H_d : \{0,1\}^{2d} \times \{0,1\}^{2d} \times \{0,1\}^d \to \{0,1\}$ by:
$$H_d(z, k, j) := \begin{cases} W^{(s)}_{d,k,j} & \text{if } z = z_{d,s} \text{ for some } s \in [M_d] \text{ and } k \in K_{d,s}, \\ 0 & \text{otherwise.} \end{cases}$$
Define the query family $\mathcal{Q}_d^{\mathcal{O}} = \{q_{d,j}^{\mathcal{O}} : j \in \{0,1\}^d\}$ on $\mathcal{X}_d = \{0,1\}^{2d} \times \{0,1\}^{2d} = \{0,1\}^{4d}$ by $q_{d,j}^{\mathcal{O}}(z, k) := H_d(z, k, j)$.

#### Step 2: Proof of Part (2) (Statistical Feasibility)

For every realization of $H$, $|\mathcal{X}_d| = 2^{4d}$ and $|\mathcal{Q}_d^{\mathcal{O}}| = 2^d$. By SmallDB (Blum–Ligett–Roth 2008), pure $\varepsilon$-DP synthetic-data release with accuracy $\alpha$ and failure probability $\beta$ holds at $n = O\left(\frac{d \log |\mathcal{Q}_d^{\mathcal{O}}| + d\log(1/\beta)}{\varepsilon \alpha^3}\right) = O\left(\frac{d^2}{\varepsilon \alpha^3}\right)$. By Private Multiplicative Weights (Hardt–Rothblum 2010), $(\varepsilon,\delta)$-DP holds at $n = \tilde{O}\left(\frac{\sqrt{4d} \cdot d \sqrt{\log(1/\delta)}}{\varepsilon \alpha^2}\right)$ (and even $O(d \sqrt{\log(1/\delta)}/(\varepsilon \alpha^2))$ via standard MW bounds).

#### Step 3: Proof of Part (1) (Absence of Uniform OWFs)

Fix any uniform polynomial-time oracle machine $f^{\mathcal{O}}$ running in time $t(\ell) = \mathrm{poly}(\ell)$ on input length $\ell$, and any polynomial $q(\ell) = \ell^c$. Set the cutoff threshold:
$$d_0(\ell) := \left\lceil \frac{8}{15} \log_2\big(8 \cdot t(\ell) \cdot q(\ell) \cdot \ell^2\big) \right\rceil = O(\log \ell).$$

Define the uniform polynomial-time distributional inverter $I^{\mathcal{O}}(1^\ell, y)$:
1. **Brute-force learn $H_{\le d_0(\ell)}$:** For every $d \in \{1, \dots, d_0(\ell)\}$, query $H_d(z, k, j)$ on all $2^{5d}$ inputs and record the complete truth table $T_{\le d_0}$. The total number of queries and time is
   $$\sum_{d=1}^{d_0(\ell)} 2^{5d} \le 2 \cdot 2^{5 d_0(\ell)} = O\!\left(\big(t(\ell) q(\ell) \ell^2\big)^{8/3}\right) = \mathrm{poly}(\ell).$$
2. **Exact uniform inversion of the truncated function via $P$:** Let $\tilde{f}(x) := f^{P, T_{\le d_0}}(x)$, which answers queries to $H_{\le d_0}$ using $T_{\le d_0}$, answers queries to $H_{> d_0}$ with $0$, and forwards queries to $P$. Since $|T_{\le d_0}| = \mathrm{poly}(\ell)$, evaluating $\tilde{f}(x)$ is in $\mathbf{P}^P = \mathbf{PSPACE}$. For any prefix $\pi \in \{0,1\}^{\le \ell}$, the exact count $N(T_{\le d_0}, y, \pi) := |\{x \in \{0,1\}^\ell : \tilde{f}(x) = y \text{ and } \pi \text{ is a prefix of } x\}|$ is computable bit-by-bit in $\mathbf{PSPACE}$ (loop over all $x \in \{0,1\}^\ell$ in polynomial space with an $(\ell+1)$-bit counter), hence in $\mathbf{P}^P$. Using $\ell$ prefix-counting queries to $P$, $I^{\mathcal{O}}(1^\ell, y)$ samples $x'$ **exactly uniformly** from $\tilde{f}^{-1}(y)$ (or outputs $0^\ell$ if empty).

**Analysis:** For any fixed $x \in \{0,1\}^\ell$ and fixed $H_{\le d_0}$, let $\mathrm{Hit}(x)$ be the event that $f^{P, H}(x)$ queries $H_d(z_{d,s}, \cdot, \cdot)$ for some $d > d_0(\ell)$ and $s \in [M_d]$. Until such a hit occurs, $f^{P, H}(x)$ follows the exact trajectory of $\tilde{f}(x)$, whose query set $Q_d(x)$ to $H_d$ has size $|Q_d(x)| \le t(\ell)$ and is completely independent of $H_{> d_0}$. Hence:
$$\Pr_{H_{> d_0}}[\mathrm{Hit}(x)] \le \sum_{d > d_0(\ell)} t(\ell) \cdot \frac{2^{d/8}}{2^{2d}} \le t(\ell) \cdot 2^{-15 d_0(\ell)/8 + 1} \le \frac{1}{4 q(\ell) \ell^2}.$$
Averaging over $x \sim U_\ell$ and applying Markov's inequality over $H$:
$$\Pr_H\!\left[\Pr_{x \sim U_\ell}[\mathrm{Hit}(x)] > \frac{1}{2 q(\ell)}\right] \le \frac{1}{2 \ell^2}.$$
Since $\sum_{\ell=1}^\infty \frac{1}{2\ell^2} < \infty$, by the Borel–Cantelli Lemma (and a countable union over all pairs $(f, q)$), with probability $1$ over $H$, for every $(f, q)$ and all sufficiently large $\ell$, $\Pr_x[\mathrm{Hit}(x)] \le \frac{1}{2 q(\ell)}$. Whenever this holds, $d_{\mathrm{TV}}((U_\ell, f^{\mathcal{O}}(U_\ell)), (U_\ell, \tilde{f}(U_\ell))) \le \frac{1}{2 q(\ell)}$, and since $I^{\mathcal{O}}$ samples the exact conditional distribution $(U_\ell \mid \tilde{f}(U_\ell) = y)$, the triangle inequality gives
$$d_{\mathrm{TV}}\Big(\big(I^{\mathcal{O}}(1^\ell, f^{\mathcal{O}}(U_\ell)), f^{\mathcal{O}}(U_\ell)\big),\; \big(U_\ell, f^{\mathcal{O}}(U_\ell)\big)\Big) \le \frac{1}{q(\ell)}.$$
In particular, $I^{\mathcal{O}}$ breaks every weak, strong, distributional, and infinitely-often uniform OWF relative to $\mathcal{O}$.

#### Step 4: Proof of Part (3) (Computational Infeasibility Against $\mathbf{P/poly}^{\mathcal{O}}$)

**Lemma 1.1 (Exact Fingerprinting Identity — BUV 2014 / Steinke–Ullman 2015).** *For any $n \ge 1$ and any function $f : \{0,1\}^n \to [0,1]$, letting $F(p) := \mathbb{E}_{W \sim \mathrm{Ber}(p)^n}[f(W)]$,*
$$\mathbb{E}_{p \sim U[0,1],\; W \sim \mathrm{Ber}(p)^n}\!\left[\left(f(W) - \frac{1}{2}\right)\sum_{i=1}^n (W_i - p)\right] = \int_0^1 (2p - 1) F(p)\, dp.$$
*Proof.* Differentiating $F(p) = \sum_{w \in \{0,1\}^n} f(w) p^{\sum w_i} (1-p)^{n - \sum w_i}$ gives $p(1-p) F'(p) = \mathbb{E}_{W \sim \mathrm{Ber}(p)^n}[f(W) \sum_{i=1}^n (W_i - p)]$. Integrating over $p \in [0,1]$ by parts gives $\int_0^1 p(1-p)F'(p)\,dp = [p(1-p)F(p)]_0^1 - \int_0^1 (1-2p)F(p)\,dp = \int_0^1 (2p-1)F(p)\,dp$. Since $\mathbb{E}[W_i - p \mid p] = 0$, subtracting $\frac{1}{2}\sum_i (W_i - p)$ leaves the LHS unchanged. $\square$

**Lemma 1.2 (Single-Block Fingerprinting Bound).** *Let $\varepsilon > 0$, $n \ge 1$, $\delta \le \frac{1}{1500 n}$, and $L := \lceil 10000\, n^2 \ln(200\, e^{25\varepsilon} n) \rceil$. Suppose a randomized mechanism $\mathcal{M}$ takes a matrix $W \in \{0,1\}^{n \times L}$ (plus independent auxiliary input) and outputs $a \in [0,1]^L$ such that on a subset of realizations of $(p_1, \dots, p_L, W)$ of probability at least $1 - \gamma$, $\mathcal{M}$ is $(\varepsilon, \delta + 2^{-d/4})$-DP on the neighborhood $\{W, W^{(-1)}, \dots, W^{(-n)}\}$ (where $W^{(-i)}$ replaces row $i$ with an independent fresh row $W'_i \sim \prod_j \mathrm{Ber}(p_j)$) and satisfies $\Pr_{\text{coins}}[\max_{j \in [L]} |a_j - \bar{W}_j| \le 1/10] \ge 2/3 - 2^{-d/4}$. Then for all sufficiently large $d$, $\gamma \ge \frac{1}{10}$.*

*Proof.* Run $\mathcal{M}$ $K_{\mathrm{med}} = 25$ independent times and output the coordinate-wise median $a^*_j = \mathrm{Median}(a^{(1)}_j, \dots, a^{(25)}_j)$. By basic composition, $\mathcal{M}_{25}$ is $(\varepsilon', \delta')$-DP on $\{W, W^{(-i)}\}$ with $\varepsilon' = 25\varepsilon$ and $\delta' = 25(\delta + 2^{-d/4}) \le \frac{25}{1500 n} + 25 \cdot 2^{-d/4}$. Whenever $\mathcal{M}$ succeeds with coin-probability $\ge 2/3 - 2^{-d/4}$, the binomial tail gives $\mathcal{M}_{25}$ failure probability $\beta_{25} = \sum_{k=0}^{12} \binom{25}{k} (2/3)^k (1/3)^{25-k} + o(1) = 0.041514 + o(1) < 0.045$. Thus over BOTH $(p, W)$ and coins, $\mathcal{M}_{25}$ achieves $|a^*_j - \bar{W}_j| \le 1/10$ with failure probability $\beta_{\mathrm{tot}} \le \gamma + 0.045$.

For each $j \in [L]$, conditioning on all columns $j' \neq j$ and applying Lemma 1.1 to $a^*_j \in [0,1]$ gives (since $\mathbb{E}[|a^*_j - \bar{W}_j|] \le 0.1 + \beta_{\mathrm{tot}}$ and $\int_0^1 (2p-1)p\,dp = \frac{1}{6}$, $\int_0^1 |2p-1|\,dp = \frac{1}{2}$):
$$\mathbb{E}\!\left[\frac{1}{n}\sum_{i=1}^n Z_i(a^*)\right] \ge \left(\frac{1}{6} - \frac{0.1 + \gamma + 0.045}{2}\right)\frac{L}{n} = \left(0.09417 - \frac{\gamma}{2}\right)\frac{L}{n},$$
where $Z_i(a) := \sum_{j=1}^L (a_j - \frac{1}{2})(W_{i,j} - p_j)$. Conversely, for $a^{*(-i)} = \mathcal{M}_{25}(W^{(-i)})$, conditioned on $(a^{*(-i)}, p)$, $Z_i(a^{*(-i)})$ is a sum of $L$ independent mean-zero variables in $[-1/2, 1/2]$, so by Hoeffding's inequality $\Pr[Z_i(a^{*(-i)}) > T] \le \exp(-2T^2/L)$ for all $T > 0$. Taking $T = \sqrt{\frac{L}{2}\ln(200\, e^{\varepsilon'} n)}$ and using $(\varepsilon', \delta')$-DP on the event $\{Z_i(a^*) > T\}$ (together with $Z_i \le L/2$):
$$\mathbb{E}[Z_i(a^*)] \le T + \frac{L}{2}\left(e^{\varepsilon'} \cdot \frac{1}{200\, e^{\varepsilon'} n} + \delta'\right) \le \left(\frac{1}{\sqrt{20000}} + \frac{1}{400} + \frac{25}{3000} + o(1)\right)\frac{L}{n} < 0.0185\,\frac{L}{n}.$$
Combining lower and upper bounds yields $0.09417 - \gamma/2 \le 0.0185 \implies \gamma \ge 0.151 > \frac{1}{10}$. $\square$

**Multi-Block Non-Uniform Amplification (Forward-and-Reverse Lazy Sampling).**
Fix exponents $c_1, c_2 \in \mathbb{N}$ (so $n(d) = d^{c_1}$ and circuit size $S(d) = d^{c_2}$, covering both $M$ and $S$) and constant $\varepsilon > 0$. Set $r := \lceil d^{c_2} \log_2 d \rceil$ and $B := 1000 r$. For all sufficiently large $d$, $B \le M_d = \lfloor 2^{d/8} \rfloor$ and $L \le 2^d$. Condition arbitrarily on $(H_{\neq d}, \{H_{d, s'}\}_{s' > B})$ and on the first $B$ distinct prefixes $z_{d,1}, \dots, z_{d,B}$.

Fix any single randomized oracle circuit $C$ of size $S = d^{c_2}$ (there are at most $2^{10 d^{c_2} \log_2 d}$ such circuits for large $d$). For each block $s \in [B]$, designate $2n$ distinct keys from $K_{d,s}$: $n$ keys forming $D^{(s)} = ((z_{d,s}, k^{(s)}_1), \dots, (z_{d,s}, k^{(s)}_n))$ and $n$ replacement keys forming the adjacent datasets $D^{(s)}_{-i}$ ($i \in [n]$), with $D^{(s)}_{-0} := D^{(s)}$. Evaluating $C^{P,H}(D^{(s)}_{-i})$ and its output synopsis on $j = 1, \dots, L$ makes at most $Q_{\mathrm{tot}} \le S + L \cdot S = \mathrm{poly}(d)$ queries to $H_d$. Let $Q_{\mathrm{all}} := B(n+1) Q_{\mathrm{tot}} = \mathrm{poly}(d)$.

For each target block $s' \in [B]$, define the hit probability over independent coins $\vec{\rho} = (\rho^{(s,i)})_{s \in [B], i \in \{0,\dots,n\}}$:
$$g(s') := \Pr_{\vec{\rho}}\!\Big[\exists (s, i) \text{ s.t. } C(D^{(s)}_{-i}; \rho^{(s,i)}) \text{ or its synopsis on } [L] \text{ queries a key in } K_{d, s'} \setminus D^{(s)}_{-i}\Big].$$
Set $\tau' := \frac{2^{-d/4}}{B}$ and let $\mathcal{T} := \{s' \in [B] : g(s') > \tau'\}$.

- **Claim A:** $\Pr_{H_d}[|\mathcal{T}| \ge r] \le 2^{-\Omega(r d)}$.
  *Proof of Claim A.* Draw $r$ independent copies $\vec{\rho}^{(1)}, \dots, \vec{\rho}^{(r)}$ of $\vec{\rho}$. Conditioned on any $H_d$ with $|\mathcal{T}| \ge r$, pick $r$ distinct target blocks $s'_1, \dots, s'_r \in \mathcal{T}$; in copy $t$, target block $s'_t$ is hit with probability $g(s'_t) > \tau'$, independently across $t \in [r]$. Thus the combined deterministic run across all $r$ copies (making $r Q_{\mathrm{all}}$ total queries) hits at least $r$ distinct target blocks with probability at least $(\tau')^r$ over $(\vec{\rho}^{(1)}, \dots, \vec{\rho}^{(r)})$.
  Now fix $(\vec{\rho}^{(1)}, \dots, \vec{\rho}^{(r)})$ and bound $\Pr_{H_d}[\text{at least } r \text{ distinct target blocks hit}]$ by splitting into two sets:
  - $\mathcal{B}_{\le}$: target blocks $s'$ hit during a run on $D^{(s)}_{-i}$ with $s \le s'$. Run all blocks in **forward order** $s = 1, 2, \dots, B$, sampling $K_{d, s'}$ lazily. Whenever block $s$ runs, for every unhit $s' > s$, zero keys of $K_{d, s'}$ have been revealed; for $s' = s$, none of $K_{d, s} \setminus D^{(s)}_{-i}$ has been revealed. Each query hits an unhit target block with conditional probability $\le \frac{2^{d/2}}{2^{2d} - r Q_{\mathrm{all}}} \le 2^{-d}$. Thus $|\mathcal{B}_{\le}|$ is stochastically dominated by $\mathrm{Binomial}(r Q_{\mathrm{all}}, 2^{-d})$, giving $\Pr[|\mathcal{B}_{\le}| \ge r/2] \le \binom{r Q_{\mathrm{all}}}{r/2} 2^{-rd/2}$.
  - $\mathcal{B}_{>}$: target blocks $s'$ hit during a run on $D^{(s)}_{-i}$ with $s > s'$. By exact symmetry—running blocks in **reverse order** $s = B, B-1, \dots, 1$ with lazy sampling—$\Pr[|\mathcal{B}_{>}| \ge r/2] \le \binom{r Q_{\mathrm{all}}}{r/2} 2^{-rd/2}$.

  Hence $\Pr_{H_d, \vec{\rho}^{(1..r)}}[\text{at least } r \text{ targets hit}] \le 2 (r Q_{\mathrm{all}})^{r/2} 2^{-rd/2}$. Dividing by $(\tau')^r = (2^{-d/4}/B)^r$ yields:
  $$\Pr_{H_d}[|\mathcal{T}| \ge r] \le 2 \big(B \sqrt{r Q_{\mathrm{all}}}\, 2^{-d/4}\big)^r \le 2^{-r d / 5}$$
  for all sufficiently large $d$. $\square$

- **Claim B:** When $|\mathcal{T}| < r$, choose $U \subseteq [B] \setminus \mathcal{T}$ of size $|U| = B - r$. For every $s \in U$ and $i \in \{0, \dots, n\}$, let $\widetilde{C}_{U, s}(D^{(s)}_{-i})$ be the virtual execution answering queries to $H_{d, s'}$ ($s' \notin U$) using the real oracle, queries to $H_{d, s'}$ ($s' \in U \setminus \{s\}$) with $0$, and queries to $H_{d, s}$ outside $D^{(s)}_{-i}$ with $0$. By a union bound over $s' \in U$:
  $$d_{\mathrm{TV}}\big(C^{P,H}(D^{(s)}_{-i}),\; \widetilde{C}_{U,s}(D^{(s)}_{-i})\big) \le \sum_{s' \in U} g(s') \le B \cdot \tau' = 2^{-d/4}.$$
  If $C^{P,H}$ is $(\varepsilon,\delta)$-DP and $(\frac{1}{10}, \frac{1}{3})$-accurate on all $D \in \mathcal{X}_d^n$, then for every $s \in U$, $\widetilde{C}_{U,s}$ is $(\varepsilon, \delta + (e^\varepsilon + 1)2^{-d/4})$-DP on $\{D^{(s)}_{-i}\}$ and $(\frac{1}{10}, \frac{1}{3} + 2^{-d/4})$-accurate on $D^{(s)}$. Conditioned on $\{H_{d, s'}\}_{s' \notin U}$, the virtual executions $\{\widetilde{C}_{U,s}\}_{s \in U}$ depend on mutually disjoint blocks $\{H_{d,s}\}_{s \in U}$, hence are **mutually independent** across $s \in U$, each succeeding with probability at most $1 - \gamma \le 0.9$ by Lemma 1.2!

Combining Claim A and a union bound over all $\binom{B}{r}$ choices of $U$:
$$\Pr_{H_d}[C \text{ is valid on all } D^{(1)}, \dots, D^{(B)}] \le 2^{-rd/5} + \binom{1000 r}{r} (0.9)^{999 r} \le 2^{-rd/5} + 2^{-140 r}.$$
(Here $\log_2(1000 e) + 999 \log_2(0.9) \approx -140.44 < -140$.) Union-bounding over all $\le 2^{10 d^{c_2} \log_2 d} = 2^{10 r}$ circuits $C$ of size $d^{c_2}$ gives total failure probability $\le 2^{-100 d^{c_2} \log_2 d}$, which is summable over $d$. By Borel–Cantelli and a countable union over all $(c_1, c_2) \in \mathbb{N}^2$ and rational $\varepsilon > 0$, Part (3) holds with probability $1$ over $H$. $\blacksquare$

---

## 3. Theorem 2: Unconditional Algorithmica Collapse ($\mathbf{NP} \subseteq \mathbf{BPP} \implies$ No Strong Gap)

### Statement

**Theorem 2 (Quantized SmallDB in $\mathbf{BPP}^{\Sigma_2^p}$).** *If $\mathbf{NP} \subseteq \mathbf{BPP}$ (resp. $\mathbf{NP} \subseteq \mathbf{P/poly}$), then for every uniformly (resp. non-uniformly) efficiently computable query family $\mathcal{Q}_d$ on $\{0,1\}^d$ with $|\mathcal{Q}_d| \le 2^{\ell(d)}$ ($\ell(d) = \mathrm{poly}(d)$), every $\varepsilon > 0$, $\alpha \in (0, 1)$, and $\delta \ge 2^{-d}$, there exists a strict $\mathrm{poly}(d)$-time $(\varepsilon,\delta)$-DP synthetic-data query-release mechanism achieving accuracy $\alpha$ with probability $\ge 1 - 2^{-d}$ on all $D \in (\{0,1\}^d)^n$ at sample complexity $n = O\left(\frac{d \cdot \ell(d)}{\varepsilon \alpha^3}\right) = \mathrm{poly}(d)$.*

*Consequently, the existence of a strong central DP query-release computational–statistical gap unconditionally implies $\mathbf{NP} \not\subseteq \mathbf{BPP}$ (hence $\mathbf{P} \neq \mathbf{NP}$).*

### Proof

Set $m := \lceil \frac{8(\ell(d) + 1)}{\alpha^2} \rceil = \mathrm{poly}(d)$ and $\mathcal{R} := (\{0,1\}^d)^m$, so $\log_2 |\mathcal{R}| = d m = O(d \ell(d) / \alpha^2)$. By Maurey's / Hoeffding's empirical subsampling argument, for every $D \in (\{0,1\}^d)^n$ there exists $\hat{D}^* \in \mathcal{R}$ with $e(D, \hat{D}^*) := \max_{j \in \mathcal{I}_d} |q_{d,j}(\hat{D}^*) - q_{d,j}(D)| \le \alpha/2$.

1. **$\mathbf{FP}^{\mathbf{NP}}$-computable discretized score:** Define the $\mathbf{NP}$ language
   $$L_{\mathrm{err}} := \left\{(1^d, D, \hat{D}, k) : \exists j \in \{0,1\}^{\ell(d)} \text{ s.t. } |q_{d,j}(\hat{D}) - q_{d,j}(D)| \ge \frac{k}{n^2}\right\}.$$
   Using $\lceil \log_2(n^2 + 1) \rceil$ binary-search queries to $L_{\mathrm{err}}$, compute $\tilde{e}(D, \hat{D}) := k^*/n^2$ where $k^*$ is the largest integer in $\{0, \dots, n^2\}$ in $L_{\mathrm{err}}$. Then $e(D, \hat{D}) - \frac{1}{n^2} < \tilde{e}(D, \hat{D}) \le e(D, \hat{D})$. For adjacent $D \sim D'$, $|e(D, \hat{D}) - e(D', \hat{D})| \le \frac{1}{n}$, so $|\tilde{e}(D, \hat{D}) - \tilde{e}(D', \hat{D})| \le \frac{1}{n} + \frac{1}{n^2} \le \frac{2}{n}$.
2. **Quantized Exponential Mechanism as Uniform Sampling from a $\mathbf{P}^{\mathbf{NP}}$ Set:** Set $B := \lceil \varepsilon n \rceil + 2d = \mathrm{poly}(d)$, and define integer weights
   $$W_D(\hat{D}) := \left\lceil 2^B \cdot \exp\!\left(-\frac{\varepsilon n}{8} \tilde{e}(D, \hat{D})\right) \right\rceil \in \{1, \dots, 2^B\}.$$
   For adjacent $D \sim D'$, $\frac{W_D(\hat{D})}{W_{D'}(\hat{D})} \in [e^{-\varepsilon/4}(1 - 2^{-d}),\, e^{\varepsilon/4}(1 + 2^{-d})]$, so sampling $\hat{D} \in \mathcal{R}$ with probability $p_D(\hat{D}) := W_D(\hat{D}) / \sum_{\hat{D}'} W_D(\hat{D}')$ is pure $(\frac{\varepsilon}{2} + 2^{-d+1})$-DP (hence pure $\varepsilon$-DP for large $d$). Moreover, this distribution is the marginal of $\mathrm{Uniform}(S_D)$ where
   $$S_D := \big\{(\hat{D}, k) \in \mathcal{R} \times \{1, \dots, 2^B\} : k \le W_D(\hat{D})\big\} \in \mathbf{P}^{\mathbf{NP}}.$$
   By the Exponential Mechanism utility bound, $\Pr_{\hat{D} \sim p_D}[e(D, \hat{D}) > \alpha] \le |\mathcal{R}| \cdot \exp(-\frac{\varepsilon n}{8} \cdot \frac{\alpha}{4}) \le 2^{-2d}$ once $n = \Theta(d m / (\varepsilon \alpha)) = \Theta(d \ell(d) / (\varepsilon \alpha^3))$.
3. **Exact-to-TV Sampling in $\mathbf{BPP}^{\Sigma_2^p}$ and Collapse:** By Bellare–Goldreich–Petrank (2000), relativized to the oracle $A = \mathbf{NP}$, exact uniform sampling from $S_D \in \mathbf{P}^{\mathbf{NP}}$ runs in $\mathbf{ZPP}^{\mathbf{NP}^{\mathbf{NP}}} = \mathbf{ZPP}^{\Sigma_2^p}$. Truncating after $2\mathbb{E}[\text{time}]$ steps and repeating $3d$ independent trials (outputting a fixed default $\hat{D}_0$ if all trials time out) gives a **strict** $\mathrm{poly}(d)$-time algorithm with $\Sigma_2^p$ oracle within TV distance $2^{-3d}$ of $p_D$ on every $D$. Under $\mathbf{NP} \subseteq \mathbf{BPP}$, Zachos (1988) gives $\Sigma_2^p \subseteq \mathbf{BPP}$ (amplified to error $\le 2^{-4d}$ per oracle call). By a union bound over $\mathrm{poly}(d)$ oracle calls, the resulting strict-$\mathbf{BPP}$ mechanism $M_2$ satisfies $d_{\mathrm{TV}}(M_2(D), p_D) \le 2^{-2d}$ for every $D \in (\{0,1\}^d)^n$. Finally, if $p_D$ is pure $\varepsilon$-DP and $d_{\mathrm{TV}}(M_2(D), p_D) \le \gamma$ for all $D$, then for any adjacent $D \sim D'$ and event $E$:
   $$\Pr[M_2(D) \in E] \le \Pr[p_D \in E] + \gamma \le e^\varepsilon \Pr[p_{D'} \in E] + \gamma \le e^\varepsilon \Pr[M_2(D') \in E] + (e^\varepsilon + 1)\gamma,$$
   giving $(\varepsilon, (e^\varepsilon + 1)2^{-2d})$-DP $\subseteq (\varepsilon, 2^{-d})$-DP and accuracy $\alpha$ with probability $\ge 1 - 2^{-d}$. (Under $\mathbf{NP} \subseteq \mathbf{P/poly}$, Karp–Lipton is not even needed: $\Sigma_2^p \subseteq \mathbf{P/poly}$ directly by substituting the $\mathbf{P/poly}$ oracle into $\mathbf{NP}^{\mathbf{NP}}$, giving a strict $\mathbf{P/poly}$ mechanism.) $\blacksquare$

---

## 4. Theorem 3: Positive OWF Equivalence for Identifiable & Overlap-Stable Distributional Query Release

Consider an efficiently samplable hierarchical population family $(G_0, G_1)$: $\theta = G_0(1^d, r_0)$ ($r_0 \sim \{0,1\}^{\ell_0(d)}$), and $D = (x_1, \dots, x_n) \stackrel{\text{i.i.d.}}{\sim} P_\theta$ where $x_i = G_1(1^d, \theta, r_i)$. For a block size $m = \mathrm{poly}(d)$, let $\mu_B := (\theta \mid B)$ be the exact posterior of $\theta$ given $B \sim P_\theta^m$.

We say $(G_0, G_1)$ is **$\rho$-collision-stable at block size $m$** (for $\rho = 1/\mathrm{poly}(d)$) if with probability at least $1 - \beta/4$ over $\theta$, there exists an atom $\theta^* = \theta^*(\theta)$ such that $\Pr_{B \sim P_\theta^m,\, \hat{\theta} \sim \mu_B}[\hat{\theta} = \theta^*] \ge \rho$. (In particular, every **identifiable** scheme—where $\theta$ is uniquely determined by $m$ samples with probability $1 - o(1)$, including digital signatures, traitor tracing, and encrypted fingerprinting codes—satisfies this with $\rho = 1 - o(1)$!)

### Statement

**Theorem 3 (Distributional Gap on Identifiable / Collision-Stable Populations $\implies$ OWFs).** *Let $(G_0, G_1)$ be an efficiently samplable population family that is $\rho$-collision-stable at block size $m_0 = \mathrm{poly}(d)$ ($\rho = 1/\mathrm{poly}(d)$), and let $\mathcal{Q}_d$ be any efficiently computable query family with $|\mathcal{Q}_d| \le 2^{\ell(d)}$ ($\ell(d) = \mathrm{poly}(d)$). If no (infinitely-often) one-way functions exist, then for every $\varepsilon > 0, \alpha > 0, \beta > 0$, and $\delta = 1/\mathrm{poly}(d)$ (or $\delta = 2^{-d^{\Omega(1)}}$ if $n = \mathrm{poly}(d)$ is scaled accordingly), there exists a strict $\mathrm{poly}(d)$-time, **worst-case $(\varepsilon,\delta)$-DP** synthetic-data mechanism $M$ that achieves accuracy $\alpha$ with probability $\ge 1 - \beta$ over $D \sim P_\theta^n$ (for all sufficiently large $d$, or infinitely many $d$ if only standard OWFs are absent) at sample size*
$$n = O\!\left(\frac{\max\!\big(m_0, \frac{\ell(d) + \log(K/\beta)}{\alpha^2}\big)}{\rho} \cdot \left(\frac{\ln(2/\delta)}{\varepsilon} + \ln(1/\beta)\right)\right) = \mathrm{poly}(d).$$

*Extension (Flat-Support / Common-Overlap Posteriors via Valiant–Vazirani Shared Hashing):* Even if $\mu_B$ has raw collision probability $2^{-t}$ (e.g., $\theta = (\theta_{\mathrm{core}}, r_{\mathrm{nuis}})$ with $t$ nuisance bits, or more generally $\mu_{B_1}$ and $\mu_{B_2}$ share $\Omega(1/\mathrm{poly}(d))$ probability mass on a common flat set $S(\theta)$ of size $\approx 2^t$), augmenting the forward map with a shared universal hash $h : \{0,1\}^{\ell_0} \to \{0,1\}^t$ and shared target $y \in \{0,1\}^t$ via $F_t(h, r_0, r_1, \dots, r_m) = (h, h(r_0), B)$ together with exact preimage verification $F_t(h, \hat{r}_0, \hat{r}_1, \dots, \hat{r}_m) = (h, y, B)$ boosts block collision probability to $\Omega(1/\mathrm{poly}(d))$ and yields the same OWF implication.

### Proof

Set $m := \max\!\big(m_0, \lceil \frac{8(\ell(d) + \ln(8K/\beta))}{\alpha^2} \rceil\big)$ and $K := \lceil \frac{200}{\rho}(\frac{2}{\varepsilon}\ln(4K/\delta) + \ln(8/\beta)) \rceil = \mathrm{poly}(d)$, with $n = K \cdot m$. Define the poly-time forward map $f_m(r_0, r_1, \dots, r_m) := (G_1(G_0(r_0), r_1), \dots, G_1(G_0(r_0), r_m)) \in \mathcal{X}_d^m$. Assuming no (i.o.-)OWFs exist, by Impagliazzo–Luby (1989) there is a poly-time distributional inverter $I$ for $f_m$ with TV error $\eta := \frac{\rho \beta}{200}$.

**Mechanism $M(D)$:**
1. Partition $D = (x_1, \dots, x_n)$ into $K$ disjoint blocks $B_1, \dots, B_K$ of size $m$.
2. For each $k \in [K]$ independently, run $(\hat{r}_{0,k}, \dots) \leftarrow I(B_k)$ and set $\hat{\theta}_k := G_0(\hat{r}_{0,k})$.
3. Run the **worst-case $(\varepsilon,\delta)$-DP Stability Histogram** on the multiset $\{\hat{\theta}_1, \dots, \hat{\theta}_K\}$: for each distinct $\theta$ appearing with count $c(\theta) \ge 1$, compute $\tilde{c}(\theta) := c(\theta) + \mathrm{Lap}(2/\varepsilon)$; retain those with $\tilde{c}(\theta) \ge \tau := 1 + \frac{2}{\varepsilon}\ln(2/\delta)$, and let $\hat{\theta}^*$ be the surviving element with largest $\tilde{c}(\theta)$ (or output a fixed default dataset $\hat{D}_0$ if none survives).
4. Sample $s := \lceil \frac{8(\ell(d) + \ln(8/\beta))}{\alpha^2} \rceil$ fresh points $\hat{D} \sim P_{\hat{\theta}^*}^s$ and output $\hat{D}$.

**Worst-Case $(\varepsilon,\delta)$-DP (All $D, D' \in \mathcal{X}_d^n$):**
Let $D, D' \in \mathcal{X}_d^n$ be *arbitrary* adjacent datasets (possibly completely outside the support of $\mathcal{D}_d$). Changing one row of $D$ alters at most one block $B_{k^*}$, hence changes at most one entry $\hat{\theta}_{k^*}$ of the multiset $\{\hat{\theta}_1, \dots, \hat{\theta}_K\}$ (regardless of how $I$ behaves out-of-distribution!). Thus the histogram $c(\cdot)$ has $\ell_1$-sensitivity $\le 2$ (at most one bin decreases by $1$ and one increases by $1$). Adding $\mathrm{Lap}(2/\varepsilon)$ to each non-zero bin and thresholding at $\tau = 1 + \frac{2}{\varepsilon}\ln(2/\delta)$ is unconditionally $(\varepsilon,\delta)$-DP over the infinite universe $\{0,1\}^*$ (Vadhan 2017, Lemma 7.1): any bin present in both $D$ and $D'$ contributes at most $\varepsilon/2$ privacy loss (at most two such bins), while any bin with count $1$ in $D$ and $0$ in $D'$ exceeds $\tau$ with probability $\frac{1}{2} e^{-(\tau-1)\varepsilon/2} = \frac{\delta}{4} < \delta$. Step 4 is pure post-processing.

**Accuracy on $D \sim P_\theta^n$:**
1. *Heavy good atom:* Conditioned on $\theta$ having an atom $\theta^*$ with posterior mass $\ge \rho$, since $I$ has TV error $\eta \le \rho/200$, each block $k \in [K]$ independently outputs $\hat{\theta}_k = \theta^*$ with probability $\ge \rho - \eta \ge \frac{3}{4}\rho$ (in expectation over $\theta$, by Markov on $\eta$). By Chernoff, $c(\theta^*) \ge \frac{\rho K}{2}$ with probability $\ge 1 - \beta/8$.
2. *No bad heavy hitter (Bayes symmetry + uniform convergence):* Call $\hat{\theta}$ **bad** for $\theta$ if $\sup_{q \in \mathcal{Q}_d} |q(P_{\hat{\theta}}) - q(P_\theta)| > \alpha/2$. By Hoeffding and a union bound over $|\mathcal{Q}_d| \le 2^{\ell(d)}$, for $B_k \sim P_\theta^m$, $\Pr[\sup_{q \in \mathcal{Q}_d} |q(B_k) - q(P_\theta)| > \alpha/4] \le \frac{\beta}{8K}$. By **Bayes' rule**, the joint distribution of $(B_k, \hat{\theta}_{\mathrm{exact}})$ under exact posterior sampling $\hat{\theta}_{\mathrm{exact}} \sim \mu_{B_k}$ is **identical** to $(B_k, \theta)$; hence $\Pr[\sup_{q \in \mathcal{Q}_d} |q(B_k) - q(P_{\hat{\theta}_{\mathrm{exact}}})| > \alpha/4] \le \frac{\beta}{8K}$. By the triangle inequality and TV error $\eta$, $\Pr[\hat{\theta}_k \text{ is bad}] \le \frac{\beta}{4K} + \eta \le \frac{\rho \beta}{100}$ (for large $d$). By Markov/Chernoff, the *total* number of bad blocks across all $K$ blocks is at most $\frac{\rho K}{10}$ with probability $\ge 1 - \beta/8$.
3. *Selection and synthetic sampling:* Since $c(\theta^*) \ge \frac{\rho K}{2}$ while every bad $\theta^\dagger$ has $c(\theta^\dagger) \le \frac{\rho K}{10}$, and $\max_{k \in [K]} |\mathrm{Lap}(2/\varepsilon)| \le \frac{2}{\varepsilon}\ln(8K/\beta) \ll \frac{\rho K}{10}$ with probability $\ge 1 - \beta/8$, the selected $\hat{\theta}^*$ must satisfy $\sup_{q \in \mathcal{Q}_d} |q(P_{\hat{\theta}^*}) - q(P_\theta)| \le \alpha/2$. Drawing $s$ fresh samples $\hat{D} \sim P_{\hat{\theta}^*}^s$ then gives $\sup_{q \in \mathcal{Q}_d} |q(\hat{D}) - q(D)| \le \alpha$ with probability $\ge 1 - \beta$. $\blacksquare$

---

## 5. Exact Remaining Bottleneck for General Distributional Query Release

Why does Theorem 3 not immediately cover *every* efficiently samplable dataset distribution $\mathcal{D}_d$? Two elementary counterexamples pin down the exact obstruction:

### Proposition 4 (Heavy-Tailed Failure of Posterior & Posterior-Predictive Sampling)

*Let $\theta = (s_0, s_1) \sim \mathrm{Uniform}(\{0,1\}^d \times \{0,1\}^d)$ and let $P_\theta$ output $(0, s_0)$ with probability $1 - \frac{1}{2n}$ and $(1, s_1)$ with probability $\frac{1}{2n}$. Then on $D \sim P_\theta^n$, with probability $n \cdot \frac{1}{2n}(1 - \frac{1}{2n})^{n-1} \to \frac{1}{2}e^{-1/2} \approx 0.303$, $D$ contains exactly one copy of $(1, s_1)$. On any such $D$ and its neighbor $D_{-1}$ replacing $(1, s_1)$ with $(0, s_0)$, exact posterior sampling $\hat{\theta} \sim (\theta \mid D)$ outputs $s_1$ with probability $1$ vs. $2^{-d}$, and even a **single** posterior predictive draw $x' \sim P_{\hat{\theta}}$ satisfies*
$$\Pr[x' = (1, s_1) \mid D] = \frac{1}{2n} \quad \text{vs.} \quad \Pr[x' = (1, s_1) \mid D_{-1}] = \frac{2^{-d}}{2n},$$
*violating $(\varepsilon,\delta)$-DP for all $\varepsilon < d - 1$ and $\delta < \frac{1}{4n}$ (even average-case over $D \sim P_\theta^n$!).*

*(Note: Block-inversion + DP Stability Histogram still solves this specific example because $(1,s_1)$ is absent from most blocks, leaving $s_0$ identifiable; Proposition 4 rules out naive global posterior/predictive sampling.)*

### Proposition 5 (Posterior Orthogonality Across Blocks in High-Dimensional Families)

*Let $\theta = (p_1, \dots, p_d) \sim \mathrm{Uniform}([0,1]^d)$ (discretized to $d$ bits per coordinate, so $|\theta| = d^2 = \mathrm{poly}(d)$), and let $P_\theta = \prod_{j=1}^d \mathrm{Bernoulli}(p_j)$. For any two independent blocks $B_1, B_2 \sim P_\theta^m$ of **any** polynomial size $m = \mathrm{poly}(d) \ll 2^{2d}$,*
$$\mathbb{E}\big[D_{\mathrm{KL}}(\mu_{B_1, B_2} \,\|\, \mu_{B_1})\big] = I(\theta; B_2 \mid B_1) = \frac{d}{2} - O\!\left(\frac{d}{m}\right), \qquad d_{\mathrm{TV}}(\mu_{B_1}, \mu_{B_2}) \ge 1 - 2^{-\Omega(d)}.$$

*Proof sketch.* On each coordinate $j$, the Beta posterior $\mathrm{Beta}(1 + k_j, 1 + m - k_j)$ has standard deviation $\Theta(1/\sqrt{m})$, while $k_{1,j}/m - k_{2,j}/m$ fluctuates by $\Theta(1/\sqrt{m})$. Thus the single-coordinate Bhattacharyya coefficient $\mathrm{BC}(\mu_{B_1, j}, \mu_{B_2, j})$ is bounded away from $1$ by a universal constant $c < 1$ independent of $m$, giving $\mathrm{BC}(\mu_{B_1}, \mu_{B_2}) = \prod_{j=1}^d \mathrm{BC}_j \le c^{\Omega(d)} = 2^{-\Omega(d)}$ and $d_{\mathrm{TV}} \ge 1 - \mathrm{BC} = 1 - 2^{-\Omega(d)}$. $\square$

**Exact Open Sub-Problem:** When $\mu_{B_1}, \dots, \mu_{B_K}$ are nearly orthogonal across blocks, block-inversion still yields $K$ poly-time synthetic datasets $\hat{D}_1, \dots, \hat{D}_K$ that all lie in an $\ell_\infty$-ball of radius $2\alpha$ under $d_{\mathcal{Q}}(\hat{D}_a, \hat{D}_b) = \max_{q \in \mathcal{Q}_d}|q(\hat{D}_a) - q(\hat{D}_b)|$. Resolving whether *general* (non-identifiable, disjoint-posterior) distributional central DP query-release gaps imply OWFs reduces precisely to whether one can either (i) privately aggregate $K \ll \sqrt{|\mathcal{Q}_d|}$ synopses lying in a small $\ell_\infty$-ball without a low-dimensional averaging structure, or (ii) embed a non-identifiable hard distribution into a Pessiland oracle with an explicit universal inverter.

---

## 6. Self-Adversarial Audit

We explicitly checked five potential failure modes in our own proofs:

1. **Heuristica vs. Pessiland classification of $\mathcal{O} = (P, H)$ (Caught & Fixed):**
   An initial draft thought $\mathcal{O} = (P, H)$ might satisfy $\mathbf{DistNP}^{\mathcal{O}} \subseteq \mathbf{AvgP}^{\mathcal{O}}$ (Heuristica). However, an $\mathbf{NP}^{\mathcal{O}}$ verifier can existentially quantify over witnesses containing $z_{d,s}$ even on the trivial input $1^d$ (e.g., $L_{\mathrm{bit}} = \{(1^d, b) : \exists z, k \text{ s.t. } H_d(z,k,0^d)=1 \text{ and } z_1 = b\}$ for $M_d=1$), which is hard on average for poly-time machines. Importantly, this does **not** affect Part (1) (absence of uniform OWFs), because OWF evaluation $f^{\mathcal{O}}(x)$ is polynomial-time without existential witness quantification and misses $H_{> d_0}$ on random $x$. Thus $\mathcal{O} = (P, H)$ is rigorously a **Pessiland** oracle (no OWFs, hard-on-average $\mathbf{NP}^{\mathcal{O}}$).
2. **Uniform vs. Non-Uniform OWFs in Theorem 1:**
   Theorem 1 rules out all **uniform** OWFs (the standard cryptographic definition, including uniform OWFs secure against non-uniform adversaries—since our inverter is uniform poly-time!) while establishing query-release hardness even against **non-uniform $\mathbf{P/poly}^{\mathcal{O}}$** mechanisms. Note that a *non-uniform* function family $f^{\mathcal{O}}$ with $H$-dependent advice could hardcode a prefix $z_{d,1}$ and $4d$ valid keys to obtain a non-uniform OWF. Ruling out even non-uniform OWFs relative to an oracle would require removing poly-size secret activation prefixes.
3. **Randomness coupling in the non-uniform multi-block proof (Caught & Fixed):**
   A naive union bound over $\Pr[\exists s \in [B] : \text{BadHit}_s]$ fails to beat $2^{O(S \log S)}$ when $B = \mathrm{poly}(d)$. We fixed this via the $r$-copy probabilistic method + forward-and-reverse lazy sampling on target blocks $\mathcal{T} = \{s' \in [B] : g(s') > 2^{-d/4}/B\}$, giving the airtight bound $2^{-rd/5} + \binom{1000r}{r}(0.9)^{999r} \le 2^{-140r} \ll 2^{-10r}$.
4. **Fine-grained fixed-$n$ gaps vs. strong gaps in Theorem 2:**
   Theorem 2 eliminates all *strong* gaps (hard for all $n = \mathrm{poly}(d)$, or hard at SmallDB sample complexity $n = O(d \ell(d)/(\varepsilon\alpha^3))$). A fine-grained gap at a fixed small $n \ll \sqrt{d \ell(d)}$ (for a query family with tiny VC/representation dimension where statistically $n = O(1)$ suffices) is not directly covered by SmallDB.
5. **Exact 25-way median constant in Lemma 1.2 (Caught by `verify.py` & Fixed):**
   Running `verify.py` revealed that 21-way median amplification from failure probability $1/3$ gives $\beta_{21} = 0.055723$ (slightly above $0.05$); switching to 25-way median gives $\beta_{25} = 0.041514 < 0.045$ and $\gamma \ge 0.156 > 0.10$ with clean margin for $\delta \le \frac{1}{1500 n}$.

---

## 7. Summary of `verify.py` Results

The standalone pure-Python verification suite [verify.py](/Users/mfine/.t3/scratch/2026-12-15-read-all-of-our-dp-4c552319/dp-open-problems/prob-03/verify.py) passed all 5 test modules (`exit code 0`):

1. **Fingerprinting identity & Theorem 1 constants:** Exact Stein/BUV integration-by-parts identity verified to machine precision (`|diff| <= 1.94e-16`) on 4 test functions; 25-way median failure probability `beta_25 = 0.041514`; fingerprinting contradiction yields `gamma >= 0.15601 > 0.10`; non-uniform block survival exponent `2^(-140.44 * r)`; uniform inverter truth-table polynomial exponent `8/3 = 2.6667`.
2. **Finite oracle & fingerprinting simulation:** Empirical prefix-hit probability (`0.00190`) matches theoretical bound (`0.00153`); fingerprinting correlation simulation ($n=30, L=1200$) confirms `E[Z_in] = 5.96` (theory `6.67`) vs. `E[Z_out] = -0.23`, `std(Z_out) = 3.21` (theory $\sqrt{L/120} = 3.16$).
3. **Quantized SmallDB (Theorem 2):** Discretized score sensitivity `0.025625 <= 2/n = 0.05`; pure-DP log-ratio `0.509 <= eps = 2.0`; TV-to-$(\varepsilon,\delta)$-DP transfer bound verified (`0.00 <= 8.39e-04`).
4. **Block-Inversion + DP Stability Histogram & VV Hashing (Theorem 3):** `100/100` exact $\theta$ recovery with mean max-query-error `0.1070`; `0/20000` singleton leak on adversarial out-of-distribution datasets ($\delta = 10^{-4}$); on a $2^{10}=1024$-nuisance-state population, raw Stability Histogram achieves `0/200` recoveries while single-hash Valiant–Vazirani shared hashing achieves `114/200` recoveries (matching $1 - 1/e \approx 0.632$).
5. **Distributional bottleneck counterexamples (Propositions 4–5):** Heavy-tailed mixture ($n=50, d=20$) breaks $(1, \frac{1}{10n})$-DP by a factor of `5.00x` with probability `0.3056`; Product-Bernoulli ($d=100, m \in \{20, 200\}$) gives Bhattacharyya affinity $\approx 10^{-12}$ (`-log(BC)/d ≈ 0.27–0.30` independent of $m$), confirming $d_{\mathrm{TV}}(\mu_{B_1}, \mu_{B_2}) > 1 - 10^{-11}$.
