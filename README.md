# Differential Privacy Open Problems & Lean 4 Formalizations

Research drafts, manuscripts (`.tex`/`.pdf`), numerical sanity scripts, AI-model referee reports, and Lean 4 formalizations for open problems in differential privacy.

## Read this before citing or sharing

1. **No human peer review yet.** Every referee report and Lean audit in this repository (`REFEREE_*.md`, `REVIEW_*.md`, `SPEC_AUDIT_BATCH1_ASTRA.md`, `SPEC_AUDIT_BATCH2_ASTRA.md`) was produced by AI models (`gpt-6.3-astra`, `gemini-4-neon`, `claude-fable-5-2`), not human reviewers. Treat paper-only proofs as unreviewed preprints until checked by a human expert.
2. **Axiom hygiene does not equal blanket paper equivalence.** All 19 tracked Lean paper modules pass Lean 4's kernel axiom allowlist (`{propext, Classical.choice, Quot.sound}`, zero `sorry`, 17,011 local declarations across Core + 19 papers). Statement-only kernel audits now cover all **19/19** modules ([`SPEC_AUDIT_BATCH1_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md) + [`SPEC_AUDIT_BATCH2_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH2_ASTRA.md)), with **1** unrestricted `PASS` (`Paper 04`), **10** `PASS WITH EXPLICIT SCOPE NOTE`, and **8** `FAIL` (due to external textbook/statistical `Prop` premises or missing algorithm-to-risk bridges). [`lean-dp/SPEC_LEDGER.md`](lean-dp/SPEC_LEDGER.md) has been refreshed with full transitive definitions and all 19/19 SHA-256 hashes match disk.
3. **`lake build` currently checks only the 4 core library files, not the 19 paper modules or `Audit.lean`.** [`lean-dp/DPTheory.lean`](lean-dp/DPTheory.lean) imports only `Defs`, `Composition`, `Mechanisms`, and `Information`. A green `lake build` does not compile any file under `lean-dp/DPTheory/Papers/`. Until unified build wiring and CI are added, each paper module must be checked individually with `lake env lean DPTheory/Papers/<File>.lean`.
4. **`verify.py` scripts are weak evidence.** They test small numerical examples and inequalities, not proof soundness. Several tracks that our own AI referees marked **REFUTED** (`hg-04/neon`, `hg-09/neon`, `moonshot-01/neon`) still pass `verify.py`.
5. **Cross-document staleness.** [`papers/prob-10`](papers/prob-10/) and [`holy-grails/moonshot-01-dynamic-herdisc`](holy-grails/moonshot-01-dynamic-herdisc/) were written before `HG05` and still state that the $T^{1/4}$–$T^{1/3}$ continual turnstile distinct-counting gap is open.
6. **Unrevised drafts remain in `papers/`.** Nine directories under `papers/` (`prob-02, 03, 07, 08, 18, 19, 20, 22, 23`) are unrevised Round-1 `MAJOR REVISION` markdown drafts with no TeX or PDF and are excluded from the 17-paper compendium. Three of them (`prob-19`, `prob-22`, `prob-23`) still carry `PROVED (Full)` headers in `SOLUTION.md` even though their own `REFEREE_FABLE.md` reports find false statements and recommend withdrawing that label.

---

## Status Categories Used Below

- **Formalized (no external premises):** Main theorem formalized in Lean 4 on a concrete mechanism with no unproved mathematical premises beyond routine parameter/domain constraints.
- **Formalized (with external premises / scoped):** Compiles in Lean 4 with clean axioms, but either assumes external `Prop` premises (e.g., concentration, VC, DISJ, PABI, Stein IBP) or covers a narrower domain than the paper (e.g., finite alphabets, component reductions).
- **Proved on paper (AI-checked):** Complete written proof; passed AI-model refereeing with no known fatal error, but no Lean 4 formalization and no human peer review.
- **Partial / Main question open:** Solves a restricted regime, subproblem, or barrier; the headline question remains open.
- **Unresolved Major Revision:** Round-1 AI referee found fatal errors, false statements, or broken novelty claims; not revised.
- **Refuted (archived):** Failed adversarial AI audit; retained in the repository solely with its referee report for transparency.

---

## 1. Holy Grails (`holy-grails/`) and Moonshot #1

Every `astra/` track was cross-checked by `gemini-4-neon`; secondary `neon/` tracks were audited by `gpt-6.3-astra`. **No human peer review has occurred.**

| Track | Problem | Current Status | Lean 4 & SpecAudit Status | Manuscript (`.tex`/`.pdf`) |
|---|---|---|---|---|
| **HG #05** (`hg-05/astra`) | Event-level continual turnstile count-distinct in $\widetilde{O}(T^{1/4}\varepsilon^{-3/4})$ | **Formalized (no external premises)** | **`HG05_TurnstileQuarterPower.lean`** (968 decls). `SPEC_AUDIT_BATCH1_ASTRA`: **PASS WITH EXPLICIT SCOPE NOTE** (discrete PMF mechanism; reconstruction lower bound not in expanded ledger; `T=2` witness only). | [paper.pdf](holy-grails/hg-05/astra/paper.pdf) · [paper.tex](holy-grails/hg-05/astra/paper.tex) (28 pp) |
| **HG #06** (`hg-06/astra`) | Poly-time $\kappa$-free $\widetilde{O}(d/\alpha^2 + d/(\alpha\varepsilon))$ nonlinear GLMs without covariance release | **Formalized (with external premises)** | **`HG06_NonlinearGLM.lean`** (561 decls). **Partly verified:** worst-case privacy proved unconditionally; accuracy assumes `GoodDesignEvent` (probability for random data not formalized) and preconditioning lower bounds rest on assumed inputs. `SPEC_AUDIT_BATCH1_ASTRA`: **FAIL**. | [paper.pdf](holy-grails/hg-06/astra/paper.pdf) · [paper.tex](holy-grails/hg-06/astra/paper.tex) (33 pp) |
| **HG #08** (`hg-08/astra`) | Minimax rates for general convex $\ell_p$ & rectangular Schatten-$p$ DP-SCO/ERM ($2 \le p < \infty$) | **Partial / Proved on paper (AI-checked)** — resolves **Part B** ($2 \le p < \infty$); **Part A is not solved** | `HG08_LpSchattenSCO.lean` failed Round-2 audit (`MAJOR REVISION`, vector upper bounds & matrix risk incomplete); Round-2 fix in progress on remote host, not yet in repo. | [paper.pdf](holy-grails/hg-08/astra/paper.pdf) · [paper.tex](holy-grails/hg-08/astra/paper.tex) (39 pp) |
| **HG #01** (`hg-01/astra`) | $\Theta(\log^* N \cdot \log\log^* N)$ interior points, proper thresholds, VC-1 | **Proved on paper (AI-checked)** | Not formalized in Lean | [paper.pdf](holy-grails/hg-01/astra/paper.pdf) · [paper.tex](holy-grails/hg-01/astra/paper.tex) (32 pp) |
| **HG #07** (`hg-07/astra`) | Unweighted Hall ratio `PRDim`, $\mathrm{CD}^* \le 2$ vs. $3$ cutoff, proper/improper tradeoffs | **Proved on paper (AI-checked)** *(complementary `hg-07/neon` also revised)* | Not formalized in Lean | [paper.pdf](holy-grails/hg-07/astra/paper.pdf) · [paper.tex](holy-grails/hg-07/astra/paper.tex) (30 pp) |
| **HG #10** (`hg-10/astra` + `neon`) | Part I: $\Theta(\sqrt{n}/\log n)$ single- vs. multi-message shuffle separation; Part II: interactive LDP hierarchy | **Proved on paper (AI-checked)** | Not formalized in Lean | [paper.pdf](holy-grails/hg-10/paper.pdf) · [paper.tex](holy-grails/hg-10/paper.tex) (47 pp) |
| **HG #02** (`hg-02/astra`) | Multi-epoch random-reshuffling DP-SGD | **Partial** — worst-case transcript Rényi DP asymptotics through order $\alpha \le 2$ only; full multi-epoch reshuffling conjecture open | Not formalized in Lean | [paper.pdf](holy-grails/hg-02/astra/paper.pdf) · [paper.tex](holy-grails/hg-02/astra/paper.tex) (36 pp) |
| **HG #03** (`hg-03/astra`) | Polynomial-time marginal release (Vadhan 7.9) | **Main question remains open** — restricted SoS/SQ barriers proved; unrestricted poly-time exponent open | Not formalized in Lean | [paper.pdf](holy-grails/hg-03/astra/paper.pdf) · [paper.tex](holy-grails/hg-03/astra/paper.tex) (31 pp) |
| **HG #04** (`hg-04/astra`) | Sub-$\sqrt{n}$ two-party CDP $\Rightarrow$ OT | **Main question remains open** — restricted adaptive-reveal barrier proved; unrestricted implication open | Not formalized in Lean | [paper.pdf](holy-grails/hg-04/astra/paper.pdf) · [paper.tex](holy-grails/hg-04/astra/paper.tex) (33 pp) |
| **HG #09** (`hg-09/astra`) | Heterogeneous user-level DP heavy-user transition | **Partial** — bounded consensus and limiting two-tier model only; full HG-09 open | Not formalized in Lean | [paper.pdf](holy-grails/hg-09/astra/paper.pdf) · [paper.tex](holy-grails/hg-09/astra/paper.tex) (34 pp) |
| **Moonshot #1** (`moonshot-01-dynamic-herdisc/astra`) | Dynamic hereditary discrepancy / causal reconstruction trees | **Partial** — input-domain-dependent fourth-root barrier; still refers to $T^{1/4}$–$T^{1/3}$ turnstile gap as open (closed by HG #05) | Not formalized in Lean | [paper.pdf](holy-grails/moonshot-01-dynamic-herdisc/astra/paper.pdf) · [paper.tex](holy-grails/moonshot-01-dynamic-herdisc/astra/paper.tex) (30 pp) |
| **Refuted `neon/` tracks** | `hg-02/neon`, `hg-03/neon`, `hg-04/neon`, `hg-05/neon`, `hg-06/neon`, `hg-08/neon`, `hg-09/neon`, `moonshot-01/neon` | **Refuted (archived)** — fatal flaws found by `gpt-6.3-astra` (see each `REFEREE_ASTRA.md`). Note `hg-01/neon` was also superseded by `hg-01/astra`. | None | Archived markdown only |

---

## 2. Lean 4 Formalizations (`lean-dp/`)

Core library: [`DPTheory/Defs.lean`](lean-dp/DPTheory/Defs.lean), [`DPTheory/Composition.lean`](lean-dp/DPTheory/Composition.lean), [`DPTheory/Mechanisms.lean`](lean-dp/DPTheory/Mechanisms.lean), [`DPTheory/Information.lean`](lean-dp/DPTheory/Information.lean), plus [`DPTheory/Audit.lean`](lean-dp/DPTheory/Audit.lean).

### Known Core & Infrastructure Caveats

- **Core `f`-DP continuity gap (`DPTheory/Defs.lean`):** `IsValidTradeoff` enforces convexity, antitonicity, and range bounds, but omits continuity on $[0,1]$ (required by Paper 03's definition). Consequently, $f(0) = 1, f(\alpha) = 0$ ($\alpha > 0$) satisfies `IsValidTradeoff` and receives a `ProbFDP` certificate as a lower bound, though it is not an exact continuous tradeoff curve. Papers 03 and 17 impose continuity separately on their composition theorems; a continuous `IsContinuousTradeoff` predicate will be added to `Defs.lean` in the next Lean pass.
- **Fresh ledger & remaining source-copy mismatches:** [`lean-dp/SPEC_LEDGER.md`](lean-dp/SPEC_LEDGER.md) now matches all 19/19 Lean module hashes on disk (1,136/1,136 transitive headline definitions expanded with 0 comment leaks). Five TeX copies under `lean-dp/sources/` (for Papers 02, 04, 05, 13, 14) still differ editorially from `papers/` copies and will be unified in the upcoming single-paper-per-result cleanup.
- **No blanket paper equivalence:** Every module passes Lean's axiom allowlist (`{propext, Classical.choice, Quot.sound}`, 0 `sorry`), but that certifies only kernel validity—not that a Lean theorem matches every paper claim or that every example witness is non-trivial.

### Five-Axis Certification Matrix (All 19 Tracked Paper Modules)

Columns separate **Kernel Integrity**, **Privacy**, **Utility / Lower Bound**, **Non-Vacuity**, and **Paper Equivalence** (incorporating [`SPEC_AUDIT_BATCH1_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH1_ASTRA.md), [`SPEC_AUDIT_BATCH2_ASTRA.md`](lean-dp/SPEC_AUDIT_BATCH2_ASTRA.md), and independent Lean 4.37.0 spot-checks):

| Module | Kernel | Privacy | Utility / Lower Bound | Non-Vacuity | Paper Equivalence & SpecAudit |
|---|---|---|---|---|---|
| [`HG05_TurnstileQuarterPower.lean`](lean-dp/DPTheory/Papers/HG05_TurnstileQuarterPower.lean) | Clean (968 decls; kernel-replayed) | Unconditional (replacement + no-op, online prefix causality) | Unconditional simultaneous $T^{1/4}\varepsilon^{-3/4}$ upper bound | In-file `T=2` witness is vacuous (error $= 2$); separate Lean check proves general bound $< T/2$ at $T = 2^{100}, \varepsilon = 1, \delta = T^{-2}, \beta = 1/4$ (ruling out input-independent laws) | **Strong (discrete variant).** Uses rounded discrete Laplace instead of continuous noise; reconstruction LB omitted from expanded ledger. SpecAudit: **PASS (scoped)**. |
| [`HG06_NonlinearGLM.lean`](lean-dp/DPTheory/Papers/HG06_NonlinearGLM.lean) | Clean (561 decls) | Unconditional worst-case row privacy | Conditional: accuracy assumes `GoodDesignEvent`; preconditioning LBs assume Stein/score inputs | Gate-opening witness uses exact minimizer | **Partial.** Probability of `GoodDesignEvent` for random data is not formalized. SpecAudit: **FAIL**. |
| [`Paper01_TwoTroppSoS.lean`](lean-dp/DPTheory/Papers/Paper01_TwoTroppSoS.lean) | Clean (933 decls) | Concrete `boostingMech` `ProbApproxDP` | Conditional accuracy (assumes Grothendieck, Tropp, Borell–TIS); genuine little-$o$ sample theorem | Weak concrete witness (`d=2`, no size-3 scope, error $= 1$ satisfied by zero coefficients) | **Partial / Scoped.** Computational complexity separate. SpecAudit Batch 2: **FAIL**. |
| [`Paper02_TwoPartyCDP.lean`](lean-dp/DPTheory/Papers/Paper02_TwoPartyCDP.lean) | Clean (763 decls) | Statistical predictor & Fejér `ProbPureDP` | Unconditional predictor & ideal integer-channel barrier | Concrete `n=16` & `n=4` witnesses | **Scoped.** PPT OT hybrid, uniform runtime, and unfloored continuous channel outside proof. SpecAudit: **PASS (scoped)**. |
| [`Paper03_CompFDP.lean`](lean-dp/DPTheory/Papers/Paper03_CompFDP.lean) | Clean (951 decls) | Oriented poly-round comp-$f$-DP composition (with explicit continuity) | Composition theorem holds under poly-circuit suffix sampler | **Misleading encryption witness** (`pk = sk`, output `(pk, m ⊕ pk)` tests 1-coordinate observers only, not poly-size circuits) | **Scoped.** Separate toy observer example from circuit composition. SpecAudit Batch 2: **PASS (scoped)**. |
| [`Paper04_VCPacking.lean`](lean-dp/DPTheory/Papers/Paper04_VCPacking.lean) | Clean (297 decls) | Pure/approx DP packing & PAC LBs | Unconditional packing, genuine i.i.d. PAC lower bounds & decoding barrier | Concrete witnesses & controls verified | **Strong (unrestricted).** Distinguishes fixed-data vs. PAC. SpecAudit Batch 2: **PASS**. |
| [`Paper05_ProperPureDP.lean`](lean-dp/DPTheory/Papers/Paper05_ProperPureDP.lean) | Clean (238 decls; kernel-replayed) | Normalized learner `ProbPureDP` | Unconditional proper dichotomy & point separation (finite-support input laws) | Witnesses & controls added (ineffective floor witness noted) | **Strong for covered results.** Derandomization/locality outside file; weaker quantitative constants. SpecAudit Batch 2: **PASS (scoped)**. |
| [`Paper06_Halfspaces.lean`](lean-dp/DPTheory/Papers/Paper06_Halfspaces.lean) | Clean (742 decls) | Unconditional adaptive transcript & decoded-output `ProbZCDP`/`ProbApproxDP` | Conditional: LP/PAC utility assumes round concentration & `HalfspaceRelativeVCBound` | Component privacy/rescaling witnesses | **Partial.** Concentration & relative VC external. SpecAudit: **FAIL**. |
| [`Paper07_StreamingPanDP.lean`](lean-dp/DPTheory/Papers/Paper07_StreamingPanDP.lean) | Clean (656 decls) | Unconditional discrete-state single-intrusion pan-DP & bucket/Boyer–Moore | Conditional multi-pass LB (assumes external DISJ communication LB with uniform $c_0$) | Bucket witness has loose tolerance (`2000` over `100`) | **Partial.** External DISJ LB; discrete state only. SpecAudit: **FAIL**. |
| [`Paper08_TurnstileCountDistinct.lean`](lean-dp/DPTheory/Papers/Paper08_TurnstileCountDistinct.lean) | Clean (1,018 decls) | Turnstile adjacencies | Unconditional two-phase restrictions & core equivalences | Concrete utility witnesses exceed count range | **Strong for reductions/equivalences** (does not construct faster algorithm). SpecAudit Batch 2: **PASS (scoped)**. |
| [`Paper09_MatrixFact.lean`](lean-dp/DPTheory/Papers/Paper09_MatrixFact.lean) | Clean (1,080 decls) | Unconditional Gaussian release zCDP | Unconditional encoder sufficiency & projected-encoder results | Concrete witnesses & controls verified | **Strong.** Weaker spectral constants & incomplete extensions. SpecAudit Batch 2: **PASS (scoped)**. |
| [`Paper10_NonSmoothSCO.lean`](lean-dp/DPTheory/Papers/Paper10_NonSmoothSCO.lean) | Clean (592 decls) | Unconditional 1D adaptive privacy & 2D stability barrier | Conditional: risk bounds take abstract real sequences `Fbar`, `Fw` unconnected to sample law / query counts | Component tests + compiled stability counterexample to source Thm 3 | **Component-level only.** $d$-dim smoothed proxy & ReSQue not formalized. SpecAudit: **FAIL**. |
| [`Paper11_NonConvexSCO.lean`](lean-dp/DPTheory/Papers/Paper11_NonConvexSCO.lean) | Clean (819 decls) | Unconditional `ProbApproxDP` & `ProbPureDP` on actual output law | Unconditional population gradient norm bounds on the same output law (standard Borel) | Concrete Huber/throttling/pure witnesses & controls | **Strong (top tier).** Lower-bound quantifiers restrict to loss-oblivious procedures; gradient count untyped. SpecAudit: **PASS (scoped)**. |
| [`Paper12_MultiEpochPABI.lean`](lean-dp/DPTheory/Papers/Paper12_MultiEpochPABI.lean) | Clean (1,600 decls) | Conditional on external `FMTT18Prop21` / `PABIChainBound` & checkpoint certificates | Unconditional linear chain & double-well obstructions; eventual fixed-$\varepsilon$ failure weaker than full two-sided growth | Translated Gaussian & toy witnesses (do not prove universal PABI) | **Conditional.** Does not derive PABI from replacement SGD. SpecAudit: **FAIL**. |
| [`Paper13_ShuffleDP.lean`](lean-dp/DPTheory/Papers/Paper13_ShuffleDP.lean) | Clean (873 decls) | Unconditional shuffle `ProbApproxDP` (finite alphabets) | Unconditional lower bounds & IKOS dropout for arbitrary measurable analyzers | Concrete `n=300, k=40000` & small-$\varepsilon$/large-$\varepsilon$ witnesses | **Scoped.** Finite public coins and finite message alphabets only (paper allows standard Borel). SpecAudit: **PASS (scoped)**. |
| [`Paper14_LDPHierarchy.lean`](lean-dp/DPTheory/Papers/Paper14_LDPHierarchy.lean) | Clean (621 decls) | Per-seed blackboard privacy (standard Borel messages + public randomness) | Unconditional staircase lower bounds | Concrete witnesses & controls verified | **Strong for lower bounds.** Constructive upper bound & SCO hierarchy outside file. SpecAudit Batch 2: **PASS (scoped)**. |
| [`Paper15_SparsePCA.lean`](lean-dp/DPTheory/Papers/Paper15_SparsePCA.lean) | Clean (1,156 decls) | Unconditional concrete GSPPM / pure / hybrid privacy | Conditional: accuracy assumes batch concentration; low-degree LB assumes Hermite orthonormality, odd moments, even tensor sum & polynomial spanning | Low-degree witness uses 4 Boolean outcomes (degree 2 on coordinate signs), not Gaussian Hermite | **Partial.** Gaussian statistical & Hermite bridges remain external. SpecAudit: **FAIL**. |
| [`Paper16_Waterfilling.lean`](lean-dp/DPTheory/Papers/Paper16_Waterfilling.lean) | Clean (1,143 decls) | Unconditional conditional-CMI & localized/two-stage `ProbZCDP` | Unconditional conditional-CMI frontier, group converse, rotated harmonic collapse | Anisotropic, rotation, power-law, peeling witnesses & controls | **Strong (top tier) for CMI frontier.** Sparse-PCA uniform projector risk $\le 1/4$ & computational claims not certified. SpecAudit: **PASS (scoped)**. |
| [`Paper17_SyntheticInference.lean`](lean-dp/DPTheory/Papers/Paper17_SyntheticInference.lean) | Clean (1,041 decls) | Unconditional banded measurement `ProbFDP` & adaptive composition (with continuous per-round tradeoffs) | Unconditional Gaussian Hotelling exact law & Gaussian-location minimax LB; firewall/asymptotic applications conditional | Private-mean minimax (`d=100, n=10000`) & limit-law witnesses | **Partial.** Audit also flagged a false mean-IPM $\Rightarrow W_1$ direction in the source text. SpecAudit: **FAIL**. |

### Compiling Lean Modules Locally

```bash
cd lean-dp
lake build                                                  # builds ONLY the 4 core modules (Defs, Composition, Mechanisms, Information)
lake env lean DPTheory/Audit.lean                           # runs axiom gate on the 4 core modules
lake env lean DPTheory/Papers/HG05_TurnstileQuarterPower.lean  # compiles HG05 + its 968-declaration axiom gate
```

---

## 3. Compendium Papers & Unrevised Drafts (`papers/`)

`papers/compendium/DP_Theory_Book_Compendium.pdf` (508 pages) collects **17** revised papers (AI-refereed only, no human peer review):
- **14** have individual directories with TeX + PDF under `papers/`: `prob-01`, `prob-04`, `prob-05`, `prob-06`, `prob-09`, `prob-10` *(note: still calls the $T^{1/4}$–$T^{1/3}$ turnstile gap open, predating `HG05`)*, `prob-11`, `prob-12`, `prob-13`, `prob-14`, `prob-15`, `prob-16`, `prob-17`, `prob-21`.
- **3** are standalone manuscripts under `papers/compendium/cloud-papers/` (with sources in `papers/compendium/cloud-papers-src/`): `paper1_waterfilling_book.pdf` (Paper 16), `paper2_comp_fdp_book.pdf` (Paper 03), `paper3_synthetic_inference.pdf` (Paper 17).

### Unrevised Round-1 `MAJOR REVISION` Drafts (Excluded from Compendium — No TeX/PDF)

The remaining **9** `papers/prob-*` directories contain only Round-1 markdown drafts (`SOLUTION.md`, `REFEREE_FABLE.md`, `verify.py`) that failed Round-1 AI review and were **not** revised or included in the compendium:

| Directory | Topic | Status | Referee Note (`REFEREE_FABLE.md`) |
|---|---|---|---|
| [`papers/prob-02`](papers/prob-02/) | Linear query release / $\gamma_2$ | **Unresolved Major Revision** | Headline novelty claim false (already in Edmonds–Nikolov–Ullman STOC 2020). |
| [`papers/prob-03`](papers/prob-03/) | Minimal crypto for DP query release | **Unresolved Major Revision** | Lemma 1.2 contains a false step. |
| [`papers/prob-07`](papers/prob-07/) | JDP linear contextual bandits | **Unresolved Major Revision** | Lemma 1 union bound error; not revised. |
| [`papers/prob-08`](papers/prob-08/) | Adaptive Data Analysis (ADA) | **Unresolved Major Revision** | Round-1 Major Revision; not revised. |
| [`papers/prob-18`](papers/prob-18/) | Private APSP distances | **Unresolved Major Revision** | Novelty gap & repairs unapplied. |
| [`papers/prob-19`](papers/prob-19/) | Node-DP subgraph counting | **Unresolved Major Revision** | **`SOLUTION.md` still says `PROVED (Full)`**, which `REFEREE_FABLE.md` explicitly says must be withdrawn due to 3 blocking flaws. |
| [`papers/prob-20`](papers/prob-20/) | Poly-time DP GMM learning | **Unresolved Major Revision** | Blocking Round-1 issues unrevised. |
| [`papers/prob-22`](papers/prob-22/) | Sublinear group privacy | **Unresolved Major Revision** | **`SOLUTION.md` still says `PROVED (Full)`**, while `REFEREE_FABLE.md` identifies three false statements as written. |
| [`papers/prob-23`](papers/prob-23/) | Adaptive / concurrent $f$-DP filters | **False as stated (Unresolved)** | **`SOLUTION.md` still says `PROVED (Full)`**; refund rule is false (privacy loss builds up while budget resets), "LIL-optimal" claim is false, and `verify.py` fails an assertion (`0.003` vs `0.015`). |

---

## 4. Batch-2 Open Problems (`batch2-open-problems/`, `#24–#35`)

All 12 problems now have standalone LaTeX + PDF manuscripts (`paper.tex` + `paper.pdf`); none are formalized in Lean 4 yet, and **all 12 Round-2 AI referee verdicts on `SOLUTION.md` were `MINOR REVISION` (none `ACCEPT`)**.

| Dir | Topic | Scope / Status | Round-2 AI Verdict (`REFEREE_FABLE_R2.md`) | Manuscript (`.tex`/`.pdf`) |
|---|---|---|---|---|
| [`prob-24`](batch2-open-problems/prob-24/) | Poly-time heavy-tailed mean estimation ($k$-th moment) | **Partial** — $k > 2$ poly-time algorithm proved; $k = 2$ with unknown anisotropic $\Sigma$ remains open | `MINOR REVISION` (0 P0, 4 P1, 7 P2) | [paper.pdf](batch2-open-problems/prob-24/paper.pdf) · [paper.tex](batch2-open-problems/prob-24/paper.tex) (33 pp) |
| [`prob-25`](batch2-open-problems/prob-25/) | Private distribution testing | **Proved on paper (AI-checked)** | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-25/paper.pdf) · [paper.tex](batch2-open-problems/prob-25/paper.tex) (37 pp) |
| [`prob-26`](batch2-open-problems/prob-26/) | Edge-DP densest subgraph, matching, spectral/cut | **Proved on paper (AI-checked)** | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-26/paper.pdf) · [paper.tex](batch2-open-problems/prob-26/paper.tex) (29 pp) |
| [`prob-27`](batch2-open-problems/prob-27/) | Explicit constants for private Euclidean $k$-means/$k$-median | **Proved on paper (AI-checked)** | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-27/paper.pdf) · [paper.tex](batch2-open-problems/prob-27/paper.tex) (34 pp) |
| [`prob-28`](batch2-open-problems/prob-28/) | Non-Euclidean ($\ell_p$ & Schatten-$p$) DP-SCO | **Partial** — pure-DP resolved; approximate-DP gaps left open here (later addressed for $2 \le p < \infty$ in `HG #08`) | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-28/paper.pdf) · [paper.tex](batch2-open-problems/prob-28/paper.tex) (35 pp) |
| [`prob-29`](batch2-open-problems/prob-29/) | Private online experts & proper online classification | **Proved on paper (AI-checked)** | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-29/paper.pdf) · [paper.tex](batch2-open-problems/prob-29/paper.tex) (28 pp) |
| [`prob-30`](batch2-open-problems/prob-30/) | Adaptive machine unlearning vs. DP in SCO | **Partial** — *Partially Resolved* (balanced-shard assumption for insertions stated explicitly in `paper.tex`) | `MINOR REVISION` (0 P0, 8 P1, 11 P2) | [paper.pdf](batch2-open-problems/prob-30/paper.pdf) · [paper.tex](batch2-open-problems/prob-30/paper.tex) (35 pp) |
| [`prob-31`](batch2-open-problems/prob-31/) | Exact leading constant in continual counting ($\frac{1}{\pi}\ln T$) | **Needs R3 re-audit** — Round-2 report had **1 P0 (`R2-P0-1`)** on `SOLUTION.md` when $\ln(\mu T) = o(\ln T)$; `paper.tex` enforces the $\ln\ln(\mu T)$ fix (no R3 report yet) | `MINOR REVISION` (**1 P0** on draft) | [paper.pdf](batch2-open-problems/prob-31/paper.pdf) · [paper.tex](batch2-open-problems/prob-31/paper.tex) (31 pp) |
| [`prob-32`](batch2-open-problems/prob-32/) | Pure-DP design-adaptive regression & GLMs | **Partial** — pure-DP proved; linear-in-$d$ approximate-DP GLMs left open here (addressed in `HG #06`) | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-32/paper.pdf) · [paper.tex](batch2-open-problems/prob-32/paper.tex) (42 pp) |
| [`prob-33`](batch2-open-problems/prob-33/) | Multi-party CDP ($m \ge 3$) & decentralized/gossip DP | **Proved on paper (AI-checked)** | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-33/paper.pdf) · [paper.tex](batch2-open-problems/prob-33/paper.tex) (34 pp) |
| [`prob-34`](batch2-open-problems/prob-34/) | Distribution-shifted public-assisted DP learning | **Partial** — open questions flagged in Part 1 (Markov repair needed on Thm 4.5) | `MINOR REVISION` (0 P0) | [paper.pdf](batch2-open-problems/prob-34/paper.pdf) · [paper.tex](batch2-open-problems/prob-34/paper.tex) (40 pp) |
| [`prob-35`](batch2-open-problems/prob-35/) | Profile-optimal heterogeneous user-level DP | **Partial** — *Conditional / Partial Characterization* (Thm 3.4 / Thm 5.6 safe-event privacy proof rewritten unconditionally via transcript factorization + Ville's inequality in `paper.tex`) | `MINOR REVISION` (0 P0, 3 P1, 11 P2) | [paper.pdf](batch2-open-problems/prob-35/paper.pdf) · [paper.tex](batch2-open-problems/prob-35/paper.tex) (38 pp) |

---

## License

Apache 2.0 — see [`LICENSE`](LICENSE).
