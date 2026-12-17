module

public import DPTheory.Papers.HG08_LpSchattenSCO
public import DPTheory.Papers.ExactContinualCountingConstants
public import DPTheory.Papers.Paper12_MultiEpochPABI
public import DPTheory.Papers.Paper17_SyntheticInference

/-!
# Private polar descent and the rank of the mean gradient

This module proves the gap-free singular-value comparison, the cubic matrix
iteration and its convergence, Gaussian privacy on standardized transcripts,
and the linear optimization bounds on the unit operator ball. The upper bound
uses a covering estimate for Gaussian noise. The normalized converse works
in known row-block coordinates and retains both record constraints in a
specialization of the HG08 fingerprinting argument. The nuclear-norm estimator
uses a measurable approximate rank-constrained fit. The numerical controls
compare bounds and scales. They do not assert a risk lower bound for a
specific competing algorithm.

The directional comparison uses the two singular frames separately. Averaging the
left and right quadratic forms avoids choosing eigenvectors of a symmetric dilation.
-/

@[expose] public section
noncomputable section
namespace DPTheory.PrivatePolarDescent

open MeasureTheory ProbabilityTheory Matrix HG08 ExactContinualCountingConstants
open scoped Matrix NNReal ENNReal
set_option maxHeartbeats 800000

def cubic (x : ℝ) := x * (3 - x^2) / 2

lemma cubic_error (x : ℝ) : 1 - cubic x = (1-x)^2 * (2+x)/2 := by
  unfold cubic
  ring

lemma cubic_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x ≤ cubic x ∧ cubic x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := hx
  have a : x ≤ cubic x := by
    unfold cubic
    nlinarith [mul_nonneg h (show 0 ≤ 1 - x^2 by nlinarith)]
  exact ⟨a,h.trans a,sub_nonneg.mp (by rw [cubic_error]; positivity)⟩

theorem cubic_growth {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    11/8*x ≤ cubic x := by
  obtain ⟨h,h'⟩ := hx
  unfold cubic
  nlinarith [mul_nonneg h (show 0 ≤ 1/4 - x^2 by nlinarith)]

lemma iter_range {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    x ≤ cubic^[k] x ∧ cubic^[k] x ∈ Set.Icc (0:ℝ) 1 := by
  induction k with
  | zero => exact ⟨le_rfl,hx⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (cubic_range ih.2).1,(cubic_range ih.2).2⟩

theorem warmup {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h : ℕ)
    (hh : 1/2 ≤ (11/8:ℝ)^h * x) : 1/2 ≤ cubic^[h] x := by
  induction h generalizing x with
  | zero => simpa using hh
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    by_cases h' : x ≤ 1/2
    · apply ih (cubic_range hx).2
      rw [pow_succ, mul_assoc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (cubic_growth ⟨hx.1,h'⟩) (by positivity))
    · exact (le_of_not_ge h').trans ((cubic_range hx).1.trans (iter_range (cubic_range hx).2 h).1)

theorem quadratic {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (h j : ℕ)
    (hh : 1/2 ≤ (11/8:ℝ)^h * x) :
    1 - cubic^[h+j] x ≤ (2/3:ℝ)*(3/4:ℝ)^(2^j) := by
  induction j with
  | zero => norm_num; linarith [warmup hx h hh]
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', cubic_error, pow_succ 2, pow_mul]
    have hu := (iter_range hx (h+j)).2.2
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) ih 2
    nlinarith [mul_nonneg (sq_nonneg (1 - cubic^[h+j] x)) (sub_nonneg.mpr hu)]

theorem gap_free {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    x * (1 - cubic^[k] x) ≤ (8/11:ℝ)^k := by
  induction k generalizing x with
  | zero => simp; nlinarith [hx.2, sq_nonneg x]
  | succ k ih =>
    rw [pow_succ]
    by_cases h : x ≤ 1/2
    · rw [Function.iterate_succ_apply]
      have hy := (cubic_range hx).2
      linarith [mul_le_mul_of_nonneg_right (cubic_growth ⟨hx.1,h⟩)
        (sub_nonneg.mpr (iter_range hy k).2.2), ih hy]
    · rw [Function.iterate_succ_apply']
      have hy := iter_range hx k
      set y := cubic^[k] x
      have hc : 1 - cubic y ≤ (8/11)*(1-y) := by
        rw [cubic_error]
        have hl : 1/2 ≤ y := by linarith [hy.1]
        have hu : y ≤ 1 := hy.2.2
        nlinarith [mul_nonneg (sub_nonneg.mpr hu)
          (show 0 ≤ 16/11 - (1-y)*(2+y) by nlinarith)]
      linarith [mul_le_mul_of_nonneg_left hc hx.1, ih hx]


variable {m d : ℕ}
abbrev Mat (m d : ℕ) := Matrix (Fin m) (Fin d) ℝ
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev L (A : Mat m d) := gramEigenvectorMat A
abbrev V (A : Mat m d) := matrixThinSVD_V A

def spectral (A : Mat m d) (p : Vec m) : Mat m d :=
  L A * diagonal p * V A

lemma pairing (A : Mat m d) (u : Vec m) (v : Vec d) :
    u ⬝ᵥ A *ᵥ v = matBilin A u v := by
  simp [matBilin, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma adj (A : Mat m d) (u : Vec m) (v : Vec d) :
    u ⬝ᵥ A *ᵥ v = Aᵀ *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma dot_sq (v : Vec d) : v ⬝ᵥ v = (lpNorm 2 v)^2 := by
  rw [lpNorm_two_sq]
  simp [dotProduct, sq]

lemma op_apply (A : Mat m d) (v : Vec d) :
    lpNorm 2 (A *ᵥ v) ≤ schattenInfNorm A * lpNorm 2 v := by
  have h := abs_matBilin_le_schattenInfNorm A (A *ᵥ v) v
  rw [← pairing, dot_sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [lpNorm_nonneg 2 (A *ᵥ v), mul_nonneg (schattenInfNorm_nonneg A) (lpNorm_nonneg 2 v)]

lemma op_adj (A : Mat m d) (u : Vec m) :
    lpNorm 2 (Aᵀ *ᵥ u) ≤ schattenInfNorm A * lpNorm 2 u := by
  have h := abs_matBilin_le_schattenInfNorm A u (Aᵀ *ᵥ u)
  rw [← pairing, adj, dot_sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [lpNorm_nonneg 2 (Aᵀ *ᵥ u), mul_nonneg (schattenInfNorm_nonneg A) (lpNorm_nonneg 2 u)]

lemma left_iso (A : Mat m d) (u : Vec m) :
    (L A)ᵀ *ᵥ u ⬝ᵥ (L A)ᵀ *ᵥ u = u ⬝ᵥ u := by
  rw [adj, transpose_transpose, mulVec_mulVec, gramEigenvectorMat_mul_transpose, one_mulVec]

lemma right_short (A : Mat m d) (v : Vec d) :
    V A *ᵥ v ⬝ᵥ V A *ᵥ v ≤ v ⬝ᵥ v := by
  let w := V A *ᵥ v
  have h : (V A)ᵀ *ᵥ w ⬝ᵥ (V A)ᵀ *ᵥ w ≤ w ⬝ᵥ w := by
    rw [adj, transpose_transpose, mulVec_mulVec, matrixThinSVD_V_mul_transpose]
    apply Finset.sum_le_sum
    intro i _
    rw [mulVec_diagonal]
    split <;> simp [mul_self_nonneg]
  have hn := sq_nonneg (lpNorm 2 (v - (V A)ᵀ *ᵥ w))
  rw [← dot_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, adj (V A)ᵀ v w, transpose_transpose, ← adj (V A) w v] at hn
  change w ⬝ᵥ w ≤ _
  change 0 ≤ v ⬝ᵥ v - w ⬝ᵥ w - (w ⬝ᵥ w - _) at hn
  linarith

lemma spec_dot (A : Mat m d) (p : Vec m) (u : Vec m) (v : Vec d) :
    u ⬝ᵥ spectral A p *ᵥ v = ∑ i, ((L A)ᵀ *ᵥ u) i * (p i * (V A *ᵥ v) i) := by
  rw [spectral, ← mulVec_mulVec, ← mulVec_mulVec, adj]
  simp only [dotProduct, mulVec_diagonal]

lemma spectral_norm (A : Mat m d) (p : Vec m) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i, |p i| ≤ b) : schattenInfNorm (spectral A p) ≤ b := by
  apply schattenInfNorm_le_of_bilinear _ hb
  intro u v hu hv
  rw [← pairing, spec_dot]
  let x := (L A)ᵀ *ᵥ u
  let y := V A *ᵥ v
  have hs : ∑ i, b * ((x i)^2 + (y i)^2) ≤ 2*b := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← lpNorm_two_sq, ← lpNorm_two_sq,
      ← dot_sq, ← dot_sq, left_iso, dot_sq u, hu]
    have h := right_short A v
    rw [dot_sq v,hv] at h
    change y ⬝ᵥ y ≤ _ at h
    nlinarith
  have hh : ∑ i, 2 * |x i * (p i * y i)| ≤ 2*b := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hs
    rw [abs_mul, abs_mul]
    nlinarith [mul_nonneg hb (sq_nonneg (|x i| - |y i|)),
      mul_le_mul_of_nonneg_right (hp i) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (y i))),
      congrArg (fun z => b*z) (sq_abs (x i)), congrArg (fun z => b*z) (sq_abs (y i))]
  rw [← Finset.mul_sum] at hh
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by change ∑ i, |x i * (p i * y i)| ≤ b; linarith)


lemma svd_left (A : Mat m d) : (L A)ᵀ * A = diagonal (singularVal A) * V A := by
  calc
    _ = (L A)ᵀ * (L A * diagonal (singularVal A) * V A) :=
      congrArg ((L A)ᵀ * ·) (matrix_thinSVD_eq A)
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_mul_gramEigenvectorMat, one_mul]

lemma svd_right (A : Mat m d) : A * (V A)ᵀ = L A * diagonal (singularVal A) := by
  have h : diagonal (singularVal A) * (V A * (V A)ᵀ) = diagonal (singularVal A) := by
    rw [matrixThinSVD_V_mul_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp_all
  calc
    _ = L A * ((L A)ᵀ * A) * (V A)ᵀ := by
      rw [← Matrix.mul_assoc, gramEigenvectorMat_mul_transpose, Matrix.one_mul]
    _ = _ := by rw [svd_left, Matrix.mul_assoc, Matrix.mul_assoc, h]

lemma residual (Y : Mat m d) (p : Vec m) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i, singularVal Y i * (1 - p i) ≤ c)
    (u : Vec m) (v : Vec d) (hu : lpNorm 2 u = 1) (hv : lpNorm 2 v = 1) :
    let P := spectral Y p
    2 * (u ⬝ᵥ Y *ᵥ v) ≤ (Pᵀ *ᵥ u ⬝ᵥ Yᵀ *ᵥ u) + (P *ᵥ v ⬝ᵥ Y *ᵥ v) + 2*c := by
  intro P
  let x := (L Y)ᵀ *ᵥ u
  let y := V Y *ᵥ v
  let t := singularVal Y
  have h₀ : u ⬝ᵥ Y *ᵥ v = ∑ i, x i * (t i * y i) :=
    (congrArg (fun Z => u ⬝ᵥ Z *ᵥ v) (matrix_thinSVD_eq Y)).trans (spec_dot Y t u v)
  have h₁ : Pᵀ *ᵥ u ⬝ᵥ Yᵀ *ᵥ u = ∑ i, x i * (p i * (t i * x i)) := by
    have he := congrArg Matrix.transpose (svd_right Y)
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at he
    rw [← adj, spec_dot, mulVec_mulVec, he, ← mulVec_mulVec]
    simp only [x,t,mulVec_diagonal]
  have h₂ : P *ᵥ v ⬝ᵥ Y *ᵥ v = ∑ i, (t i * y i) * (p i * y i) := by
    rw [dotProduct_comm, spec_dot, mulVec_mulVec, svd_left, ← mulVec_mulVec]
    simp only [y,t,mulVec_diagonal]
  have h₃ : ∑ i, c * (x i ^ 2 + y i ^ 2) ≤ 2*c := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← lpNorm_two_sq, ← lpNorm_two_sq,
      ← dot_sq, ← dot_sq, left_iso, dot_sq u, hu]
    have h := right_short Y v
    rw [dot_sq v,hv] at h
    change y ⬝ᵥ y ≤ _ at h
    nlinarith
  rw [h₀,h₁,h₂]
  refine le_trans ?_ (add_le_add_right h₃ _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ht : 0 ≤ t i := singularVal_nonneg Y i
  have hi : t i * (1-p i) ≤ c := hp i
  linarith [mul_nonneg ht (sq_nonneg (x i - y i)),
    mul_le_mul_of_nonneg_right hi (add_nonneg (sq_nonneg (x i)) (sq_nonneg (y i)))]

lemma unit_bilin (A : Mat m d) {u : Vec m} {v : Vec d}
    (hu : lpNorm 2 u ≤ 1) (hv : lpNorm 2 v ≤ 1) :
    |u ⬝ᵥ A *ᵥ v| ≤ schattenInfNorm A := by
  rw [pairing]
  refine (abs_matBilin_le_schattenInfNorm _ _ _).trans ?_
  have h := schattenInfNorm_nonneg A
  exact (mul_le_of_le_one_right (mul_nonneg h (lpNorm_nonneg _ _)) hv).trans
    (mul_le_of_le_one_right h hu)

theorem singular_direction (A Y : Mat m d) (p : Vec m) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ i, singularVal Y i * (1 - p i) ≤ c) (hb : ∀ i, |p i| ≤ 1)
    (u : Vec m) (v : Vec d) (hu : lpNorm 2 u = 1) (hv : lpNorm 2 v = 1)
    {t : ℝ} (ht : 0 ≤ t) (ha : A *ᵥ v = t • u) (ha' : Aᵀ *ᵥ u = t • v) :
    let P := spectral Y p
    t * (1 - u ⬝ᵥ P *ᵥ v) ≤ min (2*t) (2*schattenInfNorm (Y-A) + c) := by
  intro P
  have hP : schattenInfNorm P ≤ 1 := spectral_norm Y p zero_le_one hb
  refine le_min ?_ ?_
  · nlinarith [(abs_le.mp ((unit_bilin P hu.le hv.le).trans hP)).1]
  have h₀ := (abs_le.mp (unit_bilin (Y-A) hu.le hv.le)).1
  have h₁ := (abs_le.mp (unit_bilin (Y-A) hu.le
    ((op_adj P u).trans (by rw [hu,mul_one]; exact hP)))).2
  have h₂ := (abs_le.mp (unit_bilin (Y-A)
    ((op_apply P v).trans (by rw [hv,mul_one]; exact hP)) hv.le)).2
  rw [sub_mulVec, dotProduct_sub, ha, dotProduct_smul, dot_sq, hu] at h₀
  rw [adj, transpose_sub, sub_mulVec, sub_dotProduct, ha', smul_dotProduct,
    dotProduct_comm v, ← adj P, dotProduct_comm (Yᵀ *ᵥ u)] at h₁
  rw [sub_mulVec, dotProduct_sub, ha, dotProduct_smul, dotProduct_comm _ u] at h₂
  have hr := residual Y p hc hp u v hu hv
  change 2 * (u ⬝ᵥ Y *ᵥ v) ≤ (Pᵀ *ᵥ u ⬝ᵥ Yᵀ *ᵥ u) + (P *ᵥ v ⬝ᵥ Y *ᵥ v) + 2*c at hr
  simp only [smul_eq_mul] at h₀ h₁ h₂
  linarith


def mode (A P : Mat m d) (i : Fin m) :=
  singularVal A i * (1 - (L A).col i ⬝ᵥ P *ᵥ (V A).row i)

lemma excess_sum (A P : Mat m d) :
    schattenNorm 1 A - matIP A P = ∑ i, mode A P i := by
  have hn : schattenNorm 1 A = ∑ i, singularVal A i := by rw [schattenNorm_eq_rpow]; simp
  rw [hn, matIP_comm, matIP_eq_trace_mul_transpose]
  conv_lhs =>
    rhs
    rw [matrix_thinSVD_eq A, transpose_mul, transpose_mul, diagonal_transpose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  simp only [trace, diag, mul_diagonal, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((L A)ᵀ * (P * (V A)ᵀ)) i i = (L A).col i ⬝ᵥ P *ᵥ (V A).row i := rfl
  rw [he, mode]
  ring

lemma frame (A : Mat m d) (i : Fin m) (hi : singularVal A i ≠ 0) :
    lpNorm 2 ((L A).col i) = 1 ∧ lpNorm 2 ((V A).row i) = 1 ∧
    A *ᵥ (V A).row i = singularVal A i • (L A).col i ∧
    Aᵀ *ᵥ (L A).col i = singularVal A i • (V A).row i := by
  refine ⟨?_,?_,?_,?_⟩
  · have h : (L A).col i ⬝ᵥ (L A).col i = 1 := by
      change ((L A)ᵀ * L A) i i = 1
      rw [transpose_mul_gramEigenvectorMat, one_apply_eq]
    rw [dot_sq] at h
    nlinarith [lpNorm_nonneg 2 ((L A).col i)]
  · have h : (V A).row i ⬝ᵥ (V A).row i = 1 := by
      change (V A * (V A)ᵀ) i i = 1
      rw [matrixThinSVD_V_mul_transpose, diagonal_apply_eq, ite_eq_right hi]
    rw [dot_sq] at h
    nlinarith [lpNorm_nonneg 2 ((V A).row i)]
  · funext j
    change (A * (V A)ᵀ) j i = singularVal A i * L A j i
    rw [svd_right, mul_diagonal, mul_comm]
  · funext j
    change (Aᵀ * (L A)) j i = singularVal A i * V A i j
    have h := congrArg Matrix.transpose (svd_left A)
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at h
    rw [h, mul_diagonal, transpose_apply, mul_comm]

def coeff (K : Option ℕ) (a s : ℝ) :=
  match K with
  | none => (1:ℝ)
  | some k => cubic^[k] (s/a)

def charge (K : Option ℕ) (a : ℝ) :=
  match K with
  | none => (0:ℝ)
  | some k => a * (8/11:ℝ)^k

def polar (Y : Mat m d) (K : Option ℕ := none) (a : ℝ := 0) :=
  spectral Y fun i => coeff K a (singularVal Y i)

lemma coeff_bounds (K : Option ℕ) {a s : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    |coeff K a s| ≤ 1 ∧ s * (1 - coeff K a s) ≤ charge K a := by
  cases K with
  | none => simp [coeff, charge]
  | some k =>
    rcases (hs.trans ha).eq_or_lt with h|h
    · have h0 : s = 0 := by linarith
      have hz : cubic^[k] 0 = 0 := Function.iterate_fixed (show cubic 0 = 0 by norm_num [cubic]) k
      simp [coeff,charge,h0,← h,hz]
    have hx : s/a ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one h).mpr ha⟩
    have hy := (iter_range hx k).2
    refine ⟨(abs_of_nonneg hy.1).trans_le hy.2,?_⟩
    have hg := mul_le_mul_of_nonneg_left (gap_free hx k) h.le
    rw [← mul_assoc, mul_div_cancel₀ _ h.ne'] at hg
    exact hg

theorem feasible (Y : Mat m d) (K : Option ℕ) {a : ℝ} (ha : schattenInfNorm Y ≤ a) :
    schattenInfNorm (polar Y K a) ≤ 1 :=
  spectral_norm _ _ zero_le_one fun i => (coeff_bounds K (singularVal_nonneg Y i)
    ((singularVal_le_schattenInfNorm Y i).trans ha)).1

lemma mode_bound (A Y : Mat m d) (K : Option ℕ) {a : ℝ} (ha : schattenInfNorm Y ≤ a)
    (i : Fin m) :
    mode A (polar Y K a) i ≤ min (2*singularVal A i) (2*schattenInfNorm (Y-A) + charge K a) := by
  have hc : 0 ≤ charge K a := by
    have h := (schattenInfNorm_nonneg Y).trans ha
    cases K <;> simp only [charge] <;> positivity
  by_cases hi : singularVal A i = 0
  · simp [mode,hi,add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (schattenInfNorm_nonneg (Y-A))) hc]
  obtain ⟨hu,hv,h,h'⟩ := frame A i hi
  have hb := fun j => coeff_bounds K (singularVal_nonneg Y j)
    ((singularVal_le_schattenInfNorm Y j).trans ha)
  exact singular_direction A Y (fun j => coeff K a (singularVal Y j)) hc
    (fun j => (hb j).2) (fun j => (hb j).1) _ _ hu hv (singularVal_nonneg _ _) h h'

/-- Lemma 4, for unrelated singular bases, including rectangular and singular inputs. -/
theorem directional_loss (A Y : Mat m d) (K : Option ℕ) {a : ℝ} (ha : schattenInfNorm Y ≤ a) :
    0 ≤ schattenNorm 1 A - matIP A (polar Y K a) ∧
    schattenNorm 1 A - matIP A (polar Y K a) ≤
      ∑ i, min (2*singularVal A i) (2*schattenInfNorm (Y-A) + charge K a) := by
  constructor
  · exact sub_nonneg.mpr ((le_abs_self _).trans ((abs_matIP_le_nuclear_mul_op _ _).trans
      (mul_le_of_le_one_right (schattenNorm_nonneg _ _) (feasible Y K ha))))
  · rw [excess_sum]
    exact Finset.sum_le_sum fun i _ => mode_bound A Y K ha i


theorem exact_polar (A : Mat m d) :
    schattenInfNorm (polar A) ≤ 1 ∧ matIP A (polar A) = schattenNorm 1 A := by
  have h := directional_loss A A none (le_refl (schattenInfNorm A))
  have hz : schattenInfNorm (0 : Mat m d) = 0 := by
    refine le_antisymm ?_ (schattenInfNorm_nonneg _)
    apply schattenInfNorm_le_of_bilinear _ le_rfl
    intros
    simp [matBilin]
  have hu : ∑ i, min (2*singularVal A i) (2*schattenInfNorm (A-A) + charge none (schattenInfNorm A)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (min_le_right _ _).trans (by simp [hz,charge])
  exact ⟨feasible A none (a := schattenInfNorm A) (le_refl (schattenInfNorm A)), (sub_eq_zero.mp (le_antisymm (h.2.trans hu) h.1)).symm⟩

lemma polar_start (A : Mat m d) (a : ℝ) :
    polar A (some 0) a = a⁻¹ • A := by
  have h : (fun i => coeff (some 0) a (singularVal A i)) = a⁻¹ • singularVal A := by
    funext i
    simp [coeff, div_eq_mul_inv, mul_comm]
  rw [polar, spectral, h, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← matrix_thinSVD_eq]

theorem polar_step (A : Mat m d) (a : ℝ) (k : ℕ) :
    let P := polar A (some k) a
    polar A (some (k+1)) a = (1/2:ℝ) • ((3:ℝ) • P - P * Pᵀ * P) := by
  intro P
  let p := fun i => coeff (some k) a (singularVal A i)
  have he : diagonal p * (V A * (V A)ᵀ) = diagonal p := by
    rw [matrixThinSVD_V_mul_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    split
    · rename_i h
      have hz := Function.iterate_fixed (show cubic 0 = 0 by norm_num [cubic]) k
      simp [p,coeff,h,hz]
    · simp
  have h₁ : P * Pᵀ = L A * diagonal p * diagonal p * (L A)ᵀ := by
    change (L A * diagonal p * V A) * (L A * diagonal p * V A)ᵀ = _
    rw [transpose_mul, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (L A * _), Matrix.mul_assoc (L A), he, ← Matrix.mul_assoc]
  have h₂ : P * Pᵀ * P = spectral A (fun i => p i * p i * p i) := by
    rw [h₁]
    change _ * (L A * diagonal p * V A) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L A)ᵀ,
      transpose_mul_gramEigenvectorMat, Matrix.mul_one, Matrix.mul_assoc (L A),
      diagonal_mul_diagonal, Matrix.mul_assoc (L A), diagonal_mul_diagonal]
    rfl
  have h₃ : (fun i => coeff (some (k+1)) a (singularVal A i)) =
      (1/2:ℝ) • ((3:ℝ) • p - (fun i => p i * p i * p i)) := by
    funext i
    simp [p,coeff,Function.iterate_succ_apply', cubic]
    ring
  rw [h₂]
  unfold P polar spectral
  have hd : diagonal ((3:ℝ) • p - (fun i => p i * p i * p i)) =
      diagonal ((3:ℝ) • p) - diagonal (fun i => p i * p i * p i) := (diagonal_sub _ _).symm
  rw [h₃, diagonal_smul, hd, diagonal_smul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]

open Filter Topology

lemma polar_limit (Y : Mat m d) :
    Tendsto (fun k : ℕ => polar Y (some k) (schattenInfNorm Y)) atTop (𝓝 (polar Y)) := by
  let a := schattenInfNorm Y
  have h : Tendsto (fun k : ℕ => diagonal (fun i => coeff (some k) a (singularVal Y i)) * V Y)
      atTop (𝓝 (diagonal (fun i => coeff none 0 (singularVal Y i)) * V Y)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [diagonal_mul, coeff]
    by_cases hi : singularVal Y i = 0
    · have h0 : V Y i j = 0 := by simp [V, matrixThinSVD_V, diagonal_mul, hi]
      simp [h0]
    have hs := lt_of_le_of_ne (singularVal_nonneg Y i) (Ne.symm hi)
    have ha : singularVal Y i ≤ a := singularVal_le_schattenInfNorm Y i
    have hh : Tendsto (fun k : ℕ => cubic^[k] (singularVal Y i/a)) atTop (𝓝 1) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/11)
        (by norm_num)).const_mul a
      have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub (ht.div_const (singularVal Y i))
      simp only [mul_zero,zero_div,sub_zero] at hl
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
      · intro k
        have hg := (coeff_bounds (some k) hs.le ha).2
        simp only [coeff,charge] at hg
        apply sub_le_comm.mp
        rw [le_div_iff₀ hs, mul_comm]
        exact hg
      · exact fun k => (le_abs_self _).trans (coeff_bounds (some k) hs.le ha).1
    exact hh.mul_const _
  simp only [polar, spectral, Matrix.mul_assoc]
  exact ((continuous_const (y := L Y)).matrix_mul (continuous_id (X := Mat m d))).continuousAt.tendsto.comp h

theorem measurable_polar : Measurable (fun A : Mat m d => polar A) := by
  apply measurable_of_tendsto_metrizable' (f := fun k (A : Mat m d) => polar A (some k) (schattenInfNorm A)) atTop
  · intro k
    induction k with
    | zero =>
      simp only [polar_start]
      exact continuous_schattenInfNorm.measurable.inv.smul measurable_id
    | succ k ih =>
      simp only [polar_step]
      exact (show Continuous (fun X : Mat m d => (1/2:ℝ) • ((3:ℝ) • X - X * Xᵀ * X)) by fun_prop).measurable.comp ih
  · exact tendsto_pi_nhds.mpr polar_limit


theorem gaussian_op_sq {m b : ℕ}
    (hm : 1 ≤ m) (hmb : m ≤ b) :
    let μG : Measure (Fin (m * b) → ℝ) := Measure.pi (fun _ : Fin (m * b) => gaussianReal 0 1)
    Integrable (fun ω => (schattenInfNorm (vecToMat ω)) ^ 2) μG ∧
    ∫ ω, (schattenInfNorm (vecToMat ω)) ^ 2 ∂μG ≤ 72 * (b : ℝ) := by
  intro μG
  have hb : 1 ≤ b := le_trans hm hmb
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hmgf : ∀ (_i : Fin (m * b)) (c : ℝ),
      ∫⁻ y, ENNReal.ofReal (Real.exp (c * y)) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (c ^ 2 / 2)) := fun _ c => by
    have hint := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) c
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (Real.exp_pos _).le),
        mgf_gaussianReal_std c]
  have hX_m : Measurable (fun ω : Fin (m * b) → ℝ => schattenInfNorm (vecToMat ω)) :=
    (continuous_schattenInfNorm.comp continuous_vecToMat).measurable
  have htail : ∀ t : ℝ, 8 * Real.sqrt (b : ℝ) ≤ t →
      μG {ω | t < schattenInfNorm (vecToMat ω)} ≤
        ENNReal.ofReal (2 * (9 : ℝ) ^ (2 * b) * Real.exp (-(t ^ 2) / 8)) := fun t ht => by
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    refine (prob_schattenInfNorm_gt_le_of_mgf (fun _ => gaussianReal 0 1) hmgf ht0).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (9 : ℝ) ^ (m + b) ≤ (9 : ℝ) ^ (2 * b) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 9) (by omega : m + b ≤ 2 * b)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Real.exp_pos _).le
  have hlin := lintegral_sq_le_of_subgauss_tail hX_m (fun ω => schattenInfNorm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 2 * (9 : ℝ) ^ (2 * b)) (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt (b : ℝ)) htail
  have hrhs_le : (8 * Real.sqrt (b : ℝ)) ^ 2 + 8 * (2 * (9 : ℝ) ^ (2 * b)) * Real.exp (-((8 * Real.sqrt (b : ℝ)) ^ 2) / 8) ≤
      72 * (b : ℝ) := by
    have hsq : (8 * Real.sqrt (b : ℝ)) ^ 2 = 64 * (b : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hb0.le]; ring
    rw [hsq]
    have hexp_le : (9 : ℝ) ^ (2 * b) * Real.exp (-(64 * (b : ℝ)) / 8) ≤ 1 / 2 := by
      have harg : -(64 * (b : ℝ)) / 8 = -((8 : ℝ) * (b : ℝ)) := by ring
      rw [harg, Real.exp_neg]
      have hbase : (9 : ℝ) ^ (2 * b) = (81 : ℝ) ^ b := by rw [pow_mul]; norm_num
      have he8 : (256 : ℝ) ≤ Real.exp 8 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ (Real.exp 1) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h2e 8
        rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow; exact hpow
      have he8b : (256 : ℝ) ^ b ≤ Real.exp ((8 : ℝ) * (b : ℝ)) := by
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 256) he8 b
        rw [← Real.exp_natCast_mul] at hpow
        simpa [mul_comm] using hpow
      rw [hbase, ← div_eq_mul_inv]
      calc (81 : ℝ) ^ b / Real.exp ((8 : ℝ) * (b : ℝ))
          ≤ (81 : ℝ) ^ b / (256 : ℝ) ^ b := div_le_div_of_nonneg_left (by positivity) (by positivity) he8b
        _ = (81 / 256 : ℝ) ^ b := (div_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
        _ = 1 / 2 := pow_one _
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hlin_op : ∫⁻ ω, ENNReal.ofReal ((schattenInfNorm (vecToMat ω)) ^ 2) ∂μG ≤ ENNReal.ofReal (72 * (b : ℝ)) :=
    hlin.trans (ENNReal.ofReal_le_ofReal hrhs_le)
  have hv_m : Measurable (fun ω : Fin (m * b) → ℝ => (schattenInfNorm (vecToMat ω)) ^ 2) :=
    (continuous_schattenInfNorm.comp continuous_vecToMat).measurable.pow_const 2
  have hint : Integrable (fun ω => (schattenInfNorm (vecToMat ω)) ^ 2) μG := by
    refine ⟨hv_m.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have heq : ∀ ω : Fin (m * b) → ℝ,
        ‖(schattenInfNorm (vecToMat ω)) ^ 2‖ₑ = ENNReal.ofReal ((schattenInfNorm (vecToMat ω)) ^ 2) := fun ω => by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    simp_rw [heq]
    exact lt_of_le_of_lt hlin_op ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof : ENNReal.ofReal (∫ ω, (schattenInfNorm (vecToMat ω)) ^ 2 ∂μG) ≤
      ENNReal.ofReal (72 * (b : ℝ)) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    exact hlin_op
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof

lemma profile {X Y : Type} [MeasurableSpace Y] {M : X → Measure Y}
    {Adj : X → X → Prop} {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ)
    (h : ProbFDP M Adj (Paper17.gaussianTradeoff μ)) :
    ProbApproxDP M Adj ε (analyticDelta μ ε) := by
  rw [← gaussian_gap hμ]
  apply gdp_approx hε
  refine ⟨h.1,Paper03.isContinuousTradeoff_gaussianTradeoff μ |>.1,?_⟩
  intro x y hxy t ht
  unfold Paper03.gaussianTradeoff
  rw [Paper17.tradeoffFn_gaussianReal_eq _ _ one_ne_zero ht.1]
  simpa [abs_of_pos hμ] using h.2.2 x y hxy t ht

theorem adaptive_accounting {X : Type} {Adj : X → X → Prop} {ε μ : ℝ}
    (hε : 0 ≤ ε) (hμ : 0 < μ) (T : ℕ)
    (q : ∀ t : Fin T, X → (Fin t.val → ℝ) → ℝ)
    (hq : ∀ t x, Measurable (q t x))
    (h : ∀ x y, Adj x y → ∀ z, Paper17.adaptiveQuadVar 1 T q x y z ≤ μ^2) :
    ProbApproxDP (Paper17.adaptiveGaussKernel 1 T q) Adj ε (analyticDelta μ ε) := by
  apply profile hε hμ
  exact Paper17.theorem1_part1_adaptiveGaussFilter_probFDP one_pos hμ.le T q hq h


def lambda (δ : ℝ) := Real.sqrt (2*Real.log (1.25/δ))

lemma lambda_one {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/100) : 1 ≤ lambda δ := by
  have h : Real.exp 1 ≤ 1.25/δ := (le_div_iff₀ hδ).mpr (by nlinarith [Real.exp_one_lt_d9])
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp] at h
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem calibration {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    analyticDelta (ε / lambda δ) ε ≤ δ := by
  let l := lambda δ
  have hl : 1 ≤ l := lambda_one hδ hd
  have hl0 : 0 < l := by linarith
  have hs : l^2 = 2*Real.log (1.25/δ) := by
    have hh := Real.log_nonneg (show 1 ≤ 1.25/δ from (le_div_iff₀ hδ).mpr (by linarith))
    exact Real.sq_sqrt (by positivity)
  let z := l - ε/l/2
  have hz : 0 ≤ z := by
    have h := (div_le_one hl0).mpr (he.trans hl)
    unfold z
    linarith
  have ht : Paper03.stdNormalCDF (-z) ≤ 1/2 * Real.exp (-(z^2)/2) :=
    Paper12.stdNormalCDF_neg_le_half_exp hz
  have hz' : -(z^2)/2 ≤ 1/2 - Real.log (1.25/δ) := by
    have hh : l*(ε/l) = ε := mul_div_cancel₀ _ hl0.ne'
    unfold z
    nlinarith [sq_nonneg (ε/l)]
  have he' : Real.exp (1/2) ≤ 2 := by
    have h : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9]
  have hb := Real.exp_le_exp.mpr hz'
  rw [Real.exp_sub,Real.exp_log (by positivity),div_div_eq_mul_div] at hb
  unfold analyticDelta
  rw [show ε / lambda δ / 2 - ε / (ε / lambda δ) = -z by
    change ε / l / 2 - ε / (ε/l) = -(l - ε/l/2)
    field_simp
    ring]
  refine (sub_le_self _ (mul_nonneg (Real.exp_pos _).le ?_)).trans (ht.trans ?_)
  · exact ENNReal.toReal_nonneg
  · have hb' : Real.exp (-(z^2)/2) ≤ 2*δ := hb.trans ((div_le_iff₀ (by norm_num)).mpr (by
      exact (mul_le_mul_of_nonneg_right he' hδ.le).trans (mul_le_mul_of_nonneg_left
        (by linarith : δ ≤ δ*1.25) (by norm_num) |>.trans_eq (by ring))) )
    linarith


abbrev noise (m d : ℕ) := Measure.pi fun _ : Fin (m*d) => gaussianReal 0 1

lemma gaussian_op (hm : 1 ≤ m) (hmd : m ≤ d) :
    Integrable (fun z => schattenInfNorm (vecToMat (m := m) (b := d) z)) (noise m d) ∧
    ∫ z, schattenInfNorm (vecToMat (m := m) (b := d) z) ∂noise m d ≤ 9*Real.sqrt d := by
  let f := fun z => schattenInfNorm (vecToMat (m := m) (b := d) z)
  obtain ⟨hi,hb⟩ := gaussian_op_sq hm hmd
  have hf : Integrable f (noise m d) := by
    refine (hi.add (integrable_const 1)).mono'
      (continuous_schattenInfNorm.comp continuous_vecToMat).aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    change ‖f z‖ ≤ f z ^ 2 + 1
    have hn : 0 ≤ f z := schattenInfNorm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    nlinarith [sq_nonneg (f z - 1)]
  refine ⟨hf,?_⟩
  let a := 9*Real.sqrt d
  have hh : ∫ z, 2*a*f z ∂noise m d ≤ ∫ z, f z^2 + a^2 ∂noise m d :=
    integral_mono (hf.const_mul _) (hi.add (integrable_const _)) fun z => by
      change 2*a*f z ≤ f z^2 + a^2
      nlinarith [sq_nonneg (f z - a)]
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul] at hh
  have ha : a^2 = 81*(d:ℝ) := by unfold a; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  change ∫ z, f z ^ 2 ∂noise m d ≤ _ at hb
  change ∫ z, f z ∂noise m d ≤ a
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp : 0 < a := by unfold a; positivity
  nlinarith

def excess (A W : Mat m d) := schattenNorm 1 A - matIP A W

def noisy (A : Mat m d) (σ : ℝ) (z : Vec (m*d)) := A + σ • vecToMat z

def tail (A : Mat m d) (s : ℝ) := ∑ i, min (singularVal A i) s

/-- Expected directional loss under an independent Gaussian in every entry.
The universal constant uses a finite covering estimate for the operator norm. -/
theorem spectral_tail (hm : 1 ≤ m) (hmd : m ≤ d) (A : Mat m d) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ z, excess A (polar (noisy A σ z)) ∂noise m d ≤ 18 * tail A (σ*Real.sqrt d) := by
  let f := fun z => schattenInfNorm (vecToMat (m := m) (b := d) z)
  let g := fun i z => min (2*singularVal A i) (2*σ*f z)
  obtain ⟨hi,hb⟩ := gaussian_op hm hmd
  have hg : ∀ i, Integrable (g i) (noise m d) :=
    fun i => (integrable_const _).inf (hi.const_mul _)
  have h : ∀ z, 0 ≤ excess A (polar (noisy A σ z)) ∧
      excess A (polar (noisy A σ z)) ≤ ∑ i, g i z := by
    intro z
    have he : noisy A σ z - A = σ • vecToMat z := add_sub_cancel_left _ _
    have hl := directional_loss A (noisy A σ z) none (le_refl _)
    rw [he,schattenInfNorm_smul,abs_of_nonneg hσ] at hl
    simp only [charge,add_zero,← mul_assoc] at hl
    exact hl
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => (h z).1)
    (integrable_finsetSum _ fun i _ => hg i) (ae_of_all _ fun z => (h z).2)).trans ?_
  rw [integral_finsetSum _ fun i _ => hg i, tail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h₁ := integral_mono (hg i) (integrable_const (2*singularVal A i))
    (show g i ≤ fun _ => 2*singularVal A i from fun _ => min_le_left _ _)
  rw [integral_const,probReal_univ,one_smul] at h₁
  have h₂ := integral_mono (hg i) (hi.const_mul (2*σ))
    (show g i ≤ fun z => 2*σ*f z from fun _ => min_le_right _ _)
  rw [integral_const_mul] at h₂
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 18)]
  exact le_min (by linarith [singularVal_nonneg A i])
    (h₂.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*σ)).trans_eq (by ring)))

lemma support_le_rank (A : Mat m d) :
    (Finset.univ.filter fun i => singularVal A i ≠ 0).card ≤ A.rank := by
  classical
  have he : diagonal (singularVal A) = (L A)ᵀ * (A * (V A)ᵀ) := by
    rw [svd_right, ← Matrix.mul_assoc, transpose_mul_gramEigenvectorMat, Matrix.one_mul]
  have hr : (diagonal (singularVal A)).rank ≤ A.rank := by
    rw [he]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  rw [rank_diagonal,Fintype.card_subtype] at hr
  exact hr

lemma tail_rank (A : Mat m d) {k : ℕ} (hk : A.rank ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    tail A s ≤ k*s := by
  unfold tail
  let I := Finset.univ.filter fun i => singularVal A i ≠ 0
  calc
    _ = ∑ i ∈ I, min (singularVal A i) s := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi h
      simp only [Finset.mem_filter,hi,true_and,not_not] at h
      rw [h,min_eq_left hs]
    _ ≤ ∑ _i ∈ I, s := Finset.sum_le_sum fun _ _ => min_le_right _ _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (support_le_rank A).trans hk) hs

theorem rank_upper (hm : 1 ≤ m) (hmd : m ≤ d) (A : Mat m d) {k : ℕ} (hk : A.rank ≤ k)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ z, excess A (polar (noisy A σ z)) ∂noise m d ≤ 18*k*σ*Real.sqrt d :=
  (spectral_tail hm hmd A hσ).trans ((mul_le_mul_of_nonneg_left
    (tail_rank A hk (by positivity : 0 ≤ σ*Real.sqrt d)) (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring))


variable {n k r : ℕ}

def avg (X : Fin n → Mat m d) := (1/(n:ℝ)) • ∑ i, X i

def Record (m d r : ℕ) (B : ℝ) :=
  {X : Mat m d // schattenNorm 1 X ≤ B ∧ schattenNorm 2 X ≤ B/Real.sqrt r}

def mean {B : ℝ} (X : Fin n → Record m d r B) := avg fun i => (X i).val

lemma mean_budget {B : ℝ} (hn : 0 < n) (X : Fin n → Record m d r B) :
    schattenNorm 1 (mean X) ≤ B := by
  rw [mean,avg,schattenNorm_smul one_pos,abs_of_nonneg (by positivity)]
  have hs : schattenNorm 1 (∑ i, (X i).val) ≤ ∑ _i : Fin n, B :=
    (schattenNorm_sum_le le_rfl _ _).trans (Finset.sum_le_sum fun i _ => (X i).property.1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq (by field_simp)

lemma sensitivity {B : ℝ} (hb : 0 < B) (X Y : Fin n → Record m d r B)
    [DecidableEq (Record m d r B)] (h : HammingAdj X Y) :
    Paper17.l2Norm (matToVec (mean Y) - matToVec (mean X)) ≤ 2*B/(n*Real.sqrt r) := by
  have he (A : Mat m d) : Paper17.l2Norm (matToVec A) = schattenNorm 2 A := by
    rw [schattenNorm_two_eq_sqrt_frob]
    have hi := matIP_eq_vecIP A A
    unfold matIP vecIP at hi
    simp only [Paper17.l2Norm,Paper17.l2NormSq,frobNormSq,sq,hi]
  rw [← matToVec_sub,he,mean,mean,avg,avg,← smul_sub,← Finset.sum_sub_distrib,
    schattenNorm_smul (by norm_num), abs_of_nonneg (by positivity)]
  let I := Finset.univ.filter fun i => X i ≠ Y i
  have hi : I.card ≤ 1 := h
  have hs : (∑ i, ((Y i).val - (X i).val)) = ∑ i ∈ I, ((Y i).val - (X i).val) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi h'
    simp only [Finset.mem_filter,hi,true_and,not_not] at h'
    rw [h',sub_self]
  rw [hs]
  have hu : schattenNorm 2 (∑ i ∈ I, ((Y i).val - (X i).val)) ≤ ∑ _i ∈ I, (B/Real.sqrt r+B/Real.sqrt r) :=
    (schattenNorm_sum_le (by norm_num) _ _).trans (Finset.sum_le_sum fun i _ =>
      (schattenNorm_sub_le (by norm_num) _ _).trans (add_le_add (Y i).property.2 (X i).property.2))
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have hi' : (I.card:ℝ) ≤ 1 := by exact_mod_cast hi
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_of_le_one_left (by positivity) hi'))
    (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq ?_
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def output (A : Mat m d) (σ : ℝ) := (noise m d).map fun z => polar (noisy A σ z)

lemma post_eq (F : Mat m d → Mat m d) (hF : Measurable F) (A : Mat m d) (σ : ℝ) :
    (noise m d).map (fun z => F (noisy A σ z)) = (Paper17.gaussianVecMeasure (matToVec A) (Paper17.nnSq σ)).map
      (fun z => F (vecToMat (m := m) (b := d) z)) := by
  let f := fun (i : Fin (m*d)) (x : ℝ) => σ*x + matToVec A i
  have hf : ∀ i, Measurable (f i) := by intro i; unfold f; fun_prop
  have he : (noise m d).map (fun z i => f i (z i)) =
      Paper17.gaussianVecMeasure (matToVec A) (Paper17.nnSq σ) := by
    have : ∀ i, IsProbabilityMeasure ((gaussianReal 0 1).map (f i)) :=
      fun i => isProbabilityMeasure_map_measurable (hf i)
    unfold noise
    rw [Measure.pi_map_pi (f := f) (fun i => (hf i).aemeasurable)]
    simp [f,Paper17.gaussianReal_map_affine,Paper17.gaussianVecMeasure]
  rw [← he,Measure.map_map (show Measurable (fun z => F (vecToMat (m := m) (b := d) z)) from hF.comp continuous_vecToMat.measurable)
    (show Measurable (fun z : Vec (m*d) => fun i => f i (z i)) by unfold f; fun_prop)]
  congr 1
  funext z
  have h : (fun i => f i (z i)) = matToVec (noisy A σ z) := by
    rw [noisy,matToVec_add,matToVec_smul,matToVec_vecToMat]
    funext i
    exact add_comm _ _
  simp [h,vecToMat_matToVec]

def scale (B ε δ : ℝ) (n r : ℕ) := 2*B/(n*Real.sqrt r) * (lambda δ/ε)

theorem private_post {B ε δ : ℝ} (hb : 0 < B) (hn : 0 < n) (hr : 0 < r)
    (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100)
    [DecidableEq (Record m d r B)] {F : Mat m d → Mat m d} (hF : Measurable F) :
    ProbApproxDP (fun X : Fin n → Record m d r B => (noise m d).map (fun z => F (noisy (mean X) (scale B ε δ n r) z)))
      HammingAdj ε δ := by
  let Δ := 2*B/(n*Real.sqrt r)
  have hp : 0 < Δ := by unfold Δ; positivity
  have hl : 0 < lambda δ := lt_of_lt_of_le one_pos (lambda_one hδ hd)
  have hs : 0 < scale B ε δ n r := by unfold scale; positivity
  have hf := Paper17.gaussianVecMech_probFDP (fun X : Fin n → Record m d r B => matToVec (mean X))
    hp.le hs (Adj := HammingAdj) (fun x y => sensitivity hb x y)
  rw [show Δ / scale B ε δ n r = ε / lambda δ by change Δ / (Δ * _) = _; field_simp] at hf
  have ha := profile hε.le (by positivity) hf
  simp_rw [post_eq F hF]
  have hm := hF.comp (continuous_vecToMat (m := m) (b := d)).measurable
  refine ⟨fun _ => isProbabilityMeasure_map_measurable hm,hε.le,hδ.le,?_⟩
  intro X Y h S hS
  exact (ha.2.2.2.postprocess_map hm X Y h S hS).trans
    (add_le_add_right (ENNReal.ofReal_le_ofReal (calibration hε he hδ hd)) _)

theorem private_polar {B ε δ : ℝ} (hb : 0 < B) (hn : 0 < n) (hr : 0 < r)
    (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100)
    [DecidableEq (Record m d r B)] :
    ProbApproxDP (fun X : Fin n → Record m d r B => output (mean X) (scale B ε δ n r))
      HammingAdj ε δ := by
  exact private_post hb hn hr hε he hδ hd measurable_polar


lemma excess_meas (A : Mat m d) : Measurable (excess A) := by
  have h := matLinLoss_measurable.comp (measurable_const (a := A) |>.prodMk measurable_id)
  exact (measurable_const (a := schattenNorm 1 A)).add h

theorem upper {B ε δ : ℝ} (hb : 0 < B) (hn : 0 < n) (hr : 0 < r)
    (hm : 1 ≤ m) (hmd : m ≤ d) (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100)
    [DecidableEq (Record m d r B)] :
    ∃ M : (Fin n → Record m d r B) → Measure (Mat m d),
      ProbApproxDP M HammingAdj ε δ ∧
      (∀ X, ∀ᵐ W ∂M X, schattenInfNorm W ≤ 1) ∧
      ∀ X, (mean X).rank ≤ k →
        ∫ W, excess (mean X) W ∂M X ≤
          B * min 1 (36 * lambda δ * k * Real.sqrt ((d:ℝ)/r) / (n*ε)) := by
  let σ := scale B ε δ n r
  have hl := lambda_one hδ hd
  have hs : 0 < σ := by
    have hl' : 0 < lambda δ := by linarith
    unfold σ scale
    positivity
  by_cases h : 36 * lambda δ * k * Real.sqrt ((d:ℝ)/r) / (n*ε) ≤ 1
  · refine ⟨fun X => output (mean X) σ,private_polar hb hn hr hε he hδ hd,?_,?_⟩
    · intro X
      dsimp only
      rw [output,post_eq _ measurable_polar]
      exact ae_map_iff (measurable_polar.comp continuous_vecToMat.measurable).aemeasurable
        (measurableSet_le continuous_schattenInfNorm.measurable measurable_const) |>.mpr
          (ae_of_all _ fun _ => (exact_polar _).1)
    · intro X hk
      dsimp only
      have hm' : Measurable (noisy (mean X) σ) :=
        by unfold noisy; exact (continuous_const.add ((continuous_const (y := σ)).smul (continuous_vecToMat (m := m) (b := d)))).measurable
      rw [min_eq_right h,output,integral_map (show Measurable (fun z => polar (noisy (mean X) σ z)) from measurable_polar.comp hm').aemeasurable
        (excess_meas _).aestronglyMeasurable]
      refine (rank_upper hm hmd (mean X) hk hs.le).trans_eq ?_
      rw [Real.sqrt_div (by positivity)]
      unfold σ scale
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
  · refine ⟨fun _ => Measure.dirac 0, ⟨fun _ => inferInstance,hε.le,hδ.le,?_⟩,?_,?_⟩
    · intro X Y _ S _
      exact le_add_right ((le_mul_of_one_le_left' (ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
        |>.trans' (by simp))) )
    · intro X
      apply (ae_dirac_iff (measurableSet_le continuous_schattenInfNorm.measurable measurable_const)).mpr
      exact (schattenInfNorm_le_schattenNorm one_pos _).trans (by rw [schattenNorm_zero_mat one_pos]; norm_num)
    · intro X _
      dsimp only
      rw [min_eq_left (le_of_not_ge h),mul_one,integral_dirac]
      simpa [excess,matIP] using mean_budget hn X


open scoped Classical
open Finset Set

/-! ## Known row block converse

We specialize the rectangular fingerprinting proof from HG08 to retain the
Frobenius bound on each prototype. The ordinary Schatten ball conclusion
alone loses this information. -/

private lemma proto_frob {m b M s n t : ℕ} {p : ℝ} (hb : 1 ≤ b) (hs : 1 ≤ s) (hp : 2 ≤ p)
    (I : Fin M → SparseMask m s) (bm : Fin M → Fin (m*b) → Bool) (i : Fin n) :
    schattenNorm 2 (matErmDataset n t p I bm i) ≤ (s:ℝ)^(1/p) / Real.sqrt s := by
  unfold matErmDataset
  split
  · rename_i h
    let l : Fin M := ⟨i.val / t,(Nat.div_lt_iff_lt_mul h.2).mpr (by rw [mul_comm]; exact h.1)⟩
    have hu := sparseRows_schattenNorm_q_le (by norm_num : (0:ℝ) < 2) le_rfl (matProto I bm l)
      (I l).val (I l).prop.le (fun r hr c => by simp [matProto,hr])
      (fun r c => by
        dsimp [matProto]
        split
        · cases bm l (finProdFinEquiv (r,c)) <;> simp [signVal]
        · simp)
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hu
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
    have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
    have he : (s:ℝ)^(1/dualExp p) = (s:ℝ)/(s:ℝ)^(1/p) := by
      rw [show 1/dualExp p = 1-1/p by linarith [inv_add_inv_dualExp (show 1 < p by linarith)],
        Real.rpow_sub hs0,Real.rpow_one]
    rw [matProtoRec,schattenNorm_smul (by norm_num),abs_of_pos (by positivity),he]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hs0.le]
  · rw [schattenNorm_zero_mat (by norm_num)]
    positivity
private lemma continuous_rademacherWeight (b : Bool) : Continuous (fun z : ℝ => rademacherWeight z b) := by
  unfold rademacherWeight signVal
  cases b <;> simp <;> fun_prop

private lemma continuous_allProtoSignWeight {d M : ℕ} (b : Fin M → Fin d → Bool) :
    Continuous (fun P : Fin d → ℝ => allProtoSignWeight P b) := by
  unfold allProtoSignWeight protoSignWeight
  refine continuous_finsetProd Finset.univ fun l _ =>
    continuous_finsetProd Finset.univ fun j _ =>
      (continuous_rademacherWeight (b l j)).comp (continuous_apply j)

private lemma integrable_of_continuous_on_unifCube {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (unifCube d) := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [unifCube_ae_mem d] with P hP
  exact hB P fun j _ => abs_le.mp (hP j)

set_option maxHeartbeats 2400000 in
private theorem block_fingerprint {m b n : ℕ} {p ε δ : ℝ}
    (hm : 1 ≤ m) (hmb : m ≤ b) (hD : (10 : ℝ) ^ 48 ≤ (m : ℝ) * (b : ℝ)) (hn : 10 ^ 8 ≤ n)
    (hp : 2 ≤ p) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / (400 * (n : ℝ)))
    (M_alg : (Fin n → Matrix (Fin m) (Fin b) ℝ) → Measure (Matrix (Fin m) (Fin b) ℝ))
    (hDP : DPTheory.ProbApproxDP M_alg DPTheory.HammingAdj ε δ)
    (hfeas : ∀ S, ∀ᵐ X ∂(M_alg S), schattenNorm p X ≤ 1) :
    let s := supportParam m b n (n*ε) (H0Param (m*b) n δ)
    ∃ (S : Fin n → Matrix (Fin m) (Fin b) ℝ) (XStar : Matrix (Fin m) (Fin b) ℝ),
      (∀ k : Fin n, schattenNorm (dualExp p) (S k) ≤ 1) ∧
      (∀ i, schattenNorm 2 (S i) ≤ (s:ℝ) ^ (1 / p) / Real.sqrt s) ∧
      schattenNorm p XStar ≤ 1 ∧
      (10 : ℝ) ^ (-74 : ℤ) * minimaxPrivRate p (m : ℝ) (b : ℝ) ((n : ℝ) * ε) (HMinus ((m : ℝ) * (b : ℝ)) (n : ℝ) δ) ≤
        ∫ X, ((1 / (n : ℝ)) * ∑ k : Fin n, (matLinLoss (S k) X - matLinLoss (S k) XStar)) ∂(M_alg S) := by
  dsimp only
  have hb : 1 ≤ b := le_trans hm hmb
  have hn1 : 1 ≤ n := by omega
  have hD_nat : 1 ≤ m * b := Nat.mul_pos (by omega) (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let D : ℝ := (m : ℝ) * (b : ℝ)
  have hD0 : 0 < D := mul_pos hm0 hb0
  let E : ℝ := (n : ℝ) * ε
  have hE0 : 0 < E := mul_pos hn0 hε0
  let H₀ : ℝ := H0Param D (n : ℝ) δ
  let s : ℕ := supportParam m b n E H₀
  let M : ℕ := protoCountParam m b n E H₀
  let u : ℝ := (s : ℝ) * (b : ℝ)
  let γ₀ : ℝ := gamma0Param m b n E H₀
  let t : ℕ := ermRepeatParam m b n E H₀
  let γ_erm : ℝ := gammaERMParam m b n E H₀
  obtain ⟨hs1, hsm, hu48, hs_def, hM1, hMn, hM_lo, hM_hi, hγ_lo, hγ_le1, htMn, ht_gt1⟩ :=
    param_checks_eq9 hm hb hD hn hε0 hε1 hδ0 hδ
  obtain ⟨hH1, hHleHm, _, _⟩ := H0Param_bounds hD hn0 hδ0 hδ
  have hH0_pos : 0 < H₀ := by linarith
  have hs1' : 1 ≤ s := hs1
  have hM1' : 1 ≤ M := hM1
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hs1'
  have hu0 : 0 < u := mul_pos hs0 hb0
  have hu_nat : 1 ≤ s * b := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hs1') (by omega)
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hM1'
  have ht1 : 1 ≤ t := le_max_left 1 _
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; unfold gamma0Param; positivity
  have hγ_erm_pos : 0 < γ_erm := by linarith
  have hrate10 := (fingerprinting_rate_eq10_all_regimes hp hm hb hD hn hε0 hε1 hδ0 hδ).2
  by_contra hcontra; push Not at hcontra
  have hlow_all : ∀ (I : Fin M → SparseMask m s) (bm : Fin M → Fin (m * b) → Bool) (XStar : Matrix (Fin m) (Fin b) ℝ),
      schattenNorm p XStar ≤ 1 →
      ∫ X, ((1 / (n : ℝ)) * ∑ k : Fin n, (matLinLoss (matErmDataset n t p I bm k) X -
        matLinLoss (matErmDataset n t p I bm k) XStar)) ∂(M_alg (matErmDataset n t p I bm)) ≤
        (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := fun I bm XStar hXS => by
    have hlt := hcontra (matErmDataset n t p I bm) XStar (matErmDataset_valid hb hs1 hp I bm) (proto_frob hb hs1 hp I bm) hXS
    have hstep : (10 : ℝ) ^ (-74 : ℤ) * minimaxPrivRate p (m : ℝ) (b : ℝ) E (HMinus D (n : ℝ) δ) ≤
        (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by
      have h10 : (10 : ℝ) ^ (-74 : ℤ) = (0.001 : ℝ) * (10 : ℝ) ^ (-71 : ℤ) := by norm_num
      rw [h10, mul_assoc, mul_assoc (0.001 : ℝ)]; dsimp only [E, D, γ_erm, s, H₀]
      exact mul_le_mul_of_nonneg_left hrate10 (by norm_num)
    exact le_of_lt (lt_of_lt_of_le hlt hstep)
  have : Nonempty (SparseMask m s) := sparseMask_nonempty hsm
  have hcardM_pos : (0 : ℝ) < (Fintype.card (Fin M → SparseMask m s) : ℝ) := by exact_mod_cast Fintype.card_pos
  let Q : (Fin M → SparseMask m s) → (Fin M → Fin (m * b) → Bool) → Measure (Matrix (Fin m) (Fin b) ℝ) :=
    fun I bm => M_alg (matErmDataset n t p I bm)
  have hQ_prob : ∀ I bm, IsProbabilityMeasure (Q I bm) := fun I bm => hDP.1 _
  have hlow_avg :
      (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) *
        ∑ I : Fin M → SparseMask m s, ∫ P, (∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
          (∫ X, (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
            (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X)) ∂(Q I bm)))
          ∂(unifCube (m * b)) ≤
        (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by
    have hI_le : ∀ I : Fin M → SparseMask m s,
        ∫ P, (∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
          (∫ X, (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
            (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X)) ∂(Q I bm)))
          ∂(unifCube (m * b)) ≤ (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := fun I => by
      have hae : ∀ᵐ P ∂(unifCube (m * b)),
          ∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
            (∫ X, (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X)) ∂(Q I bm)) ≤
            (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by
        filter_upwards [unifCube_ae_mem (m * b)] with P hP
        calc _ ≤ ∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
                ((0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p)) := by
              refine Finset.sum_le_sum fun bm _ => mul_le_mul_of_nonneg_left ?_ (allProtoSignWeight_nonneg hP bm)
              have heq_X : ∀ X : Matrix (Fin m) (Fin b) ℝ,
                  γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
                    (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X) =
                  (1 / (n : ℝ)) * ∑ k : Fin n, (matLinLoss (matErmDataset n t p I bm k) X -
                    matLinLoss (matErmDataset n t p I bm k) (matComparator m b p P)) := fun X => by
                have h1 := matErmDataset_empLoss_eq hm hb hs1' hM1' hn1 hp ht1 htMn I bm X
                have h2 := matErmDataset_empLoss_eq hm hb hs1' hM1' hn1 hp ht1 htMn I bm (matComparator m b p P)
                conv_rhs => rw [Finset.sum_sub_distrib, mul_sub, h1, h2]
                dsimp only [γ_erm, gammaERMParam, t, M, D]; ring
              simp_rw [heq_X]
              exact hlow_all I bm (matComparator m b p P) (matComparator_schattenNorm_p_le hm hb hp P)
          _ = (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by
              rw [← Finset.sum_mul, sum_allProtoSignWeight, one_mul]
      have hgood_m : MeasurableSet {P : Fin (m * b) → ℝ | schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ)} :=
        (isClosed_le (continuous_schattenInfNorm.comp continuous_vecToMat) continuous_const).measurableSet
      have hint : Integrable (fun P : Fin (m * b) → ℝ =>
          ∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
            (∫ X, (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X)) ∂(Q I bm)))
          (unifCube (m * b)) := by
        refine integrable_finsetSum Finset.univ fun bm _ => ?_
        have := hQ_prob I bm
        have hm_ip : Measurable (fun X : Matrix (Fin m) (Fin b) ℝ => matIP (matEmpMean I bm) X) := by
          unfold matIP; exact Finset.measurable_sum Finset.univ fun r _ => Finset.measurable_sum Finset.univ fun c _ =>
            measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply r))
        have hint_ip : Integrable (fun X => matIP (matEmpMean I bm) X) (Q I bm) := by
          refine Integrable.of_bound hm_ip.aestronglyMeasurable (∑ r : Fin m, ∑ c : Fin b, |matEmpMean I bm r c|) ?_
          filter_upwards [hfeas _] with X hX
          rw [Real.norm_eq_abs]; unfold matIP
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_))
          rw [abs_mul]
          have hXrc : |X r c| ≤ 1 := by
            have hb' := abs_matBilin_le_schattenInfNorm X (stdBasisVec m r) (stdBasisVec b c)
            rw [lpNorm_stdBasisVec (by norm_num), lpNorm_stdBasisVec (by norm_num), mul_one, mul_one] at hb'
            have hbil : matBilin X (stdBasisVec m r) (stdBasisVec b c) = X r c := by
              unfold matBilin stdBasisVec
              rw [Finset.sum_eq_single r _ (fun h => (h (Finset.mem_univ r)).elim)]
              · rw [Finset.sum_eq_single c _ (fun h => (h (Finset.mem_univ c)).elim)]
                · simp
                · intro c' _ hc'; simp [hc']
              · intro r' _ hr'; simp [hr']
            rw [hbil] at hb'
            exact hb'.trans ((linfNorm_le_lpNorm (by linarith) (singularVal X)).trans hX)
          exact mul_le_of_le_one_right (abs_nonneg _) hXrc
        have hrew : ∀ P : Fin (m * b) → ℝ,
            ∫ X, (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (matIP (matEmpMean I bm) (matComparator m b p P) - matIP (matEmpMean I bm) X)) ∂(Q I bm) =
            γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (matIP (matEmpMean I bm) (matComparator m b p P) - ∫ X, matIP (matEmpMean I bm) X ∂(Q I bm)) := fun P => by
          rw [integral_const_mul, integral_sub (integrable_const _) hint_ip, integral_const, probReal_univ, one_smul]
        simp_rw [hrew]
        have hcomp_ip_eq : (fun P : Fin (m * b) → ℝ => matIP (matEmpMean I bm) (matComparator m b p P)) =
            fun P => if schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) then
              ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P)
            else 0 := funext fun P => by
          unfold matComparator; split_ifs
          · unfold matIP; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
          · unfold matIP; simp
        simp_rw [congrFun hcomp_ip_eq]
        have hcont_ip : Continuous (fun P : Fin (m * b) → ℝ =>
            ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P)) := by
          refine continuous_const.mul ?_
          unfold matIP vecToMat
          exact continuous_finsetSum Finset.univ fun r _ => continuous_finsetSum Finset.univ fun c _ =>
            continuous_const.mul (continuous_apply (finProdFinEquiv (r, c)))
        have h1 : Integrable (fun P : Fin (m * b) → ℝ =>
            allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (if schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) then
                ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P) else 0)))
            (unifCube (m * b)) := by
          have hrew2 : (fun P : Fin (m * b) → ℝ => allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) *
              ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (if schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) then
                ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P) else 0))) =
              Set.indicator {P | schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ)}
                (fun P => allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) *
                  ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
                  (((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P)))) :=
            funext fun P => by by_cases hg : schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) <;> simp [hg]
          rw [hrew2]
          exact (integrable_of_continuous_on_unifCube ((continuous_allProtoSignWeight bm).mul
            (continuous_const.mul hcont_ip))).indicator hgood_m
        have h2 : Integrable (fun P : Fin (m * b) → ℝ =>
            allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              ∫ X, matIP (matEmpMean I bm) X ∂(Q I bm))) (unifCube (m * b)) :=
          integrable_of_continuous_on_unifCube ((continuous_allProtoSignWeight bm).mul continuous_const)
        have hsplit : (fun P : Fin (m * b) → ℝ =>
            allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              ((if schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) then
                ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P) else 0) -
                ∫ X, matIP (matEmpMean I bm) X ∂(Q I bm)))) =
            fun P => allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
              (if schattenInfNorm (vecToMat P) ≤ 20 * Real.sqrt (b : ℝ) then
                ((1 : ℝ) / (20 * (m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ))) * matIP (matEmpMean I bm) (vecToMat P) else 0)) -
              allProtoSignWeight P bm * (γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) * ((m : ℝ) ^ (1 / p) * Real.sqrt (b : ℝ) / D) *
                ∫ X, matIP (matEmpMean I bm) X ∂(Q I bm)) := funext fun P => by ring
        rw [hsplit]; exact h1.sub h2
      calc ∫ P, _ ∂(unifCube (m * b)) ≤ ∫ _P, ((0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p)) ∂(unifCube (m * b)) :=
            integral_mono_ae hint (integrable_const _) hae
        _ = (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by simp
    calc (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) * ∑ I, _
        ≤ (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) *
            ∑ _I : Fin M → SparseMask m s, ((0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hI_le I) (by positivity)
      _ = (0.001 : ℝ) * γ_erm * ((s : ℝ) / (m : ℝ)) ^ (1 / p) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcardM_pos.ne']
  let M_flat : (Fin n → Matrix (Fin m) (Fin b) ℝ) → Measure (Fin (m * b) → ℝ) :=
    fun S => (M_alg S).map (matClippedFlatten m b p)
  have hM_flat_DP : DPTheory.ProbApproxDP M_flat DPTheory.HammingAdj ε δ :=
    probApproxDP_map hDP (matClippedFlatten_measurable (by linarith))
  let Q_flat : (Fin M → SparseMask m s) → (Fin M → Fin (m * b) → Bool) → Measure (Fin (m * b) → ℝ) :=
    fun I bm => M_flat (matErmDataset n t p I bm)
  have hQ_flat_prob : ∀ I bm, IsProbabilityMeasure (Q_flat I bm) := fun I bm => hM_flat_DP.1 _
  have hmap_V : ∀ I bm idx,
      ∫ X, fpClippedVec (m * b) 2 (matClippedFlatten m b p X) idx ∂(Q I bm) =
      ∫ y, fpClippedVec (m * b) 2 y idx ∂(Q_flat I bm) := fun I bm idx => by
    dsimp [Q_flat, M_flat, Q]
    exact (MeasureTheory.integral_map (matClippedFlatten_measurable (by linarith)).aemeasurable
      ((measurable_pi_apply idx).comp (fpClippedVec_measurable (by norm_num))).aestronglyMeasurable).symm
  let innerPV : ℝ := (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) *
    ∑ I : Fin M → SparseMask m s, ∫ P, (∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
      vecIP P (fun idx => ∫ y, fpClippedVec (m * b) 2 y idx ∂(Q_flat I bm))) ∂(unifCube (m * b))
  have heq11 : (0.028 : ℝ) * D < 2 * innerPV := by
    have h11 := mat_fp_low_excess_to_eq11 hm hmb hs1 hsm hM1 hp hγ_erm_pos hM_lo Q (fun I bm => hfeas _) hlow_avg
    simpa only [hmap_V] using h11
  let E_X : Fin M → ℝ := fun l =>
    (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) *
      ∑ I : Fin M → SparseMask m s, ∫ P, (∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
        (∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm))) ∂(unifCube (m * b))
  have heq12 : ∑ l : Fin M, E_X l = 2 * innerPV := by
    dsimp only [E_X, innerPV]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hscore_eq : ∀ (l : Fin M) (P : Fin (m * b) → ℝ) (bm : Fin M → Fin (m * b) → Bool),
        ∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm) =
        ∑ idx ∈ (liftRowMask (I l)).val, (∫ y, fpClippedVec (m * b) 2 y idx ∂(Q_flat I bm)) * (signVal (bm l idx) - P idx) :=
      fun l P bm => by
        have := hQ_flat_prob I bm; unfold fpScore
        rw [integral_finsetSum (liftRowMask (I l)).val
          (f := fun idx y => fpClippedVec (m * b) 2 y idx * (signVal (bm l idx) - P idx)) fun idx _ =>
          (Integrable.of_bound ((measurable_pi_apply idx).comp (fpClippedVec_measurable (by norm_num))).aestronglyMeasurable
            1000 (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using fpClippedVec_entry_le y idx)).mul_const _]
        refine Finset.sum_congr rfl fun idx _ => integral_mul_const _ _
    simp_rw [hscore_eq]
    exact fp_identity_eq12_unifCube (fun l => liftRowMask (I l))
      (fun bm idx => ∫ y, fpClippedVec (m * b) 2 y idx ∂(Q_flat I bm))
      (fun bm bm' hdep => by ext idx; dsimp only [Q_flat]; rw [matErmDataset_dep I hdep])
  let Δ_t : ℝ := (∑ i ∈ Finset.range t, Real.exp ((i : ℝ) * ε)) * δ
  have hEX_le : ∀ l : Fin M, E_X l ≤ 10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := fun l => by
    have hI_bound : ∀ I : Fin M → SparseMask m s,
        ∫ P, (∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
          (∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm))) ∂(unifCube (m * b)) ≤
        10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := fun I => by
      have hae : ∀ᵐ P ∂(unifCube (m * b)),
          ∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
            (∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm)) ≤
          10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := by
        filter_upwards [unifCube_ae_mem (m * b)] with P hP
        let eB : ((Fin (m * b) → Bool) × ({l' : Fin M // l' ≠ l} → Fin (m * b) → Bool)) ≃ (Fin M → Fin (m * b) → Bool) :=
          { toFun := fun ⟨b_l, b_rest⟩ l' => if h : l' = l then b_l else b_rest ⟨l', h⟩
            invFun := fun bm => (bm l, fun l' => bm l'.1)
            left_inv := fun ⟨b_l, b_rest⟩ => Prod.ext (by simp) (by ext ⟨l', hl'⟩ j; simp [hl'])
            right_inv := fun bm => by ext l' j; by_cases h : l' = l <;> simp [h] }
        rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_comm]
        have hw_rest_sum : ∑ b_rest : {l' : Fin M // l' ≠ l} → Fin (m * b) → Bool,
            ∏ l' : {l' : Fin M // l' ≠ l}, protoSignWeight P (b_rest l') = 1 := by
          rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => sum_protoSignWeight P
        calc _ ≤ ∑ b_rest : {l' : Fin M // l' ≠ l} → Fin (m * b) → Bool,
                (∏ l' : {l' : Fin M // l' ≠ l}, protoSignWeight P (b_rest l')) *
                  (10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t) := by
              refine Finset.sum_le_sum fun b_rest _ => ?_
              let b0 : Fin M → Fin (m * b) → Bool := eB (fun _ => false, b_rest)
              have heB_upd : ∀ b_l, eB (b_l, b_rest) = Function.update b0 l b_l := fun b_l => by
                ext l' j; by_cases h : l' = l <;> simp [eB, b0, Function.update, h]
              have hfac : ∀ b_l, allProtoSignWeight P (eB (b_l, b_rest)) =
                  (∏ l' : {l' : Fin M // l' ≠ l}, protoSignWeight P (b_rest l')) * protoSignWeight P b_l := fun b_l => by
                unfold allProtoSignWeight
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm]
                congr 1
                · refine Finset.prod_bij (fun l' hl' => ⟨l', (Finset.mem_erase.mp hl').1⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun ⟨l', hl'⟩ _ => ⟨l', Finset.mem_erase.mpr ⟨hl', Finset.mem_univ _⟩, rfl⟩)
                    (fun l' hl' => by simp [eB, (Finset.mem_erase.mp hl').1])
                · simp [eB]
              have hrew : (∑ b_l : Fin (m * b) → Bool, allProtoSignWeight P (eB (b_l, b_rest)) *
                  (∫ y, fpScore 2 P (liftRowMask (I l)) (eB (b_l, b_rest) l) y ∂(Q_flat I (eB (b_l, b_rest))))) =
                  (∏ l' : {l' : Fin M // l' ≠ l}, protoSignWeight P (b_rest l')) *
                    ∑ b_l : Fin (m * b) → Bool, protoSignWeight P b_l *
                      (∫ y, fpScore 2 P (liftRowMask (I l)) b_l y ∂(M_flat (matErmDataset n t p I (Function.update b0 l b_l)))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b_l _ => ?_
                rw [hfac, heB_upd, Function.update_self]; dsimp only [Q_flat]; ring
              rw [hrew]
              refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun l' _ => protoSignWeight_nonneg hP _)
              let S₀ : Fin n → Matrix (Fin m) (Fin b) ℝ := fun k =>
                if h : k.val < t * M ∧ 0 < t then
                  if k.val / t = l.val then 0
                  else matProtoRec s p I b0 ⟨k.val / t, (Nat.div_lt_iff_lt_mul h.2).mpr (by rw [mul_comm]; exact h.1)⟩
                else 0
              have h13 := fp_joint_score_transfer_eq13 hD_nat hu_nat le_rfl hM_flat_DP hP (liftRowMask (I l)) S₀
                (fun b_l => matErmDataset n t p I (Function.update b0 l b_l))
                (fun b_l => matErmDataset_hammingDist_le hn1 I b0 l b_l)
              simpa [u, D, Δ_t, Nat.cast_mul] using h13
          _ = 10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := by
              rw [← Finset.sum_mul, hw_rest_sum, one_mul]
      have hint : Integrable (fun P : Fin (m * b) → ℝ =>
          ∑ bm : Fin M → Fin (m * b) → Bool, allProtoSignWeight P bm *
            (∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm))) (unifCube (m * b)) := by
        refine integrable_of_continuous_on_unifCube (continuous_finsetSum Finset.univ fun bm _ =>
          (continuous_allProtoSignWeight bm).mul ?_)
        have hrew : (fun P : Fin (m * b) → ℝ => ∫ y, fpScore 2 P (liftRowMask (I l)) (bm l) y ∂(Q_flat I bm)) =
            (fun P : Fin (m * b) → ℝ => ∑ idx ∈ (liftRowMask (I l)).val,
              (∫ y, fpClippedVec (m * b) 2 y idx ∂(Q_flat I bm)) * (signVal (bm l idx) - P idx)) := by
          ext P; have := hQ_flat_prob I bm; unfold fpScore
          rw [integral_finsetSum (liftRowMask (I l)).val
            (f := fun idx y => fpClippedVec (m * b) 2 y idx * (signVal (bm l idx) - P idx)) fun idx _ =>
            (Integrable.of_bound ((measurable_pi_apply idx).comp (fpClippedVec_measurable (by norm_num))).aestronglyMeasurable
              1000 (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using fpClippedVec_entry_le y idx)).mul_const _]
          refine Finset.sum_congr rfl fun idx _ => integral_mul_const _ _
        rw [hrew]
        exact continuous_finsetSum (liftRowMask (I l)).val fun idx _ =>
          continuous_const.mul (continuous_const.sub (continuous_apply idx))
      calc ∫ P, _ ∂(unifCube (m * b)) ≤ ∫ _P, (10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t) ∂(unifCube (m * b)) :=
            integral_mono_ae hint (integrable_const _) hae
        _ = 10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := by simp
    calc E_X l ≤ (1 / (Fintype.card (Fin M → SparseMask m s) : ℝ)) *
            ∑ _I : Fin M → SparseMask m s, (10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ => hI_bound I) (by positivity)
      _ = 10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcardM_pos.ne']
  have hsum_EX : ∑ l : Fin M, E_X l ≤
      10000 * Real.sqrt (u * (M : ℝ) * E * γ_erm) + 4 * D * ((M : ℝ) * Δ_t) := by
    calc ∑ l : Fin M, E_X l
        ≤ ∑ _l : Fin M, (10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) + 4 * D * Δ_t) :=
          Finset.sum_le_sum fun l _ => hEX_le l
      _ = (M : ℝ) * (10000 * Real.sqrt u * Real.sqrt ((t : ℝ) * ε)) + 4 * D * ((M : ℝ) * Δ_t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 10000 * Real.sqrt (u * (M : ℝ) * E * γ_erm) + 4 * D * ((M : ℝ) * Δ_t) := by
          congr 1
          have hrt : (M : ℝ) * Real.sqrt u * Real.sqrt ((t : ℝ) * ε) = Real.sqrt (u * (M : ℝ) * E * γ_erm) := by
            have hsq : ((M : ℝ) * Real.sqrt u * Real.sqrt ((t : ℝ) * ε)) ^ 2 = u * (M : ℝ) * E * γ_erm := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt (by positivity)]
              dsimp only [E, γ_erm, gammaERMParam, t, M]; field_simp [hn0.ne']
            rw [← hsq, Real.sqrt_sq (by positivity)]
          linarith
  have hfirst : 10000 * Real.sqrt (u * (M : ℝ) * E * γ_erm) ≤ (0.001 : ℝ) * D := by
    by_cases ht_eq1 : t = 1
    · have hrt_eq : Real.sqrt (u * (M : ℝ) * E * γ_erm) = (M : ℝ) * Real.sqrt u * Real.sqrt ε := by
        have hsq : ((M : ℝ) * Real.sqrt u * Real.sqrt ε) ^ 2 = u * (M : ℝ) * E * γ_erm := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hε0.le]
          have hγ_eq : γ_erm = (t : ℝ) * (M : ℝ) / (n : ℝ) := rfl
          rw [hγ_eq, ht_eq1]; dsimp only [E]; push_cast; field_simp [hn0.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      rw [hrt_eq]
      have hrtε : Real.sqrt ε ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε1
      have hrtH : 1 ≤ Real.sqrt H₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH1
      have hMu : (M : ℝ) * Real.sqrt u ≤ 2 * (10 : ℝ) ^ (-14 : ℤ) * D := by
        calc (M : ℝ) * Real.sqrt u
            ≤ (2 * (10 : ℝ) ^ (-14 : ℤ) * D / Real.sqrt (u * H₀)) * Real.sqrt u :=
              mul_le_mul_of_nonneg_right hM_hi (Real.sqrt_nonneg _)
          _ = 2 * (10 : ℝ) ^ (-14 : ℤ) * D / Real.sqrt H₀ := by
              rw [Real.sqrt_mul hu0.le]; field_simp [(Real.sqrt_pos.mpr hu0).ne', (Real.sqrt_pos.mpr hH0_pos).ne']
          _ ≤ 2 * (10 : ℝ) ^ (-14 : ℤ) * D := div_le_self (by positivity) hrtH
      have h1 : (M : ℝ) * Real.sqrt u * Real.sqrt ε ≤ 2 * (10 : ℝ) ^ (-14 : ℤ) * D :=
        (mul_le_of_le_one_right (by positivity) hrtε).trans hMu
      calc 10000 * ((M : ℝ) * Real.sqrt u * Real.sqrt ε)
          ≤ 10000 * (2 * (10 : ℝ) ^ (-14 : ℤ) * D) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (10000 * (2 * (10 : ℝ) ^ (-14 : ℤ))) * D := by ring
        _ ≤ (0.001 : ℝ) * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
    · have ht_gt : 1 < t := by omega
      have hγ_le := (ht_gt1 ht_gt).1
      have hγ₀_le : γ₀ ≤ (10 : ℝ) ^ (-22 : ℤ) * ((D / E) * Real.sqrt (H₀ / u)) := by
        dsimp only [γ₀]; unfold gamma0Param; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have hEγ : E * γ_erm ≤ (10 : ℝ) ^ (-22 : ℤ) * D * Real.sqrt (H₀ / u) := by
        calc E * γ_erm ≤ E * γ₀ := mul_le_mul_of_nonneg_left hγ_le hE0.le
          _ ≤ E * ((10 : ℝ) ^ (-22 : ℤ) * ((D / E) * Real.sqrt (H₀ / u))) := mul_le_mul_of_nonneg_left hγ₀_le hE0.le
          _ = (10 : ℝ) ^ (-22 : ℤ) * D * Real.sqrt (H₀ / u) := by field_simp [hE0.ne']
      have hprod_le : u * (M : ℝ) * E * γ_erm ≤ 2 * (10 : ℝ) ^ (-36 : ℤ) * D ^ 2 := by
        calc u * (M : ℝ) * E * γ_erm = u * (M : ℝ) * (E * γ_erm) := by ring
          _ ≤ u * (2 * (10 : ℝ) ^ (-14 : ℤ) * D / Real.sqrt (u * H₀)) *
                ((10 : ℝ) ^ (-22 : ℤ) * D * Real.sqrt (H₀ / u)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM_hi hu0.le) hEγ (by positivity) (by positivity)
          _ = 2 * (10 : ℝ) ^ (-36 : ℤ) * D ^ 2 := by
              rw [Real.sqrt_mul hu0.le, Real.sqrt_div hH0_pos.le]
              field_simp [(Real.sqrt_pos.mpr hu0).ne', (Real.sqrt_pos.mpr hH0_pos).ne']
              rw [Real.sq_sqrt hu0.le]
      have hrt : Real.sqrt (u * (M : ℝ) * E * γ_erm) ≤ 2 * (10 : ℝ) ^ (-18 : ℤ) * D := by
        have hsq_cmp : 2 * (10 : ℝ) ^ (-36 : ℤ) * D ^ 2 ≤ (2 * (10 : ℝ) ^ (-18 : ℤ) * D) ^ 2 := by
          have hpow : (2 * (10 : ℝ) ^ (-18 : ℤ) * D) ^ 2 = 4 * (10 : ℝ) ^ (-36 : ℤ) * D ^ 2 := by
            rw [mul_pow, mul_pow]; norm_num
          rw [hpow]
          have : (2 : ℝ) * (10 : ℝ) ^ (-36 : ℤ) ≤ 4 * (10 : ℝ) ^ (-36 : ℤ) := by norm_num
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        calc Real.sqrt (u * (M : ℝ) * E * γ_erm)
            ≤ Real.sqrt ((2 * (10 : ℝ) ^ (-18 : ℤ) * D) ^ 2) := Real.sqrt_le_sqrt (hprod_le.trans hsq_cmp)
          _ = 2 * (10 : ℝ) ^ (-18 : ℤ) * D := Real.sqrt_sq (by positivity)
      calc 10000 * Real.sqrt (u * (M : ℝ) * E * γ_erm)
          ≤ 10000 * (2 * (10 : ℝ) ^ (-18 : ℤ) * D) := mul_le_mul_of_nonneg_left hrt (by norm_num)
        _ = (10000 * (2 * (10 : ℝ) ^ (-18 : ℤ))) * D := by ring
        _ ≤ (0.001 : ℝ) * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
  have hdelta : (M : ℝ) * Δ_t ≤ 1 / 400 := by
    by_cases ht_eq1 : t = 1
    · dsimp only [Δ_t]; rw [ht_eq1]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      have hMn' : M ≤ n := hMn
      exact erm_delta_sum_bound_t1 hn0 (by exact_mod_cast hMn') hδ0.le hδ
    · have ht_gt : 1 < t := by omega
      obtain ⟨hγ_le, htε_le⟩ := ht_gt1 ht_gt
      have hγ₀_le22 : γ₀ ≤ (10 : ℝ) ^ (-22 : ℤ) := by
        dsimp only [γ₀]; unfold gamma0Param
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (mul_one _)
      have hsum_exp : ∑ i ∈ Finset.range t, Real.exp ((i : ℝ) * ε) ≤ (t : ℝ) * Real.exp ((t : ℝ) * ε) := by
        calc ∑ i ∈ Finset.range t, Real.exp ((i : ℝ) * ε)
            ≤ ∑ _i ∈ Finset.range t, Real.exp ((t : ℝ) * ε) := Finset.sum_le_sum fun i hi =>
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) hε0.le)
          _ = (t : ℝ) * Real.exp ((t : ℝ) * ε) := by simp
      have hH_log : H₀ ≤ Real.log (1 / ((n : ℝ) * δ)) := hHleHm.trans (min_le_right _ _)
      have hbound := erm_delta_sum_bound_tgt1 hn0 hδ0 hH0_pos.le hH_log hγ₀_pos.le hγ₀_le22
      calc (M : ℝ) * Δ_t
          ≤ (M : ℝ) * (((t : ℝ) * Real.exp ((t : ℝ) * ε)) * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_exp hδ0.le) hM0.le
        _ = (n : ℝ) * γ_erm * δ * Real.exp ((t : ℝ) * ε) := by
            have hγ_eq : γ_erm = (t : ℝ) * (M : ℝ) / (n : ℝ) := rfl
            rw [hγ_eq]; field_simp [hn0.ne']
        _ ≤ (n : ℝ) * γ₀ * δ * Real.exp ((10 : ℝ) ^ (-8 : ℤ) * H₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le hn0.le) hδ0.le)
              (Real.exp_le_exp.mpr htε_le) (Real.exp_nonneg _) (by positivity)
        _ ≤ (10 : ℝ) ^ (-22 : ℤ) := hbound
        _ ≤ 1 / 400 := by norm_num
  exact fingerprinting_contradiction_core hD0 E_X heq11 heq12 hsum_EX hfirst hdelta

private lemma large_p {a b E H : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hE : 0 < E)
    (hH : 1 ≤ H) (h : E ≤ a*Real.sqrt b) :
    ∃ p : ℝ, 2 ≤ p ∧ a^(1/p) ≤ 1 + (10:ℝ)^(-78:ℤ) ∧
      1/2 ≤ minimaxPrivRate p a b E H := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hH' : 0 < H := by linarith
  have ht : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun p : ℝ => 1/dualExp p) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub ht
    rw [sub_zero] at hh
    exact hh.congr' (by filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp using
      (by linarith [inv_add_inv_dualExp hp] : 1-1/p = 1/dualExp p))
  have hr {x : ℝ} (hx : 0 < x) : Tendsto (fun p : ℝ => x^(1/p)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_const_rpow hx.ne').continuousAt.tendsto.comp ht
  have hr' {x : ℝ} (hx : 0 < x) : Tendsto (fun p : ℝ => x^(1/dualExp p)) atTop (𝓝 x) := by
    simpa [Function.comp_def] using (Real.continuous_const_rpow hx.ne').continuousAt.tendsto.comp hu
  have hm : Tendsto (fun p => minimaxPrivRate p a b E H) atTop
      (𝓝 (min 1 (min 1 (min (a*Real.sqrt (b*H)/E) (a*b*1/E))))) :=
    tendsto_const_nhds.min ((hr (by positivity)).min
      (((hr' ha').mul_const _ |>.div_const _).min (((hr' (mul_pos ha' hb')).mul (hr hH')).div_const _)))
  have hh : a * Real.sqrt b ≤ a * Real.sqrt (b*H) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_mul_of_one_le_right hb'.le hH)) ha'.le
  have hh' : a * Real.sqrt b ≤ a*b :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hb'.le,by nlinarith⟩) ha'.le
  rw [min_eq_left (show 1 ≤ min (a*Real.sqrt (b*H)/E) (a*b*1/E) from le_min ((one_le_div hE).mpr (h.trans hh))
    ((one_le_div hE).mpr (by simpa using h.trans hh'))),min_self] at hm
  obtain ⟨p,hp,hx,hy⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (((hr ha').eventually (gt_mem_nhds (show (1:ℝ) < 1+10^(-78:ℤ) by norm_num))).and
      (hm.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))))).exists
  exact ⟨p,hp,hx.le,hy.le⟩

lemma op_to_p {p : ℝ} (hp : 0 < p) (A : Mat m d) (h : schattenInfNorm A ≤ 1) :
    schattenNorm p A ≤ (m:ℝ)^(1/p) := by
  rw [schattenNorm_eq_rpow]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (singularVal_nonneg A i) _) _ (by positivity)
  have he : (m:ℝ) = ∑ _i : Fin m, (1:ℝ) := by simp
  conv_rhs => rw [he]
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_one (singularVal_nonneg A i)
    ((singularVal_le_schattenInfNorm _ _).trans h) hp.le

lemma ip_smul (A W : Mat m d) (t : ℝ) : matIP (t • A) W = t * matIP A W := by
  simp [matIP,Finset.mul_sum,mul_assoc]

lemma empirical (S : Fin n → Mat m d) (W Z : Mat m d) :
    1/(n:ℝ) * ∑ i, (matLinLoss (S i) W - matLinLoss (S i) Z) =
      matIP (avg S) Z - matIP (avg S) W := by
  have h (U : Mat m d) : matIP (∑ i, S i) U = ∑ i, matIP (S i) U := by
    rw [matIP_eq_trace_mul_transpose, Matrix.sum_mul, trace_sum]
    simp_rw [matIP_eq_trace_mul_transpose]
  rw [avg,ip_smul,ip_smul,h,h]
  simp only [matLinLoss,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring


lemma ip_le (A W : Mat m d) (hw : schattenInfNorm W ≤ 1) :
    |matIP A W| ≤ schattenNorm 1 A :=
  (abs_matIP_le_nuclear_mul_op A W).trans (mul_le_of_le_one_right (schattenNorm_nonneg _ _) hw)

lemma int_ip (A : Mat m d) {μ : Measure (Mat m d)} [IsProbabilityMeasure μ]
    (hw : ∀ᵐ W ∂μ, schattenInfNorm W ≤ 1) : Integrable (matIP A) μ := by
  have hm : Continuous (matIP A) := by unfold matIP; fun_prop
  exact Integrable.of_bound hm.aestronglyMeasurable (schattenNorm 1 A) (by
    filter_upwards [hw] with W hW
    rw [Real.norm_eq_abs]
    exact ip_le _ _ hW)

def zeroRec (m d r : ℕ) : Record m d r 1 :=
  ⟨0,by rw [schattenNorm_zero_mat one_pos,schattenNorm_zero_mat (by norm_num : (0:ℝ) < 2)]
        exact ⟨zero_le_one,by positivity⟩⟩

private def halfRec (r : ℕ) (A : Mat m d) : Record m d r 1 :=
  if h : schattenNorm 1 A ≤ 2 ∧ schattenNorm 2 A ≤ 2/Real.sqrt r then
    ⟨(1/2:ℝ) • A,by
      rw [schattenNorm_smul one_pos,schattenNorm_smul (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num)]
      constructor
      · linarith [h.1]
      · exact (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)⟩
  else zeroRec _ _ _

private lemma saturated {ε δ : ℝ} (hm : 1 ≤ m) (hmd : m ≤ d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (hD : (10:ℝ)^48 ≤ (m:ℝ)*d) (hn : 10^8 ≤ n)
    (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/(400*n))
    (hE : n*ε ≤ m*Real.sqrt ((d:ℝ)/r))
    (M : (Fin n → Record m d r 1) → Measure (Mat m d))
    (hM : ProbApproxDP M HammingAdj ε δ)
    (hw : ∀ S, ∀ᵐ W ∂M S, schattenInfNorm W ≤ 1) :
    ∃ S, (10:ℝ)^(-76:ℤ) ≤ ∫ W, excess (mean S) W ∂M S := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hm.trans hmd
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he' : 0 < n*ε := by positivity
  obtain ⟨hH,hH',_,_⟩ := H0Param_bounds hD hn' hδ hd
  obtain ⟨p,hp,hp',hR⟩ := large_p hm' hd' he' (hH.trans hH')
    (hE.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_self (by positivity) hr')) (by positivity)))
  let c := 1 + (10:ℝ)^(-78:ℤ)
  have hc : 0 < c := by unfold c; positivity
  let Q := fun S : Fin n → Mat m d => M (halfRec r ∘ S)
  have hQ : ProbApproxDP Q HammingAdj ε δ := by
    refine ⟨fun _ => hM.1 _,hε.le,hδ.le,?_⟩
    intro X Y h
    apply hM.2.2.2
    exact (Finset.card_le_card (show univ.filter (fun i => halfRec r (X i) ≠ halfRec r (Y i)) ⊆
      univ.filter (fun i => X i ≠ Y i) from fun i hi => mem_filter.mpr
        ⟨mem_univ _,fun heq => (mem_filter.mp hi).2 (congrArg _ heq)⟩)).trans h
  have hf : Measurable (fun W : Mat m d => c⁻¹ • W) := by fun_prop
  obtain ⟨S,Z,hS,hF,hZ,hL⟩ := block_fingerprint hm hmd hD hn hp hε he hδ hd _
    (probApproxDP_map hQ hf) (fun S => by
      apply (ae_map_iff hf.aemeasurable (measurableSet_le
        (continuous_schattenNorm (by linarith : 1 ≤ p)).measurable measurable_const)).mpr
      filter_upwards [hw (halfRec r ∘ S)] with W hW
      rw [schattenNorm_smul (by linarith), abs_of_pos (by positivity),inv_mul_le_iff₀ hc,mul_one]
      exact (op_to_p (by linarith) W hW).trans hp')
  let s := supportParam m d n (n*ε) (H0Param (m*d) n δ)
  obtain ⟨_,hs,_,hs',_⟩ := param_checks_eq9 hm (hm.trans hmd) hD hn hε he hδ hd
  have hrs : (r:ℝ) ≤ s := by
    dsimp only [s]
    rw [hs']
    refine le_trans ?_ (Nat.le_ceil _)
    apply le_min (by exact_mod_cast hrm)
    apply le_max_of_le_right
    apply le_max_of_le_right
    rw [le_div_iff₀ (by positivity)]
    have hh := pow_le_pow_left₀ he'.le hE 2
    rw [mul_pow (m:ℝ),Real.sq_sqrt (by positivity)] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (r:ℝ))).trans ?_
    have hr0 : 0 < (r:ℝ) := by linarith
    rw [show (r:ℝ)*((m:ℝ)^2*((d:ℝ)/r)) = (m:ℝ)^2*d by field_simp]
    exact le_mul_of_one_le_right (by positivity) hH
  have hcap : ∀ i, (halfRec r (S i)).val = (1/2:ℝ) • S i := by
    intro i
    have hc₁ : schattenNorm 1 (S i) ≤ 2 := by
      have hh := schattenNorm_le_dim_rpow_mul one_pos (one_lt_dualExp (show 1 < p by linarith)).le (S i)
      rw [show 1/(1:ℝ) - 1/dualExp p = 1/p by linarith [inv_add_inv_dualExp (show 1 < p by linarith)]] at hh
      exact hh.trans ((mul_le_of_le_one_right (by positivity) (hS i)).trans (hp'.trans (by norm_num)))
    have hc₂ : schattenNorm 2 (S i) ≤ 2/Real.sqrt r := by
      have hr0 : 0 < (r:ℝ) := by linarith
      refine (hF i).trans (div_le_div₀ (by norm_num) ?_ (by positivity) (Real.sqrt_le_sqrt hrs))
      exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (show s ≤ m from hs))
        (div_nonneg zero_le_one (by linarith : 0 ≤ p))).trans (hp'.trans (by norm_num))
    simp [halfRec,hc₁,hc₂]
  let X := halfRec r ∘ S
  have hmean : mean X = (1/2:ℝ) • avg S := by
    simp only [mean,X,Function.comp_apply,hcap,avg,← Finset.smul_sum]
    rw [smul_comm]
  have hnorm : schattenNorm 1 (avg S) ≤ 2 := by
    have h := mean_budget (by omega : 0 < n) X
    rw [hmean,schattenNorm_smul one_pos,abs_of_pos (by norm_num)] at h
    linarith
  have hZ' := (le_abs_self _).trans (ip_le (avg S) Z
    ((schattenInfNorm_le_schattenNorm (by linarith) _).trans hZ))
  refine ⟨X,?_⟩
  have : IsProbabilityMeasure (M X) := hM.1 _
  have hi := int_ip (avg S) (hw X)
  simp_rw [empirical] at hL
  dsimp only [Q] at hL
  rw [integral_map hf.aemeasurable (by
    apply Continuous.aestronglyMeasurable
    unfold matIP
    fun_prop)] at hL
  have heq (W : Mat m d) : matIP (avg S) (c⁻¹ • W) = c⁻¹ * matIP (avg S) W := by
    rw [matIP_comm,ip_smul,matIP_comm]
  simp_rw [heq] at hL
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at hL
  have hh := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hR
    (by norm_num : (0:ℝ) ≤ 10^(-74:ℤ))).trans hL) hc.le
  rw [mul_sub,← mul_assoc c c⁻¹,mul_inv_cancel₀ hc.ne',one_mul] at hh
  unfold excess
  simp_rw [hmean,schattenNorm_smul one_pos,abs_of_pos (by norm_num : (0:ℝ) < 1/2),ip_smul]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul]
  change _ ≤ _ - _ * ∫ W, matIP (avg S) W ∂M X
  change _ ≤ _ - ∫ W, matIP (avg S) W ∂M X at hh
  unfold c at hh
  linarith


private lemma binary {ε δ : ℝ} (hm : 1 ≤ m) (hmd : m ≤ d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (hn : 0 < n) (hε : n*ε ≤ 1) (hd : n*δ ≤ 1/100)
    (M : (Fin n → Record m d r 1) → Measure (Mat m d))
    (hM : ProbApproxDP M HammingAdj ε δ)
    (hw : ∀ S, ∀ᵐ W ∂M S, schattenInfNorm W ≤ 1) :
    ∃ S, 1/10 ≤ ∫ W, excess (mean S) W ∂M S := by
  let A := diagMat hmd fun _ => 1/(m:ℝ)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h₁ : schattenNorm 1 A = 1 := by
    rw [schattenNorm_diagMat hmd one_pos,lpNorm_one_eq]
    simp [abs_of_pos hm',hm'.ne']
  have h₂ : schattenNorm 2 A ≤ 1/Real.sqrt r := by
    rw [schattenNorm_diagMat hmd (by norm_num)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [lpNorm_two_sq,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,div_pow,div_pow,Real.sq_sqrt hr'.le]
    have h : (r:ℝ) ≤ m := by exact_mod_cast hrm
    field_simp
    exact h
  let U : Fin n → Record m d r 1 := fun _ => ⟨A,h₁.le,h₂⟩
  let T : Fin n → Record m d r 1 := fun _ => ⟨-A,by
    rw [schattenNorm_neg_mat one_pos,schattenNorm_neg_mat (by norm_num : (0:ℝ) < 2)]
    exact ⟨h₁.le,h₂⟩⟩
  have hc (Z : Mat m d) : avg (fun _ : Fin n => Z) = Z := by
    rw [avg,Finset.sum_const,Finset.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      one_div,inv_mul_cancel₀ (by positivity),one_smul]
  have hu : mean U = A := hc A
  have ht : mean T = -A := hc (-A)
  let E := {W : Mat m d | 0 ≤ matIP A W}
  have he : MeasurableSet E := measurableSet_le measurable_const
    (show Continuous (matIP A) by unfold matIP; fun_prop).measurable
  have hdist : HammingDist U T ≤ n := (card_filter_le _ _).trans (card_fin n).le
  have hlo := scalar_erm_dp_lower_bound hM hε hdist he
  have hprob (S : Fin n → Record m d r 1) (F : Set (Mat m d)) (hF : MeasurableSet F)
      (hs : schattenNorm 1 (mean S) = 1) (hf : ∀ W ∈ F, matIP (mean S) W ≤ 0) :
      (M S F).toReal ≤ ∫ W, excess (mean S) W ∂M S := by
    have : IsProbabilityMeasure (M S) := hM.1 _
    have hi : Integrable (excess (mean S)) (M S) :=
      (integrable_const _).sub (int_ip _ (hw S))
    have hj : ∫ W, F.indicator (fun _ => (1:ℝ)) W ∂M S ≤ ∫ W, excess (mean S) W ∂M S := by
      apply integral_mono_ae ((integrable_const _).indicator hF) hi
      filter_upwards [hw S] with W hW
      unfold excess
      by_cases h : W ∈ F
      · rw [indicator_of_mem h,hs]
        linarith [hf W h]
      · rw [indicator_of_notMem h]
        exact sub_nonneg.mpr ((le_abs_self _).trans (ip_le _ _ hW))
    simpa [integral_indicator_const _ hF,Measure.real] using hj
  have hU := hprob U Eᶜ he.compl (by rw [hu,h₁]) (fun W h => by rw [hu]; exact le_of_not_ge h)
  have hT := hprob T E he (by rw [ht,schattenNorm_neg_mat one_pos,h₁]) (fun W h => by
    rw [ht,← neg_one_smul ℝ A,ip_smul]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) h)
  have hl : 1/5 ≤ (1-Real.exp 1*n*δ)/Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9,mul_le_mul_of_nonneg_left hd (Real.exp_pos 1).le]
  by_contra! h
  linarith [h U,h T]


private def pad {a : ℕ} (_h : a ≤ n) (S : Fin a → Record m d r 1) (i : Fin n) :=
  if hi : i.val < a then S ⟨i.val,hi⟩ else zeroRec m d r

private lemma pad_adj {a : ℕ} (h : a ≤ n) (S T : Fin a → Record m d r 1)
    (hst : HammingAdj S T) : HammingAdj (pad h S) (pad h T) := by
  let I := univ.filter fun i => S i ≠ T i
  have hs : (univ.filter fun i => pad h S i ≠ pad h T i) ⊆ I.image (Fin.castLE h) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    unfold pad at hh
    split at hh
    · rename_i h'
      exact mem_image.mpr ⟨⟨i.val,h'⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
    · contradiction
  exact (Finset.card_le_card hs).trans (card_image_le.trans hst)

private lemma pad_cost {a : ℕ} (h : a ≤ n) (ha : 0 < a) (S : Fin a → Record m d r 1)
    (W : Mat m d) : excess (mean (pad h S)) W = ((a:ℝ)/n)*excess (mean S) W := by
  have hs : ∑ i, (pad h S i).val = ∑ i, (S i).val := by
    have hi : Function.Injective (Fin.castLE h) := fun i j he => Fin.ext (congrArg (fun x : Fin n => x.val) he)
    calc
      _ = ∑ i ∈ univ.image (Fin.castLE h), (pad h S i).val := by
        symm
        apply Finset.sum_subset (subset_univ _)
        intro i _ h'
        have hh : ¬ i.val < a := fun hh => h' (mem_image.mpr ⟨⟨i.val,hh⟩,mem_univ _,rfl⟩)
        simp [pad,hh,zeroRec]
      _ = _ := by
        rw [sum_image hi.injOn]
        exact sum_congr rfl fun i _ => by simp [pad]
  have he : mean (pad h S) = ((a:ℝ)/n) • mean S := by
    rw [mean,mean,avg,avg,hs,smul_smul]
    congr 1
    have hn : 0 < n := ha.trans_le h
    field_simp
  rw [excess,he,schattenNorm_smul one_pos,abs_of_nonneg (by positivity),ip_smul,excess,mul_sub]

def q (k d r n : ℕ) (ε : ℝ) := k * Real.sqrt ((d:ℝ)/r) / (n*ε)

/-- The minimax converse in known k-by-d coordinates, in units B = R = 1.
Privacy holds on the whole constrained record space, including across supports. -/
theorem known_block_lower {ε δ : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hn : 0 < n) (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/(100*n))
    (M : (Fin n → Record k d r 1) → Measure (Mat k d))
    (hM : ProbApproxDP M HammingAdj ε δ)
    (hw : ∀ S, ∀ᵐ W ∂M S, schattenInfNorm W ≤ 1) :
    ∃ S, (10:ℝ)^(-80:ℤ)*min 1 (q k d r n ε) ≤ ∫ W, excess (mean S) W ∂M S := by
  let D := (k:ℝ)*d
  let w := k*Real.sqrt ((d:ℝ)/r)
  let N := min (n:ℝ) (w/ε)
  have hn' : 0 < (n:ℝ) := by positivity
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hk.trans hkd
  have hw' : w ≤ D := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,(div_le_self (by positivity) hr').trans (by nlinarith)⟩
  have hN : N/(n:ℝ) = min 1 (q k d r n ε) := by
    unfold N
    rw [← min_div_div_right hn'.le, div_self hn'.ne',div_div]
    unfold q w
    rw [mul_comm ε]
  have hd₀ := (le_div_iff₀ (by positivity : 0 < 100*(n:ℝ))).mp hd
  have hcase : ∃ a : ℕ, 0 < a ∧ a ≤ n ∧
      ((N ≤ 8*a ∧ 10^8 ≤ a ∧ 400*(a:ℝ)*δ ≤ 1 ∧ a*ε ≤ w ∧ (10:ℝ)^48 ≤ D) ∨
       (N ≤ (10:ℝ)^50*a ∧ a*ε ≤ 1)) := by
    by_cases h : (10:ℝ)^48 ≤ D ∧ 4*10^8 ≤ N
    · let a := ⌊N/4⌋₊
      have ha : 10^8 ≤ a := Nat.le_floor (by push_cast; linarith [h.2])
      have hu : (a:ℝ) ≤ N/4 := Nat.floor_le (by linarith [h.2])
      have h₁ : N ≤ n := min_le_left _ _
      have h₂ : N ≤ w/ε := min_le_right _ _
      refine ⟨a,by omega, Nat.cast_le (α := ℝ) |>.mp (by linarith), Or.inl
        ⟨?_,ha,?_,(le_div_iff₀ hε).mp (by linarith),h.1⟩⟩
      · have ht : N/4 < (a:ℝ)+1 := Nat.lt_floor_add_one _
        linarith [h.2]
      · nlinarith [mul_le_mul_of_nonneg_right (show 4*(a:ℝ) ≤ n by linarith) hδ.le]
    · let t := min (n:ℝ) (1/ε)
      have ht : 1 ≤ t := le_min (by exact_mod_cast hn) ((one_le_div hε).mpr he)
      let a := ⌊t⌋₊
      have ha : 1 ≤ a := Nat.le_floor (by simpa)
      have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
      have hu : (a:ℝ) ≤ t := Nat.floor_le (by linarith)
      have ht' : t < (a:ℝ)+1 := Nat.lt_floor_add_one _
      refine ⟨a,ha,Nat.cast_le (α := ℝ) |>.mp (hu.trans (min_le_left _ _)),
        Or.inr ⟨?_,(le_div_iff₀ hε).mp (hu.trans (min_le_right _ _))⟩⟩
      by_cases h' : (10:ℝ)^48 ≤ D
      · have : N < 4*10^8 := lt_of_not_ge (fun hh => h ⟨h',hh⟩)
        linarith
      have hN' : N ≤ (10:ℝ)^48*t := by
        unfold t
        rw [mul_min_of_nonneg _ _ (by positivity)]
        refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hn'.le (by norm_num))) ?_
        rw [← mul_div_assoc,mul_one]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (hw'.trans (le_of_not_ge h')) hε.le)
      linarith
  obtain ⟨a,ha,han,hcases⟩ := hcase
  let Q := fun S : Fin a → Record k d r 1 => M (pad han S)
  have hp : ProbApproxDP Q HammingAdj ε δ :=
    ⟨fun _ => hM.1 _,hε.le,hδ.le,fun S T h => hM.2.2.2 _ _ (pad_adj han S T h)⟩
  have hW : ∀ S, ∀ᵐ W ∂Q S, schattenInfNorm W ≤ 1 := fun S => hw _
  have aux : ∃ S, (10:ℝ)^(-80:ℤ)*N ≤ (a:ℝ) * ∫ W, excess (mean S) W ∂Q S := by
    rcases hcases with ⟨h1,h2,h3,h4,h5⟩|⟨h1,h2⟩
    · obtain ⟨S,hS⟩ := saturated hk hkd hr hrk h5 h2 hε he hδ
        ((le_div_iff₀ (by positivity)).mpr (by linarith)) h4 Q hp hW
      exact ⟨S,(show (10:ℝ)^(-80:ℤ)*N ≤ (a:ℝ)*(10:ℝ)^(-76:ℤ) by norm_num; linarith [Nat.cast_nonneg (α := ℝ) a]).trans
        (mul_le_mul_of_nonneg_left hS (by positivity))⟩
    · have hδa : a*δ ≤ 1/100 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr han) hδ.le).trans (by linarith)
      obtain ⟨S,hS⟩ := binary hk hkd hr hrk ha h2 hδa Q hp hW
      exact ⟨S,(show (10:ℝ)^(-80:ℤ)*N ≤ a*(1/10:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) a]).trans
        (mul_le_mul_of_nonneg_left hS (by positivity))⟩
  obtain ⟨S,hS⟩ := aux
  refine ⟨pad han S,?_⟩
  rw [← hN]
  simp_rw [pad_cost han ha S,integral_const_mul]
  change _ ≤ (a:ℝ)/n * ∫ W, excess (mean S) W ∂Q S
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hS hn'.le


/-! ## Estimation in nuclear norm -/

lemma rank_sub (A B : Mat m d) : (A-B).rank ≤ A.rank + B.rank := by
  simp only [← finrank_range_mulVecLin]
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank A.mulVecLin.range B.mulVecLin.range)
  rintro _ ⟨v,rfl⟩
  rw [mulVecLin_apply,sub_mulVec]
  exact Submodule.sub_mem_sup ⟨v,rfl⟩ ⟨v,rfl⟩

lemma op_neg (A : Mat m d) : schattenInfNorm (-A) = schattenInfNorm A := by
  simpa using schattenInfNorm_smul (-1) A

/-- A measurable approximate best rank-k fit. The positive tolerance permits
a countable search, without any measurability assumptions on singular frames. -/
theorem measurable_fit (m d k : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∃ F : Mat m d → Mat m d, Measurable F ∧ (∀ Y, (F Y).rank ≤ k) ∧
      ∀ Y A, A.rank ≤ k → schattenInfNorm (Y-F Y) ≤ schattenInfNorm (Y-A) + τ := by
  let R : Set (Mat m d) := {X | X.rank ≤ k}
  have : Nonempty R := ⟨⟨0, by change (0 : Mat m d).rank ≤ k; simp⟩⟩
  have : SecondCountableTopology R := by unfold R; infer_instance
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq R
  let f := fun (Y : Mat m d) (i : ℕ) => schattenInfNorm (Y-(u i).val)
  let b := fun Y => ⨅ i, f Y i
  have hf (i : ℕ) : Measurable (fun Y => f Y i) :=
    (continuous_schattenInfNorm.comp (continuous_id.sub continuous_const)).measurable
  have hb : Measurable b := Measurable.iInf hf
  let P := fun Y i => f Y i < b Y + τ
  have hp : ∀ Y, ∃ i, P Y i := fun Y =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (b Y) ht)
  let j := fun Y => Nat.find (hp Y)
  have hj : Measurable j := measurable_find hp fun i =>
    measurableSet_lt (hf i) (hb.add measurable_const)
  refine ⟨fun Y => (u (j Y)).val,(measurable_of_countable (fun i => (u i).val)).comp hj,
    fun Y => (u (j Y)).property,?_⟩
  intro Y A hA
  have h : b Y ≤ schattenInfNorm (Y-A) := by
    by_contra! h
    obtain ⟨i,hi⟩ := hu.exists_mem_open (s := {X : R | schattenInfNorm (Y-X.val) < b Y})
      (isOpen_lt (continuous_schattenInfNorm.comp (continuous_const.sub continuous_subtypeVal))
        continuous_const) ⟨⟨A,hA⟩,h⟩
    exact (not_lt_of_ge (ciInf_le (show BddBelow (Set.range (f Y)) from
      ⟨0, by rintro _ ⟨l,rfl⟩; exact schattenInfNorm_nonneg _⟩) i)) hi
  exact (show f Y (j Y) < b Y + τ from Nat.find_spec (hp Y)).le.trans (by gcongr)

theorem mean_estimation (hm : 1 ≤ m) (hmd : m ≤ d) (k : ℕ) {σ : ℝ} (hs : 0 < σ) :
    ∃ F : Mat m d → Mat m d, Measurable F ∧ ∀ A : Mat m d, A.rank ≤ k →
      ∫ z, schattenNorm 1 (F (noisy A σ z) - A) ∂noise m d ≤ 38*k*σ*Real.sqrt d := by
  have hd : 0 < d := hm.trans hmd
  obtain ⟨F,hF,hk,hfit⟩ := measurable_fit m d k (by positivity : 0 < σ * Real.sqrt d)
  refine ⟨F,hF,?_⟩
  intro A hA
  obtain ⟨hi,hb⟩ := gaussian_op hm hmd
  let g := fun z => schattenInfNorm (vecToMat (m := m) (b := d) z)
  have hu : ∀ z, schattenNorm 1 (F (noisy A σ z) - A) ≤
      (2*k:ℝ)*(2*σ*g z + σ*Real.sqrt d) := by
    intro z
    let Y := noisy A σ z
    have hr := (rank_sub (F Y) A).trans (Nat.add_le_add (hk Y) hA)
    have h := schattenNorm_q_le_of_rank_le one_pos ((support_le_rank _).trans hr)
    simp only [div_one, Real.rpow_one,Nat.cast_add] at h
    have he : schattenInfNorm (Y-A) = σ*g z := by
      unfold Y noisy g
      rw [add_sub_cancel_left,schattenInfNorm_smul,abs_of_pos hs]
    have ht := schattenInfNorm_add_le (-(Y-F Y)) (Y-A)
    rw [show -(Y-F Y) + (Y-A) = F Y - A by abel,op_neg] at ht
    have hh := hfit Y A hA
    rw [he] at ht hh
    rw [two_mul (k:ℝ)]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hg : Integrable g (noise m d) := hi
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => schattenNorm_nonneg _ _)
    (((hg.const_mul (2*σ)).add (integrable_const (σ*Real.sqrt d))).const_mul (2*k:ℝ))
    (ae_of_all _ hu)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (hg.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  change ∫ z, g z ∂noise m d ≤ _ at hb
  calc
    _ ≤ 2*(k:ℝ)*(2*σ*(9*Real.sqrt d)+σ*Real.sqrt d) := by gcongr
    _ = _ := by ring

/-- The positive modes need only meet the warmup threshold. Zero modes cancel. -/
theorem polar_quadratic (Y : Mat m d) {a : ℝ} (ha : schattenInfNorm Y ≤ a) (h j : ℕ)
    (hw : ∀ i, singularVal Y i ≠ 0 → 1/2 ≤ (11/8:ℝ)^h * (singularVal Y i/a)) :
    schattenInfNorm (polar Y (some (h+j)) a - polar Y) ≤ (2/3:ℝ)*(3/4:ℝ)^(2^j) := by
  let p := fun i => cubic^[h+j] (singularVal Y i/a)
  let b := fun i => if singularVal Y i = 0 then 0 else p i - 1
  have he : polar Y (some (h+j)) a - polar Y = spectral Y b := by
    unfold polar spectral
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_sub]
    congr 1
    ext i l
    simp only [Matrix.sub_apply,diagonal_mul,coeff,b]
    split
    · rename_i hi
      have hz : V Y i l = 0 := by simp [V,matrixThinSVD_V,diagonal_mul,hi]
      simp [hz]
    · rw [sub_mul]
  rw [he]
  apply spectral_norm _ _ (by positivity)
  intro i
  unfold b
  split
  · rw [abs_zero]; positivity
  · rename_i hi
    have hs := lt_of_le_of_ne (singularVal_nonneg Y i) (Ne.symm hi)
    have hu := (singularVal_le_schattenInfNorm Y i).trans ha
    have hx : singularVal Y i/a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs.le (hs.trans_le hu).le,(div_le_one (hs.trans_le hu)).mpr hu⟩
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (iter_range hx (h+j)).2.2)]
    exact quadratic hx h j (hw i hi)


/-- Group the standardized transcript coordinates by round. Sensitivity
is the Euclidean norm of the entire conditional shift in a round. -/
theorem round_accounting {T N : ℕ} {X : Type} {Adj : X → X → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (round : Fin N → Fin T) (s σ : Vec T) (hσ : ∀ t, 0 < σ t)
    (f : ∀ i : Fin N, X → (Fin i.val → ℝ) → ℝ)
    (hf : ∀ i x, Measurable (f i x))
    (hs : ∀ x y, Adj x y → ∀ z : Vec N, ∀ t,
      ∑ i ∈ univ.filter (fun i => round i = t),
        (f i x (Paper17.prefixHist i z) - f i y (Paper17.prefixHist i z))^2 ≤ (s t)^2)
    (hpos : 0 < ∑ t, (s t)^2/(σ t)^2) :
    ProbApproxDP (Paper17.adaptiveGaussKernel 1 N (fun i x z => f i x z / σ (round i)))
      Adj ε (analyticDelta (Real.sqrt (∑ t, (s t)^2/(σ t)^2)) ε) := by
  apply adaptive_accounting hε (Real.sqrt_pos.mpr hpos) _ _ (fun i x => (hf i x).div_const _)
  intro x y hxy z
  rw [Real.sq_sqrt hpos.le]
  unfold Paper17.adaptiveQuadVar
  simp only [div_one,← sub_div,div_pow]
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := round) (fun _ _ => mem_univ _)]
  apply Finset.sum_le_sum
  intro t _
  refine le_trans ?_ (div_le_div_of_nonneg_right (hs x y hxy z t) (sq_pos_of_pos (hσ t)).le)
  rw [Finset.sum_div]
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

/-- Exact hockey-stick profile for fixed shifts in all coordinates. -/
theorem fixed_shifts {N : ℕ} (u v : Vec N) {ε δ : ℝ} (hd : 0 ≤ δ)
    (hp : 0 < Paper17.l2Norm (u-v)) :
    analyticDelta (Paper17.l2Norm (u-v)) ε ≤ δ ↔
      ∀ S, MeasurableSet S → Paper17.gaussianVecMeasure v 1 S ≤
        ENNReal.ofReal (Real.exp ε)*Paper17.gaussianVecMeasure u 1 S + ENNReal.ofReal δ := by
  rw [exact_calibration hp hd,approxDP_pair_iff_tradeoffFn _ _ hd,approxDP_pair_iff_tradeoffFn _ _ hd]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [Paper17.tradeoffFn_gaussianVecMeasure_eq _ _ one_ne_zero ht,
    Paper17.tradeoffFn_gaussianReal_eq _ _ one_ne_zero ht.1]
  simp [abs_of_pos hp]

/-- The ceiling of the logarithm suffices for the warmup test. -/
theorem logarithmic_warmup {a s : ℝ} (hs : 0 < s) (ha : s ≤ a) :
    1/2 ≤ (11/8:ℝ)^⌈Real.log (a/(2*s))/Real.log (11/8)⌉₊ * (s/a) := by
  have ha' := hs.trans_le ha
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 11/8)
  let h := ⌈Real.log (a/(2*s))/Real.log (11/8)⌉₊
  have he : Real.log (a/(2*s)) ≤ (h:ℝ) * Real.log (11/8) :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  rw [← Real.log_pow] at he
  have hh := (Real.log_le_log_iff (by positivity) (by positivity)).mp he
  change 1/2 ≤ (11/8:ℝ)^h * (s/a)
  field_simp at hh ⊢
  linarith


/-! ## Non-vacuity and controls -/

private lemma spike (d : ℕ) [NeZero d] :
    ∃ A : Mat d d, A.rank ≤ 1 ∧ schattenNorm 1 A = 1 ∧ schattenNorm 2 A = 1 := by
  let v : Vec d := Pi.single 0 1
  let A := diagMat (le_refl d) v
  have he : A = vecMulVec v v := by
    ext i j
    simp only [A,diagMat,vecMulVec,← Fin.ext_iff]
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [v,hi]
    · by_cases hi : i = 0
      · subst i
        simp [v,Ne.symm h,h]
      · simp [v,hi,h]
  refine ⟨A,he ▸ rank_vecMulVec_le v v,?_,?_⟩
  · rw [schattenNorm_diagMat _ one_pos,lpNorm_one_eq]
    simp [v,Pi.single_apply,apply_ite abs]
  · rw [schattenNorm_diagMat _ (by norm_num)]
    have hh := lpNorm_two_sq v
    simp [v,Pi.single_apply] at hh
    rcases hh with hh|hh
    · exact hh
    · change lpNorm 2 v = -1 at hh
      linarith [lpNorm_nonneg 2 v]

private lemma concrete_lambda :
    1 ≤ lambda (1/100000000) ∧ lambda (1/100000000) ≤ 8 := by
  refine ⟨lambda_one (by norm_num) (by norm_num),?_⟩
  have h : (125000000:ℝ) ≤ Real.exp 32 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1) 32
    rw [← Real.exp_natCast_mul] at h'
    norm_num at h'
    linarith
  have hl := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 125000000)).mpr h
  unfold lambda
  apply Real.sqrt_le_iff.mpr
  norm_num
  linarith

lemma rank_one_loss (A Y : Mat m d) (hk : A.rank ≤ 1) :
    excess A (polar Y) ≤ 2*schattenInfNorm (Y-A) := by
  have hl := (directional_loss A Y none (le_refl _)).2
  simp only [charge,add_zero] at hl
  have ht := tail_rank A hk (schattenInfNorm_nonneg (Y-A))
  rw [Nat.cast_one,one_mul] at ht
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)))
  unfold tail
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)).symm.le

/-- At d = 4096 and k = r = ε = 1, all records can be the same unit spike.
The comparisons concern upper bounds and noise scales, not realized losses. -/
theorem witness :
    ∃ (X : Fin 32768 → Record 4096 4096 1 1)
      (M : (Fin 32768 → Record 4096 4096 1 1) → Measure (Mat 4096 4096)),
      (mean X).rank ≤ 1 ∧ schattenNorm 1 (mean X) = 1 ∧
      ProbApproxDP M HammingAdj 1 (1/100000000) ∧
      (∀ Z, ∀ᵐ W ∂M Z, schattenInfNorm W ≤ 1) ∧
      (∫ W, excess (mean X) W ∂M X) ≤ 9/16 ∧
      ∀ Y : Mat 4096 4096, excess (mean X) (polar Y) ≤ 2*schattenInfNorm (Y-mean X) := by
  obtain ⟨A,ha,h₁,h₂⟩ := spike 4096
  let X : Fin 32768 → Record 4096 4096 1 1 := fun _ => ⟨A,h₁.le,by simpa using h₂.le⟩
  have he : mean X = A := by
    change (1/((32768:ℕ):ℝ)) • (∑ _i : Fin 32768, A) = A
    rw [Finset.sum_const,Finset.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  obtain ⟨M,hM,hw,hu⟩ := upper (k := 1) (m := 4096) (d := 4096) (n := 32768) (r := 1)
    (B := 1) (ε := 1) (δ := 1/100000000) one_pos (by decide) (by decide) (by decide)
    le_rfl one_pos le_rfl (by norm_num) (by norm_num)
  have hk : (mean X).rank ≤ 1 := he.symm ▸ ha
  refine ⟨X,M,hk,he.symm ▸ h₁,hM,hw,(hu X hk).trans ?_,?_⟩
  · have hs : Real.sqrt 4096 = 64 := Real.sqrt_eq_cases.mpr (by norm_num)
    norm_num [hs]
    linarith [concrete_lambda.2]
  · intro Y
    exact rank_one_loss _ _ hk

/-- The rank-free bound saturates. The isotropic Frobenius noise scale is strictly larger. -/
theorem controls :
    let σ := scale 1 1 (1/100000000) 32768 1
    0 < σ ∧ 18*σ*Real.sqrt 4096 < 4096*σ ∧
    18*σ*Real.sqrt 4096 < min 1 (18*4096*σ*Real.sqrt 4096) ∧
    q 4096 4096 1 32768 1 = 8 ∧ q 1 4096 1 32768 1 = 1/512 := by
  have hs : Real.sqrt 4096 = 64 := Real.sqrt_eq_cases.mpr (by norm_num)
  obtain ⟨hl,hu⟩ := concrete_lambda
  norm_num [scale,hs,q]
  constructor <;> first | linarith | constructor <;> first | linarith | constructor <;> linarith


/-- Lemma 4 written as the Frobenius pairing with the difference of directions. -/
theorem directional_pairing (A E : Mat m d) (K : Option ℕ) {a : ℝ}
    (ha : schattenInfNorm (A+E) ≤ a) :
    matIP A (polar A - polar (A+E) K a) ≤
      ∑ i, min (2*singularVal A i) (2*schattenInfNorm E + charge K a) := by
  rw [matIP_sub_right,(exact_polar A).2]
  simpa only [add_sub_cancel_left] using (directional_loss A (A+E) K ha).2

theorem private_estimator {B ε δ : ℝ} (hb : 0 < B) (hn : 0 < n) (hr : 0 < r)
    (hm : 1 ≤ m) (hmd : m ≤ d) (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100)
    (k : ℕ) :
    ∃ M : (Fin n → Record m d r B) → Measure (Mat m d),
      ProbApproxDP M HammingAdj ε δ ∧
      ∀ X, (mean X).rank ≤ k →
        ∫ W, schattenNorm 1 (W-mean X) ∂M X ≤
          76*B*lambda δ*q k d r n ε := by
  let σ := scale B ε δ n r
  have hl : 0 < lambda δ := lt_of_lt_of_le one_pos (lambda_one hδ hd)
  have hs : 0 < σ := by unfold σ scale; positivity
  obtain ⟨F,hF,hfit⟩ := mean_estimation hm hmd k hs
  refine ⟨fun X => (noise m d).map (fun z => F (noisy (mean X) σ z)),?_,?_⟩
  · exact private_post hb hn hr hε he hδ hd hF
  · intro X hX
    have hc : Continuous (noisy (mean X) σ) :=
      continuous_const.add ((continuous_const (y := σ)).smul (continuous_vecToMat (m := m) (b := d)))
    dsimp only
    rw [integral_map (show Measurable (fun z => F (noisy (mean X) σ z)) from
      hF.comp hc.measurable).aemeasurable
      (show Continuous (fun W => schattenNorm 1 (W-mean X)) from
        (continuous_schattenNorm le_rfl).comp (continuous_id.sub continuous_const)).aestronglyMeasurable]
    refine (hfit (mean X) hX).trans_eq ?_
    unfold q σ scale
    rw [Real.sqrt_div (by positivity)]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring


lemma profile_lower {μ : ℝ} (hμ : 0 < μ) (ε z : ℝ) :
    Paper03.stdNormalCDF (μ-z) - Real.exp ε * Paper03.stdNormalCDF (-z) ≤ analyticDelta μ ε := by
  have ht (u : ℝ) : (gaussianReal u 1).real (Ioi z) = Paper03.stdNormalCDF (u-z) := by
    have hh : (gaussianReal u 1).real (Iic z) + (gaussianReal u 1).real (Ioi z) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 =>
        not_lt.mpr (Set.mem_Iic.mp h1) (Set.mem_Ioi.mp h2)) measurableSet_Ioi,
        Iic_union_Ioi,probReal_univ]
    rw [Paper03.gaussianReal_Iic_eq_stdNormalCDF] at hh
    rw [← neg_sub z,Paper03.stdNormalCDF_neg]
    linarith
  have hh := gap_dominates (gaussianReal_absolutelyContinuous μ 0 one_ne_zero) (Real.exp ε) (Ioi z)
  rwa [ht,ht,zero_sub,gaussian_gap hμ] at hh

theorem profile_strict (ε : ℝ) : StrictMonoOn (fun μ => analyticDelta μ ε) (Ioi 0) := by
  intro x hx y hy hxy
  let z := x/2 + ε/x
  refine lt_of_lt_of_le ?_ (profile_lower hy ε z)
  simp only [analyticDelta]
  rw [show -x/2-ε/x = -z by unfold z; ring]
  exact sub_lt_sub_right (Paper03.stdNormalCDF_strictMono (show x/2-ε/x < y-z by
    unfold z
    linarith)) _

theorem exact_budget {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1) (hδ : 0 < δ) (hd : δ ≤ 1/100) :
    ∃! μ : ℝ, 0 < μ ∧ analyticDelta μ ε = δ ∧ 1/μ ≤ lambda δ/ε := by
  have hl := lambda_one hδ hd
  have h0 : 0 < ε/lambda δ := div_pos hε (by linarith)
  have h1 : ε/lambda δ ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h8 : δ ≤ analyticDelta 8 ε := by
    refine le_trans ?_ (profile_lower (by norm_num) ε 4)
    have ht : Paper03.stdNormalCDF (-4) ≤ 1/2 * Real.exp (-(4^2)/2) :=
      Paper12.stdNormalCDF_neg_le_half_exp (by norm_num)
    have hhalf : Paper03.stdNormalCDF 0 = 1/2 := by
      have hh := Paper03.stdNormalCDF_neg 0
      rw [neg_zero] at hh
      linarith
    have hu := Paper03.stdNormalCDF_strictMono.monotone (by norm_num : (0:ℝ) ≤ 8-4)
    have hx : (16:ℝ) ≤ Real.exp 8 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ Real.exp 1) 8
      rw [← Real.exp_natCast_mul] at hh
      norm_num at hh
      linarith
    rw [show -(4:ℝ)^2/2 = -8 by norm_num,Real.exp_neg] at ht
    have hb := (inv_le_inv₀ (Real.exp_pos 8) (by norm_num : (0:ℝ) < 16)).mpr hx
    have hp := mul_le_mul ((Real.exp_le_exp.mpr he).trans (by linarith [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3)) (show Paper03.stdNormalCDF (-4) ≤ 1/32 by linarith)
      (by exact ENNReal.toReal_nonneg) (by norm_num)
    linarith
  have hc : ContinuousOn (fun μ => analyticDelta μ ε) (Icc (ε/lambda δ) 8) := by
    have hdiv : ContinuousOn (fun μ => ε/μ) (Icc (ε/lambda δ) 8) := (continuousOn_const (c := ε)).div continuousOn_id
      (fun x hx => (h0.trans_le hx.1).ne')
    unfold analyticDelta
    exact (Paper03.stdNormalCDF_continuous.comp_continuousOn
      ((continuousOn_id.div_const _).sub hdiv)).sub (continuousOn_const.mul
        (Paper03.stdNormalCDF_continuous.comp_continuousOn
          ((continuousOn_id.neg.div_const _).sub hdiv)))
  obtain ⟨μ,hμ,hval⟩ := intermediate_value_Icc h1 hc ⟨calibration hε he hδ hd,h8⟩
  have hμ' := h0.trans_le hμ.1
  refine ⟨μ,⟨hμ',hval,?_⟩,fun x hx => (profile_strict ε).injOn hx.1 hμ' (hx.2.1.trans hval.symm)⟩
  rw [div_le_div_iff₀ hμ' hε,one_mul,mul_comm]
  exact (div_le_iff₀ (by linarith : 0 < lambda δ)).mp hμ.1

#print axioms profile_strict
#print axioms exact_budget
#print axioms polar_start
#print axioms polar_limit
#print axioms gaussian_op
#print axioms sensitivity
#print axioms cubic_growth
#print axioms warmup
#print axioms quadratic
#print axioms gap_free
#print axioms singular_direction
#print axioms feasible
#print axioms directional_loss
#print axioms exact_polar
#print axioms polar_step
#print axioms measurable_polar
#print axioms gaussian_op_sq
#print axioms adaptive_accounting
#print axioms calibration
#print axioms spectral_tail
#print axioms rank_upper
#print axioms private_post
#print axioms private_polar
#print axioms upper
#print axioms block_fingerprint
#print axioms known_block_lower
#print axioms measurable_fit
#print axioms mean_estimation
#print axioms polar_quadratic
#print axioms round_accounting
#print axioms fixed_shifts
#print axioms logarithmic_warmup
#print axioms witness
#print axioms controls
#print axioms directional_pairing
#print axioms private_estimator

/-! ## Negative controls -/

/-- Dropping the noise in `private_polar` destroys privacy. For every positive sample
size, shape, and budget, the exact polar direction of the mean fails (ε, δ)-DP at
every ε and every δ < 1. The all-zero dataset releases 0 almost surely, and changing
one record to a nonzero matrix releases a nonzero direction almost surely. -/
theorem neg_control_noiseless_not_dp {B ε δ : ℝ} (hb : 0 < B) (hn : 0 < n) (hr : 0 < r)
    (hm : 0 < m) (hd : 0 < d) (hδ : δ < 1) :
    ¬ ProbApproxDP (fun X : Fin n → Record m d r B => output (mean X) 0) HammingAdj ε δ := by
  rintro ⟨-,-,-,h⟩
  let E : Mat m d := fun _ _ => 1
  let a := schattenNorm 1 E
  let b := schattenNorm 2 E
  have ha : 0 ≤ a := schattenNorm_nonneg _ _
  have hb' : 0 ≤ b := schattenNorm_nonneg _ _
  have hs : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  let c := B / (Real.sqrt r * (1+a+b))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c * (1+a+b) = B / Real.sqrt r := by unfold c; field_simp
  have hB : B / Real.sqrt r ≤ B := div_le_self hb.le hs
  let R : Record m d r B := ⟨c • E, by
    rw [schattenNorm_smul one_pos,schattenNorm_smul (by norm_num : (0:ℝ) < 2),abs_of_pos hc]
    change c * a ≤ B ∧ c * b ≤ B / Real.sqrt r
    constructor <;> nlinarith [mul_nonneg hc.le ha,mul_nonneg hc.le hb']⟩
  let Z : Record m d r B := ⟨0, by
    rw [schattenNorm_zero_mat one_pos,schattenNorm_zero_mat (by norm_num : (0:ℝ) < 2)]
    exact ⟨hb.le,by positivity⟩⟩
  let i : Fin n := ⟨0,hn⟩
  let X : Fin n → Record m d r B := fun _ => Z
  let Y : Fin n → Record m d r B := Function.update X i R
  have hX : mean X = 0 := by
    change (1/(n:ℝ)) • (∑ _i : Fin n, (0 : Mat m d)) = 0
    simp
  have hY : mean Y = (1/(n:ℝ)) • c • E := by
    change (1/(n:ℝ)) • (∑ j, (Y j).val) = _
    congr 1
    rw [Finset.sum_eq_single i]
    · exact congrArg Subtype.val (Function.update_self i R X)
    · intro j _ hj
      exact congrArg Subtype.val (Function.update_of_ne hj R X)
    · simp
  have hadj : HammingAdj Y X := by
    change (Finset.univ.filter fun j => Y j ≠ X j).card ≤ 1
    refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (Finset.card_singleton i).le
    by_contra hji
    exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne (by simpa using hji) _ _)
  have hout (A : Mat m d) : output A 0 = Measure.dirac (polar A) := by
    simp [output,noisy,Measure.map_const]
  have hpX : polar (0 : Mat m d) = 0 := by
    simp [polar,spectral,V,matrixThinSVD_V]
  have hpY : polar (mean Y) ≠ 0 := by
    intro hz
    have hN := (exact_polar (mean Y)).2
    rw [hz] at hN
    have hN' : schattenNorm 1 (mean Y) = 0 := by rw [← hN]; simp [matIP]
    have he := (abs_entry_le_schattenInfNorm (mean Y) ⟨0,hm⟩ ⟨0,hd⟩).trans
      ((schattenInfNorm_le_schattenNorm one_pos _).trans hN'.le)
    rw [hY] at he
    have hp : 0 < (1/(n:ℝ)) * (c * 1) := by positivity
    change |(1/(n:ℝ)) * (c * 1)| ≤ 0 at he
    rw [abs_of_pos hp] at he
    linarith
  have hS : MeasurableSet ({0}ᶜ : Set (Mat m d)) := (measurableSet_singleton 0).compl
  have hh := h Y X hadj _ hS
  simp only [hout] at hh
  rw [hX,hpX,Measure.dirac_apply' _ hS,Measure.dirac_apply' _ hS] at hh
  simp only [Set.indicator,Set.mem_compl_iff,Set.mem_singleton_iff,hpY,not_false_eq_true,
    ite_true,not_true_eq_false,ite_false,Pi.one_apply,mul_zero,zero_add] at hh
  exact absurd hh (not_le.mpr (ENNReal.ofReal_lt_one.mpr hδ))

/-- The rank premise in the directional comparison is necessary. Rank at most k gives
loss at most 2k times the perturbation norm. For every k < d the same bound fails once
the premise is dropped: take A = I and Y = -I/d, where the loss is 2d and the bound is
2k(1 + 1/d). This concerns the deterministic comparison, not the expected Gaussian loss. -/
theorem neg_control_unrestricted_rank_fails_rank_k_bound (hk : k < d) :
    (∀ A Y : Mat d d, A.rank ≤ k →
      excess A (polar Y) ≤ 2*k*schattenInfNorm (Y-A)) ∧
    ¬ ∀ A Y : Mat d d, excess A (polar Y) ≤ 2*k*schattenInfNorm (Y-A) := by
  constructor
  · intro A Y hA
    have hl := (directional_loss A Y none (le_refl _)).2
    simp only [charge,add_zero] at hl
    have ht := tail_rank A hA (schattenInfNorm_nonneg (Y-A))
    refine hl.trans ?_
    simp_rw [← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · intro h
    have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    let I : Mat d d := diagMat (le_refl d) fun _ => 1
    have hI : I = 1 := by
      ext i j
      simp [I,diagMat,Matrix.one_apply,Fin.ext_iff]
    have hN : schattenNorm 1 I = d := by
      rw [schattenNorm_diagMat _ one_pos,lpNorm_one_eq]
      simp
    have hop : schattenInfNorm I ≤ 1 := by
      apply schattenInfNorm_le_of_bilinear _ zero_le_one
      intro u v hu hv
      rw [← pairing,hI,one_mulVec]
      have hp := sq_nonneg (lpNorm 2 (u-v))
      have hq := sq_nonneg (lpNorm 2 (u+v))
      have huu := dot_sq u
      have hvv := dot_sq v
      rw [← dot_sq] at hp hq
      simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
        dotProduct_comm v u,huu,hvv,hu,hv] at hp hq
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    let t := 1/(d:ℝ)
    have ht : 0 < t := by unfold t; positivity
    have hdt : d*t = 1 := by unfold t; field_simp
    have hP := (exact_polar ((-t) • I)).2
    rw [ip_smul,schattenNorm_smul one_pos,hN,abs_neg,abs_of_pos ht] at hP
    have hP' : matIP I (polar ((-t) • I)) = -d := by
      apply mul_left_cancel₀ ht.ne'
      linarith
    have hh := h I ((-t) • I)
    rw [excess,hN,hP',show (-t) • I - I = (-(t+1)) • I by module,schattenInfNorm_smul,
      abs_neg,abs_of_pos (by positivity)] at hh
    have hk' : (k:ℝ) + 1 ≤ d := by exact_mod_cast hk
    have hu : 2*(k:ℝ)*((t+1)*schattenInfNorm I) ≤ 2*(k:ℝ)*(t+1) := by
      have := mul_le_mul_of_nonneg_left hop (by positivity : 0 ≤ 2*(k:ℝ)*(t+1))
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hk' ht.le]

#print axioms neg_control_noiseless_not_dp
#print axioms neg_control_unrestricted_rank_fails_rank_k_bound

end DPTheory.PrivatePolarDescent
