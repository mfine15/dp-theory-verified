/-
Copyright (c) 2026 DPTheory Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DPTheory
meta import Lean.Util.CollectAxioms

/-!
# Exhaustive Axiom Audit and Automated Allowlist Gate for `DPTheory`

1. Runs `#print axioms` on EVERY public `theorem`, `lemma`, and proof-carrying `instance`
   across `DPTheory.Defs`, `DPTheory.Composition`, `DPTheory.Mechanisms`, and
   `DPTheory.Information` (100% coverage).
2. Runs an automated compile-time gate (`run_cmd`) using `Lean.collectAxioms` over EVERY
   constant declared in the four `DPTheory` library modules, failing compilation if any
   declaration depends on any axiom outside `{propext, Classical.choice, Quot.sound}` or is
   a custom axiom / unsafe / partial declaration.
-/

-- DPTheory.Defs (55 declarations)
#print axioms DPTheory.HammingDist_self
#print axioms DPTheory.HammingDist_comm
#print axioms DPTheory.HammingDist_triangle
#print axioms DPTheory.HammingDist_eq_zero
#print axioms DPTheory.hammingAdj_refl
#print axioms DPTheory.hammingAdj_symm
#print axioms DPTheory.hammingAdj_update
#print axioms DPTheory.addRemoveAdj_refl
#print axioms DPTheory.addRemoveAdj_symm
#print axioms DPTheory.addRemoveAdj_cons
#print axioms DPTheory.addRemoveAdj_cons_right
#print axioms DPTheory.AdjChain.single
#print axioms DPTheory.AdjChain.trans
#print axioms DPTheory.AdjChain.mono
#print axioms DPTheory.AdjChain.symm
#print axioms DPTheory.adjChain_hammingAdj_of_hammingDist_le
#print axioms DPTheory.adjChain_addRemoveAdj_replace
#print axioms DPTheory.approxDP_iff_epsDeltaClose
#print axioms DPTheory.pureDP_iff_approxDP_zero
#print axioms DPTheory.PureDP.approxDP
#print axioms DPTheory.ProbPureDP.toProbApproxDP
#print axioms DPTheory.measure_le_mul_add_trans
#print axioms DPTheory.EpsDeltaClose.refl
#print axioms DPTheory.EpsDeltaClose.mono
#print axioms DPTheory.EpsDeltaClose.trans
#print axioms DPTheory.EpsDeltaClose.map
#print axioms DPTheory.approxDP_toReal
#print axioms DPTheory.lintegral_le_of_measure_le_mul_add
#print axioms DPTheory.lintegral_le_of_measure_le_mul
#print axioms DPTheory.integral_le_of_approxDP_pair
#print axioms DPTheory.EpsDeltaClose.bind
#print axioms DPTheory.EpsDeltaClose.prod
#print axioms DPTheory.pureDP_pmf_iff
#print axioms DPTheory.pureDP_pmf_of_real
#print axioms DPTheory.discontinuousZeroOne_valid_not_continuous
#print axioms DPTheory.ProbContinuousFDP.toProbFDP
#print axioms DPTheory.tradeoffFn_antitone
#print axioms DPTheory.tradeoffFn_nonneg
#print axioms DPTheory.tradeoffFn_le_one
#print axioms DPTheory.tradeoffFn_self
#print axioms DPTheory.tradeoffFn_le_map
#print axioms DPTheory.tradeoffFn_le_one_sub
#print axioms DPTheory.tradeoffFn_convexOn
#print axioms DPTheory.isValidTradeoff_tradeoffFn
#print axioms DPTheory.tradeoffFn_le_bind
#print axioms DPTheory.tradeoffFn_convex_comb_ge
#print axioms DPTheory.approxDP_pair_iff_tradeoffFn
#print axioms DPTheory.approxDP_iff_fdp
#print axioms DPTheory.approxDP_iff_sym_fdp
#print axioms DPTheory.renyiDiv_of_ac
#print axioms DPTheory.renyiDiv_of_not_ac
#print axioms DPTheory.renyiDiv_self
#print axioms DPTheory.lintegral_pmf_toMeasure
#print axioms DPTheory.renyiDiv_pmf_eq
#print axioms DPTheory.zcdp_iff_forall_rdp

-- DPTheory.Composition (42 declarations)
#print axioms DPTheory.PureDP.mono
#print axioms DPTheory.ApproxDP.mono
#print axioms DPTheory.RDP.mono
#print axioms DPTheory.ZCDP.mono
#print axioms DPTheory.FDP.mono
#print axioms DPTheory.PureDP.postprocess_map
#print axioms DPTheory.ApproxDP.postprocess_map
#print axioms DPTheory.FDP.postprocess_map
#print axioms DPTheory.FDP.postprocess_bind
#print axioms DPTheory.PureDP.postprocess_bind
#print axioms DPTheory.ApproxDP.postprocess_bind
#print axioms DPTheory.pmf_bind_toMeasure
#print axioms DPTheory.pmf_map_toMeasure
#print axioms DPTheory.PureDP.postprocess_pmf_map
#print axioms DPTheory.ApproxDP.postprocess_pmf_map
#print axioms DPTheory.PureDP.postprocess_pmf_bind
#print axioms DPTheory.ApproxDP.postprocess_pmf_bind
#print axioms DPTheory.PureDP.group_privacy
#print axioms DPTheory.ApproxDP.group_privacy
#print axioms DPTheory.group_privacy_delta_closed_form
#print axioms DPTheory.PureDP.group_privacy_hamming
#print axioms DPTheory.ApproxDP.group_privacy_hamming
#print axioms DPTheory.PureDP.adaptive_compProd
#print axioms DPTheory.ApproxDP.adaptive_compProd
#print axioms DPTheory.PureDP.adaptive_bind
#print axioms DPTheory.ApproxDP.adaptive_bind
#print axioms DPTheory.PureDP.prod_comp
#print axioms DPTheory.ApproxDP.prod_comp
#print axioms DPTheory.PureDP.adaptive_pmf_joint
#print axioms DPTheory.PureDP.adaptive_pmf_bind
#print axioms DPTheory.ApproxDP.adaptive_pmf_bind
#print axioms DPTheory.ApproxDP.adaptive_pmf_joint
#print axioms DPTheory.PureDP.pi_comp
#print axioms DPTheory.ApproxDP.pi_comp
#print axioms DPTheory.measurable_finSnoc
#print axioms DPTheory.instIsProbabilityMeasureAdaptivePi
#print axioms DPTheory.PureDP.adaptive_pi
#print axioms DPTheory.ApproxDP.adaptive_pi
#print axioms DPTheory.PureDP.parallel_prod
#print axioms DPTheory.ApproxDP.parallel_prod
#print axioms DPTheory.PureDP.parallel_pi
#print axioms DPTheory.ApproxDP.parallel_pi

-- DPTheory.Mechanisms (41 declarations)
#print axioms DPTheory.deterministic_not_approxDP
#print axioms DPTheory.deterministic_not_pureDP
#print axioms DPTheory.deterministic_not_rdp
#print axioms DPTheory.deterministic_not_zcdp
#print axioms DPTheory.bool_id_not_rdp
#print axioms DPTheory.rrBoolPMF_apply
#print axioms DPTheory.rrBoolPMF_pureDP
#print axioms DPTheory.rrBoolPMF_tight
#print axioms DPTheory.rrBoolEstimator_expectation
#print axioms DPTheory.rrBoolEstimator_variance
#print axioms DPTheory.rrFinPMF_apply
#print axioms DPTheory.rrFinPMF_pureDP
#print axioms DPTheory.rrFinPMF_tight
#print axioms DPTheory.rrFinEstimator_expectation
#print axioms DPTheory.rrFinEstimator_variance
#print axioms DPTheory.expPartition_pos
#print axioms DPTheory.boltzmannPMF_apply
#print axioms DPTheory.expMechPMF_pureDP
#print axioms DPTheory.expMechMonotonePMF_pureDP
#print axioms DPTheory.expMechPMF_utility_tail
#print axioms DPTheory.approxDP_pmf_of_good_set
#print axioms DPTheory.weightedPMF_apply
#print axioms DPTheory.weightedPMF_approxDP
#print axioms DPTheory.discLapWeight_nonneg
#print axioms DPTheory.hasSum_discLapWeight
#print axioms DPTheory.discLapPMF_apply
#print axioms DPTheory.discLapMech_apply
#print axioms DPTheory.discLapMech_pureDP
#print axioms DPTheory.discLapWeight_neg
#print axioms DPTheory.discLapPMF_neg
#print axioms DPTheory.discLapPMF_tail_eq
#print axioms DPTheory.discLapPMF_tail_le
#print axioms DPTheory.discLapPMF_mean
#print axioms DPTheory.discLapPMF_variance
#print axioms DPTheory.instIsProbabilityMeasureGaussianMech
#print axioms DPTheory.gaussianReal_absolutelyContinuous
#print axioms DPTheory.gaussianReal_rnDeriv_gaussianReal
#print axioms DPTheory.renyiDiv_gaussianReal
#print axioms DPTheory.gaussianMech_zcdp
#print axioms DPTheory.gaussianMech_zcdp_exact
#print axioms DPTheory.gaussianMech_zcdp_tight

-- DPTheory.Information (61 declarations)
#print axioms DPTheory.packing_lower_bound_pureDP
#print axioms DPTheory.packing_lower_bound_pureDP_hamming
#print axioms DPTheory.packing_lower_bound_approxDP
#print axioms DPTheory.packing_lower_bound_approxDP_hamming
#print axioms DPTheory.PureDP.event_lower_bound
#print axioms DPTheory.PureDP.event_lower_bound_avg
#print axioms DPTheory.ApproxDP.event_lower_bound
#print axioms DPTheory.ApproxDP.event_lower_bound_avg
#print axioms DPTheory.tvProb_nonneg
#print axioms DPTheory.tvProb_comm
#print axioms DPTheory.tvProb_self
#print axioms DPTheory.tvProb_triangle
#print axioms DPTheory.tvProb_le_one
#print axioms DPTheory.abs_sub_le_tvProb
#print axioms DPTheory.tvProb_eq_of_isHahnDecomposition
#print axioms DPTheory.tvProb_map_le
#print axioms DPTheory.abs_integral_sub_le_tvProb
#print axioms DPTheory.tvProb_prod_left
#print axioms DPTheory.tvProb_prod_right
#print axioms DPTheory.tvProb_prod_le_add
#print axioms DPTheory.tvProb_pi_le_sum
#print axioms DPTheory.klDiv_prod_eq_add
#print axioms DPTheory.klDiv_pi_eq_sum
#print axioms DPTheory.three_mul_sq_le_klFun
#print axioms DPTheory.pinsker_inequality_real
#print axioms DPTheory.pinsker_inequality
#print axioms DPTheory.tvProb_le_sqrt_half_klDiv
#print axioms DPTheory.le_cam_two_point
#print axioms DPTheory.le_cam_two_point_kl
#print axioms DPTheory.le_cam_two_point_test
#print axioms DPTheory.chiSqDiv_of_not_ac
#print axioms DPTheory.chiSqDiv_self
#print axioms DPTheory.klDiv_le_chiSqDiv
#print axioms DPTheory.PureDP.absolutelyContinuous
#print axioms DPTheory.PureDP.rnDeriv_le
#print axioms DPTheory.PureDP.exp_neg_le_rnDeriv
#print axioms DPTheory.klDiv_le_of_pureDP
#print axioms DPTheory.chiSqDiv_le_of_pureDP_symm
#print axioms DPTheory.klDiv_le_of_pureDP_symm
#print axioms DPTheory.klDiv_le_half_sq_of_pureDP_symm
#print axioms DPTheory.klDiv_symm_le_of_pureDP
#print axioms DPTheory.chiSqFin_nonneg
#print axioms DPTheory.hellingerSqFin_nonneg
#print axioms DPTheory.tvFin_nonneg
#print axioms DPTheory.klDivFin_eq_sum_klFun
#print axioms DPTheory.klDivFin_nonneg
#print axioms DPTheory.klDivFin_le_chiSqFin
#print axioms DPTheory.klDivFin_le_log_one_add_chiSqFin
#print axioms DPTheory.two_mul_hellingerSqFin_le_klDivFin
#print axioms DPTheory.hellingerSqFin_le_tvFin
#print axioms DPTheory.tvFin_sq_le_two_mul_hellingerSqFin
#print axioms DPTheory.tvFin_sq_le_quarter_chiSqFin
#print axioms DPTheory.tvFin_sq_le_half_klDivFin
#print axioms DPTheory.klDivPMF_le_chiSqPMF
#print axioms DPTheory.two_mul_tvPMF_sq_le_klDivPMF
#print axioms DPTheory.four_mul_tvPMF_sq_le_chiSqPMF
#print axioms DPTheory.klDivPMF_pure_ne
#print axioms DPTheory.chiSqPMF_pure_ne
#print axioms DPTheory.klDiv_pmf_eq_klDivPMF
#print axioms DPTheory.chiSqDiv_pmf_eq_chiSqPMF
#print axioms DPTheory.tvProb_pmf_eq_tvPMF

/-! ### Automated Exhaustive Allowlist Gate -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targetMods : Array Name :=
    #[`DPTheory.Defs, `DPTheory.Composition, `DPTheory.Mechanisms, `DPTheory.Information]
  let mut checked : Nat := 0
  for modName in targetMods do
    let some modIdx := env.getModuleIdx? modName
      | throwError "Audit gate failed: module {modName} not found in environment"
    let constNames := env.header.moduleData[modIdx.toNat]!.constNames
    for c in constNames do
      let some ci := env.find? c | continue
      if ci.isUnsafe then
        throwError "Audit gate failed: unsafe declaration {c} in {modName}"
      let axioms ← liftCoreM <| Lean.collectAxioms c
      for ax in axioms do
        if !allowed.contains ax then
          throwError "Audit gate failed: {c} depends on disallowed axiom {ax}"
      checked := checked + 1
  if checked == 0 then
    throwError "Audit gate failed: no declarations checked"
  logInfo m!"DPTheory automated axiom gate PASSED: {checked} declarations checked across 4 modules; all axioms ⊆ \{propext, Classical.choice, Quot.sound}."
