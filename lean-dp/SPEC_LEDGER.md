# `DPTheory` Automated Statement-Only Kernel SpecAudit Ledger

> Generated strictly from the Lean 4.37.0 kernel environment via `scripts/extract_spec_ledger.py` + `scripts/dump_spec_env.lean` (`Lean.Elab.runFrontend` / `Lean.importModules` + `Lean.PrettyPrinter.ppExpr` + `Lean.collectAxioms`). Zero docstrings, zero source comments, zero prose paraphrasing. Covers all 19 formally `ACCEPT`ed paper modules (`HG08_LpSchattenSCO.lean` intentionally excluded) plus `DPTheory` Core (`Defs`, `Composition`, `Mechanisms`, `Information`).

## 1. Grand Totals & Kernel Integrity Gate

| Scope | Modules | Lines | Local Kernel Decls | User-Visible Decls | Transitive Axioms Union | `sorry` / `axiom` / `opaque` / user `unsafe` / user `partial` / `extern` / user `implemented_by` |
|---|---:|---:|---:|---:|---|---|
| `DPTheory` Core (4 library modules) | 4 | 5,235 | 398 | 261 | {`Classical.choice`, `Quot.sound`, `propext`} | `0 / 0 / 0 / 0 / 0 / 0 / 0` |
| 19 Accepted Paper Modules | 19 | 223,054 | 16,423 | 5,817 | {`Classical.choice`, `Quot.sound`, `propext`} | `0 / 0 / 0 / 0 / 0 / 0 / 0` |
| **Grand Total (Core 4 + 19 Papers)** | **23** | **228,289** | **16,821** | **6,078** | **{`Classical.choice`, `Quot.sound`, `propext`}** | **`0 / 0 / 0 / 0 / 0 / 0 / 0`** |

- Additional root/audit Core files: `DPTheory.lean` (44 lines) + `DPTheory/Audit.lean` (251 lines) = 295 lines (total lines including root/audit: **228,584**).
- Disallowed axioms across all 16,821 local kernel declarations: **0**.
- Compiler-generated helpers verified and axiom-checked: 7 `ctorIdx._impl` (`unsafe`), 7 `ctorIdx` (`implemented_by`), 19 `_unsafe_rec` (`partial` for safe recursive defs).
- Witness / Negative-Control Coverage across 19 accepted papers: **14/19** PASS (both compiled witnesses & negative controls), **2/19** PARTIAL (negative controls only; missing explicit `witness_*`/`nonvac_*`), **3/19** MISSING BOTH (94 compiled witnesses + 67 negative controls total).

## 2. `DPTheory` Core Modules

Full kernel-elaborated definitions and theorem types: [`spec_ledger/DPTheory_Core.md`](spec_ledger/DPTheory_Core.md)

| Module | File | SHA-256 (12) | Lines | Local Decls | Public | Axioms OK | `sorry`/`ax`/`opq`/`uUns`/`uPar`/`ext`/`uImp` | NegCtrls |
|---|---|---|---:|---:|---:|:---:|---|---:|
| `DPTheory.Defs` | `DPTheory/Defs.lean` | `9df817908b5a` | 1,132 | 112 | 76 | YES | `0/0/0/0/0/0/0` | 0 |
| `DPTheory.Composition` | `DPTheory/Composition.lean` | `d4cf3d97ab3e` | 929 | 57 | 43 | YES | `0/0/0/0/0/0/0` | 0 |
| `DPTheory.Mechanisms` | `DPTheory/Mechanisms.lean` | `1f49aa8a4021` | 1,358 | 122 | 56 | YES | `0/0/0/0/0/0/0` | 5 |
| `DPTheory.Information` | `DPTheory/Information.lean` | `7557d8c42b6f` | 1,816 | 107 | 71 | YES | `0/0/0/0/0/0/0` | 0 |

## 3. All 19 Formally `ACCEPT`ed Paper Modules

| # | File | SHA-256 (12) | Lines | Local Decls | Key Defs | Headlines | Witnesses | NegCtrls | Compiler Helpers (`uns`/`par`/`imp`) | SpecAudit Witness Gate | Per-Paper Ledger |
|---:|---|---|---:|---:|---:|---:|---:|---:|---|---|---|
| 1 | `Paper01_TwoTroppSoS.lean` | `c9d8f47f6bde` | 11,917 | 919 | 29 | 20 | 0 | 0 | `0/0/0` | **FLAG: MISSING BOTH** | [`spec_ledger/Paper01_TwoTroppSoS.md`](spec_ledger/Paper01_TwoTroppSoS.md) |
| 2 | `Paper02_TwoPartyCDP.lean` | `3b5081de59e2` | 7,972 | 763 | 50 | 20 | 3 | 1 | `0/5/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper02_TwoPartyCDP.md`](spec_ledger/Paper02_TwoPartyCDP.md) |
| 3 | `Paper03_CompFDP.lean` | `8a48226fcf92` | 7,802 | 889 | 50 | 20 | 1 | 3 | `1/6/1` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper03_CompFDP.md`](spec_ledger/Paper03_CompFDP.md) |
| 4 | `Paper04_VCPacking.lean` | `1d227d4fc968` | 4,009 | 283 | 23 | 20 | 0 | 1 | `0/0/0` | **FLAG: MISSING WITNESSES** | [`spec_ledger/Paper04_VCPacking.md`](spec_ledger/Paper04_VCPacking.md) |
| 5 | `Paper05_ProperPureDP.lean` | `7dacb6d1f410` | 3,512 | 229 | 15 | 20 | 0 | 0 | `0/0/0` | **FLAG: MISSING BOTH** | [`spec_ledger/Paper05_ProperPureDP.md`](spec_ledger/Paper05_ProperPureDP.md) |
| 6 | `Paper06_Halfspaces.lean` | `dec8b5be8d94` | 9,601 | 742 | 50 | 20 | 5 | 5 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper06_Halfspaces.md`](spec_ledger/Paper06_Halfspaces.md) |
| 7 | `Paper07_StreamingPanDP.lean` | `878456c56356` | 11,220 | 1,217 | 50 | 20 | 4 | 4 | `2/0/2` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper07_StreamingPanDP.md`](spec_ledger/Paper07_StreamingPanDP.md) |
| 8 | `Paper08_TurnstileCountDistinct.lean` | `6ac7a6b913b2` | 10,643 | 999 | 50 | 20 | 1 | 3 | `2/1/2` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper08_TurnstileCountDistinct.md`](spec_ledger/Paper08_TurnstileCountDistinct.md) |
| 9 | `Paper09_MatrixFact.lean` | `d5938302721a` | 12,483 | 1,049 | 15 | 24 | 0 | 2 | `0/3/0` | **FLAG: MISSING WITNESSES** | [`spec_ledger/Paper09_MatrixFact.md`](spec_ledger/Paper09_MatrixFact.md) |
| 10 | `Paper10_NonSmoothSCO.lean` | `42348a7f1258` | 7,007 | 592 | 15 | 20 | 9 | 6 | `0/1/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper10_NonSmoothSCO.md`](spec_ledger/Paper10_NonSmoothSCO.md) |
| 11 | `Paper11_NonConvexSCO.lean` | `6affd2889716` | 16,897 | 819 | 50 | 24 | 5 | 5 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper11_NonConvexSCO.md`](spec_ledger/Paper11_NonConvexSCO.md) |
| 12 | `Paper12_MultiEpochPABI.lean` | `2fa788454b71` | 19,655 | 1,600 | 50 | 24 | 7 | 5 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper12_MultiEpochPABI.md`](spec_ledger/Paper12_MultiEpochPABI.md) |
| 13 | `Paper13_ShuffleDP.lean` | `a9e1057d3d27` | 12,820 | 873 | 44 | 24 | 9 | 4 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper13_ShuffleDP.md`](spec_ledger/Paper13_ShuffleDP.md) |
| 14 | `Paper14_LDPHierarchy.lean` | `ed460d9f3a97` | 9,399 | 580 | 27 | 20 | 0 | 0 | `0/1/0` | **FLAG: MISSING BOTH** | [`spec_ledger/Paper14_LDPHierarchy.md`](spec_ledger/Paper14_LDPHierarchy.md) |
| 15 | `Paper15_SparsePCA.lean` | `fc79eabe3c68` | 18,995 | 1,156 | 50 | 24 | 21 | 6 | `0/1/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper15_SparsePCA.md`](spec_ledger/Paper15_SparsePCA.md) |
| 16 | `Paper16_Waterfilling.lean` | `c0e9340ad1db` | 20,136 | 1,143 | 48 | 24 | 9 | 6 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper16_Waterfilling.md`](spec_ledger/Paper16_Waterfilling.md) |
| 17 | `Paper17_SyntheticInference.lean` | `2bcf6813cffa` | 21,761 | 1,041 | 50 | 24 | 14 | 11 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/Paper17_SyntheticInference.md`](spec_ledger/Paper17_SyntheticInference.md) |
| 18 | `HG05_TurnstileQuarterPower.lean` | `611563870a15` | 8,029 | 968 | 41 | 20 | 3 | 3 | `2/1/2` | **PASS (Witness + NegCtrl)** | [`spec_ledger/HG05_TurnstileQuarterPower.md`](spec_ledger/HG05_TurnstileQuarterPower.md) |
| 19 | `HG06_NonlinearGLM.lean` | `e5860971fb88` | 9,196 | 561 | 24 | 20 | 3 | 2 | `0/0/0` | **PASS (Witness + NegCtrl)** | [`spec_ledger/HG06_NonlinearGLM.md`](spec_ledger/HG06_NonlinearGLM.md) |

## 4. Compiled Non-Vacuity Witness & Negative-Control Matrix (Explicit Flags)

| File | Gate | Compiled Non-Vacuity Witnesses (Kernel Names) | Negative-Control / Anti-Gaming Theorems (Kernel Names) |
|---|---|---|---|
| `Paper01_TwoTroppSoS.lean` | **FLAG: MISSING BOTH** | **NONE** | **NONE** |
| `Paper02_TwoPartyCDP.lean` | **PASS (Witness + NegCtrl)** | `witness_theorem1_nontrivial`, `witness_theorem3B_nontrivial`, `witness_theorem3B_universal_app` | `negative_control_illegal_adaptive_subset` |
| `Paper03_CompFDP.lean` | **PASS (Witness + NegCtrl)** | `prop1_nonvacuous` | `decryptable_transcript_reveals_input`, `unbounded_M2_breaks_comp_k2`, `plaintext_fails_ind_cpa` |
| `Paper04_VCPacking.lean` | **FLAG: MISSING WITNESSES** | **NONE** | `fixed_dataset_not_pac_counterexample` |
| `Paper05_ProperPureDP.lean` | **FLAG: MISSING BOTH** | **NONE** | **NONE** |
| `Paper06_Halfspaces.lean` | **PASS (Witness + NegCtrl)** | `witness_theorem1_alg1_concrete`, `witness_adaptive_basis_feedback_2round`, `witness_unconditional_rescaling_adversarial`, `witness_lemma1_bool_d2`, `witness_lemma2_primal_dual_concrete` | `zero_measure_not_probZCDP`, `zero_measure_not_probApproxDP`, `deterministic_nonconstant_not_probZCDP`, `zero_measure_not_probMeasure`, `never_halting_fails_prob_utility` |
| `Paper07_StreamingPanDP.lean` | **PASS (Witness + NegCtrl)** | `witness_nonvac_thm1_params`, `witness_nonvac_thm2`, `witness_nonvac_thm3`, `witness_nonvac_thmD2` | `witness_negControl_zeroMeasure`, `witness_negControl_eventAdj_separation`, `witness_negControl_bucket_overflow`, `witness_negControl_pan_indiscrete_vs_discrete` |
| `Paper08_TurnstileCountDistinct.lean` | **PASS (Witness + NegCtrl)** | `strictOnly_nonStrict_ignored_witness` | `zero_measure_not_probPureDP`, `not_coreAdmitsPolySavings_one`, `clairvoyantMech_not_online` |
| `Paper09_MatrixFact.lean` | **FLAG: MISSING WITNESSES** | **NONE** | `dpMFEncoderMech_zcdp_zero_var`, `dpMFReleaseMech_zcdp_zero_var` |
| `Paper10_NonSmoothSCO.lean` | **PASS (Witness + NegCtrl)** | `witness_d2_zigzag_stability_barrier`, `witness_d2_generic_solver_and_asymptotic`, `witness_noise_floor_violates_approxDP`, `witness_phasedSGD1d_privacy_and_queries`, `witness_lemma1_accounting_calibrations`, `witness_boosted_restart_and_pigeonhole`, `witness_corollary1_universal_linear`, `witness_iterative_localization_telescope`, `witness_multilevel_and_1d_optimized_risk` | `subsampling_noise_floor_mechanism_not_approxDP`, `counterexample_unbounded_relative_subgrad_1d`, `counterexample_postupdate_avg_bridge_1d`, `negcontrol_d2_violates_1d_stability_bound`, `negcontrol_sgd1d_no_noise_not_approxDP`, `negcontrol_unboosted_restart_penalty_gap` |
| `Paper11_NonConvexSCO.lean` | **PASS (Witness + NegCtrl)** | `witness_bool_huber_setup`, `witness_spider_privacy_and_iterations`, `witness_peeled_and_unified`, `witness_pure_dp_and_corollary2`, `witness_structural_barriers` | `prop4_objpert_unique_min_and_dp_failure`, `prop4_support_separation_fails_dp`, `negcontrol_unnoised_empGrad_fails_all_dp`, `negcontrol_unfloored_throttle_violates_floor`, `negcontrol_objpert_support_separation` |
| `Paper12_MultiEpochPABI.lean` | **PASS (Witness + NegCtrl)** | `witness_repaired_pabi_and_poincare`, `witness_thm_unbounded_cyclic_and_linear`, `witness_dobrushin_and_bounded_eps_delta`, `witness_gibbs1D_exact_and_probPureDP`, `witness_theta_sq_rdp_and_shuffling`, `witness_doubleWell_and_clockLocked`, `witness_entropicNeck_complete` | `negcontrol_no_noise_deterministic_not_probRDP`, `negcontrol_unbounded_linear_exceeds_any_budget`, `negcontrol_theta_sq_strictly_beats_linear_theta`, `negcontrol_double_well_exceeds_convex_rate`, `negcontrol_entropic_neck_exceeds_strongly_convex_by_factor` |
| `Paper13_ShuffleDP.lean` | **PASS (Witness + NegCtrl)** | `witness_const_shuffleProtocol_isShuffleDP`, `witness_thm1_hypotheses_satisfiable`, `witness_rr_1msg_shuffleProtocol_isShuffleDP`, `witness_ikos_failure_n3_k100`, `witness_ikos_simultaneous_gap`, `witness_qaryRR_shuffleProtocol_isShuffleDP`, `witness_thm2_selection_dist_hypotheses_satisfiable`, `witness_thm3_parity_hypotheses_satisfiable`, `witness_cor1_pop_no_delta_hypotheses_satisfiable` | `zero_measure_not_probApproxDP`, `negcontrol_noiseless_identity_not_shuffleDP`, `negcontrol_delta_one_allows_noiseless_exact_mean`, `negcontrol_delta_one_violates_emp_mse_bound` |
| `Paper14_LDPHierarchy.lean` | **FLAG: MISSING BOTH** | **NONE** | **NONE** |
| `Paper15_SparsePCA.lean` | **PASS (Witness + NegCtrl)** | `nonvac_thm_1_truncSDP_detect`, `nonvac_thm_1_truncSDP_detect_s2`, `nonvac_lemma_4_1_minkowski`, `nonvac_lemma_4_1_minkowski_swap`, `nonvac_thm_2_gsppm_end_to_end`, `nonvac_cor_2_1_pure_gsppm_end_to_end`, `nonvac_cor_2_2_hybrid_gsppm_end_to_end`, `nonvac_cor_2_2_hybrid_randInit`, `nonvac_gsppm_rate_budget`, `nonvac_thm_2_gsppm_batch`, `nonvac_thm_3a_score_attack`, `nonvac_thm_3a_score_attack_bridge`, `nonvac_thm_3a_score_attack_bridge_twoAtom`, `nonvac_thm_3b_tournament`, `nonvac_thm_3b_quarterNet_detect`, `nonvac_thm_3b_tournament_utility`, `nonvac_bool_forward_kl_uniform`, `nonvac_thm_3c_low_degree_poly`, `nonvac_thm_3c_low_degree_poly_complete_span`, `nonvac_thm_3c_low_degree`, `nonvac_rem_3_1_subsampling` | `truncSDP_s1_interior_counterexample`, `poly_regime_necessary_counterexample`, `poly_regime_necessary_counterexample_full`, `poly_regime_necessary_counterexample_vanishing`, `neg_control_unnoised_truncDetect_not_dp`, `neg_control_unnoised_powerIterate_not_zcdp` |
| `Paper16_Waterfilling.lean` | **PASS (Witness + NegCtrl)** | `witness_lemma1_zcdp_and_cmi`, `witness_theorem1_exact_waterfilling`, `witness_theorem2_and_corollary1`, `witness_propositions_1_and_2`, `witness_appendixA_lemmas`, `witness_theorem3_strict_zcdp`, `witness_theorem3_noncircular_tuning`, `witness_sparsePCA_distinct_peeling`, `witness_theorem4_unknown_basis` | `neg_ctrl_zero_measure_not_probZCDP`, `neg_ctrl_identity_not_probZCDP`, `neg_ctrl_unclipped_fisher_not_probZCDP`, `neg_ctrl_suboptimal_alloc_strictly_worse`, `neg_ctrl_classical_rd_vacuous_at_unit`, `neg_ctrl_admissible_rejects_zero_and_negative` |
| `Paper17_SyntheticInference.lean` | **PASS (Witness + NegCtrl)** | `witness_theorem1_part1_adaptiveGaussFilter`, `witness_theorem1_part1_bandMF`, `witness_theorem1_part2_pureDPToGDP`, `witness_theorem1_part3_sampleSplit_and_zeroEpsEnsemble`, `witness_theorem2_parts_a_b_c_d_e`, `witness_prop1_schur_and_consistency`, `witness_lemma1_fvt_chiSq_contraction`, `witness_theorem3_part1_minimax_W1`, `witness_theorem3_parts_2_3_and_example1`, `witness_theorem1_part2_nonconstant_pureDP`, `witness_lemma1_informative_contraction`, `witness_theorem1_part3_randomized_splits`, `witness_theorem3_part1_minimax_W1_end_to_end`, `witness_lemma1_clamped_privateMean_informative` | `prop1_part1_singular_gram_counterexample`, `negative_zero_measure_not_probFDP`, `negative_zero_measure_not_probPureDP`, `negative_deterministic_not_probFDP_gaussian`, `negative_addRemove_variable_size_fails_probFDP`, `negative_naive_single_table_ci_undercoverage`, `negative_constant_centering_zero_replace_gain`, `prop1_part1_singular_gram_seq_counterexample`, `negative_bernoulliSplit_shardSize_leaks_probFDP`, `negative_single_table_ci_undercoverage`, `negative_bernoulliSplitMultiset_shardSize_leaks_probFDP` |
| `HG05_TurnstileQuarterPower.lean` | **PASS (Witness + NegCtrl)** | `embedVec_nonvacuity_witness`, `projBall_needed_witness`, `nonvacuity_arbitraryUniverse_witness` | `zero_measure_not_probApproxDP`, `deterministic_distinctCount_not_probApproxDP`, `clairvoyant_not_isOnline` |
| `HG06_NonlinearGLM.lean` | **PASS (Witness + NegCtrl)** | `large_condition_number_outlier_witness`, `end_to_end_mechanism_witness`, `preconditioner_reduction_witness` | `zero_measure_not_probApproxDP`, `unnoised_mle_not_probApproxDP` |

## 5. Explicit Action Flags for SpecAudit Witness / Negative-Control Pass

- **MISSING BOTH (`0` explicit compiled witnesses, `0` negative controls)**: `Paper01_TwoTroppSoS.lean`, `Paper05_ProperPureDP.lean`, `Paper14_LDPHierarchy.lean`
- **MISSING EXPLICIT WITNESSES (`0` explicit `witness_*`/`nonvac_*`, has negative controls)**: `Paper04_VCPacking.lean`, `Paper09_MatrixFact.lean`
- **THIN WITNESS COVERAGE (`1` witness only; inspect whether all main theorem hypotheses are witnessed)**: `Paper03_CompFDP.lean`, `Paper08_TurnstileCountDistinct.lean`
