import MathlibProject.V4.WignerBlockingSets

/-!
  VerifyV4_81_1.lean
  v5.1 Axiom Audit Script for Case `81-1` (`R03`, `MathlibProject.V4.WignerBlockingSets`).
  Audits ALL main theorems (`M1`–`M10`), ALL Mathlib/`ℝ` bridge theorems (`M11`),
  ALL Section 10 exact Jamison/orbit/tight-bound theorems, and ALL supporting key public lemmas.
  Every declaration must depend strictly on `[propext, Classical.choice, Quot.sound]` (or a subset thereof).
-/

-- Foundational algebraic & unit-circle lemmas
#print axioms WignerBlockingSets.re_pow_unit_bounds
#print axioms WignerBlockingSets.oddPrime_five
#print axioms WignerBlockingSets.modInv_spec
#print axioms WignerBlockingSets.cxPow_mod
#print axioms WignerBlockingSets.cxConj_primRoot_pow
#print axioms WignerBlockingSets.cxSum_primRoot_mul_eq_zero

-- M1: Stabilizer polytope achieves Jamison's bound `2p - 1`
#print axioms WignerBlockingSets.stab_polytope_achieves_jamison_bound

-- M2: Quantum nonnegative support is an affine blocking set (and key lemmas)
#print axioms WignerBlockingSets.trMul_outerProd
#print axioms WignerBlockingSets.pureState_isQuantumState
#print axioms WignerBlockingSets.line_sum_phasePointOp_eq_outerProd
#print axioms WignerBlockingSets.wigner_nonneg_support_is_blocking

-- M3: Qutrit (`p = 3`) quantum upper-bound witness (`β_Q(3) ≤ 5`; exact `= 5` in Section 10)
#print axioms WignerBlockingSets.p3_quantum_saturates_jamison

-- M5: Universal SOS PSD obstruction for line-containing `(2p - 1)`-blocking sets (`p ≥ 5`)
#print axioms WignerBlockingSets.no_quantum_state_of_sos_cert
#print axioms WignerBlockingSets.line_blocking_sos_identity_all_odd_primes

-- M6: √p-free full Clifford covariance `SL^{±}_2(𝔽_p) ⋉ 𝔽_p^2` (5 generators + full theorem)
#print axioms WignerBlockingSets.hasSOSCert_shift
#print axioms WignerBlockingSets.hasSOSCert_shear
#print axioms WignerBlockingSets.hasSOSCert_fourier
#print axioms WignerBlockingSets.hasSOSCert_scale
#print axioms WignerBlockingSets.hasSOSCert_conj
#print axioms WignerBlockingSets.clifford_conj_preserves_sos_cert

-- M7: Universal unrealizability of ALL line-containing `(2p - 1)`-blocking sets (`p ≥ 5`)
#print axioms WignerBlockingSets.no_line_minimal_blocking_all_odd_primes

-- M8: Exhaustive kernel classification of 9-point blocking sets in `AG(2, 5)` (plus group laws)
#print axioms WignerBlockingSets.det_mul_pm1_5
#print axioms WignerBlockingSets.affMap5_comp_apply
#print axioms WignerBlockingSets.affMap5_inv_left
#print axioms WignerBlockingSets.affMap5_inv_right
#print axioms WignerBlockingSets.ag25_blocking9_classification

-- M9: All 4 Case B4 exact `ℤ[ζ₅]` LDL/SOS certificates + sign-assumption-free `β_Q(5) ≥ 10`
#print axioms WignerBlockingSets.primRoot5_sq_pos_re
#print axioms WignerBlockingSets.caseB4_all_four_orbits_exact_ldl_certs
#print axioms WignerBlockingSets.quantum_jamison_p5_strict_lower_bound

-- M10: Sign-assumption-free pure-state upper bound `β_Q(5) ≤ 13`
#print axioms WignerBlockingSets.p5_quantum_pure_state_upper_bound_13

-- M11: Native Mathlib `v4.37.0-rc1` integration & concrete `ℝ` instantiations
#print axioms WignerBlockingSets.isOddPrime_of_mathlib
#print axioms WignerBlockingSets.card_pt_eq_zmod_sq
#print axioms WignerBlockingSets.mat_eq_mathlib_matrix
#print axioms WignerBlockingSets.cardAG_eq_finset_card
#print axioms WignerBlockingSets.mathlib_no_line_minimal_blocking_all_odd_primes
#print axioms WignerBlockingSets.realPrimRoot3_isPrimRoot
#print axioms WignerBlockingSets.realPrimRoot5_isPrimRoot
#print axioms WignerBlockingSets.mathlib_p3_quantum_saturates_jamison_real
#print axioms WignerBlockingSets.mathlib_p5_quantum_jamison_bracket_real

-- Section 10: Exact Jamison lower bounds at p = 3, 5, M8 converse & orbit distinctness,
-- exact β_Q(5) = 10 rank-2 mixed witness, pure-state β_Q^pure(5) ≤ 12, and ℝ exports
#print axioms WignerBlockingSets.ag23_jamison_lower_bound
#print axioms WignerBlockingSets.p3_quantum_exact_5
#print axioms WignerBlockingSets.ag25_jamison_lower_bound
#print axioms WignerBlockingSets.caseB4Rep_is_nonline_blocking9
#print axioms WignerBlockingSets.caseB4Rep_orbits_pairwise_disjoint
#print axioms WignerBlockingSets.p5_quantum_mixed_state_upper_bound_10
#print axioms WignerBlockingSets.quantum_jamison_p5_exact_10
#print axioms WignerBlockingSets.p5_quantum_pure_state_upper_bound_12
#print axioms WignerBlockingSets.mathlib_p3_quantum_exact_5_real
#print axioms WignerBlockingSets.mathlib_p5_quantum_exact_10_real
