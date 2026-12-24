import MathlibProject.V4.RootSystemZeroEntropy

/-!
# Axiom Audit for R11 (`37-1`): Root-System Reflection Representations, Langlands Duality,
and Combinatorial Zero-Entropy Characterization

This script prints the exact axiom dependencies of all 10 main theorems (`M1`–`M9b`) and all
supporting key lemmas in `MathlibProject.V4.RootSystemZeroEntropy`. Every declaration must
depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
-/

-- Section 1: M1 Main Theorem & Supporting Lemmas
#print axioms RootSystemZeroEntropy.matAbs_apply
#print axioms RootSystemZeroEntropy.descentSign_pm1
#print axioms RootSystemZeroEntropy.anRepMatrix_entry_eq
#print axioms RootSystemZeroEntropy.connectTheDotsMatrix_eq_matAbs
#print axioms RootSystemZeroEntropy.anRepMatrix_hasRowSigns
#print axioms RootSystemZeroEntropy.sum_halfOpen_telescope
#print axioms RootSystemZeroEntropy.anRepMatrix_mul_comp
#print axioms RootSystemZeroEntropy.anRepMatrix_id
#print axioms RootSystemZeroEntropy.connect_the_dots_equals_abs_an_rep

-- Section 2: M2 Main Theorem & Supporting Lemmas
#print axioms RootSystemZeroEntropy.sum_natAbs_le
#print axioms RootSystemZeroEntropy.sum_natAbs_eq_iff_signCoherent
#print axioms RootSystemZeroEntropy.matAbs_mul_le
#print axioms RootSystemZeroEntropy.matAbs_pow_le
#print axioms RootSystemZeroEntropy.entrywise_submultiplicativity_and_equality_char

-- Section 3: M4 Main Theorem & Supporting Lemmas
#print axioms RootSystemZeroEntropy.peel_signed_perm_levels
#print axioms RootSystemZeroEntropy.blockUpperSignedPerm_inv
#print axioms RootSystemZeroEntropy.gl_r_z_zero_entropy_rigidity

-- Section 4: M3 & M5 Main Theorems & Supporting Lemmas
#print axioms RootSystemZeroEntropy.simpleReflMat_invol
#print axioms RootSystemZeroEntropy.weylWordMat_append
#print axioms RootSystemZeroEntropy.weylWordMat_inv
#print axioms RootSystemZeroEntropy.langlands_dual_isospectrality
#print axioms RootSystemZeroEntropy.exists_sorting_perm
#print axioms RootSystemZeroEntropy.parabolic_permutation_normal_form_and_trace_bound

-- Section 5: Decidable Bridges, Native `Matrix.charpoly`, & M6 Main Theorem
#print axioms RootSystemZeroEntropy.charpoly_fin_two_eq
#print axioms RootSystemZeroEntropy.charpoly_fin_three_eq
#print axioms RootSystemZeroEntropy.reach2_iff
#print axioms RootSystemZeroEntropy.isCombZeroEntropy2_iff
#print axioms RootSystemZeroEntropy.reach3_iff
#print axioms RootSystemZeroEntropy.isCombZeroEntropy3_iff
#print axioms RootSystemZeroEntropy.m2ToMat_matToM2
#print axioms RootSystemZeroEntropy.m2ToMat_mul
#print axioms RootSystemZeroEntropy.m3ToMat_matToM3
#print axioms RootSystemZeroEntropy.m3ToMat_mul
#print axioms RootSystemZeroEntropy.m3ToMat_inj
#print axioms RootSystemZeroEntropy.m2HasRowSigns_sound
#print axioms RootSystemZeroEntropy.m3HasRowSigns_sound
#print axioms RootSystemZeroEntropy.m3HasNonzeroRows_sound
#print axioms RootSystemZeroEntropy.m3SubmultEqBool_iff
#print axioms RootSystemZeroEntropy.a3_s4_full_census_and_asymmetries

-- Section 6: M7 & M8 Main Theorems & Supporting Lemmas
#print axioms RootSystemZeroEntropy.m3ToMat_wordB3
#print axioms RootSystemZeroEntropy.m3ToMat_wordC3
#print axioms RootSystemZeroEntropy.b3_c3_langlands_duality_and_census
#print axioms RootSystemZeroEntropy.m2ToMat_wordB2
#print axioms RootSystemZeroEntropy.m2ToMat_wordG2
#print axioms RootSystemZeroEntropy.g2_and_b2_exact_root_entropy_census

-- Section 7: M9a Necessity Counterexamples on `Matrix (Fin 2) (Fin 2) ℚ`
#print axioms RootSystemZeroEntropy.rational_and_nonunimodular_failure_boundaries

-- Section 8: M9b Pattern-Containment Non-Closure & Universal 2-Level Layered-Permutation Characterization
#print axioms RootSystemZeroEntropy.layerLo_spec
#print axioms RootSystemZeroEntropy.layerHi_go_spec
#print axioms RootSystemZeroEntropy.layerHi_spec
#print axioms RootSystemZeroEntropy.layer_endpoints_unique
#print axioms RootSystemZeroEntropy.layeredPerm_invol
#print axioms RootSystemZeroEntropy.layeredPerm_injective
#print axioms RootSystemZeroEntropy.layeredPerm_twoLevel_blockUpperSignedPerm
#print axioms RootSystemZeroEntropy.layeredPerm_isBlockUpperSignedPerm
#print axioms RootSystemZeroEntropy.pattern_containment_nonclosure_and_layered_class
