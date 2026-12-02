import MathlibProject.V4.LocalRepairClosure

open LocalRepairClosure

-- Main theorems (M1–M9)
#print axioms clR_closure_axioms
#print axioms cl1_full_maclane_steinitz_exchange
#print axioms binary_r2_flat_exchange
#print axioms nonbinary_flat_exchange_failure
#print axioms binary_r_ge_3_flat_exchange_failure
#print axioms flat_exchange_dichotomy
#print axioms min_length_6_r2_flat_exchange
#print axioms binary_r2_catalytic_failure_w4
#print axioms binary_r2_noncatalytic_nonflat_failure_w5
#print axioms concrete_field_instantiations_zmod2_zmod3

-- Supporting key lemmas (Gate 2 comprehensive audit)
#print axioms isBinaryField_iff_not_three
#print axioms binary_one_add_one
#print axioms binary_neg_eq
#print axioms hasAtLeastThree_iff_exists_beta
#print axioms dot_comm
#print axioms dot_add_right
#print axioms dot_smul_right
#print axioms dot_zero_right
#print axioms dualCode_ortho_iff_span
#print axioms hammingWt_le_n
#print axioms hammingWt_le_of_subset_finset
#print axioms hammingWt_le_3_of_subset
#print axioms hammingWt_le_2_only_two
#print axioms hammingWt_le_3_only_three
#print axioms clR_extensive
#print axioms clR_mono
#print axioms clR_idem
#print axioms clGlob_extensive
#print axioms clGlob_mono
#print axioms clGlob_idem
#print axioms clR_mono_r
#print axioms clR_sub_clGlob
#print axioms clR_eq_clGlob_of_le
#print axioms isGlobalFlat_iff_no_single_ext
#print axioms clR_closed_of_no_single_ext
#print axioms flat_eliminator
#print axioms boolToF_eq_zero_iff
#print axioms boolToF_eq_true_of_ne_zero
#print axioms boolToF_xor
#print axioms boolToF_and
#print axioms boolToF_bXor
#print axioms bCnt_eq_hammingWt
#print axioms binary_lift_span
#print axioms isBinaryField_zmod2
#print axioms hasAtLeastThree_zmod3
