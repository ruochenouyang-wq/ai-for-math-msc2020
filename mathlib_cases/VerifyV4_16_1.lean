import MathlibEven.V4.FrobeniusWfaDefect

/-!
# Standalone Axiom Audit for v4.0 Case 16-1 (`MathlibEven.V4.FrobeniusWfaDefect`)

Audits `#print axioms` on ALL 10 main theorems (`M1`–`M9b`) and ALL 54 supporting lemmas
(64 theorem/lemma declarations total, 100% coverage of `FrobeniusWfaDefect`).
Every declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
Note: Main Theorem 3 (`M3`, `hankel_asymmetry_nakayama_and_wfa_intertwining`) is proved
algebraically over arbitrary Mathlib `[CommRing K]` from an explicit inverse `Ginv` with zero
`Classical.choose`, `by_contra`, or excluded middle in the proof script; `Classical.choice`
appears in its `#print axioms` output solely via Mathlib's `BigOperators`/`Finset.sum` library.
-/

-- Main Theorems (M1 through M9b)
#print axioms FrobeniusWfaDefect.rank_nullity_and_syntactic_kernel_hierarchy
#print axioms FrobeniusWfaDefect.frobenius_collapse_dichotomy_and_wfa_hankel_identity
#print axioms FrobeniusWfaDefect.hankel_asymmetry_nakayama_and_wfa_intertwining
#print axioms FrobeniusWfaDefect.peirce_cartan_imbalance_lower_bound
#print axioms FrobeniusWfaDefect.upper_triangular_exact_defect_all_n
#print axioms FrobeniusWfaDefect.poset_incidence_algebra_syntactic_criterion_and_peirce_bound
#print axioms FrobeniusWfaDefect.quantum_exterior_infinite_order_nakayama_wfa
#print axioms FrobeniusWfaDefect.cyclic_nakayama_order3_and_m2_non_frobenius_functional
#print axioms FrobeniusWfaDefect.radical_square_zero_imbalance_failure_boundary
#print axioms FrobeniusWfaDefect.poset_k313_f2_vs_large_field_sharp_boundary

-- Section 1 supporting lemmas (Matrix rank bridge & FinAlg calculus)
#print axioms FrobeniusWfaDefect.hasRankLe_iff_rank_le
#print axioms FrobeniusWfaDefect.rank_eq_iff_exact_factorization
#print axioms FrobeniusWfaDefect.rank_submatrix_le_self
#print axioms FrobeniusWfaDefect.le_rank_of_submatrix_right_inv
#print axioms FrobeniusWfaDefect.rank_add_le_sum
#print axioms FrobeniusWfaDefect.rank_finset_sum_le
#print axioms FrobeniusWfaDefect.rank_eq_iff_isUnit
#print axioms FrobeniusWfaDefect.algMul_assoc
#print axioms FrobeniusWfaDefect.algMul_one_left
#print axioms FrobeniusWfaDefect.algMul_one_right
#print axioms FrobeniusWfaDefect.algMul_add_left
#print axioms FrobeniusWfaDefect.algMul_add_right
#print axioms FrobeniusWfaDefect.algMul_zero_left
#print axioms FrobeniusWfaDefect.algMul_zero_right
#print axioms FrobeniusWfaDefect.algMul_smul_left
#print axioms FrobeniusWfaDefect.algMul_smul_right
#print axioms FrobeniusWfaDefect.algMul_eq_vecMul_rightMulMat
#print axioms FrobeniusWfaDefect.algMul_eq_mulVec_leftMulMat
#print axioms FrobeniusWfaDefect.rightMulMat_mul
#print axioms FrobeniusWfaDefect.leftMulMat_mul
#print axioms FrobeniusWfaDefect.rightMulMat_one
#print axioms FrobeniusWfaDefect.leftMulMat_one
#print axioms FrobeniusWfaDefect.assocForm_eq_dotProduct_gramMat
#print axioms FrobeniusWfaDefect.mem_leftKerSubmodule_iff
#print axioms FrobeniusWfaDefect.mem_rightKerSubmodule_iff
#print axioms FrobeniusWfaDefect.algMul_comm_of_comm

-- Section 2 supporting lemmas (WFA regular representation)
#print axioms FrobeniusWfaDefect.algWordEval_append
#print axioms FrobeniusWfaDefect.algRegularWFA_wordMat
#print axioms FrobeniusWfaDefect.algRegularWFA_series

-- Section 4 supporting lemmas (Peirce–Cartan idempotent decomposition)
#print axioms FrobeniusWfaDefect.rightMulMat_sum
#print axioms FrobeniusWfaDefect.leftMulMat_sum
#print axioms FrobeniusWfaDefect.rightMulMat_zero
#print axioms FrobeniusWfaDefect.leftMulMat_zero
#print axioms FrobeniusWfaDefect.orth_proj_rank_sum

-- Sections 5-6 supporting lemmas (Poset incidence algebras & T_n)
#print axioms FrobeniusWfaDefect.posetPairOf_posetIdx
#print axioms FrobeniusWfaDefect.posetIdx_posetPairOf
#print axioms FrobeniusWfaDefect.posetAlg_gramMat
#print axioms FrobeniusWfaDefect.posetAlg_mul_single
#print axioms FrobeniusWfaDefect.posetAlg_peirce_ranks
#print axioms FrobeniusWfaDefect.posetAlg_triple_proj
#print axioms FrobeniusWfaDefect.posetAlg_isSyntactic_iff
#print axioms FrobeniusWfaDefect.posetDim_fin
#print axioms FrobeniusWfaDefect.tn_peirce_sum
#print axioms FrobeniusWfaDefect.poset_general_criterion

-- Sections 8-9b supporting lemmas (Quiver J^2 algebras & K_{3,1,3})
#print axioms FrobeniusWfaDefect.quiverJ2Alg_gramMat
#print axioms FrobeniusWfaDefect.quiverJ2Alg_rightMulMat_vertex
#print axioms FrobeniusWfaDefect.quiverJ2Alg_leftMulMat_vertex
#print axioms FrobeniusWfaDefect.k2Loop_rank_le_four
#print axioms FrobeniusWfaDefect.k2Loop_isSyntactic_lamStar
#print axioms FrobeniusWfaDefect.k313_minimal_layer0
#print axioms FrobeniusWfaDefect.k313_maximal_layer2
#print axioms FrobeniusWfaDefect.zmod2_eq_one_of_ne_zero
#print axioms FrobeniusWfaDefect.k313_sub10_mul_inv
#print axioms FrobeniusWfaDefect.k313_large_field_attainment
