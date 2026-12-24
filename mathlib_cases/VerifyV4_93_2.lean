import MathlibProject.V4.BinaryKrylovHorizon

-- Exhaustive axiom audit for R15 (93-2): ALL 39 theorems and supporting lemmas
-- in MathlibProject.V4.BinaryKrylovHorizon.
-- Every output must lie strictly within {propext, Classical.choice, Quot.sound}.

-- Section 1: Core Definitions & Similarity / Block-Basis Invariance (M1)
#print axioms BinaryKrylovHorizon.krylovVec_eq_pow_mulVec
#print axioms BinaryKrylovHorizon.krylovVec_add
#print axioms BinaryKrylovHorizon.mulVec_sum
#print axioms BinaryKrylovHorizon.similarity_and_block_basis_invariance

-- Section 2: Odd-Prime Invertibility Dichotomy (M2)
#print axioms BinaryKrylovHorizon.hyperplane_card_eq
#print axioms BinaryKrylovHorizon.binary_reachability_invertibility_dichotomy

-- Section 3: Iterated Binary Kneser-Stabilizer & Krylov Upper Bound (M3)
#print axioms BinaryKrylovHorizon.addStab_isSubgroup
#print axioms BinaryKrylovHorizon.mem_iterBinSum_iff
#print axioms BinaryKrylovHorizon.iterated_binary_kneser_stabilizer
#print axioms BinaryKrylovHorizon.spanning_block_subgroup_bound
#print axioms BinaryKrylovHorizon.nat_pow_sub_one_ratio
#print axioms BinaryKrylovHorizon.binary_kneser_stabilizer_and_krylov_upper_bound

-- Section 4: Super-Davenport Companion Family (M4, M5, M6)
#print axioms BinaryKrylovHorizon.compNilBlock_mulVec
#print axioms BinaryKrylovHorizon.compNilBlockInv_mulVec
#print axioms BinaryKrylovHorizon.nilpotent_block_companion_orbit_formula
#print axioms BinaryKrylovHorizon.odd_prime_parity_obstruction_and_exact_missed_set
#print axioms BinaryKrylovHorizon.subset_translate_surjectivity_and_exact_super_davenport_horizon

-- Section 5: Davenport Cyclic-Shift Benchmark & n = 1 Maximum (M7)
#print axioms BinaryKrylovHorizon.davenport_basis_repetition_and_n1_exact_benchmark

-- Section 6: Sound-and-Complete Kernel DP & (2,3)/(3,3) Classifications (M8)
#print axioms BinaryKrylovHorizon.decode_encode
#print axioms BinaryKrylovHorizon.encode_decode
#print axioms BinaryKrylovHorizon.fastDot_eq_dotProduct
#print axioms BinaryKrylovHorizon.fastMulVec_eq_mulVec
#print axioms BinaryKrylovHorizon.fastKrylovVec_eq_krylovVec
#print axioms BinaryKrylovHorizon.reachVecList_iff
#print axioms BinaryKrylovHorizon.isFullReach_iff_reachVecList
#print axioms BinaryKrylovHorizon.exceptional_2_3_exhaustive_classification
#print axioms BinaryKrylovHorizon.concrete_super_davenport_witnesses_3_3_to_5_5

-- Section 7: Three Universal Sharp Failure Boundaries (M9)
#print axioms BinaryKrylovHorizon.nilShiftMat_krylov
#print axioms BinaryKrylovHorizon.three_sharp_failure_boundaries

-- Section 8: Exact Characteristic-2 Minimax Horizon (M(n, 2) = n)
#print axioms BinaryKrylovHorizon.char2_exact_minimax_horizon

-- Section 9: Full M2 Dichotomy, Controllable Canonical Form (M(2,3)=5, M(3,3)=7), & (4,7) Refutation
#print axioms BinaryKrylovHorizon.mulVec_surjective_imp_exists_inv
#print axioms BinaryKrylovHorizon.singular_controllable_exists_left_kernel
#print axioms BinaryKrylovHorizon.odd_prime_true_invertibility_dichotomy
#print axioms BinaryKrylovHorizon.compMat_krylovVec_lt
#print axioms BinaryKrylovHorizon.compMat_isControllable
#print axioms BinaryKrylovHorizon.compMat_isUnit_of_ne_zero
#print axioms BinaryKrylovHorizon.controllable_similar_to_compMat
#print axioms BinaryKrylovHorizon.exact_minimax_2_3_and_3_3
#print axioms BinaryKrylovHorizon.refute_OddPrimeMinimaxHorizonProp_4_7
