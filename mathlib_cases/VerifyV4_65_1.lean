import MathlibEven.V4.CartanSorHecke

/-!
# Verification & Complete Axiom Audit Script for Case 65-1 (v4.0)

Audits `#print axioms` on ALL 10 main theorems (`M1`–`M9`) AND ALL supporting lemmas
of `MathlibEven.V4.CartanSorHecke`, confirming every theorem and lemma uses only
standard Lean 4 axioms (`⊆ {propext, Classical.choice, Quot.sound}`).
-/

-- Section 1 (M1): Coordinate SOR Idempotents, Hecke Quadratic Law & Artin Braid Defects
#print axioms CartanSorHecke.rowMat_mul_rowMat
#print axioms CartanSorHecke.rowMat_sq
#print axioms CartanSorHecke.rowMat_triple
#print axioms CartanSorHecke.sor_idempotent_and_hecke_quadratic
#print axioms CartanSorHecke.lin5_mul_rowLeft
#print axioms CartanSorHecke.lin5_mul_rowRight
#print axioms CartanSorHecke.lin5_mul_sorLeft
#print axioms CartanSorHecke.lin5_mul_sorRight
#print axioms CartanSorHecke.lin5_sub
#print axioms CartanSorHecke.sor_braid_defect_identities

-- Section 2 (M2): Cartan-Screened SOR Iwahori-Hecke Representation
#print axioms CartanSorHecke.cartan_screened_sor_iwahori_hecke_rep

-- Section 3 (M3): Sweep Triangular Equations & Unit-Lower-Triangular Uniqueness
#print axioms CartanSorHecke.sweepPrefix_invariant
#print axioms CartanSorHecke.sor_sweep_triangular_equation_and_uniqueness

-- Section 4 (M4): Zero-Winding Potentials, Tree Universality & Exact Diagonal Intertwining
#print axioms CartanSorHecke.edgeDir_skew
#print axioms CartanSorHecke.walkWinding_append
#print axioms CartanSorHecke.walkWinding_cast
#print axioms CartanSorHecke.walkWinding_reverse
#print axioms CartanSorHecke.forest_has_orderPotential
#print axioms CartanSorHecke.minSat_spec
#print axioms CartanSorHecke.compRoot_walk
#print axioms CartanSorHecke.compRoot_eq_of_walk
#print axioms CartanSorHecke.zero_winding_diagonal_intertwining_and_tree_universality

-- Section 5 (M5): Coxeter-SOR Homothety & Exact Finite-Sweep Direct Solver
#print axioms CartanSorHecke.matPow_conj
#print axioms CartanSorHecke.sorVecStep_err
#print axioms CartanSorHecke.sorVecPrefix_err
#print axioms CartanSorHecke.coxeter_sor_homothety_and_exact_direct_solver

-- Section 6 (M6): Finite Weyl Witnesses (A3, B3, D4, F4, G2) & Exact Q Direct Solvers
#print axioms CartanSorHecke.ofIntMat_one
#print axioms CartanSorHecke.ofIntMat_neg
#print axioms CartanSorHecke.ofIntMat_sub
#print axioms CartanSorHecke.ofIntMat_mul
#print axioms CartanSorHecke.ofIntMat_pow
#print axioms CartanSorHecke.ofIntMat_sweepPrefix
#print axioms CartanSorHecke.ofIntMat_titsCoxeter
#print axioms CartanSorHecke.lift_titsCoxeter_pow_one
#print axioms CartanSorHecke.lift_titsCoxeter_pow_neg_one
#print axioms CartanSorHecke.isCartan_A3
#print axioms CartanSorHecke.isCartan_B3
#print axioms CartanSorHecke.isCartan_D4
#print axioms CartanSorHecke.isCartan_F4
#print axioms CartanSorHecke.isCartan_G2
#print axioms CartanSorHecke.pot_A3
#print axioms CartanSorHecke.pot_B3
#print axioms CartanSorHecke.pot_D4
#print axioms CartanSorHecke.pot_F4
#print axioms CartanSorHecke.pot_G2
#print axioms CartanSorHecke.coxeter_A3_int
#print axioms CartanSorHecke.coxeter_B3_int
#print axioms CartanSorHecke.coxeter_D4_int
#print axioms CartanSorHecke.coxeter_F4_int
#print axioms CartanSorHecke.coxeter_G2_int
#print axioms CartanSorHecke.finite_weyl_universal
#print axioms CartanSorHecke.finite_weyl_hecke_braid_and_homothety_witnesses

-- Section 7 (M7): Positive-Characteristic Witness over ZMod 11
#print axioms CartanSorHecke.char_p_f11_hecke_and_homothety_witness

-- Section 8 (M8): Affine D4~ Permanent Jordan-Block Obstruction in Characteristic Zero
#print axioms CartanSorHecke.isCartan_D4Tilde
#print axioms CartanSorHecke.isForest_D4Tilde
#print axioms CartanSorHecke.pot_D4Tilde
#print axioms CartanSorHecke.d4Tilde_int_jordan_identities
#print axioms CartanSorHecke.d4Tilde_int_pow_formula
#print axioms CartanSorHecke.d4Tilde_char0_universal
#print axioms CartanSorHecke.affine_d4_tilde_jordan_block_obstruction

-- Section 9 (M9): C4 Zero-Winding Dichotomy, 24-Permutation Census & Gauss-Seidel Failure
#print axioms CartanSorHecke.isCartan_C4
#print axioms CartanSorHecke.pot_C4_RB
#print axioms CartanSorHecke.c4_zeroWinding_iff
#print axioms CartanSorHecke.c4_zero_winding_dichotomy_and_off_critical_failure
