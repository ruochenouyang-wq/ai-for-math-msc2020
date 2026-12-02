import MathlibProject.V4.ControlledInvariantLattice

-- M1: (A, B)-invariance, Friend Feedback, n-Step ISA, Lattice & Grassmann Submodularity
#print axioms ControlledInvariantLattice.abInv_friend_isa_lattice_and_dim_submodularity

-- M2: Universal Cover Jump Bound & Birkhoff Upper-Semimodular Grading
#print axioms ControlledInvariantLattice.universal_cover_jump_and_converse_grading_criterion

-- M3: Heymann Feedback Cyclicity, Pole Placement & Irreducible Atom Obstruction
#print axioms ControlledInvariantLattice.heymann_lemma
#print axioms ControlledInvariantLattice.heymann_pole_placement_and_irreducible_atom_obstruction

-- M4: Core 7-IFF Field-Dependent 3-Tier Trichotomy (+ Mathlib4 Master Theorem)
#print axioms ControlledInvariantLattice.controlled_invariant_lattice_field_dichotomy_and_trichotomy
#print axioms ControlledInvariantLattice.mathlib_controlled_invariant_trichotomy

-- M5: Codimension-1 Punctured Projective Geometry & Universal Finite-Field Möbius Law
#print axioms ControlledInvariantLattice.leftMobius_unique
#print axioms ControlledInvariantLattice.codim1_punctured_pg_and_exact_mobius_formula
#print axioms ControlledInvariantLattice.mathlib_codim1_punctured_pg_mobius

-- M6: Single-Input Polynomial Divisibility Iso, Proper-Interval Distributivity & Möbius q - 1
#print axioms ControlledInvariantLattice.single_input_poly_divisibility_iso_and_mobius_q_minus_1
#print axioms ControlledInvariantLattice.mathlib_single_input_poly_iso_and_mobius

-- M7: Mathlib4 Field Instantiations ([IsAlgClosed K], ZMod 2, ZMod 3, ℚ) & Polynomial Bridges
#print axioms ControlledInvariantLattice.isMonicIrred_iff_polynomial
#print axioms ControlledInvariantLattice.exists_isMonicIrred_iff_polynomial
#print axioms ControlledInvariantLattice.algClosed_no_irred_ge2
#print axioms ControlledInvariantLattice.zmod2_exists_irred_quad
#print axioms ControlledInvariantLattice.zmod3_exists_irred_quad
#print axioms ControlledInvariantLattice.rat_exists_irred_quad
#print axioms ControlledInvariantLattice.algebraically_closed_and_finite_field_consequences

-- M8 & M9: Pure-Kernel ZMod 2 Brunovsky Census & (2,2) vs (3,1) 4-Invariant Separation
#print axioms ControlledInvariantLattice.zmod2_census_bridge
#print axioms ControlledInvariantLattice.f2_complete_brunovsky_census_and_mobius_invariants
#print axioms ControlledInvariantLattice.f2_codim2_partition_separation_22_vs_31
#print axioms ControlledInvariantLattice.mathlib_zmod2_brunovsky_census_and_separation

-- M10: Sharp Failure Boundaries over Arbitrary [Field K]
#print axioms ControlledInvariantLattice.controlled_invariant_sharp_failure_boundaries

-- Section 11 Mathlib4 API Bridges (Matrix, Submodule, finrank, ModularLattice, IncidenceAlgebra.mu)
#print axioms ControlledInvariantLattice.matVec_eq_mulVec
#print axioms ControlledInvariantLattice.subspaceOrderIsoSubmodule
#print axioms ControlledInvariantLattice.dimOf_eq_finrank
#print axioms ControlledInvariantLattice.abInvOrderIsoSubmodule
#print axioms ControlledInvariantLattice.abCover_iff_covBy
#print axioms ControlledInvariantLattice.isModular_iff_isModularLattice
#print axioms ControlledInvariantLattice.isUpperSemimodular_iff_isWeakUpperModularLattice
#print axioms ControlledInvariantLattice.allCoversDimOne_imp_isUpperModularLattice
#print axioms ControlledInvariantLattice.isLowerSemimodular_iff_isWeakLowerModularLattice
#print axioms ControlledInvariantLattice.finEnumABInv_length_eq_fintype_card
#print axioms ControlledInvariantLattice.mobiusABInv_eq_incidence_mu
