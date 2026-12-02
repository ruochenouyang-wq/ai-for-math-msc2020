import MathlibProject.V4.MonotoneIterativeRoots

open MonotoneIterativeRootsV4

-- Main Flagship Theorems (M1-M9)
#print axioms monotone_chain_no_nontrivial_cycles
#print axioms half_basin_decoupling
#print axioms contracting_step_gap_necessity
#print axioms discrete_abel_lipschitz_necessity
#print axioms bottleneck_level_pigeonhole_bound
#print axioms explicit_piecewise_root_Ts
#print axioms truncated_shift_exact_dichotomy
#print axioms four_tier_separation_witnesses
#print axioms galois_adjoint_root_duality

-- Native Mathlib4 OrderDual Conjugation & Separation Theorem
#print axioms orderDual_vs_galois_duality

-- Core Supporting Lemmas & Bridges
#print axioms root_fixes_fixed_points
#print axioms strictlyContracting_zero
#print axioms orbitHeight_mono
#print axioms orbitHeight_apply
#print axioms orbitHeight_pow_add
#print axioms lipschitz_le_add_sub
#print axioms truncatedLeftShift_strictlyContracting
#print axioms piecewiseRootNat_mono
#print axioms galoisConnection_rightAdjoint
#print axioms galoisConnection_leftAdjoint
#print axioms leftAdjoint_rightAdjoint
#print axioms rightAdjoint_leftAdjoint
#print axioms galoisConnection_pow
#print axioms rightAdjoint_pow
#print axioms leftAdjoint_pow
#print axioms galoisConnection_shifts
#print axioms conjDual_involutive
#print axioms conjDual_pow
#print axioms conjDual_leftHalfBasin_iff
#print axioms conjDual_truncatedLeftShift
