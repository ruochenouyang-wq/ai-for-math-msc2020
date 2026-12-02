import MathlibEven.V4.LatticeOrbitMinkowski

/-!
# v4.0 Axiom Audit for Case `52-1` (`R04`): `LatticeOrbitMinkowski`

Audits `#print axioms` on EVERY main theorem AND EVERY supporting lemma (52/52) in
`MathlibEven.V4.LatticeOrbitMinkowski` under v4.0 Standard (M8).
All declarations must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- Section 1 (M1): Core Model, State Recurrence, Rational Convex Relaxation & Static 2D IDP Baseline
#print axioms LatticeOrbitMinkowski.mulVec2_eq_matrix_mulVec
#print axioms LatticeOrbitMinkowski.dot2_add_right
#print axioms LatticeOrbitMinkowski.dot2_scale_right
#print axioms LatticeOrbitMinkowski.mulVec2_one
#print axioms LatticeOrbitMinkowski.mulVec2_zero
#print axioms LatticeOrbitMinkowski.mulVec2_add
#print axioms LatticeOrbitMinkowski.mulVec2_mul
#print axioms LatticeOrbitMinkowski.mat_pow_mod_of_pow_eq_one
#print axioms LatticeOrbitMinkowski.sum_mulVec2
#print axioms LatticeOrbitMinkowski.sum_scale2
#print axioms LatticeOrbitMinkowski.inReach_iff_state_recurrence
#print axioms LatticeOrbitMinkowski.weightedSum_add
#print axioms LatticeOrbitMinkowski.weightedSum_scale
#print axioms LatticeOrbitMinkowski.list_sum_map_mul
#print axioms LatticeOrbitMinkowski.list_sum_zipWith_add
#print axioms LatticeOrbitMinkowski.dot2_weightedSum_le
#print axioms LatticeOrbitMinkowski.inConvHullD_of_mem
#print axioms LatticeOrbitMinkowski.inConvHullD_scale
#print axioms LatticeOrbitMinkowski.inConvHullD_add
#print axioms LatticeOrbitMinkowski.inReach_implies_inConvReach
#print axioms LatticeOrbitMinkowski.inConvReach_iff_rat
#print axioms LatticeOrbitMinkowski.inConvReach_convex_comb
#print axioms LatticeOrbitMinkowski.inConvReach_dot_le
#print axioms LatticeOrbitMinkowski.identity_T0_zero_holes_all_k

-- Section 2 (M2): Parabolic Shear Unimodularity, Exact Strip Relaxation & Discrete Reachability
#print axioms LatticeOrbitMinkowski.shearMat_det
#print axioms LatticeOrbitMinkowski.shearMat_pow
#print axioms LatticeOrbitMinkowski.two_mul_sMin
#print axioms LatticeOrbitMinkowski.two_mul_sMax
#print axioms LatticeOrbitMinkowski.sMin_succ
#print axioms LatticeOrbitMinkowski.sMax_sub_sMin
#print axioms LatticeOrbitMinkowski.exists_subset_sum_interval
#print axioms LatticeOrbitMinkowski.weighted_index_bounds
#print axioms LatticeOrbitMinkowski.parabolic_shear_convReach_iff
#print axioms LatticeOrbitMinkowski.parabolic_shear_reach_iff

-- Section 3 (M3): Exact Hole Characterization & Sharp m ∈ {1, 2} Phase Transition
#print axioms LatticeOrbitMinkowski.parabolic_shear_hole_iff
#print axioms LatticeOrbitMinkowski.parabolic_shear_phase_transition_m1_m2

-- Section 4 (M4): Unified Exact Hole Count (Finset.card & Nodup), Closed Forms & Time–Shear Duality
#print axioms LatticeOrbitMinkowski.mem_shearHoleListForX
#print axioms LatticeOrbitMinkowski.nodup_map_inj
#print axioms LatticeOrbitMinkowski.nodup_flatMap_disjoint
#print axioms LatticeOrbitMinkowski.length_shearHoleListForX
#print axioms LatticeOrbitMinkowski.parabolic_shear_unified_exact_hole_count
#print axioms LatticeOrbitMinkowski.twelve_mul_shearHoleSum_Icc
#print axioms LatticeOrbitMinkowski.parabolic_shear_closed_forms_and_duality

-- Section 5 (M5): General Finite-Order Unimodular Corner-Monoid Permanent-Hole Obstruction
#print axioms LatticeOrbitMinkowski.inGenMonoid_sum
#print axioms LatticeOrbitMinkowski.elliptic_corner_monoid_permanent_hole

-- Section 6 (M6): Explicit Refutation of "-I ∈ ⟨A⟩ ⇒ Eventual Healing" (rot90 & rot60)
#print axioms LatticeOrbitMinkowski.rot90_props
#print axioms LatticeOrbitMinkowski.rot60_props
#print axioms LatticeOrbitMinkowski.rot90_pow_eval
#print axioms LatticeOrbitMinkowski.rot60_pow_eval
#print axioms LatticeOrbitMinkowski.rot90_and_rot60_permanent_holes_refute_negI_healing

-- Section 7 (M7): Positive Elliptic Healing Contrast & Failure Boundaries
#print axioms LatticeOrbitMinkowski.s1Rot90_pow_eval
#print axioms LatticeOrbitMinkowski.s1_rot90_healing_and_boundary_contrasts
