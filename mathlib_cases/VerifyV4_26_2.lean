import MathlibProject.V4.BregmanCycleAsymmetry

open BregmanCycleAsymmetry

-- M1: Bregman divergence, curvature-pinching equivalence & two-sided quadratic bounds
#print axioms deriv_sub_half_sq
#print axioms deriv_half_sq_sub
#print axioms curvaturePinched_iff_strongConvex_and_smooth
#print axioms CurvaturePinched.continuous_deriv
#print axioms bregman_two_sided_quadratic_bounds

-- M2: Universal 1/√κ single-edge asymmetry law on ℝ & InnerProductSpace ℝ E lift
#print axioms bregman_normalized_sqrt_kappa
#print axioms bregman_single_edge_sqrt_kappa_bound
#print axioms bregman_innerProduct_sqrt_kappa_bound

-- M3: Explicit C¹ piecewise-quadratic sharpness witness G_κ
#print axioms hasDerivAt_piecewiseQuadKernel
#print axioms curvaturePinched_piecewiseQuadKernel
#print axioms piecewiseQuadKernel_sharpness

-- M4: Exact Bregman–Shoelace signed-area identity
#print axioms sum_fin_shift
#print axioms cyclePlus_eq_sum_deriv
#print axioms cycleMinus_eq_sum_deriv
#print axioms bregman_cycle_shoelace_identity

-- M5: 2-cycle symmetry, n = 3 quadratic rigidity, & 3-convex/3-concave sign splitting
#print axioms bregman_two_cycle_symm
#print axioms bregman_three_cycle_diff_formula
#print axioms bregman_three_cycle_quadratic_rigidity
#print axioms bregman_three_cycle_sign_splitting

-- M6: Exact Legendre orientation-reversal cycle duality & concrete instances
#print axioms bregman_legendre_edge_duality
#print axioms bregman_legendre_cycle_duality
#print axioms legendrePair_exp_kl
#print axioms legendrePair_cubic_threeHalves

-- M7: 3-cycle bound & attainment on (-√κ, 0, 1) (3-line THG 2017 Thm 4 corollary)
#print axioms cycle_shift_invariant
#print axioms three_cycle_reverse_swap
#print axioms bregman_three_cycle_sharp_bound

-- M8: Cauchy–Schwarz monotone odd-cycle hierarchy, attainment & limit √κ
#print axioms sq_sum_le_card_mul_sum_sq
#print axioms cycle_triangular_sums
#print axioms odd_cycle_quad_form_nonpos
#print axioms bregman_odd_cycle_minus_le
#print axioms cycle_reflect_swap
#print axioms cycle_pos_of_nonconst
#print axioms bregman_odd_cycle_attainment
#print axioms bregman_odd_cycle_hierarchy_and_limit

-- M9: Cubic palindromic quartic 3-cycle law, root uniqueness & KL/Exp rate + unboundedness
#print axioms cubic_denom_pos
#print axioms bregman_cubic_palindromic_quartic_law
#print axioms cubicOptT_unique_root_Ioo
#print axioms bregman_exp_and_kl_lower_bound_rate
#print axioms bregman_exp_and_kl_unbounded
