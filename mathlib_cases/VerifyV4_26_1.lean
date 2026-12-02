import MathlibProject.V4.BracketMeanAggregation

open BracketMeanAggregation

-- M1: Rooted full binary trees, Kraft identity, quasi-arithmetic linearization & caterpillar optimality
#print axioms BinTree.kraft_sum_eq_one
#print axioms BinTree.dyadicSum_of_isBalanced
#print axioms quasiArith_tree_eval
#print axioms quasiArith_balanced_invariant
#print axioms dyadicSum_le_catMaxLin
#print axioms catMinLin_le_dyadicSum
#print axioms quasiArith_caterpillar_extremal

-- M2: Universal degree-1 homogeneity geometric-proportion identity
#print axioms homogeneous_geom_proportion_adj_eq_int

-- M3: Fourth-order bisymmetry curvature expansion (o(ε⁴) and O(ε⁶))
#print axioms bracketCorePoly_exact_diffs
#print axioms even_contDiff_four_isLittleO
#print axioms bisymmetry_curvature_fourth_order_expansion
#print axioms bisymmetry_curvature_sixth_order_expansion

-- M4: Exact O(t⁶) log-profile expansions and closed-form bisymmetry curvatures
#print axioms powerMean_logProfile_isBigO6
#print axioms heronianMean_logProfile_isBigO6
#print axioms arithHarmonicMean_logProfile_isBigO6
#print axioms logMean_logProfile_isBigO6
#print axioms identricMean_logProfile_isBigO6
#print axioms bisymmetry_curvature_closed_forms

-- M5: Heronian (ω² - 4) polynomial factorizations, global trichotomy & rigidity
#print axioms heronian_poly_id_adj_int
#print axioms heronian_poly_id_int_pol
#print axioms heronian_global_trichotomy_and_rigidity

-- M6: Arithmetic-harmonic exact Bernstein identity & global polarized dominance
#print axioms arithHarmonic_pair_diff_bernstein
#print axioms arithHarmonic_adj_le_int_of_ordered
#print axioms arithHarmonic_global_polarized_dominance

-- M7: Caterpillar breakdown for M_θ and exact limit 2 as θ → 0⁺
#print axioms arithHarmonic_caterpillar_breakdown_and_limit_two

-- M8: Genuinely concave homogeneous family with bPol / C_max → +∞ & draft non-concavity witness
#print axioms concaveMean_properties
#print axioms concave_mean_unbounded_ratio
#print axioms draft_piecewise_not_concave

-- M9: 8-leaf breakdown of greedy assortative seeding for H₁
#print axioms eight_leaf_heronian_greedy_breakdown
