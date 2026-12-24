import MathlibProject.V4.LeftOrderCondorcet

-- Source-theorem axiom audit for R13 (20-1): ALL 53 source theorems and supporting lemmas
-- in MathlibProject.V4.LeftOrderCondorcet.
-- Every output must lie strictly within {propext, Classical.choice, Quot.sound}.

-- Section 1: LeftOrder, LinearOrder Bridge, and Odd-Voter Majority (M1)
#print axioms LeftOrderCondorcet.LeftOrder.ext
#print axioms LeftOrderCondorcet.LeftOrder.not_one
#print axioms LeftOrderCondorcet.LeftOrder.ne_one_of_pos
#print axioms LeftOrderCondorcet.LeftOrder.inv_pos_of_not_pos
#print axioms LeftOrderCondorcet.LeftOrder.npow_pos
#print axioms LeftOrderCondorcet.LeftOrder.toLinearOrder_mul_lt_mul_left
#print axioms LeftOrderCondorcet.LeftOrder.ofLinearOrder_toLinearOrder
#print axioms LeftOrderCondorcet.LeftOrder.toLinearOrder_ofLinearOrder_lt
#print axioms LeftOrderCondorcet.left_order_linear_order_bridge
#print axioms LeftOrderCondorcet.odd_voter_majority_antisym_trichotomy

-- Section 2: Magnitude-Reversal Obstruction & Conradian Rigidity (M2, M3)
#print axioms LeftOrderCondorcet.condorcet_obstruction_iff_magnitude_reversal
#print axioms LeftOrderCondorcet.condorcet_implies_all_left_orders_conradian

-- Section 3: Convex-Subgroup Flip & Global Convex Chain (M4)
#print axioms LeftOrderCondorcet.convex_pos_out_dominates
#print axioms LeftOrderCondorcet.convex_subgroup_flip_preserves_left_order
#print axioms LeftOrderCondorcet.condorcet_implies_global_convex_chain

-- Section 4: Finite Tararin Klein-Bottle Towers & Uncountable KInf Boundary (M5, M6)
#print axioms LeftOrderCondorcet.int_mod2_add
#print axioms LeftOrderCondorcet.int_mod2_sign_mul
#print axioms LeftOrderCondorcet.upperParityAux_zero
#print axioms LeftOrderCondorcet.upperParityAux_congr
#print axioms LeftOrderCondorcet.upperParityAux_xor
#print axioms LeftOrderCondorcet.upperParityAux_zero_above
#print axioms LeftOrderCondorcet.upperParityAux_ktMul
#print axioms LeftOrderCondorcet.upperSign_mul
#print axioms LeftOrderCondorcet.upperSign_sq
#print axioms LeftOrderCondorcet.topCoordAux_none_iff
#print axioms LeftOrderCondorcet.topCoordAux_some_spec
#print axioms LeftOrderCondorcet.topCoordAux_eq_some_of
#print axioms LeftOrderCondorcet.klein_tower_complete_classification_and_condorcet
#print axioms LeftOrderCondorcet.parityRange_ge
#print axioms LeftOrderCondorcet.parityRange_congr
#print axioms LeftOrderCondorcet.parityRange_xor
#print axioms LeftOrderCondorcet.ktiSign_eq_of_equiv
#print axioms LeftOrderCondorcet.ktiSign_mul
#print axioms LeftOrderCondorcet.ktiSign_sq
#print axioms LeftOrderCondorcet.kinf_ext
#print axioms LeftOrderCondorcet.parityRange_embed
#print axioms LeftOrderCondorcet.kinf_exists_bound
#print axioms LeftOrderCondorcet.kinfOrder_gen_iff
#print axioms LeftOrderCondorcet.infinite_klein_tower_uncountable_condorcet_boundary

-- Section 5: Z^2 Obstruction & Exact Baumslag-Solitar BS(1, 2) over Q (M7, M8)
#print axioms LeftOrderCondorcet.z2_condorcet_failure_and_incomparable_convex_subgroups
#print axioms LeftOrderCondorcet.isDyadic_zero
#print axioms LeftOrderCondorcet.isDyadic_one
#print axioms LeftOrderCondorcet.isDyadic_add
#print axioms LeftOrderCondorcet.isDyadic_neg
#print axioms LeftOrderCondorcet.isDyadic_mul_zpow
#print axioms LeftOrderCondorcet.evalBS_mul
#print axioms LeftOrderCondorcet.evalBS_one
#print axioms LeftOrderCondorcet.evalBS_mono
#print axioms LeftOrderCondorcet.bs12_rational_nonconradian_and_condorcet_failure

-- Section 6: Quotient Descent & Arrow Non-Dictatorship Contrast (M9)
#print axioms LeftOrderCondorcet.condorcet_quotient_descent_and_arrow_contrast

-- Section 7: Cardinality, Non-Finite Generation, and Odd-Voter Closure on KInf
#print axioms LeftOrderCondorcet.klein_tower_left_order_card
#print axioms LeftOrderCondorcet.kinf_not_finitely_generated
#print axioms LeftOrderCondorcet.kinf_odd_voter_condorcet
