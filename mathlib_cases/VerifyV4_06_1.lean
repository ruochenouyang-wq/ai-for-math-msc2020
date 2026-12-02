import MathlibProject.V4.SupermodularOrderDim

-- M1: Topkis Monotonicity & Quadratic-Payoff Equivalence (main theorems + key lemmas)
#print axioms SupermodularOrderDim.IsMonotoneBR.coordFree
#print axioms SupermodularOrderDim.nash_iff_fixed_point
#print axioms SupermodularOrderDim.monotoneBR_of_inc_diff
#print axioms SupermodularOrderDim.quadratic_supermodular_game

-- M2: Necessity & n ≤ 3 Rigidity
#print axioms SupermodularOrderDim.nash_two_redundant
#print axioms SupermodularOrderDim.three_players_implies_chain

-- M3: Sufficiency, Finite Szpilrajn, k-Fold Realizers & Exact Bridge (+ Native Mathlib Bridge)
#print axioms SupermodularOrderDim.TwoRedundantEmbedding.order_iso
#print axioms SupermodularOrderDim.TwoRedundantEmbedding.order_iso_except
#print axioms SupermodularOrderDim.realize_from_two_redundant
#print axioms SupermodularOrderDim.one_fold_iff_realizer
#print axioms SupermodularOrderDim.kFoldRealizer_iff_incomp_of_ge
#print axioms SupermodularOrderDim.exists_linear_ext
#print axioms SupermodularOrderDim.supermodular_realizable_iff_two_fold_realizer
#print axioms SupermodularOrderDim.mathlib_supermodular_realizable_iff_two_fold_realizer

-- M4: Boolean Cube Exact Player Count n_min(2^d) = 2d & 2^3 Impossibility
#print axioms SupermodularOrderDim.boolean_cube_lower_bound
#print axioms SupermodularOrderDim.cube3_impossible_le_5
#print axioms SupermodularOrderDim.decBits_encBits
#print axioms SupermodularOrderDim.encBits_decBits
#print axioms SupermodularOrderDim.boolean_cube_exact_players

-- M5: Self-Contained Exact n = 4 ↔ dim(L) ≤ 2 Characterization & Gallai Obstruction
#print axioms SupermodularOrderDim.winSet_count_eq_two
#print axioms SupermodularOrderDim.winSet_invariant_step
#print axioms SupermodularOrderDim.winSet_invariant_forcing
#print axioms SupermodularOrderDim.gallai_no_self_reversal
#print axioms SupermodularOrderDim.gallai_no_self_reversal_weak
#print axioms SupermodularOrderDim.dim_le_two_of_four_two_redundant
#print axioms SupermodularOrderDim.four_players_of_dim_le_two
#print axioms SupermodularOrderDim.four_players_iff_dim_le_two
#print axioms SupermodularOrderDim.mathlib_four_players_iff_dim_le_two

-- M6: Concrete Specimens (N_5, M_3, and 12-Element 5-Crown Lattice L(C_5))
#print axioms SupermodularOrderDim.N5_nonmodular
#print axioms SupermodularOrderDim.N5_realized_at_4
#print axioms SupermodularOrderDim.M3_nondistributive
#print axioms SupermodularOrderDim.M3_realized_at_4
#print axioms SupermodularOrderDim.C5Crown_gallai_self_reversal
#print axioms SupermodularOrderDim.C5Crown_impossible_at_4
#print axioms SupermodularOrderDim.C5Crown_dim_gt_two
#print axioms SupermodularOrderDim.C5Crown_realized_at_5
#print axioms SupermodularOrderDim.C5Crown_dim_eq_three
#print axioms SupermodularOrderDim.C5Crown_realizable_at_5_strict

-- M7: Unconditional Linear Lower Bound t(k)(P) ≥ dim(P) + k - 1 & n_min(L) ≥ dim(L) + 1
#print axioms SupermodularOrderDim.kfold_realizer_ge_dim_plus_k_minus_one
#print axioms SupermodularOrderDim.supermodular_players_ge_dim_plus_one
#print axioms SupermodularOrderDim.mathlib_supermodular_players_ge_dim_plus_one

-- M8: Full k-Fold Dedekind–MacNeille Invariance
#print axioms SupermodularOrderDim.dmClose_idem
#print axioms SupermodularOrderDim.dmClose_inter_closed
#print axioms SupermodularOrderDim.dmCutAt_closed
#print axioms SupermodularOrderDim.dm_preserves_kfold_realizer
#print axioms SupermodularOrderDim.dm_supermodular_iff_poset_two_fold

-- M9: Asymptotic Overhead Ratio Collapse liminf n_min(L) / dim(L) = 1
#print axioms SupermodularOrderDim.complete_graph_poset_dim_lower_bound
#print axioms SupermodularOrderDim.graham_sloane_distance4_code
#print axioms SupermodularOrderDim.complete_graph_poset_two_fold_upper_bound
#print axioms SupermodularOrderDim.supermodular_player_dim_ratio_tends_to_one
