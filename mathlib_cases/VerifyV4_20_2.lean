import MathlibEven.V4.KeiGossipConsensus

/-!
# Verification Audit for Case 20-2 (v4.0): Kei Gossip Consensus (`20N02 → 93A14`)

Audits `#print axioms` on ALL 10 main theorems (`M1`–`M9d`) and ALL key supporting
lemmas across Sections 1–7 of `MathlibEven/V4/KeiGossipConsensus.lean`.
Every audited declaration must depend strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms.
-/

open KeiGossipConsensus

-- Section 1 (M1): Kei cubing law & functoriality
#print axioms kei_displacement_cubing_law
#print axioms kei_one_step_cubing
#print axioms kei_act'_inv
#print axioms kei_act'_sq
#print axioms shelfHom_edgeStep
#print axioms shelfHom_reachable
#print axioms shelfHom_reachesConsensus
#print axioms reachable_of_applyEdges

-- Section 2 (M2): Core-group cubing law & 3-group dichotomy
#print axioms core_group_cubing_and_three_group_dichotomy
#print axioms core_k_step_disp
#print axioms core_k_step_eq_iff

-- Section 3 (M3): Exponent-3 three-node six-cycle trap
#print axioms exp3_three_node_six_cycle_trap
#print axioms exp3_sq_eq_inv
#print axioms exp3_core_symm
#print axioms exp3_core_ne_left
#print axioms exp3_core_ne_right
#print axioms exp3_k3_invariant
#print axioms exp3_k3_invariant_reachable
#print axioms exp3_p3_reachable_to_k3

-- Section 4 (M4): Star graph one-step horizon
#print axioms star_graph_one_step_horizon
#print axioms starTrapped_step
#print axioms starTrapped_reachable

-- Section 5 (M5): Abelianization mod-3 sum conservation
#print axioms abelianization_mod3_sum_conservation
#print axioms abel_exp3_pair_conserved
#print axioms abel_exp3_edgeStep_conserved
#print axioms abel_exp3_reachable_conserved

-- Section 6 (M6): Universal R_3 matching-number ν(Γ) ≥ 2 global consensus phase transition
#print axioms r3_matching_two_global_consensus
#print axioms zmod3_isExp3
#print axioms connected_matching_two_has_P4
#print axioms p4Solve_sound
#print axioms p4Drive_sound
#print axioms embedP4_apply
#print axioms pullEdges_valid
#print axioms pullEdges_ne_color
#print axioms reach_p4_nonmono
#print axioms sweepEdges_sets_end
#print axioms freeze_outside_p4
#print axioms r3_global_consensus_of_matching_two
#print axioms supergraph_of_path4_global

-- Section 7.1 (M7): Non-abelian Heisenberg F_3 witness
#print axioms heisenberg_f3_nonabelian_witness
#print axioms heis3_card
#print axioms heis3_isExp3
#print axioms heisAbHom_surjective

-- Section 7.2 (M8): Dihedral kei spectrum R_3, R_9, R_5, R_6 & R_9 → R_3 pullback
#print axioms dihedral_kei_r3_r5_r9_r6_spectrum
#print axioms coreZModToDihedral_bijective

-- Section 7.3 (M9a–c): Faithfulness & involutivity failure boundaries
#print axioms faithfulness_and_involutivity_failure_boundaries
#print axioms no_diag_collapse_all_k

-- Section 7.4 (M9d): Non-kei Alexander mod-5 degeneration
#print axioms non_kei_alexander_mod5_degeneration
#print axioms alex5P4_step_inv
#print axioms alex5P4_solve_sound
#print axioms alex5P4_trapped_not_mono
#print axioms alex5P4_apply_sound
#print axioms alex5P4_trapped_step
#print axioms alex5P4_trapped_reachable
#print axioms alex5P3_basin_iff
#print axioms alex5P4_basin_iff
