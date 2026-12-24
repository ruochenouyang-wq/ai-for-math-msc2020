import MathlibProject.V4.MatroidPortHomology

open MatroidPortHomology

-- Main Theorems 1-10
#print axioms f2_chain_complex_boundary_sq_zero_and_homology_engine
#print axioms cone_acyclic
#print axioms cone_acyclicity_and_hollow_simplex_homology
#print axioms mayer_vietoris_cone_splitting_exact_sequence
#print axioms access_structure_minor_functoriality_and_alexander_duality
#print axioms matroid_port_homology_concentration_and_crapo_beta_theorem
#print axioms seymour_four_forbidden_minor_refutations
#print axioms exhaustive_n4_iff_and_conditional_seymour_equivalence
#print axioms nonpure_matroid_ports_and_fano_alexander_duality
#print axioms vamos_v8_non_ideal_boundary
#print axioms sharp_axiom_independence_hereditary_c5_and_rp2_torsion_splitting

-- Core Supporting Combinatorial / Homological Theorems
#print axioms crapoBetaZ_zero_of_sep
#print axioms crapoBetaZ_del_con
#print axioms tutte_del_or_con_connected
#print axioms crapoBetaZ_nonneg_and_pos
#print axioms matroid_port_redBetti_exact
#print axioms crapoBetaZ_dualM
#print axioms crapoBetaZ_uniformMatroid
#print axioms crapoBetaZ_sparsePaving
#print axioms modularRankSpace_ingleton

-- Section 11: Native Mathlib4 Bridges (`Finset`, `ZMod 2`, `Matroid`)
#print axioms maskToFinset_card
#print axioms dimF2_eq_finrank_submodule
#print axioms bdryLinearMap_comp_self
#print axioms redBetti_eq_finrank_sub
#print axioms FinMatroid.toMatroid_ground
#print axioms FinMatroid.toMatroid_indep_iff
#print axioms FinMatroid.toMatroid_eRk
#print axioms FinMatroid.toMatroid_eRank
#print axioms matroidToFinMatroid_toMatroid
#print axioms toMatroid_matroidToFinMatroid
#print axioms FinMatroid.toMatroid_dualM
#print axioms FinMatroid.toMatroid_delM
#print axioms conM_eq_dualM_delM_dualM
#print axioms FinMatroid.toMatroid_conM
#print axioms mathlib_matroid_port_homology_theorem

-- Section 12: Strict 3-Way Axiom Independence, Vector-Space Bridge, & Exposed Witnesses
#print axioms vamos_v8_no_finDim_vectorSpace_rep
#print axioms vamos_v8_ingleton_16_gt_15
#print axioms k4_nonpure_explicit_facets
#print axioms redBetti_eq_zero_of_maxCard
#print axioms redBetti_all_zero_of_rref
#print axioms not_H3_asPhi
#print axioms psi3_satisfies_H3
#print axioms strip6_satisfies_H1_notH2_H3
#print axioms strict_three_way_axiom_independence
