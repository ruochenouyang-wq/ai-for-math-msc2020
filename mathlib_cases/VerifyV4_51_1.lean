import MathlibProject.V4.GQConceptLattice

-- Mathlib4 Bridges (Section 1B)
#print axioms GQConceptLattice.card_eq_finset_card
#print axioms GQConceptLattice.SymCtx.conceptOrderIso
#print axioms GQConceptLattice.SymCtx.covers_iff_covBy
#print axioms GQConceptLattice.SymCtx.hasConceptCount_iff_fintype_card
#print axioms GQConceptLattice.SymCtx.isModular_iff_isModularLattice
#print axioms GQConceptLattice.SymCtx.isUpperSemimodular_iff_isUpperModularLattice
#print axioms GQConceptLattice.SymCtx.isLowerSemimodular_iff_isLowerModularLattice
#print axioms GQConceptLattice.SymCtx.isSRG_iff_isSRGWith

-- Core Lattice Theory Supporting Lemmas
#print axioms GQConceptLattice.SymCtx.isUpperSemimodular_iff_isLowerSemimodular
#print axioms GQConceptLattice.SymCtx.isModular_imp_isUpperSemimodular
#print axioms GQConceptLattice.SymCtx.exists_maximalChain_ge_of_strictChain
#print axioms GQConceptLattice.SymCtx.isModular_of_rank_modular

-- M1: Basic GQ Counting, Duality, SRG, Mathlib Concept OrderIso & Flag Chains
#print axioms GQConceptLattice.FinGQ.point_count
#print axioms GQConceptLattice.FinGQ.line_count
#print axioms GQConceptLattice.FinGQ.is_srg
#print axioms GQConceptLattice.FinGQ.line_self_dual
#print axioms GQConceptLattice.FinGQ.flagChain_maximal
#print axioms GQConceptLattice.FinGQ.gq_basic_counting_srg_and_line_chains
#print axioms GQConceptLattice.FinGQ.gq_mathlib_srg_and_concept_iso

-- M2: Trace Size, Span Bounds & Non-Regularity Length-5 Chain
#print axioms GQConceptLattice.FinGQ.trace_card
#print axioms GQConceptLattice.FinGQ.span_bounds
#print axioms GQConceptLattice.FinGQ.nonregular_strictChain5
#print axioms GQConceptLattice.FinGQ.gq_trace_span_and_nonregular_chain

-- M3: Tier-1 Equivalence (AllRegular ↔ HasHeight 4 ↔ IsGraded)
#print axioms GQConceptLattice.FinGQ.gq_regular_iff_height_four_iff_graded

-- M4: Universal Concept-Count Lower Bound & Mathlib Fintype.card Bridge
#print axioms GQConceptLattice.FinGQ.gq_concept_count_lower_bound_and_equality
#print axioms GQConceptLattice.FinGQ.gq_mathlib_concept_card_lower_bound_and_equality

-- M5: Exterior Span-Covering Defect Identity & Payne-Thas Bound
#print axioms GQConceptLattice.FinGQ.gq_exterior_defect_identity_and_payne_thas_bound

-- M6: Tier-2 Five-Way Modularity Equivalence & Mathlib IsModularLattice Bridge
#print axioms GQConceptLattice.FinGQ.gq_modular_iff_semimodular_iff_regular_zero_defect
#print axioms GQConceptLattice.FinGQ.gq_mathlib_modular_lattice_iff

-- M7: Antiregular GQ(s, s) Exact Height 5 & Closed Concept Count
#print axioms GQConceptLattice.FinGQ.gq_antiregular_height_five_and_exact_count

-- M8: Classical Models & Brute-Force-Free Cospectral W(3) vs Q(4, 3) Separation
#print axioms GQConceptLattice.gridGQ_allRegular
#print axioms GQConceptLattice.dualGridGQ_allRegular
#print axioms GQConceptLattice.gqW2_allRegular
#print axioms GQConceptLattice.gqW3_allRegular
#print axioms GQConceptLattice.gqQ43_antiregular
#print axioms GQConceptLattice.gq_classical_models_and_cospectral_w3_q43_separation

-- M9a: Bose-Shrikhande Variance, Extremal GQ(s, s^2) Height >= 6, Q(5, 2) vs H(3, 4) Duality Fracture
#print axioms GQConceptLattice.FinGQ.bose_shrikhande_triad_centers
#print axioms GQConceptLattice.FinGQ.extremal_strictChain6
#print axioms GQConceptLattice.FinGQ.gq24_exact_height_six_and_count
#print axioms GQConceptLattice.gqH34_allRegular
#print axioms GQConceptLattice.gq_extremal_s_sq_height_six_and_q52_h34_duality

-- M9b: Non-GQ Strongly Regular Sharp Failure Boundaries (GQ(3, 1), Shrikhande, T(5), Petersen)
#print axioms GQConceptLattice.shrikCtx_isSRG
#print axioms GQConceptLattice.shrikCh4_maximal
#print axioms GQConceptLattice.shrikCh6_maximal
#print axioms GQConceptLattice.t5Ctx_isSRG
#print axioms GQConceptLattice.t5Ctx_graded_height6_and_count
#print axioms GQConceptLattice.petCtx_isSRG
#print axioms GQConceptLattice.petCtx_graded_height4_and_count
#print axioms GQConceptLattice.non_gq_srg_sharp_failure_boundaries
