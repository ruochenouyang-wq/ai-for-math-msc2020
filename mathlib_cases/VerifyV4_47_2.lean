import MathlibEven.V4.CSLHyperreflexivity

/-!
# Comprehensive Axiom Audit for v4.0 Case `47-2` (`R26`): `CSLHyperreflexivity.lean`

Audits `#print axioms` on 100% of all 49 public `theorem` and `lemma` declarations in
`MathlibEven.V4.CSLHyperreflexivity` (covering all main theorems `M1`–`M10` and all public
supporting lemmas; the 9 `private` helper lemmas are transitively verified via the audited
theorems that invoke them), certifying that every declaration depends strictly on standard
Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, and ZERO custom axioms.
-/

open CSLHyperreflexivity

-- Section 1: Finite CSL operator algebra invariance, projections & minimal distance (M1)
#print axioms finsetMax0_nonneg
#print axioms le_finsetMax0
#print axioms finsetMax0_le
#print axioms mem_forbidPairs_iff
#print axioms mem_allIdeals_iff
#print axioms mem_properIdeals_iff
#print axioms compress_entry
#print axioms mem_cslAlg_iff_invariant_ideals
#print axioms mem_cslSubalgebra_iff_invariant_ideals
#print axioms cslProj_mem
#print axioms sub_cslProj_apply
#print axioms hsNormSq_compress
#print axioms entryL1Norm_compress
#print axioms distToCSL_hsSq_eq
#print axioms distToCSL_l1_eq
#print axioms distToCSL_min_all_norms

-- Section 2: Exact ℓ^∞ → ℓ^∞ and ℓ^1 → ℓ^1 Arveson distance formula (M1)
#print axioms csl_linf_l1_arveson_exact

-- Section 3: Weak duality, biclique-to-ideal collapse, Farkas & strong LP minimax duality (M2)
#print axioms exists_properIdeal_separating
#print axioms hs_l1_hyperreflexivity_weak_duality
#print axioms dim2Star_eq_fractionalBicliqueCover
#print axioms farkas_primal_or_dual
#print axioms dim2Star_set_nonempty_bddBelow
#print axioms dualPackingSup_set_nonempty_bddAbove
#print axioms dim2Star_le_of_realizer
#print axioms le_dualPackingSup_of_dual
#print axioms dualPackingSup_le_dim2Star
#print axioms le_dim2Star_of_dual
#print axioms dim2Star_eq_of_primal_dual
#print axioms csl_hs_l1_strong_minimax_duality
#print axioms dim2Star_congr

-- Section 4: Chains / Nest algebras & Antichains / Diagonal algebras (M3, M4)
#print axioms csl_chain_hs_exact
#print axioms csl_antichain_hs_exact

-- Section 5: Boolean cubes, Dushnik–Miller standard examples & S_2 jump (M5)
#print axioms csl_boolean_cube_hs_exact
#print axioms csl_standard_example_hs_exact
#print axioms csl_standard_example_two_jump

-- Section 6: Exact ordinal-sum law & block upper-triangular algebras (M6)
#print axioms csl_ordinal_sum_exact
#print axioms block_upper_triangular_hs_exact

-- Section 7: Kronecker tensor products, subadditivity & dual-endpoint additivity (M7)
#print axioms kroneckerProd_mem_cslAlg
#print axioms csl_tensor_product_subadditivity_and_endpoint_equality

-- Section 8: Adjoint transposition, self-duality & C_2 rigidity (M8)
#print axioms transpose_mem_cslAlg_orderDual
#print axioms csl_adjoint_duality
#print axioms two_le_dim2Star_of_three_le_card
#print axioms csl_hs_c2_rigidity

-- Section 9: Sharp tensor failure boundaries & Sperner integrality gap (M9)
#print axioms csl_tensor_strict_antichain_boundaries
#print axioms csl_tensor_strict_vee_a3
#print axioms sperner_int2Dim_antichain
#print axioms csl_sperner_integrality_gap_exact_and_unbounded

-- Section 10: Order-embedding monotonicity & two-sided same-side bottom separation (M10)
#print axioms dim2Star_le_of_orderEmbedding
#print axioms csl_tensor_same_side_bottom_dichotomy
