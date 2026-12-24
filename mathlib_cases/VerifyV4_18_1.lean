import MathlibEven.V4.MinimaxEulerAdjunction

/-!
# Axiom Verification Audit — R18: Case `18-1` (`18A40 → 91A05`)

Audits `#print axioms` on **ALL 48** `theorem` and `lemma` declarations
(10 Main Theorems `M1`–`M9b` + 38 supporting lemmas) in
`MathlibEven.V4.MinimaxEulerAdjunction`.

Expected: every single declaration depends strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with ZERO `sorryAx`,
ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/

open MinimaxEulerAdjunction

-- Section 1 (M1): Fourier–Motzkin, Farkas, Goldman–Tucker Strong LP Duality & Von Neumann Minimax
#print axioms ConicGen.congr
#print axioms list_min_exists
#print axioms list_max_exists
#print axioms fourier_motzkin_alt
#print axioms conicGen_to_weights
#print axioms farkas_lemma
#print axioms farkas_lemma_nonneg
#print axioms weak_duality
#print axioms hasMinimaxChi_unique
#print axioms hasMinimaxChi_pos_and_le
#print axioms hasMinimaxChi_le_card_of_one_le_diag
#print axioms strong_lp_duality_posDiag
#print axioms hasMinimaxChi_iff_vonNeumann
#print axioms farkas_strong_lp_duality_and_von_neumann_minimax

-- Section 2 (M2): Genuine FinCat, Mathlib CategoryTheory Bridge, Universal Existence & Bounds
#print axioms FinCat.zetaMat_op
#print axioms FinCat.homCard_diag_pos
#print axioms FinCat.zetaMat_nonneg
#print axioms FinCat.zetaMat_one_le_diag
#print axioms FinAdjunction.toAdjunction_homEquiv_eq
#print axioms hasMinimaxSig_unique
#print axioms fincat_minimax_universal_existence_and_bounds

-- Section 3 (M3): Directed Adjunction Intertwining & Southeast Obstruction
#print axioms adjunction_zeta_intertwining
#print axioms adjunction_pullback_subWeighting
#print axioms adjunction_pushforward_superCoweighting
#print axioms adjunction_chi_ge
#print axioms directed_adjunction_intertwining_and_southeast_obstruction

-- Section 4 (M4): Universal Semiring Homomorphism (Coproduct & Product)
#print axioms hasMinimaxChi_coprod
#print axioms hasMinimaxChi_prod
#print axioms coprod_op_zetaMat
#print axioms prod_op_zetaMat
#print axioms minimax_semiring_coproduct_and_product

-- Section 5 (M5): Finite Poset Collapse to (|min P|, |max P|) & Galois Connection Law
#print axioms posetLE_refl
#print axioms posetLE_trans
#print axioms posetLE_antisymm
#print axioms poset_exists_le_min
#print axioms poset_exists_ge_max
#print axioms finite_poset_minimax_collapse_and_galois_law

-- Section 6 (M6): Finite Groupoids (Baez–Dolan Cardinality) & Leinster Weighting Bridge
#print axioms FinGroupoid.homCard_symm
#print axioms FinGroupoid.homCard_eq_of_hom
#print axioms FinGroupoid.rowSum_eq_compCard_mul_aut
#print axioms leinster_weighting_coweighting_sum_eq
#print axioms finite_groupoid_baez_dolan_and_leinster_coincidence

-- Section 7 (M7): Complementary Slackness, Self-Dual Collapse & Unbounded Asymmetry Family
#print axioms complementary_slackness_self_dual_and_unbounded_asymmetry_family

-- Section 8 (M8): Generic Zero-Square Category Factory, Mixed-Strategy & Semiring Witnesses
#print axioms mixed_strategy_categories_and_semiring_witnesses

-- Section 9a (M9a): Singular Zeta Survival Beyond Leinster
#print axioms singular_zeta_survival_beyond_leinster

-- Section 9b (M9b): Concrete Failure Boundaries
#print axioms opfibProj_isGrothendieckOpfib
#print axioms opfibProj_fibers_discrete2
#print axioms minimax_euler_sharp_failure_boundaries
