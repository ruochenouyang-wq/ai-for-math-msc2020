import MathlibProject.V4.ExchangeableCorrelatedEq

/-!
  VerifyV4_60_2.lean
  v4.0 Axiom Audit Script for Case `60-2` (`R05`, `MathlibProject.V4.ExchangeableCorrelatedEq`).
  Audits ALL 11 main theorems (`M1`–`M6`), ALL 3 concrete Mathlib `ℝ`/`ℚ` specializations (`M7`),
  and ALL supporting key lemmas. Every declaration must depend strictly on
  `[propext, Classical.choice, Quot.sound]` (or a subset thereof).
-/

-- Section 1: Weak compositions & Multivariate Chu–Vandermonde (M1a)
#print axioms ExchangeableCorrelatedEq.mem_allCompsList
#print axioms ExchangeableCorrelatedEq.mem_allComps
#print axioms ExchangeableCorrelatedEq.multiChoose_eq_of_same_sum
#print axioms ExchangeableCorrelatedEq.sum_allComps_succ
#print axioms ExchangeableCorrelatedEq.multivariate_vandermonde

-- Section 2: Hypergeometric semigroup & Multinomial invariance (M1b)
#print axioms ExchangeableCorrelatedEq.hyperGeom_stochastic_and_identity
#print axioms ExchangeableCorrelatedEq.choose_mul_choose_eq
#print axioms ExchangeableCorrelatedEq.multiChoose_mul_multiChoose
#print axioms ExchangeableCorrelatedEq.hyperGeom_tower_law
#print axioms ExchangeableCorrelatedEq.multinomial_sum_eq_pow
#print axioms ExchangeableCorrelatedEq.multinomialDist_isProbDist
#print axioms ExchangeableCorrelatedEq.hyperGeom_preserves_multinomial

-- Section 3: Hypergeometric IC lifting identity & Full filtration (M2)
#print axioms ExchangeableCorrelatedEq.sum_incAt
#print axioms ExchangeableCorrelatedEq.sum_decAt
#print axioms ExchangeableCorrelatedEq.mul_choose_eq_of_pos
#print axioms ExchangeableCorrelatedEq.mul_multiChoose_eq
#print axioms ExchangeableCorrelatedEq.hyperGeom_ic_lifting_identity
#print axioms ExchangeableCorrelatedEq.icFunc_congr
#print axioms ExchangeableCorrelatedEq.sce_m_exact_lifting_and_filtration

-- Section 4: Binary single-crossing de Finetti collapse & Immediate collapse dichotomy (M3)
#print axioms ExchangeableCorrelatedEq.sum_allComps_two
#print axioms ExchangeableCorrelatedEq.multinomialDist_bin
#print axioms ExchangeableCorrelatedEq.icFunc_bin_01
#print axioms ExchangeableCorrelatedEq.icFunc_bin_10
#print axioms ExchangeableCorrelatedEq.icFunc_sum_mixture
#print axioms ExchangeableCorrelatedEq.binary_single_crossing_deFinetti_collapse
#print axioms ExchangeableCorrelatedEq.strict_dominance_and_coordination_immediate_collapse

-- Section 5: 2-player urn formulas & General Period-q Arithmetic Plateau Theorem (M4)
#print axioms ExchangeableCorrelatedEq.sum_range_pointUrn
#print axioms ExchangeableCorrelatedEq.pointUrn_isProbDist
#print axioms ExchangeableCorrelatedEq.sum_range_twoPointUrn
#print axioms ExchangeableCorrelatedEq.twoPointUrn_isProbDist
#print axioms ExchangeableCorrelatedEq.choose_two_cast
#print axioms ExchangeableCorrelatedEq.hyperGeomProb_two_eval
#print axioms ExchangeableCorrelatedEq.bin2_hyperGeom_urn_formulas
#print axioms ExchangeableCorrelatedEq.nat_step_quad_nonneg
#print axioms ExchangeableCorrelatedEq.totalWelfare_congr
#print axioms ExchangeableCorrelatedEq.general_period_q_arithmetic_plateau

-- Section 6: Complete closed-form Chicken hierarchy for all m ≥ 2 (M5)
#print axioms ExchangeableCorrelatedEq.chicken_complete_exact_hierarchy

-- Section 7: 3-player double-root non-collapse witness (M6)
#print axioms ExchangeableCorrelatedEq.three_player_double_root_noncollapse

-- Section 8: Concrete Mathlib ℝ & ℚ specializations (M7)
#print axioms ExchangeableCorrelatedEq.general_period_q_arithmetic_plateau_real
#print axioms ExchangeableCorrelatedEq.chicken_complete_exact_hierarchy_real
#print axioms ExchangeableCorrelatedEq.three_player_double_root_noncollapse_rat
