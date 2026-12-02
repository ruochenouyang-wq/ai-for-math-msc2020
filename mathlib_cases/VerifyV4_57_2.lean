import MathlibProject.V4.FoxColoringObservability

/-!
# Standalone v4.0 Axiom & Signature Audit for `P4-01 (57-2): FoxColoringObservability`
Verifies every main theorem (`M1–M9`) and key supporting bridge relies strictly on
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`
and zero `Lean.ofReduceBool`.
-/

open FoxColoringObservability

-- M1: Native `ZMod p` submodule, `Module.finrank`, and Mathlib `Quandle.Dihedral` bridge
#print axioms FoxColoringObservability.foxColoring_iff_dihedralQuandleColoring
#print axioms FoxColoringObservability.dihedralQuandle_isInvolutory
#print axioms FoxColoringObservability.dihedralQuandle_act_symm
#print axioms FoxColoringObservability.one_le_foxNullity

-- M2: Reidemeister I, II, III `LinearEquiv`s and `foxNullity` invariance
#print axioms FoxColoringObservability.reidemeister1_linearEquiv
#print axioms FoxColoringObservability.reidemeister2_linearEquiv
#print axioms FoxColoringObservability.reidemeister3_linearEquiv
#print axioms FoxColoringObservability.reidemeister_invariance_foxNullity

-- M3: Directed Wirtinger vs symmetric 2-of-3 closure, soundness, injectivity & sandwich
#print axioms FoxColoringObservability.symClosure_mono
#print axioms FoxColoringObservability.wirtClosure_subset_symClosure
#print axioms FoxColoringObservability.wirtClosure_pair_ne_univ_of_mask
#print axioms FoxColoringObservability.wirtNum_ge_three_of_mask
#print axioms FoxColoringObservability.sym_step_sound_odd
#print axioms FoxColoringObservability.sym_forcing_restriction_injective
#print axioms FoxColoringObservability.odd_prime_three_tier_observability_sandwich
#print axioms FoxColoringObservability.one_le_symObsNum
#print axioms FoxColoringObservability.one_le_wirtNum

-- M4: General reduced-diagram lower bound
#print axioms FoxColoringObservability.reduced_diagram_sym_ge_two

-- M5 & M6: Borromean link strict three-tier separation (`1 < 2 < 3`) and char-2 inversion (`3 > 2`)
#print axioms FoxColoringObservability.borromean_strict_three_tier_separation
#print axioms FoxColoringObservability.borromean_char2_inversion

-- M7: Prime 3-bridge knot `8_5` (and bonus `8_20`) strict break below bridge number (`2 < 3`)
#print axioms FoxColoringObservability.knot85_sym_seed_01
#print axioms FoxColoringObservability.knot85_wirt_seed_012
#print axioms FoxColoringObservability.knot_8_5_strict_below_bridge

-- M8: General arc-identified connected-sum subadditivity, exact additivity & `foxNullity` additivity
#print axioms FoxColoringObservability.connectSum_foxNullity
#print axioms FoxColoringObservability.connectSum_sym_closed_union
#print axioms FoxColoringObservability.connectSum_wirt_closed_union
#print axioms FoxColoringObservability.connected_sum_observability_bounds

-- M9: Infinite linear-gap family `8_5^{\# m}` (`wirtNum - symObsNum = m → ∞`)
#print axioms FoxColoringObservability.iterated_8_5_exact_linear_gap
