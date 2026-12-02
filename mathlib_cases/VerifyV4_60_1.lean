import MathlibEven.V4.EventualStochMonotonePA

/-!
# Axiom Verification Harness — Case `60-1` (`R06`, v4.0 Redo)

Audits `#print axioms` for EVERY main theorem (11) and EVERY supporting lemma (20)
in `MathlibEven.V4.EventualStochMonotonePA` (31/31 theorem/lemma declarations).
All must lie strictly within `{propext, Classical.choice, Quot.sound}` (or be empty).
-/

-- Section 1 (M1): Supporting lemmas and main theorems
#print axioms EventualStochMonotonePA.ind_pos
#print axioms EventualStochMonotonePA.ind_neg
#print axioms EventualStochMonotonePA.ind_monotone_of_upset
#print axioms EventualStochMonotonePA.expect_add
#print axioms EventualStochMonotonePA.expect_mul_left
#print axioms EventualStochMonotonePA.expect_const
#print axioms EventualStochMonotonePA.cov_comm
#print axioms EventualStochMonotonePA.cov_const_left
#print axioms EventualStochMonotonePA.cov_add_left
#print axioms EventualStochMonotonePA.cov_scale_left
#print axioms EventualStochMonotonePA.cov_shift_left
#print axioms EventualStochMonotonePA.cov_eq_expect_of_mean_zero
#print axioms EventualStochMonotonePA.cov_sum_left
#print axioms EventualStochMonotonePA.mulVec_const_of_stoch
#print axioms EventualStochMonotonePA.mulVec_sum
#print axioms EventualStochMonotonePA.monotone_upset_decomp_and_pa_iff_upset_pa
#print axioms EventualStochMonotonePA.isStochastic_mul
#print axioms EventualStochMonotonePA.isStochastic_pow
#print axioms EventualStochMonotonePA.monotone_powers_semigroup

-- Section 2 (M2): Unique top/bottom & top-peeling strict covariance
#print axioms EventualStochMonotonePA.pa_unique_top_and_bottom
#print axioms EventualStochMonotonePA.pa_strictly_increasing_strict_cov

-- Section 3 (M3): Archimedean dominance, rank-2 engine, main biconditional & real spectral bridge
#print axioms EventualStochMonotonePA.arch_geom_dominance
#print axioms EventualStochMonotonePA.rank2Mat_properties
#print axioms EventualStochMonotonePA.rank2_never_monotone
#print axioms EventualStochMonotonePA.eventual_monotonicity_iff_pa
#print axioms EventualStochMonotonePA.reversible_real_spectral_hasSubdominantMode

-- Section 4 (M4): C_3 numerical semigroup ⟨2, 5⟩
#print axioms EventualStochMonotonePA.c3_numerical_semigroup_2_5

-- Section 5 (M5): Never-monotone reversible chains on M_3 and N_5
#print axioms EventualStochMonotonePA.m3_diamond_never_monotone
#print axioms EventualStochMonotonePA.n5_pentagon_never_monotone

-- Section 6 (M6): Non-distributive M_3 ⊕ 1 uniform-PA recovery
#print axioms EventualStochMonotonePA.m3_plus_top_restores_uniform_pa

-- Section 7 (M7): Distributive non-FKG B_2 & antichain boundaries
#print axioms EventualStochMonotonePA.b2_non_fkg_and_antichain_boundaries
