import MathlibEven.V4.MalcevSubshifts

/-!
# v4.0 Axiom Audit for Case `08-2` (`R02`): `MalcevSubshifts`

Audits `#print axioms` on EVERY main theorem AND EVERY supporting key lemma in
`MathlibEven.V4.MalcevSubshifts` under v4.0 Standard (M9).
All declarations must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

-- Section 1 (M1): Arbitrary-Geometry Mal'cev Difunctional Gluing
#print axioms MalcevSubshifts.lift3_malcev_left
#print axioms MalcevSubshifts.lift3_malcev_right
#print axioms MalcevSubshifts.malcev_gluing_is_difunctional
#print axioms MalcevSubshifts.malcev_preserves_rel2_comp_difunctional

-- Section 2 (M2): Loop-Ledrappier Abelian Collapse Obstruction & L5 Witness
#print axioms MalcevSubshifts.malcev_loop_ledrappier_forces_abelian
#print axioms MalcevSubshifts.malcev_loop_ledrappier_commGroup
#print axioms MalcevSubshifts.malcev_loop_ledrappier_commGroup_spec
#print axioms MalcevSubshifts.mulL5_identity
#print axioms MalcevSubshifts.mulL5_latin_rows
#print axioms MalcevSubshifts.mulL5_latin_cols
#print axioms MalcevSubshifts.mulL5_not_associative
#print axioms MalcevSubshifts.L5_no_malcev_polymorphism

-- Section 3 (M3): Non-Group, Non-Quasigroup 3-Symbol 2D Mal'cev SFT (Rled) & Failure Boundary (Rex)
#print axioms MalcevSubshifts.Rled_is_congruence_inflation
#print axioms MalcevSubshifts.pBlk_is_malcev
#print axioms MalcevSubshifts.pBlk_not_quasigroup
#print axioms MalcevSubshifts.pi3_pBlk
#print axioms MalcevSubshifts.pBlk_preserves_Rled
#print axioms MalcevSubshifts.Rled_not_Z3_group_shift
#print axioms MalcevSubshifts.pBlk_preserves_ValidStrip
#print axioms MalcevSubshifts.Rled_strip_gluing_difunctional
#print axioms MalcevSubshifts.Rled_and_Gled_exact_counts
#print axioms MalcevSubshifts.Rex_1step_difunctional
#print axioms MalcevSubshifts.Rex_2step_not_difunctional
#print axioms MalcevSubshifts.Rex_no_malcev_polymorphism

-- Section 4 (M4): Automatic SFT Main Theorem for Arbitrary 1D Mal'cev Subshifts
#print axioms MalcevSubshifts.follower_difunctional
#print axioms MalcevSubshifts.follow_suffix
#print axioms MalcevSubshifts.eqFollow_anti
#print axioms MalcevSubshifts.nat_antitone_stabilizes
#print axioms MalcevSubshifts.malcev_1d_subshift_is_sft

-- Section 5 (M5): Relational Algebra & Finite Semigroup Idempotent Lemmas
#print axioms MalcevSubshifts.serial_transitive_difunctional_is_equiv
#print axioms MalcevSubshifts.serial_transitive_difunctional_equivalence
#print axioms MalcevSubshifts.relPow_add
#print axioms MalcevSubshifts.relPow_exists_path
#print axioms MalcevSubshifts.finite_semigroup_has_idempotent

-- Section 6 (M6): Dense Periodic Points Main Theorem for Arbitrary 1D Mal'cev Subshifts
#print axioms MalcevSubshifts.malcev_1d_dense_periodic_points

-- Section 7 (M7): Global Subshift-Level Strict Separation (Xalt & Xalt2D)
#print axioms MalcevSubshifts.no_quasigroup_on_Ealt_witnesses
#print axioms MalcevSubshifts.Xalt_is_sft_memory_one
#print axioms MalcevSubshifts.Xalt_malcev_not_quasigroup_not_unishift
#print axioms MalcevSubshifts.Xalt2D_non_unishift_malcev_2d

-- Section 8 (M8): Non-SFT Obstruction Corollary — Classical Even Shift
#print axioms MalcevSubshifts.even_shift_no_malcev_polymorphism
