import MathlibEven.V4.CompleteArcGame

/-!
# Comprehensive Axiom Audit for v4.0 Case `51-2` (`R20`): `CompleteArcGame.lean`

Audits `#print axioms` on 100% of all 73 `theorem` and `lemma` declarations in
`MathlibEven.V4.CompleteArcGame`, verifying that every single declaration depends
strictly on standard Lean 4 / Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`)
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, and ZERO custom axioms.
-/

-- Section 1: Finite Linear Spaces, Arc Game Semantics, Sprague–Grundy & Parity-Lock (M1)
#print axioms CompleteArcGame.FinLinSpace.col_rot
#print axioms CompleteArcGame.FinLinSpace.col_line_exchange
#print axioms CompleteArcGame.mem_toFinset_iff
#print axioms CompleteArcGame.cardSet_eq_finset_card
#print axioms CompleteArcGame.insertPt_self
#print axioms CompleteArcGame.insertPt_of_mem
#print axioms CompleteArcGame.insertPt_mem_iff
#print axioms CompleteArcGame.toFinset_empty
#print axioms CompleteArcGame.cardSet_empty
#print axioms CompleteArcGame.cardSet_le
#print axioms CompleteArcGame.toFinset_insert
#print axioms CompleteArcGame.cardSet_insert_of_false
#print axioms CompleteArcGame.legalMoveB_iff
#print axioms CompleteArcGame.isArc_empty
#print axioms CompleteArcGame.isArc_insert
#print axioms CompleteArcGame.mex_eq_zero_iff
#print axioms CompleteArcGame.winsNextFuel_stable
#print axioms CompleteArcGame.grundyFuel_stable
#print axioms CompleteArcGame.winsNext_iff
#print axioms CompleteArcGame.grundy_eq_zero_iff_not_winsNext
#print axioms CompleteArcGame.arc_game_well_founded_sprague_grundy_and_parity_lock

-- Section 2: General Involutive Collineation Pairing Theorem (M2)
#print axioms CompleteArcGame.IsInvolutiveCollineation.inj
#print axioms CompleteArcGame.IsInvolutiveCollineation.col_iff
#print axioms CompleteArcGame.involutive_collineation_pairing_theorem

-- Section 3: Universal Finite Affine Planes AG(2, K) (M3)
#print axioms CompleteArcGame.agDecode_agEncode
#print axioms CompleteArcGame.agEncode_agDecode
#print axioms CompleteArcGame.agDecode_inj
#print axioms CompleteArcGame.agDet_eq
#print axioms CompleteArcGame.all_finite_affine_planes_p2_wins

-- Section 4: Even-Order Projective Planes PG(2, K) & Projectivization Bridge (M4)
#print axioms CompleteArcGame.pgDecode_ne_zero
#print axioms CompleteArcGame.pgDecode_pgNorm
#print axioms CompleteArcGame.pgDecode_prop_eq
#print axioms CompleteArcGame.pgNorm_pgDecode
#print axioms CompleteArcGame.pgNorm_smul
#print axioms CompleteArcGame.pgEquivProjectivization_apply
#print axioms CompleteArcGame.det3_eq_dotProduct_cross3
#print axioms CompleteArcGame.det3_refl
#print axioms CompleteArcGame.det3_symm12
#print axioms CompleteArcGame.det3_symm23
#print axioms CompleteArcGame.det3_smul_right
#print axioms CompleteArcGame.det3_smul_left
#print axioms CompleteArcGame.det3_smul_mid
#print axioms CompleteArcGame.cramer_dot3
#print axioms CompleteArcGame.cross3_ne_zero_of_ne
#print axioms CompleteArcGame.det3_zero_of_ortho
#print axioms CompleteArcGame.det3_ortho_dot_zero
#print axioms CompleteArcGame.all_even_order_projective_planes_elation_p2_wins

-- Section 5: Odd-Order Harmonic Homology Obstruction, Qvist–Segre Bound & PG(2,3)/PG(2,5) (M5)
#print axioms CompleteArcGame.harmonic_homology_violates_pairing_hyp_ii
#print axioms CompleteArcGame.lin_comb_of_det3_zero
#print axioms CompleteArcGame.pg_punctured_line_card
#print axioms CompleteArcGame.even_card_of_fpf_involution
#print axioms CompleteArcGame.odd_projective_arc_card_le
#print axioms CompleteArcGame.pg_complete_arc_secant_bound
#print axioms CompleteArcGame.pg23_every_complete_arc_has_card4
#print axioms CompleteArcGame.det3_mulVec
#print axioms CompleteArcGame.pg5_conic_sixth_valid
#print axioms CompleteArcGame.pg25_every_complete_arc_has_card6
#print axioms CompleteArcGame.odd_projective_harmonic_obstruction_and_small_p2_rigidity

-- Section 6: Universal Odd-Order Affine Bound & AG(2, 5) Move-4 Dichotomy (M6)
#print axioms CompleteArcGame.odd_affine_arc_card_le
#print axioms CompleteArcGame.ag25_tri_mem_pts
#print axioms CompleteArcGame.ag25_dich1
#print axioms CompleteArcGame.ag25_dich2
#print axioms CompleteArcGame.ag25_complete5_spec
#print axioms CompleteArcGame.ag25_complete6_spec
#print axioms CompleteArcGame.ag25_desargues_involution_move4_dichotomy

-- Section 7: Punctured Fano Planes — Sharp P2 vs P1 Transition (M7)
#print axioms CompleteArcGame.isCompleteArc_of_bool
#print axioms CompleteArcGame.punctured_fano_sharp_p2_vs_p1_transition

-- Section 8: Cyclic & Non-Cyclic STS(13) Move-5 Certificates & Involution Obstructions (M8, M9)
#print axioms CompleteArcGame.certP1Wins5_sound
#print axioms CompleteArcGame.involution_odd_has_fix
#print axioms CompleteArcGame.cycShift1_col
#print axioms CompleteArcGame.cyclic_sts13_no_involution_p1_wins
#print axioms CompleteArcGame.noncyclic_sts13_involution_axis_obstruction_p1_wins

-- Section 9: Sharp Failure Boundaries & Klavžar Geodesic Separation (M10)
#print axioms CompleteArcGame.complete_arc_game_sharp_failure_boundaries_and_klavzar_separation
