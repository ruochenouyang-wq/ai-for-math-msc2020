import MathlibEven.V4.CompleteArcGame

/-!
# Comprehensive Axiom Audit for v4.0 Case `51-2` (`R20`): `CompleteArcGame.lean`

Audits `#print axioms` on 100% of all 165 `theorem` and `lemma` declarations in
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
#print axioms CompleteArcGame.ag25_legal4_card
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

-- Section 11: Universal PGL(3, K) 4-Frame Reduction, PG(2, 7) Even-Parity Lock & PG(2, 9) Strategy (M11)
#print axioms CompleteArcGame.cardSet_pullbackPtSet
#print axioms CompleteArcGame.insertPt_pullbackPtSet
#print axioms CompleteArcGame.legalMove_pullbackPtSet_iff
#print axioms CompleteArcGame.isArc_pullbackPtSet_iff
#print axioms CompleteArcGame.isCompleteArc_pullbackPtSet_iff
#print axioms CompleteArcGame.collineation_winsNext_iff
#print axioms CompleteArcGame.FinLinSpace.col_symm12_eq
#print axioms CompleteArcGame.FinLinSpace.col_symm23_eq
#print axioms CompleteArcGame.pgMatAut_col
#print axioms CompleteArcGame.stdFrame_mem_iff
#print axioms CompleteArcGame.stdFramePts_vec_ne_zero
#print axioms CompleteArcGame.stdFrameVec_ne_zero
#print axioms CompleteArcGame.stdFramePts_eq_norm
#print axioms CompleteArcGame.stdFramePts_inj
#print axioms CompleteArcGame.stdFrame_isArc
#print axioms CompleteArcGame.stdFrame_card
#print axioms CompleteArcGame.pg_four_frame_matrix
#print axioms CompleteArcGame.pg_exists_collineation_containing_stdFrame
#print axioms CompleteArcGame.pg_exists_collineation_eq_stdFrame
#print axioms CompleteArcGame.pg_three_arc_has_legalMove
#print axioms CompleteArcGame.pg_p2_wins_of_not_winsNext_stdFrame
#print axioms CompleteArcGame.det3_one_a_b_frame
#print axioms CompleteArcGame.pgDecode_pgNorm_one_a_b
#print axioms CompleteArcGame.pg_legal_stdFrame_eq_one_a_b
#print axioms CompleteArcGame.pg_one_a_b_legal_stdFrame
#print axioms CompleteArcGame.pg_frame_compat_iff
#print axioms CompleteArcGame.pg7_remNat_bounds
#print axioms CompleteArcGame.pg7_remNat_surj
#print axioms CompleteArcGame.pg7_remNat_inj
#print axioms CompleteArcGame.pg7_remPt_inj
#print axioms CompleteArcGame.pg7_remPt_legal_stdFrame
#print axioms CompleteArcGame.pg7CompatB_iff
#print axioms CompleteArcGame.pg7NoncolB_iff
#print axioms CompleteArcGame.pg7_ext5_cert
#print axioms CompleteArcGame.pg7_ext7_cert
#print axioms CompleteArcGame.pg27_every_complete_arc_is_even
#print axioms CompleteArcGame.pg27_p2_wins
#print axioms CompleteArcGame.F9.zero_re
#print axioms CompleteArcGame.F9.zero_im
#print axioms CompleteArcGame.F9.one_re
#print axioms CompleteArcGame.F9.one_im
#print axioms CompleteArcGame.F9.add_re
#print axioms CompleteArcGame.F9.add_im
#print axioms CompleteArcGame.F9.neg_re
#print axioms CompleteArcGame.F9.neg_im
#print axioms CompleteArcGame.F9.sub_re
#print axioms CompleteArcGame.F9.sub_im
#print axioms CompleteArcGame.F9.mul_re
#print axioms CompleteArcGame.F9.mul_im
#print axioms CompleteArcGame.F9.natCast_re
#print axioms CompleteArcGame.F9.natCast_im
#print axioms CompleteArcGame.F9.intCast_re
#print axioms CompleteArcGame.F9.intCast_im
#print axioms CompleteArcGame.F9.inv_re
#print axioms CompleteArcGame.F9.inv_im
#print axioms CompleteArcGame.f9_mul_inv_cancel
#print axioms CompleteArcGame.f9SubNat_eq
#print axioms CompleteArcGame.f9MulNat_eq
#print axioms CompleteArcGame.f9Equiv_zero
#print axioms CompleteArcGame.f9Equiv_one
#print axioms CompleteArcGame.pg9_remNat_surj
#print axioms CompleteArcGame.pg9_remNat_valid
#print axioms CompleteArcGame.pg9_remPt_inj
#print axioms CompleteArcGame.pg9_remPt_legal_stdFrame
#print axioms CompleteArcGame.pg9CompatB_iff
#print axioms CompleteArcGame.pg9NoncolB_iff
#print axioms CompleteArcGame.pg9_compat_ne
#print axioms CompleteArcGame.pg9_step6_cert
#print axioms CompleteArcGame.pg9_step8_cert
#print axioms CompleteArcGame.pg9_step10_cert
#print axioms CompleteArcGame.pg9_conic6_valid
#print axioms CompleteArcGame.pg9_chosen8_valid
#print axioms CompleteArcGame.frame9Plus_mem_iff
#print axioms CompleteArcGame.frame9Plus_insert
#print axioms CompleteArcGame.frame9Plus_eq_of_mem_iff
#print axioms CompleteArcGame.frame9Plus_legal_of_compat
#print axioms CompleteArcGame.frame9Plus_legal_to_idx
#print axioms CompleteArcGame.frame9Plus_isArc_and_card
#print axioms CompleteArcGame.pg9_compat_symm
#print axioms CompleteArcGame.pg9_noncol_perm
#print axioms CompleteArcGame.sort2_mem_iff
#print axioms CompleteArcGame.ins3_mem_iff
#print axioms CompleteArcGame.ins4_mem_iff
#print axioms CompleteArcGame.ins5_mem_iff
#print axioms CompleteArcGame.pg9_quad_noncol_all
#print axioms CompleteArcGame.list_append_mem_iff_of_three
#print axioms CompleteArcGame.pg29_not_winsNext_chosen8
#print axioms CompleteArcGame.pg29_not_winsNext_conic6
#print axioms CompleteArcGame.pg29_not_winsNext_stdFrame
#print axioms CompleteArcGame.pg29_p2_wins
#print axioms CompleteArcGame.odd_projective_pg27_and_pg29_p2_wins
