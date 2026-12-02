import MathlibEven.V4.TournamentAmendmentDFA

/-!
# Axiom Verification Harness — Case `91-2` (`R08`, v4.0 Redo)

Audits `#print axioms` for EVERY main theorem (11) and EVERY supporting lemma (18)
in `MathlibEven.V4.TournamentAmendmentDFA` (29/29 theorem/lemma declarations).
All must lie strictly within `{propext, Classical.choice, Quot.sound}` (or be empty).
-/

-- Section 1 (M1): Tournament & Mathlib-native DFA core
#print axioms TournamentAmendmentDFA.Tournament.beats_of_false
#print axioms TournamentAmendmentDFA.amendmentDFA_evalFrom_eq_runWord
#print axioms TournamentAmendmentDFA.runWord_nil
#print axioms TournamentAmendmentDFA.runWord_cons
#print axioms TournamentAmendmentDFA.runWord_append
#print axioms TournamentAmendmentDFA.runWord_unchanged_of_unbeaten
#print axioms TournamentAmendmentDFA.reachIn_trans
#print axioms TournamentAmendmentDFA.reachIn_mono

-- Section 2 (M2): Out-degree double counting, Landau kings & Smith set
#print axioms TournamentAmendmentDFA.two_mul_sumOutDeg
#print axioms TournamentAmendmentDFA.max_outDeg_is_king_in
#print axioms TournamentAmendmentDFA.exists_topCycle_in_subtournament
#print axioms TournamentAmendmentDFA.king_and_smith_nonempty

-- Section 3 (M3): Top-cycle rooted Hamiltonian path & Rédei corollary
#print axioms TournamentAmendmentDFA.exists_exit_edge_of_reachIn
#print axioms TournamentAmendmentDFA.extend_rooted_beatPath
#print axioms TournamentAmendmentDFA.ham_path_from_top_cycle_and_redei

-- Section 4 (M4 & M5): Suschkewitsch kernel = Smith set, directed reset threshold & Simple Target-Reset
#print axioms TournamentAmendmentDFA.runWord_reverse_beatPath
#print axioms TournamentAmendmentDFA.runWord_eq_or_reachIn
#print axioms TournamentAmendmentDFA.runWord_ne_self_props
#print axioms TournamentAmendmentDFA.syncsTo_implies_topDomSet
#print axioms TournamentAmendmentDFA.topDomSet_implies_nodup_syncsTo
#print axioms TournamentAmendmentDFA.suschkewitsch_kernel_eq_smith_set
#print axioms TournamentAmendmentDFA.directed_reset_threshold_eq_top_dom
#print axioms TournamentAmendmentDFA.shortest_target_reset_word_nodup

-- Section 5 (M6 & M7): Global reset = domination number, Megiddo–Vishkin bound & Uncovered Set gap
#print axioms TournamentAmendmentDFA.reset_threshold_eq_domination_number
#print axioms TournamentAmendmentDFA.exists_domSet_log_bound_on
#print axioms TournamentAmendmentDFA.megiddo_vishkin_log_bound
#print axioms TournamentAmendmentDFA.uncovered_set_reset_gap_le_two

-- Section 6 (M8 & M9): Tightness witnesses (`QR_7`, `QR_7 + 7`) & boundary failures
#print axioms TournamentAmendmentDFA.paley_qr7_tight_witness_and_directed_gap
#print axioms TournamentAmendmentDFA.boundary_failures_weak_and_incomplete
