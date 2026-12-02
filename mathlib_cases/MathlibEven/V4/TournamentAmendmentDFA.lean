module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FinCases

/-!
# Sincere Amendment Voting DFA on Majority Tournaments (`91B12 → 68Q45 / 20M20`)

Unified Lean 4 + Mathlib (`v4.37.0-rc1`) formalization for **Case `91-2` (`R08`)** under the v4.0
acceptance and verification standard.

## Overview of Main Results (`M1`–`M9`)
- **Section 1 (M1 — Mathlib-Native DFA & Tournament Setup)**:
  Defines finite digraphs `Digraph n`, majority tournaments `Tournament n`, and the sincere
  amendment DFA `amendmentDFA : DFA (Fin n) (Fin n)` natively using `Mathlib.Computability.DFA`,
  proving `amendmentDFA_evalFrom_eq_runWord` (definitional equivalence with `DFA.evalFrom`), along
  with `Finset`-based dominating sets, `List.Nodup`, and beating reachability.
- **Section 2 (M2 — Landau Kings & Smith Set Nonemptiness)**:
  `king_and_smith_nonempty`: every nonempty finite tournament has a Landau king `k ∈ UC(T)`,
  `UC(T) ⊆ TC(T)`, `TC(T)` is nonempty, and every Smith-set member beats every non-member.
- **Section 3 (M3 — Top-Cycle Rooted Hamiltonian Path & Rédei Corollary)**:
  `ham_path_from_top_cycle_and_redei`: for every subset `S` and every `w ∈ TC(T[S])`, there exists
  a `List.Nodup` directed beating path covering `S` and starting at `w`; deduces Rédei's theorem.
- **Section 4 (M4 & M5 — Suschkewitsch Kernel = Smith Set, Directed Reset Threshold & Simple Target-Reset)**:
  `suschkewitsch_kernel_eq_smith_set` (with explicit right-zero and left-zero semigroup conventions),
  `directed_reset_threshold_eq_top_dom`, and `shortest_target_reset_word_nodup`.
- **Section 5 (M6 & M7 — Global Reset = Domination Number, Megiddo–Vishkin Bound & Uncovered Set Gap)**:
  `reset_threshold_eq_domination_number`, `megiddo_vishkin_log_bound` (both `2 ^ ω.length ≤ n + 1`
  and `ω.length ≤ Nat.log 2 (n + 1)` via `Nat.le_log_of_pow_le`), and `uncovered_set_reset_gap_le_two`.
- **Section 6 (M8 & M9 — Tightness Witnesses `QR_7`, `QR_7 + 7` & Boundary Failures)**:
  `paley_qr7_tight_witness_and_directed_gap` (including formal proof that `{1, 2, 7}` is a 3-element
  dominating set of `QR_7 + 7` containing `7` with `7 ∉ TC((QR_7 + 7)[{1, 2, 7}])`) and
  `boundary_failures_weak_and_incomplete` (weak tie digraph, incomplete `C_4`, non-endomorphism `C_3`).
-/

@[expose] public section

namespace TournamentAmendmentDFA

open Finset

/-! ## Section 1 (M1): Digraphs, Tournaments & Mathlib-Native Sincere Amendment DFA -/

/-- General finite irreflexive directed graph on `Fin n` (`beats a b = true` means `a ≻ b`). -/
structure Digraph (n : ℕ) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ x : Fin n, beats x x = false

/-- Majority tournament: a complete, asymmetric, irreflexive directed graph on `Fin n`. -/
structure Tournament (n : ℕ) extends Digraph n where
  asym : ∀ x y : Fin n, beats x y = true → beats y x = false
  complete : ∀ x y : Fin n, x ≠ y → beats x y = true ∨ beats y x = true

lemma Tournament.beats_of_false {n : ℕ} (T : Tournament n) {x y : Fin n}
    (hne : x ≠ y) (hfalse : T.beats x y = false) : T.beats y x = true := by
  rcases T.complete x y hne with h | h
  · rw [h] at hfalse; cases hfalse
  · exact h

/-- Single sincere-amendment transition (equivalently, right translation `x ↦ x · b` of the
tournament groupoid): challenger `b` replaces incumbent `x` iff `b ≻ x`. -/
def step {n : ℕ} (G : Digraph n) (x b : Fin n) : Fin n :=
  if G.beats b x then b else x

/-- Sincere amendment voting DFA `A(G)` realized natively as a Mathlib `DFA (Fin n) (Fin n)`. -/
def amendmentDFA {n : ℕ} (G : Digraph n) (start : Fin n) : DFA (Fin n) (Fin n) where
  step := step G
  start := start
  accept := Set.univ

/-- Right word action `x · w` evaluated via Mathlib's `DFA.evalFrom`. -/
def runWord {n : ℕ} (G : Digraph n) (x : Fin n) (w : List (Fin n)) : Fin n :=
  (amendmentDFA G x).evalFrom x w

/-- **Main Theorem M1 (`amendmentDFA_evalFrom_eq_runWord`)**:
For any digraph `G` and any choice of DFA start state `s`, Mathlib's `DFA.evalFrom` on
`amendmentDFA G s` agrees definitionally with `runWord G x w`. -/
theorem amendmentDFA_evalFrom_eq_runWord {n : ℕ} (G : Digraph n) (s x : Fin n) (w : List (Fin n)) :
    (amendmentDFA G s).evalFrom x w = runWord G x w :=
  rfl

lemma runWord_nil {n : ℕ} (G : Digraph n) (x : Fin n) : runWord G x [] = x :=
  rfl

lemma runWord_cons {n : ℕ} (G : Digraph n) (x b : Fin n) (w : List (Fin n)) :
    runWord G x (b :: w) = runWord G (step G x b) w :=
  rfl

lemma runWord_append {n : ℕ} (G : Digraph n) (x : Fin n) (w1 w2 : List (Fin n)) :
    runWord G x (w1 ++ w2) = runWord G (runWord G x w1) w2 :=
  DFA.evalFrom_of_append (amendmentDFA G x) x w1 w2

lemma runWord_unchanged_of_unbeaten {n : ℕ} (G : Digraph n) (x : Fin n) :
    ∀ {w : List (Fin n)}, (∀ b ∈ w, G.beats b x = false) → runWord G x w = x
  | [], _ => rfl
  | b :: rest, h => by
    rw [runWord_cons]
    have hb : G.beats b x = false := h b (List.Mem.head _)
    have hst : step G x b = x := by unfold step; rw [hb]; rfl
    rw [hst]
    exact runWord_unchanged_of_unbeaten G x (fun c hc => h c (List.Mem.tail _ hc))

/-- A nonempty word `w` synchronizes `A(G)` to `target`. -/
def SyncsTo {n : ℕ} (G : Digraph n) (w : List (Fin n)) (target : Fin n) : Prop :=
  w ≠ [] ∧ ∀ x : Fin n, runWord G x w = target

/-- `w` is a nonempty synchronizing (reset) word for `A(G)`. -/
def IsSyncWord {n : ℕ} (G : Digraph n) (w : List (Fin n)) : Prop :=
  ∃ target : Fin n, SyncsTo G w target

/-- `target` is a reachable synchronizing target state of `A(G)`. -/
def IsSyncTarget {n : ℕ} (G : Digraph n) (target : Fin n) : Prop :=
  ∃ w : List (Fin n), SyncsTo G w target

/-- Directed beating reachability entirely inside a vertex subset `S : Fin n → Prop`. -/
inductive ReachIn {n : ℕ} (G : Digraph n) (S : Fin n → Prop) : Fin n → Fin n → Prop where
  | refl : ∀ {x}, S x → ReachIn G S x x
  | step : ∀ {x y z}, S x → G.beats x y = true → ReachIn G S y z → ReachIn G S x z

lemma reachIn_trans {n : ℕ} {G : Digraph n} {S : Fin n → Prop} {x y z : Fin n}
    (h1 : ReachIn G S x y) (h2 : ReachIn G S y z) : ReachIn G S x z := by
  induction h1 with
  | refl _ => exact h2
  | step hx hxy _ ih => exact ReachIn.step hx hxy (ih h2)

lemma reachIn_mono {n : ℕ} {G : Digraph n} {S1 S2 : Fin n → Prop}
    (hsub : ∀ x, S1 x → S2 x) {x y : Fin n} (hr : ReachIn G S1 x y) : ReachIn G S2 x y := by
  induction hr with
  | refl hx => exact ReachIn.refl (hsub _ hx)
  | step hx hxy _ ih => exact ReachIn.step (hsub _ hx) hxy ih

/-- `w` belongs to the Top Cycle (Smith set) of the induced subdigraph `G[S]`. -/
def InTopCycleIn {n : ℕ} (G : Digraph n) (S : Fin n → Prop) (w : Fin n) : Prop :=
  S w ∧ ∀ u : Fin n, S u → ReachIn G S w u

/-- Global Smith set (Top Cycle) `TC(G)`: vertices reaching all vertices by beating paths. -/
def InSmithSet {n : ℕ} (G : Digraph n) (w : Fin n) : Prop :=
  InTopCycleIn G (fun _ => True) w

/-- Uncovered Set `UC(G)` (Miller 1980): vertices reaching every other vertex in `≤ 2` beating steps. -/
def InUncoveredSet {n : ℕ} (G : Digraph n) (w : Fin n) : Prop :=
  ∀ u : Fin n, u = w ∨ G.beats w u = true ∨ ∃ z : Fin n, G.beats w z = true ∧ G.beats z u = true

/-- Dominating set of `G`: nonempty `Finset` `D` such that every vertex lies in `D` or is beaten by `D`. -/
def IsDomSet {n : ℕ} (G : Digraph n) (D : Finset (Fin n)) : Prop :=
  D.Nonempty ∧ ∀ x : Fin n, x ∈ D ∨ ∃ d ∈ D, G.beats d x = true

/-- `w`-top-dominating set: `D` dominates `G` AND `w ∈ TC(G[D])`. -/
def IsTopDomSet {n : ℕ} (G : Digraph n) (w : Fin n) (D : Finset (Fin n)) : Prop :=
  IsDomSet G D ∧ InTopCycleIn G (fun x => x ∈ D) w

/-- Directed beating path `[v_0, v_1, ..., v_m]` with `v_0 ≻ v_1 ≻ ... ≻ v_m`. -/
def IsBeatPath {n : ℕ} (G : Digraph n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.beats a b = true ∧ IsBeatPath G (b :: rest)

/-! ## Section 2 (M2): Out-Degree Double Counting, Landau Kings & Smith Set Nonemptiness -/

/-- Out-degree of `v` inside a finite vertex set `S : Finset (Fin n)`. -/
def outDegIn {n : ℕ} (G : Digraph n) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter fun u => G.beats v u = true).card

/-- Double-counting identity on any subtournament `S : Finset (Fin n)`:
`2 * ∑_{v ∈ S} d^+_S(v) = |S| * (|S| - 1)`. -/
lemma two_mul_sumOutDeg {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) :
    2 * (∑ v ∈ S, outDegIn T.toDigraph S v) = S.card * (S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a rest hna ih =>
    have hout_insert : ∀ v : Fin n,
        outDegIn T.toDigraph (insert a rest) v =
        (if T.beats v a = true then 1 else 0) + outDegIn T.toDigraph rest v := by
      intro v; unfold outDegIn
      rw [Finset.filter_insert]
      by_cases h : T.beats v a = true
      · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem (fun hm => hna (Finset.mem_filter.mp hm).1)]
        omega
      · simp [h]
    have ha_self : outDegIn T.toDigraph (insert a rest) a = outDegIn T.toDigraph rest a := by
      rw [hout_insert a]; simp [T.irrefl a]
    rw [Finset.sum_insert hna, ha_self]
    have hsum_rest : (∑ v ∈ rest, outDegIn T.toDigraph (insert a rest) v) =
        (rest.filter fun v => T.beats v a = true).card + ∑ v ∈ rest, outDegIn T.toDigraph rest v := by
      have h1 : (∑ v ∈ rest, outDegIn T.toDigraph (insert a rest) v) =
          ∑ v ∈ rest, ((if T.beats v a = true then 1 else 0) + outDegIn T.toDigraph rest v) :=
        Finset.sum_congr rfl fun v _ => hout_insert v
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite]; simp
    rw [hsum_rest]
    have hcomp : (rest.filter fun v => T.beats v a = true) = (rest.filter fun v => ¬ (T.beats a v = true)) := by
      ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hva⟩; exact ⟨hv, by rw [T.asym v a hva]; decide⟩
      · rintro ⟨hv, hna'⟩
        have hne : a ≠ v := fun e => hna (e ▸ hv)
        exact ⟨hv, T.beats_of_false hne (Bool.eq_false_iff.mpr hna')⟩
    have hpart : outDegIn T.toDigraph rest a + (rest.filter fun v => T.beats v a = true).card = rest.card := by
      unfold outDegIn; rw [hcomp]; exact Finset.card_filter_add_card_filter_not _
    rw [Finset.card_insert_of_notMem hna, Nat.add_sub_cancel]
    have hmul : (rest.card + 1) * rest.card = rest.card * (rest.card - 1) + 2 * rest.card := by
      cases hk : rest.card with
      | zero => rfl
      | succ k =>
        have : (k + 1) * (k + 1 + 1) = (k + 1) * k + (k + 1) * 2 := by rw [← Nat.mul_add]
        rw [Nat.mul_comm (k + 1 + 1) (k + 1), this, Nat.mul_comm (k + 1) 2]; simp
    omega

/-- Any maximum out-degree vertex in a subtournament `S : Finset (Fin n)` is a **Landau king** of `S`
(reaches every vertex of `S` in `≤ 2` beating steps inside `S`). -/
lemma max_outDeg_is_king_in {n : ℕ} (T : Tournament n) {S : Finset (Fin n)}
    {k : Fin n} (hk : k ∈ S) (hmax : ∀ u ∈ S, outDegIn T.toDigraph S u ≤ outDegIn T.toDigraph S k) :
    ∀ u ∈ S, u = k ∨ T.beats k u = true ∨ ∃ z ∈ S, T.beats k z = true ∧ T.beats z u = true := by
  intro u hu
  by_cases huk : u = k
  · exact Or.inl huk
  · by_cases hku : T.beats k u = true
    · exact Or.inr (Or.inl hku)
    · right; right
      have hku_f : T.beats k u = false := Bool.eq_false_iff.mpr hku
      have huk_t : T.beats u k = true := T.beats_of_false (fun e => huk e.symm) hku_f
      by_cases hex : ∃ z ∈ S, T.beats k z = true ∧ T.beats z u = true
      · exact hex
      · exfalso
        let outK := S.filter fun z => T.beats k z = true
        let outU := S.filter fun z => T.beats u z = true
        have hlt : outK.card < outU.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · have ⟨hzS, hkz⟩ := Finset.mem_filter.mp hz
            refine Finset.mem_filter.mpr ⟨hzS, ?_⟩
            have hzu_f : T.beats z u = false := Bool.eq_false_iff.mpr fun hzu => hex ⟨z, hzS, hkz, hzu⟩
            have hzu_ne : z ≠ u := fun e => by rw [e] at hkz; rw [hkz] at hku_f; cases hku_f
            exact T.beats_of_false hzu_ne hzu_f
          · have hkU : k ∈ outU := Finset.mem_filter.mpr ⟨hk, huk_t⟩
            rw [← heq] at hkU
            have hkk := (Finset.mem_filter.mp hkU).2
            rw [T.irrefl k] at hkk; cases hkk
        have hle := hmax u hu
        dsimp only [outDegIn, outK, outU] at hle hlt
        omega

/-- Every nonempty subtournament `T[S]` (`S : Finset (Fin n)`) has a vertex in its Top Cycle `TC(T[S])`. -/
lemma exists_topCycle_in_subtournament {n : ℕ} (T : Tournament n) {S : Finset (Fin n)} (hne : S.Nonempty) :
    ∃ w : Fin n, InTopCycleIn T.toDigraph (fun x => x ∈ S) w := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S (outDegIn T.toDigraph S) hne
  refine ⟨k, hk, fun u hu => ?_⟩
  rcases max_outDeg_is_king_in T hk hmax u hu with rfl | hku | ⟨z, hzS, hkz, hzu⟩
  · exact ReachIn.refl hk
  · exact ReachIn.step hk hku (ReachIn.refl hu)
  · exact ReachIn.step hk hkz (ReachIn.step hzS hzu (ReachIn.refl hu))

/-- **Main Theorem M2 (`king_and_smith_nonempty`)**:
For every nonempty finite tournament `T` (`n ≥ 1`):
1. `T` has a Landau king `k ∈ UC(T)` (reaching every vertex in `≤ 2` beating steps);
2. Every uncovered vertex lies in the Smith set `InSmithSet T` (hence `TC(T)` is nonempty);
3. Every Smith-set member beats every non-member (`InSmithSet T w → ¬ InSmithSet T v → T.beats w v = true`). -/
theorem king_and_smith_nonempty {n : ℕ} (hn : 1 ≤ n) (T : Tournament n) :
    (∃ k : Fin n, InUncoveredSet T.toDigraph k) ∧
    (∀ w : Fin n, InUncoveredSet T.toDigraph w → InSmithSet T.toDigraph w) ∧
    (∃ w : Fin n, InSmithSet T.toDigraph w) ∧
    (∀ w v : Fin n, InSmithSet T.toDigraph w → ¬ InSmithSet T.toDigraph v → T.beats w v = true) := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (outDegIn T.toDigraph Finset.univ) huniv_ne
  have hk_uc : InUncoveredSet T.toDigraph k := by
    intro u
    rcases max_outDeg_is_king_in T hk hmax u (Finset.mem_univ u) with rfl | hku | ⟨z, _, hkz, hzu⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hku)
    · exact Or.inr (Or.inr ⟨z, hkz, hzu⟩)
  have huc_smith : ∀ w : Fin n, InUncoveredSet T.toDigraph w → InSmithSet T.toDigraph w := by
    intro w huc
    refine ⟨trivial, fun u _ => ?_⟩
    rcases huc u with rfl | hwu | ⟨z, hwz, hzu⟩
    · exact ReachIn.refl trivial
    · exact ReachIn.step trivial hwu (ReachIn.refl trivial)
    · exact ReachIn.step trivial hwz (ReachIn.step trivial hzu (ReachIn.refl trivial))
  refine ⟨⟨k, hk_uc⟩, huc_smith, ⟨k, huc_smith k hk_uc⟩, ?_⟩
  intro w v hw hnv
  have hne : w ≠ v := fun e => hnv (e ▸ hw)
  by_cases hwv : T.beats w v = true
  · exact hwv
  · exfalso; apply hnv
    have hvw : T.beats v w = true := T.beats_of_false hne (Bool.eq_false_iff.mpr hwv)
    exact ⟨trivial, fun u _ => ReachIn.step trivial hvw (hw.2 u trivial)⟩

/-! ## Section 3 (M3): Top-Cycle Rooted Hamiltonian Path & Rédei's Theorem -/

/-- Any directed path inside `S` from an element of `P` to an element outside `P` must contain
a boundary beating edge `a ≻ b` with `a ∈ P` and `b ∈ S \ P`. -/
lemma exists_exit_edge_of_reachIn {n : ℕ} {G : Digraph n} {S : Fin n → Prop} {P : List (Fin n)}
    {x y : Fin n} (hr : ReachIn G S x y) (hxP : x ∈ P) (hyP : y ∉ P) :
    ∃ a b : Fin n, a ∈ P ∧ S b ∧ b ∉ P ∧ G.beats a b = true := by
  induction hr with
  | refl _ => exact absurd hxP hyP
  | step hxS hxy hr' ih =>
    rename_i u v w
    by_cases hvP : v ∈ P
    · exact ih hvP hyP
    · have hvS : S v := by
        cases hr' with
        | refl hs => exact hs
        | step hs _ _ => exact hs
      exact ⟨u, v, hxP, hvS, hvP, hxy⟩

/-- Inductive rooted-insertion step: given a `List.Nodup` beating path `P` starting at `w` inside `S`
with an exit edge leaving `P` into `S \ P`, there exists a `List.Nodup` beating path `P'` inside `S`
with the same head `w` and length `P.length + 1`. -/
lemma extend_rooted_beatPath {n : ℕ} (T : Tournament n) {S : Fin n → Prop} :
    ∀ (P : List (Fin n)) (w : Fin n),
      P.head? = some w → P.Nodup → (∀ v ∈ P, S v) → IsBeatPath T.toDigraph P →
      (∃ a b : Fin n, a ∈ P ∧ S b ∧ b ∉ P ∧ T.beats a b = true) →
      ∃ P' : List (Fin n),
        P'.head? = some w ∧ P'.Nodup ∧ (∀ v ∈ P', S v) ∧
        IsBeatPath T.toDigraph P' ∧ P'.length = P.length + 1
  | [], _, hhd, _, _, _, _ => by cases hhd
  | [v], w, hhd, _, hPS, _, ⟨a, b, haP, hbS, hbNP, hab⟩ => by
    have hvw : v = w := by simpa using hhd
    have hav : a = v := by simpa using haP
    subst w; rw [hav] at hab
    have hwb_ne : v ≠ b := fun e => hbNP (e ▸ List.Mem.head _)
    refine ⟨[v, b], rfl, List.nodup_cons.mpr ⟨by simp [hwb_ne], List.nodup_singleton b⟩,
            fun x hx => ?_, ⟨hab, trivial⟩, rfl⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hPS _ (List.Mem.head _)
    · have : x = b := by simpa using hx'
      rw [this]; exact hbS
  | v0 :: v1 :: rest, w, hhd, hnd, hPS, ⟨hv01, hbp_tail⟩, ⟨a, b, haP, hbS, hbNP, hab⟩ => by
    have hv0w : v0 = w := by simpa using hhd
    subst w
    obtain ⟨hv0_not_tail, hnd_tail⟩ := List.nodup_cons.mp hnd
    by_cases htail_exit : ∃ a' b' : Fin n, a' ∈ (v1 :: rest) ∧ S b' ∧
        b' ∉ (v0 :: v1 :: rest) ∧ T.beats a' b' = true
    · obtain ⟨a', b', ha'T, hb'S, hb'NP, ha'b'⟩ := htail_exit
      let S' : Fin n → Prop := fun x => S x ∧ x ≠ v0
      have hTS' : ∀ x ∈ (v1 :: rest), S' x := fun x hx =>
        ⟨hPS x (List.Mem.tail _ hx), fun e => hv0_not_tail (e ▸ hx)⟩
      have hb'S' : S' b' := ⟨hb'S, fun e => hb'NP (e ▸ List.Mem.head _)⟩
      have hb'NT : b' ∉ (v1 :: rest) := fun hm => hb'NP (List.Mem.tail _ hm)
      obtain ⟨Q', hQhd, hQnd, hQS', hQbp, hQlen⟩ :=
        extend_rooted_beatPath T (v1 :: rest) v1 rfl hnd_tail hTS' hbp_tail
          ⟨a', b', ha'T, hb'S', hb'NT, ha'b'⟩
      cases Q' with
      | nil => cases hQhd
      | cons q0 qrest =>
        have hq0 : q0 = v1 := by simpa using hQhd
        rw [hq0] at hQnd hQS' hQbp hQlen
        have hv0_not_Q : v0 ∉ (v1 :: qrest) := fun hm => (hQS' v0 hm).2 rfl
        refine ⟨v0 :: v1 :: qrest, rfl, List.nodup_cons.mpr ⟨hv0_not_Q, hQnd⟩, fun x hx => ?_,
                ⟨hv01, hQbp⟩, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hPS _ (List.Mem.head _)
          · exact (hQS' x hx').1
        · simp only [List.length_cons] at hQlen ⊢; omega
    · have hav0 : a = v0 := by
        rcases List.mem_cons.mp haP with rfl | haT
        · rfl
        · exact absurd ⟨a, b, haT, hbS, hbNP, hab⟩ htail_exit
      rw [hav0] at hab
      have hv1b_f : T.beats v1 b = false := Bool.eq_false_iff.mpr fun h1b =>
        htail_exit ⟨v1, b, List.Mem.head _, hbS, hbNP, h1b⟩
      have hv1b_ne : v1 ≠ b := fun e => hbNP (e ▸ List.Mem.tail _ (List.Mem.head _))
      have hbv1 : T.beats b v1 = true := T.beats_of_false hv1b_ne hv1b_f
      have hb_not_tail : b ∉ (v1 :: rest) := fun hm => hbNP (List.Mem.tail _ hm)
      have hv0_not_btail : v0 ∉ (b :: v1 :: rest) := by
        intro hm; rcases List.mem_cons.mp hm with h0b | h0t
        · exact hbNP (h0b ▸ List.Mem.head _)
        · exact hv0_not_tail h0t
      refine ⟨v0 :: b :: v1 :: rest, rfl,
              List.nodup_cons.mpr ⟨hv0_not_btail, List.nodup_cons.mpr ⟨hb_not_tail, hnd_tail⟩⟩,
              fun x hx => ?_, ⟨hab, hbv1, hbp_tail⟩, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact hPS _ (List.Mem.head _)
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hbS
        · exact hPS x (List.Mem.tail _ hx2)

/-- **Main Theorem M3 (`ham_path_from_top_cycle_and_redei`)**:
1. **Top-Cycle Rooted Hamiltonian Path**: For every subset `S : Fin n → Prop` and every
   `w ∈ TC(T[S])`, there exists a `List.Nodup` directed beating path `P` starting at `w`
   whose vertex set is exactly `S` (`∀ x, x ∈ P ↔ S x`).
2. **Rédei's Theorem (1934) Corollary**: Every nonempty finite tournament `T` (`n ≥ 1`) has a
   `List.Nodup` directed Hamiltonian path of length `n`. -/
theorem ham_path_from_top_cycle_and_redei {n : ℕ} (T : Tournament n) :
    (∀ (S : Fin n → Prop) (w : Fin n), InTopCycleIn T.toDigraph S w →
      ∃ P : List (Fin n), P.head? = some w ∧ P.Nodup ∧
        (∀ x : Fin n, x ∈ P ↔ S x) ∧ IsBeatPath T.toDigraph P) ∧
    (1 ≤ n → ∃ P : List (Fin n), P.Nodup ∧ P.length = n ∧ IsBeatPath T.toDigraph P) := by
  have hnodup_lt : ∀ {P : List (Fin n)} {u : Fin n}, P.Nodup → u ∉ P → P.length < n := by
    intro P u hnd huP
    have hcard : P.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => huP ?_⟩
      have hu_in : u ∈ P.toFinset := by rw [heq]; exact Finset.mem_univ u
      exact List.mem_toFinset.mp hu_in
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hrooted : ∀ (S : Fin n → Prop) (w : Fin n), InTopCycleIn T.toDigraph S w →
      ∃ P : List (Fin n), P.head? = some w ∧ P.Nodup ∧
        (∀ x : Fin n, x ∈ P ↔ S x) ∧ IsBeatPath T.toDigraph P := by
    intro S w htc
    have hgrow : ∀ (fuel : ℕ) (P : List (Fin n)),
        n - P.length ≤ fuel →
        P.head? = some w → P.Nodup → (∀ v ∈ P, S v) → IsBeatPath T.toDigraph P →
        ∃ Q : List (Fin n), Q.head? = some w ∧ Q.Nodup ∧
          (∀ x : Fin n, x ∈ Q ↔ S x) ∧ IsBeatPath T.toDigraph Q := by
      intro fuel; induction fuel with
      | zero =>
        intro P hfuel hhd hnd hPS hbp
        refine ⟨P, hhd, hnd, fun x => ⟨fun hx => hPS x hx, fun hxS => ?_⟩, hbp⟩
        by_cases hxP : x ∈ P
        · exact hxP
        · exfalso; have hlt := hnodup_lt hnd hxP; omega
      | succ fuel ih =>
        intro P hfuel hhd hnd hPS hbp
        by_cases hall : ∀ x : Fin n, S x → x ∈ P
        · exact ⟨P, hhd, hnd, fun x => ⟨fun hx => hPS x hx, hall x⟩, hbp⟩
        · have hex : ∃ u : Fin n, S u ∧ u ∉ P := by
            by_contra hno; apply hall; intro u huS
            by_contra huP; exact hno ⟨u, huS, huP⟩
          obtain ⟨u, huS, huP⟩ := hex
          have hwP : w ∈ P := by
            cases P with
            | nil => cases hhd
            | cons a rest =>
              have : a = w := by simpa using hhd
              rw [this]; exact List.Mem.head _
          have hexit := exists_exit_edge_of_reachIn (htc.2 u huS) hwP huP
          obtain ⟨P', hhd', hnd', hPS', hbp', hlen'⟩ :=
            extend_rooted_beatPath T P w hhd hnd hPS hbp hexit
          have hP_lt := hnodup_lt hnd huP
          exact ih P' (by omega) hhd' hnd' hPS' hbp'
    exact hgrow n [w] (by omega) rfl (List.nodup_singleton w)
      (fun v hv => by have heq : v = w := (by simpa using hv); exact heq ▸ htc.1) trivial
  refine ⟨hrooted, fun hn => ?_⟩
  obtain ⟨w, hw⟩ := (king_and_smith_nonempty hn T).2.2.1
  obtain ⟨P, _, hnd, hcov, hbp⟩ := hrooted (fun _ => True) w hw
  have hlen : P.length = n := by
    have hset : P.toFinset = Finset.univ := by
      ext x; simp [List.mem_toFinset, hcov x]
    have hcard := congrArg Finset.card hset
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  exact ⟨P, hnd, hlen, hbp⟩

/-! ## Section 4 (M4 & M5): Suschkewitsch Kernel = Smith Set, Directed Reset Threshold & Simple Target-Reset -/

/-- Reverse of a directed beating path starting at `w` synchronizes every vertex it covers
or dominates to `w`. -/
lemma runWord_reverse_beatPath {n : ℕ} (G : Digraph n) :
    ∀ (w : Fin n) (rest : List (Fin n)),
      IsBeatPath G (w :: rest) →
      ∀ x : Fin n, (x ∈ (w :: rest) ∨ ∃ d ∈ (w :: rest), G.beats d x = true) →
        runWord G x (w :: rest).reverse = w
  | w, [], _, x, hx => by
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, runWord_cons, runWord_nil, step]
    rcases hx with hm | ⟨d, hd, hdx⟩
    · have hxw : x = w := by simpa using hm
      rw [hxw, G.irrefl w]; rfl
    · have hdw : d = w := by simpa using hd
      rw [hdw] at hdx; rw [hdx]; rfl
  | w, u :: rest', ⟨hwu, hbp_tail⟩, x, hx => by
    rw [List.reverse_cons, runWord_append]
    by_cases htail : x ∈ (u :: rest') ∨ ∃ d ∈ (u :: rest'), G.beats d x = true
    · rw [runWord_reverse_beatPath G u rest' hbp_tail x htail]
      simp only [runWord_cons, runWord_nil, step, hwu]; rfl
    · have hunb : ∀ b ∈ (u :: rest').reverse, G.beats b x = false := by
        intro b hb
        have hb' := List.mem_reverse.mp hb
        exact Bool.eq_false_iff.mpr fun hbx => htail (Or.inr ⟨b, hb', hbx⟩)
      rw [runWord_unchanged_of_unbeaten G x hunb]
      simp only [runWord_cons, runWord_nil, step]
      rcases hx with hm | ⟨d, hd, hdx⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · rw [G.irrefl x]; rfl
        · exact absurd (Or.inl hm') htail
      · rcases List.mem_cons.mp hd with rfl | hd'
        · rw [hdx]; rfl
        · exact absurd (Or.inr ⟨d, hd', hdx⟩) htail

/-- Trajectory backtracking: if `S` contains `x` and all letters of `w`, then `runWord G x w`
reaches `x` inside `S`. -/
lemma runWord_eq_or_reachIn {n : ℕ} (G : Digraph n) (S : Fin n → Prop) :
    ∀ (w : List (Fin n)) (x : Fin n),
      (∀ b ∈ w, S b) → S x →
      ReachIn G S (runWord G x w) x
  | [], x, _, hxS => ReachIn.refl hxS
  | b :: rest, x, hwS, hxS => by
    rw [runWord_cons]
    have hbS : S b := hwS b (List.Mem.head _)
    have hrestS : ∀ c ∈ rest, S c := fun c hc => hwS c (List.Mem.tail _ hc)
    unfold step
    cases hbx : G.beats b x
    · exact runWord_eq_or_reachIn G S rest x hrestS hxS
    · have ih := runWord_eq_or_reachIn G S rest b hrestS hbS
      exact reachIn_trans ih (ReachIn.step hbS hbx (ReachIn.refl hxS))

/-- If `runWord G x w ≠ x`, then `runWord G x w ∈ w` and some letter of `w` beats `x`. -/
lemma runWord_ne_self_props {n : ℕ} (G : Digraph n) :
    ∀ (w : List (Fin n)) (x : Fin n),
      runWord G x w ≠ x →
      runWord G x w ∈ w ∧ ∃ d ∈ w, G.beats d x = true
  | [], _, hne => absurd rfl hne
  | b :: rest, x, hne => by
    rw [runWord_cons] at hne ⊢
    cases hbx : G.beats b x
    · have hst : step G x b = x := by unfold step; rw [hbx]; rfl
      rw [hst] at hne ⊢
      obtain ⟨hmem, d, hd, hdx⟩ := runWord_ne_self_props G rest x hne
      exact ⟨List.Mem.tail _ hmem, d, List.Mem.tail _ hd, hdx⟩
    · have hst : step G x b = b := by unfold step; rw [hbx]; rfl
      rw [hst] at hne ⊢
      refine ⟨?_, b, List.Mem.head _, hbx⟩
      by_cases hrb : runWord G b rest = b
      · rw [hrb]; exact List.Mem.head _
      · exact List.Mem.tail _ (runWord_ne_self_props G rest b hrb).1

/-- Core lower-bound lemma: the letter `Finset` `w.toFinset` of ANY synchronizing word `w`
targeting `target` is automatically a `target`-top-dominating set (in any digraph `G`). -/
lemma syncsTo_implies_topDomSet {n : ℕ} {G : Digraph n} {w : List (Fin n)} {target : Fin n}
    (hsync : SyncsTo G w target) : IsTopDomSet G target w.toFinset := by
  obtain ⟨hne, hall⟩ := hsync
  have htarget_mem : target ∈ w := by
    cases w with
    | nil => exact absurd rfl hne
    | cons b rest =>
      by_cases htb : target = b
      · rw [htb]; exact List.Mem.head _
      · have hrun := hall b
        have hne' : runWord G b (b :: rest) ≠ b := fun e => htb (hrun.symm.trans e)
        have hmem := (runWord_ne_self_props G (b :: rest) b hne').1
        rw [hrun] at hmem; exact hmem
  have htarget_fs : target ∈ w.toFinset := List.mem_toFinset.mpr htarget_mem
  refine ⟨⟨⟨target, htarget_fs⟩, fun x => ?_⟩, htarget_fs, fun u hu => ?_⟩
  · by_cases hxt : x = target
    · exact Or.inl (hxt ▸ htarget_fs)
    · have hne' : runWord G x w ≠ x := by rw [hall x]; exact fun e => hxt e.symm
      obtain ⟨d, hd, hdx⟩ := (runWord_ne_self_props G w x hne').2
      exact Or.inr ⟨d, List.mem_toFinset.mpr hd, hdx⟩
  · have hr := runWord_eq_or_reachIn G (fun z => z ∈ w.toFinset) w u
      (fun b hb => List.mem_toFinset.mpr hb) hu
    rw [hall u] at hr; exact hr

/-- Core upper-bound lemma: every `target`-top-dominating `Finset` `D` of a tournament `T`
yields a `List.Nodup` synchronizing word `ω` of length `D.card` targeting `target`. -/
lemma topDomSet_implies_nodup_syncsTo {n : ℕ} {T : Tournament n} {target : Fin n} {D : Finset (Fin n)}
    (htd : IsTopDomSet T.toDigraph target D) :
    ∃ ω : List (Fin n), ω.Nodup ∧ ω.length = D.card ∧ SyncsTo T.toDigraph ω target := by
  obtain ⟨⟨_, hDdom⟩, htc⟩ := htd
  obtain ⟨P, hPhd, hPnd, hPcov, hPbp⟩ := (ham_path_from_top_cycle_and_redei T).1 (fun x => x ∈ D) target htc
  cases P with
  | nil => cases hPhd
  | cons p0 prest =>
    have hp0 : p0 = target := by simpa using hPhd
    rw [hp0] at hPnd hPcov hPbp
    let ω := (target :: prest).reverse
    have hω_nd : ω.Nodup := List.nodup_reverse.mpr hPnd
    have hω_len : ω.length = D.card := by
      dsimp only [ω]; rw [List.length_reverse]
      have hset : (target :: prest).toFinset = D := by
        ext x; rw [List.mem_toFinset]; exact hPcov x
      have hcard := congrArg Finset.card hset
      rw [List.toFinset_card_of_nodup hPnd] at hcard
      exact hcard
    have hω_ne : ω ≠ [] := by
      dsimp only [ω]; rw [List.reverse_cons]; intro h0
      have := congrArg List.length h0; simp at this
    refine ⟨ω, hω_nd, hω_len, hω_ne, fun x => ?_⟩
    apply runWord_reverse_beatPath T.toDigraph target prest hPbp x
    rcases hDdom x with hxD | ⟨d, hdD, hdx⟩
    · exact Or.inl ((hPcov x).mpr hxD)
    · exact Or.inr ⟨d, (hPcov d).mpr hdD, hdx⟩

/-- Element of the transformation semigroup `M^+(G)` generated by nonempty amendment words. -/
def InTransSemigroup {n : ℕ} (G : Digraph n) (f : Fin n → Fin n) : Prop :=
  ∃ w : List (Fin n), w ≠ [] ∧ ∀ x : Fin n, f x = runWord G x w

/-- Right-action word composition `(f ∘_R g)(x) = g(f(x))` matching `x · (w1 ++ w2) = (x · w1) · w2`. -/
def compRight {n : ℕ} (f g : Fin n → Fin n) : Fin n → Fin n := fun x => g (f x)

/-- Left function composition `(f ∘_L g)(x) = f(g(x))` matching `R_{b_k} ∘ ... ∘ R_{b_1}`. -/
def compLeft {n : ℕ} (f g : Fin n → Fin n) : Fin n → Fin n := fun x => f (g x)

/-- Constant map `c_w(x) = w`. -/
def constMap {n : ℕ} (w : Fin n) : Fin n → Fin n := fun _ => w

/-- Two-sided ideal of `M^+(G)` (independent of left/right multiplication convention). -/
def IsTwoSidedIdeal {n : ℕ} (G : Digraph n) (I : (Fin n → Fin n) → Prop) : Prop :=
  (∀ f, I f → InTransSemigroup G f) ∧
  (∀ f g, I f → InTransSemigroup G g → I (compRight f g) ∧ I (compRight g f))

/-- **Main Theorem M4 (`suschkewitsch_kernel_eq_smith_set`)**:
For every nonempty finite tournament `T` (`n ≥ 1`):
1. `A(T)` is synchronizing (`∃ w, IsSyncWord T w`);
2. `IsSyncTarget T w ↔ InSmithSet T w`;
3. `K(T) = {c_w : w ∈ TC(T)}` is the unique minimal two-sided ideal (Suschkewitsch kernel) of `M^+(T)`;
4. Under right-action word composition `compRight`, `K(T)` is a right-zero semigroup
   (`compRight (constMap u) (constMap v) = constMap v`), while under left function composition
   `compLeft`, `K(T)` is a left-zero semigroup (`compLeft (constMap u) (constMap v) = constMap u`). -/
theorem suschkewitsch_kernel_eq_smith_set {n : ℕ} (hn : 1 ≤ n) (T : Tournament n) :
    (∃ w : List (Fin n), IsSyncWord T.toDigraph w) ∧
    (∀ target : Fin n, IsSyncTarget T.toDigraph target ↔ InSmithSet T.toDigraph target) ∧
    (let K : (Fin n → Fin n) → Prop := fun f => ∃ w : Fin n, InSmithSet T.toDigraph w ∧ f = constMap w;
     (∃ f, K f) ∧
     IsTwoSidedIdeal T.toDigraph K ∧
     (∀ I, IsTwoSidedIdeal T.toDigraph I → (∃ f, I f) → ∀ f, K f → I f)) ∧
    (∀ u v : Fin n,
      compRight (constMap u) (constMap v) = constMap v ∧
      compLeft  (constMap u) (constMap v) = constMap u) := by
  have htarget_iff : ∀ target : Fin n, IsSyncTarget T.toDigraph target ↔ InSmithSet T.toDigraph target := by
    intro target; constructor
    · rintro ⟨w, hsync⟩
      have htd := syncsTo_implies_topDomSet hsync
      refine ⟨trivial, fun u _ => ?_⟩
      rcases htd.1.2 u with huw | ⟨d, hdw, hdu⟩
      · exact reachIn_mono (fun _ _ => trivial) (htd.2.2 u huw)
      · exact reachIn_trans (reachIn_mono (fun _ _ => trivial) (htd.2.2 d hdw))
          (ReachIn.step trivial hdu (ReachIn.refl trivial))
    · intro hsm
      have htd : IsTopDomSet T.toDigraph target Finset.univ := by
        refine ⟨⟨⟨target, Finset.mem_univ _⟩, fun x => Or.inl (Finset.mem_univ x)⟩,
                Finset.mem_univ target, fun u _ => reachIn_mono (fun x _ => Finset.mem_univ x) (hsm.2 u trivial)⟩
      obtain ⟨ω, _, _, hsync⟩ := topDomSet_implies_nodup_syncsTo htd
      exact ⟨ω, hsync⟩
  obtain ⟨w0, hw0⟩ := (king_and_smith_nonempty hn T).2.2.1
  obtain ⟨ω0, hsync0⟩ := (htarget_iff w0).mpr hw0
  refine ⟨⟨ω0, w0, hsync0⟩, htarget_iff, ?_, fun u v => ⟨rfl, rfl⟩⟩
  dsimp only
  refine ⟨⟨constMap w0, w0, hw0, rfl⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro f ⟨w, hw, rfl⟩
      obtain ⟨ω, hne, hall⟩ := (htarget_iff w).mpr hw
      exact ⟨ω, hne, fun x => (hall x).symm⟩
    · rintro f g ⟨w, hw, rfl⟩ ⟨wg, hwg_ne, hwg⟩
      constructor
      · have hgw_sm : InSmithSet T.toDigraph (g w) := by
          obtain ⟨ω, hω_ne, hω_all⟩ := (htarget_iff w).mpr hw
          apply (htarget_iff (g w)).mp
          refine ⟨ω ++ wg, fun h0 => hω_ne (List.append_eq_nil_iff.mp h0).1, fun x => ?_⟩
          rw [runWord_append, hω_all x, ← hwg w]
        exact ⟨g w, hgw_sm, funext fun _ => rfl⟩
      · exact ⟨w, hw, funext fun _ => rfl⟩
  · rintro I ⟨_, hI_ideal⟩ ⟨g, hgI⟩ f ⟨w, hw, rfl⟩
    obtain ⟨ω, hω_ne, hω_all⟩ := (htarget_iff w).mpr hw
    have hc_in : InTransSemigroup T.toDigraph (constMap w) := ⟨ω, hω_ne, fun x => (hω_all x).symm⟩
    have hmul := (hI_ideal g (constMap w) hgI hc_in).1
    have heq : compRight g (constMap w) = constMap w := funext fun _ => rfl
    rw [heq] at hmul; exact hmul

/-- **Main Theorem M5a (`directed_reset_threshold_eq_top_dom`)**:
Exact characterization of the directed reset threshold `rt^+(T, w)`:
a synchronizing word of length `≤ k` targeting `w` exists iff a `w`-top-dominating `Finset`
`D` of cardinality `≤ k` exists. -/
theorem directed_reset_threshold_eq_top_dom {n : ℕ} (T : Tournament n) (w : Fin n) (k : ℕ) :
    (∃ ω : List (Fin n), ω.length ≤ k ∧ SyncsTo T.toDigraph ω w) ↔
    (∃ D : Finset (Fin n), D.card ≤ k ∧ IsTopDomSet T.toDigraph w D) := by
  constructor
  · rintro ⟨ω, hlen, hsync⟩
    exact ⟨ω.toFinset, Nat.le_trans (List.toFinset_card_le _) hlen, syncsTo_implies_topDomSet hsync⟩
  · rintro ⟨D, hlen, htd⟩
    obtain ⟨ω, _, hωlen, hsync⟩ := topDomSet_implies_nodup_syncsTo htd
    exact ⟨ω, hωlen ▸ hlen, hsync⟩

/-- **Main Theorem M5b (`shortest_target_reset_word_nodup` — Simple Target-Reset Theorem)**:
For every finite tournament `T`, every target `w : Fin n`, and every minimum-length synchronizing
word `ω` targeting `w`:
1. `ω` is strictly duplicate-free (`ω.Nodup`);
2. `ω.length ≤ n`;
3. Whenever `2 ≤ n`, the last letter of `ω` is `w`. -/
theorem shortest_target_reset_word_nodup {n : ℕ} (T : Tournament n) (w : Fin n)
    (ω : List (Fin n)) (hsync : SyncsTo T.toDigraph ω w)
    (hmin : ∀ ω' : List (Fin n), SyncsTo T.toDigraph ω' w → ω.length ≤ ω'.length) :
    ω.Nodup ∧ ω.length ≤ n ∧ (2 ≤ n → ω.getLast hsync.1 = w) := by
  have hnd : ω.Nodup := by
    by_contra hnot
    have htd := syncsTo_implies_topDomSet hsync
    obtain ⟨ω', _, hlen', hsync'⟩ := topDomSet_implies_nodup_syncsTo htd
    have hlt : ω.toFinset.card < ω.length := by
      rw [List.card_toFinset]
      have hnot_le : ¬ ω.length ≤ ω.dedup.length := fun hle => hnot (List.nodup_iff_le_length_dedup.mpr hle)
      omega
    have hge := hmin ω' hsync'
    omega
  have hlen_le_n : ω.length ≤ n := by
    have hcard : ω.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨hnd, hlen_le_n, fun hn2 => ?_⟩
  have hsplit : ∃ pref last, ω = pref ++ [last] := by
    cases hrev : ω.reverse with
    | nil =>
      have : ω = [] := by
        have := congrArg List.reverse hrev
        simpa using this
      exact absurd this hsync.1
    | cons last rpref =>
      refine ⟨rpref.reverse, last, ?_⟩
      have := congrArg List.reverse hrev
      simpa using this
  obtain ⟨pref, last, hω_eq⟩ := hsplit
  have hlast_eq : ω.getLast hsync.1 = last := by simp [hω_eq]
  rw [hlast_eq]
  by_cases hlw : last = w
  · exact hlw
  · exfalso
    have hpref_all : ∀ x : Fin n, runWord T.toDigraph x pref = w := by
      intro x
      have hx := hsync.2 x
      rw [hω_eq, runWord_append, runWord_cons, runWord_nil] at hx
      unfold step at hx
      cases hbl : T.beats last (runWord T.toDigraph x pref)
      · rw [hbl] at hx; exact hx
      · rw [hbl] at hx; exact absurd hx hlw
    cases pref with
    | nil =>
      have h0 : (⟨0, by omega⟩ : Fin n) = w := hpref_all ⟨0, by omega⟩
      have h1 : (⟨1, by omega⟩ : Fin n) = w := hpref_all ⟨1, by omega⟩
      have heq : (⟨0, by omega⟩ : Fin n).val = (⟨1, by omega⟩ : Fin n).val :=
        congrArg Fin.val (h0.trans h1.symm)
      dsimp only at heq; omega
    | cons p0 prest =>
      have hsync_p : SyncsTo T.toDigraph (p0 :: prest) w := ⟨List.cons_ne_nil _ _, hpref_all⟩
      have hge := hmin (p0 :: prest) hsync_p
      rw [hω_eq, List.length_append] at hge; simp at hge

/-! ## Section 5 (M6 & M7): Global Reset = Domination Number, Megiddo–Vishkin Bound & Uncovered Set Gap -/

/-- **Main Theorem M6a (`reset_threshold_eq_domination_number`)**:
For every finite tournament `T`, the global nonempty reset threshold `rt^+(A(T))` equals the
domination number `γ(T)` identically. -/
theorem reset_threshold_eq_domination_number {n : ℕ} (T : Tournament n) (k : ℕ) :
    (∃ ω : List (Fin n), ω.length ≤ k ∧ IsSyncWord T.toDigraph ω) ↔
    (∃ D : Finset (Fin n), D.card ≤ k ∧ IsDomSet T.toDigraph D) := by
  constructor
  · rintro ⟨ω, hlen, target, hsync⟩
    exact ⟨ω.toFinset, Nat.le_trans (List.toFinset_card_le _) hlen, (syncsTo_implies_topDomSet hsync).1⟩
  · rintro ⟨D, hlen, hDne, hDdom⟩
    obtain ⟨w, htc⟩ := exists_topCycle_in_subtournament T hDne
    obtain ⟨ω, _, hωlen, hsync⟩ := topDomSet_implies_nodup_syncsTo ⟨⟨hDne, hDdom⟩, htc⟩
    exact ⟨ω, hωlen ▸ hlen, w, hsync⟩

/-- Recursive Megiddo–Vishkin halving lemma on any nonempty `S : Finset (Fin n)`:
there exists a nonempty `D : Finset (Fin n)` dominating `S` with `2 ^ D.card ≤ S.card + 1`. -/
lemma exists_domSet_log_bound_on {n : ℕ} (T : Tournament n) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card ≤ m → S.Nonempty →
      ∃ D : Finset (Fin n), D.Nonempty ∧ 2 ^ D.card ≤ S.card + 1 ∧
        (∀ x ∈ S, x ∈ D ∨ ∃ d ∈ D, T.beats d x = true) := by
  intro m; induction m with
  | zero =>
    intro S hcard hne
    have hpos := Finset.Nonempty.card_pos hne
    omega
  | succ m ih =>
    intro S hcard hne
    obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image S (outDegIn T.toDigraph S) hne
    have hsum_le : (∑ u ∈ S, outDegIn T.toDigraph S u) ≤ S.card * outDegIn T.toDigraph S v := by
      calc (∑ u ∈ S, outDegIn T.toDigraph S u)
          ≤ ∑ _u ∈ S, outDegIn T.toDigraph S v := Finset.sum_le_sum fun u hu => hmax u hu
        _ = S.card * outDegIn T.toDigraph S v := by simp
    have h2sum := two_mul_sumOutDeg T S
    have h2deg : S.card - 1 ≤ 2 * outDegIn T.toDigraph S v := by
      have h1 : S.card * (S.card - 1) ≤ S.card * (2 * outDegIn T.toDigraph S v) := by
        calc S.card * (S.card - 1)
            = 2 * ∑ u ∈ S, outDegIn T.toDigraph S u := h2sum.symm
          _ ≤ 2 * (S.card * outDegIn T.toDigraph S v) := Nat.mul_le_mul_left 2 hsum_le
          _ = S.card * (2 * outDegIn T.toDigraph S v) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2 S.card, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left h1 (Finset.Nonempty.card_pos hne)
    let R : Finset (Fin n) := S.filter fun u => ¬ (u = v ∨ T.beats v u = true)
    have hcov_eq : (S.filter fun u => u = v ∨ T.beats v u = true) =
        insert v (S.filter fun u => T.beats v u = true) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huS, rfl | hvu⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨huS, hvu⟩
      · rintro (rfl | ⟨huS, hvu⟩)
        · exact ⟨hvS, Or.inl rfl⟩
        · exact ⟨huS, Or.inr hvu⟩
    have hv_not_out : v ∉ S.filter fun u => T.beats v u = true := by
      intro hm; have hvv := (Finset.mem_filter.mp hm).2
      rw [T.irrefl v] at hvv; cases hvv
    have hR_card : R.card + 1 + outDegIn T.toDigraph S v = S.card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => u = v ∨ T.beats v u = true)
      rw [hcov_eq, Finset.card_insert_of_notMem hv_not_out] at hpart
      dsimp only [R, outDegIn] at hpart ⊢
      omega
    by_cases hRne : R.Nonempty
    · have hR_le_m : R.card ≤ m := by omega
      obtain ⟨D', _, hpow', hdom'⟩ := ih R hR_le_m hRne
      refine ⟨insert v D', Finset.insert_nonempty v D', ?_, fun x hxS => ?_⟩
      · have hins_le : (insert v D').card ≤ D'.card + 1 := Finset.card_insert_le v D'
        have hpow_le : 2 ^ (insert v D').card ≤ 2 ^ (D'.card + 1) := Nat.pow_le_pow_right (by omega) hins_le
        rw [Nat.pow_succ] at hpow_le
        have h2R : 2 * (R.card + 1) ≤ S.card + 1 := by omega
        have := Nat.mul_le_mul_right 2 hpow'
        omega
      · by_cases hxv : x = v
        · exact Or.inl (hxv ▸ Finset.mem_insert_self v D')
        · by_cases hvx : T.beats v x = true
          · exact Or.inr ⟨v, Finset.mem_insert_self v D', hvx⟩
          · have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hxS, fun h => h.elim hxv hvx⟩
            rcases hdom' x hxR with hxD' | ⟨d, hdD', hdx⟩
            · exact Or.inl (Finset.mem_insert_of_mem hxD')
            · exact Or.inr ⟨d, Finset.mem_insert_of_mem hdD', hdx⟩
    · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
      refine ⟨{v}, Finset.singleton_nonempty v, ?_, fun x hxS => ?_⟩
      · have hpos := Finset.Nonempty.card_pos hne
        simp; omega
      · by_cases hxv : x = v
        · exact Or.inl (hxv ▸ Finset.mem_singleton_self v)
        · by_cases hvx : T.beats v x = true
          · exact Or.inr ⟨v, Finset.mem_singleton_self v, hvx⟩
          · exfalso
            have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hxS, fun h => h.elim hxv hvx⟩
            rw [hR0] at hxR; exact Finset.notMem_empty x hxR

/-- **Main Theorem M6b (`megiddo_vishkin_log_bound`)**:
Every nonempty finite tournament `T` (`n ≥ 1`) admits a nonempty synchronizing word `ω`
satisfying BOTH the exact integer power bound `2 ^ ω.length ≤ n + 1` AND the explicit Mathlib
logarithm corollary `ω.length ≤ Nat.log 2 (n + 1)` (via `Nat.le_log_of_pow_le`). -/
theorem megiddo_vishkin_log_bound {n : ℕ} (hn : 1 ≤ n) (T : Tournament n) :
    ∃ ω : List (Fin n), IsSyncWord T.toDigraph ω ∧
      2 ^ ω.length ≤ n + 1 ∧ ω.length ≤ Nat.log 2 (n + 1) := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨D, hDne, hpow, hdom⟩ := exists_domSet_log_bound_on T n Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]) huniv_ne
  rw [Finset.card_univ, Fintype.card_fin] at hpow
  have hDdom : IsDomSet T.toDigraph D := ⟨hDne, fun x => hdom x (Finset.mem_univ x)⟩
  obtain ⟨ω, hlen, hsync⟩ := (reset_threshold_eq_domination_number T D.card).mpr ⟨D, le_refl _, hDdom⟩
  have hpow_ω : 2 ^ ω.length ≤ n + 1 := Nat.le_trans (Nat.pow_le_pow_right (by omega) hlen) hpow
  exact ⟨ω, hsync, hpow_ω, Nat.le_log_of_pow_le (by decide : 1 < 2) hpow_ω⟩

/-- **Main Theorem M7 (`uncovered_set_reset_gap_le_two`)**:
1. For every `w ∈ UC(T)` (Uncovered Set) and every dominating `Finset D`, there exists a
   synchronizing word targeting `w` of length `≤ D.card + 2` (hence `rt^+(T, w) ≤ γ(T) + 2`);
2. If `w` is a Condorcet winner (`∀ u ≠ w, T.beats w u = true`), then `[w]` synchronizes in length `1`. -/
theorem uncovered_set_reset_gap_le_two {n : ℕ} (T : Tournament n) (w : Fin n) :
    (InUncoveredSet T.toDigraph w →
      ∀ D : Finset (Fin n), IsDomSet T.toDigraph D →
        ∃ ω : List (Fin n), ω.length ≤ D.card + 2 ∧ SyncsTo T.toDigraph ω w) ∧
    ((∀ u : Fin n, u ≠ w → T.beats w u = true) → SyncsTo T.toDigraph [w] w) := by
  constructor
  · intro huc D ⟨hDne, hDdom⟩
    obtain ⟨u, htc_u⟩ := exists_topCycle_in_subtournament T hDne
    rcases huc u with huw | hwu | ⟨z, hwz, hzu⟩
    · rw [huw] at htc_u
      obtain ⟨ω, _, hlen, hsync⟩ := topDomSet_implies_nodup_syncsTo ⟨⟨hDne, hDdom⟩, htc_u⟩
      exact ⟨ω, by omega, hsync⟩
    · have htd : IsTopDomSet T.toDigraph w (insert w D) := by
        refine ⟨⟨Finset.insert_nonempty w D, fun x => ?_⟩, Finset.mem_insert_self w D, fun y hy => ?_⟩
        · rcases hDdom x with hx | ⟨d, hd, hdx⟩
          · exact Or.inl (Finset.mem_insert_of_mem hx)
          · exact Or.inr ⟨d, Finset.mem_insert_of_mem hd, hdx⟩
        · rcases Finset.mem_insert.mp hy with hyw | hyD
          · rw [hyw]; exact ReachIn.refl (Finset.mem_insert_self w D)
          · exact ReachIn.step (Finset.mem_insert_self w D) hwu
              (reachIn_mono (fun v hv => Finset.mem_insert_of_mem hv) (htc_u.2 y hyD))
      obtain ⟨ω, _, hlen, hsync⟩ := topDomSet_implies_nodup_syncsTo htd
      have hcard := Finset.card_insert_le w D
      exact ⟨ω, by omega, hsync⟩
    · have htd : IsTopDomSet T.toDigraph w (insert w (insert z D)) := by
        refine ⟨⟨Finset.insert_nonempty w _, fun x => ?_⟩, Finset.mem_insert_self w _, fun y hy => ?_⟩
        · rcases hDdom x with hx | ⟨d, hd, hdx⟩
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
          · exact Or.inr ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd), hdx⟩
        · rcases Finset.mem_insert.mp hy with hyw | hy1
          · rw [hyw]; exact ReachIn.refl (Finset.mem_insert_self w _)
          · rcases Finset.mem_insert.mp hy1 with hyz | hyD
            · rw [hyz]; exact ReachIn.step (Finset.mem_insert_self w _) hwz
                (ReachIn.refl (Finset.mem_insert_of_mem (Finset.mem_insert_self z D)))
            · exact ReachIn.step (Finset.mem_insert_self w _) hwz
                (ReachIn.step (Finset.mem_insert_of_mem (Finset.mem_insert_self z D)) hzu
                  (reachIn_mono (fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (htc_u.2 y hyD)))
      obtain ⟨ω, _, hlen, hsync⟩ := topDomSet_implies_nodup_syncsTo htd
      have hcard1 := Finset.card_insert_le w (insert z D)
      have hcard2 := Finset.card_insert_le z D
      exact ⟨ω, by omega, hsync⟩
  · intro hcw
    refine ⟨List.cons_ne_nil _ _, fun x => ?_⟩
    simp only [runWord_cons, runWord_nil, step]
    by_cases hxw : x = w
    · rw [hxw, T.irrefl w]; rfl
    · rw [hcw x hxw]; rfl

/-! ## Section 6 (M8 & M9): Tightness Witnesses (`QR_7`, `QR_7 + 7`) & Boundary Failures -/

/-- Paley tournament `QR_7`: `i ≻ j` iff `(j - i) mod 7 ∈ {1, 2, 4}`. -/
def qr7Beats (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 1 || d == 2 || d == 4

/-- The Paley 7-tournament `QR_7`. -/
def qr7 : Tournament 7 where
  beats := qr7Beats
  irrefl := by decide
  asym := by decide
  complete := by decide

/-- Extended tournament `QR_7 + 7` on `Fin 8`:
vertices `0..6` induce `QR_7`, while `7` beats ONLY `0` and loses to `1..6`. -/
def qr7ExtBeats (i j : Fin 8) : Bool :=
  if h1 : i.val < 7 then
    if h2 : j.val < 7 then qr7Beats ⟨i.val, h1⟩ ⟨j.val, h2⟩
    else i.val != 0
  else
    j.val == 0

/-- The 8-vertex tournament `QR_7 + 7`. -/
def qr7Ext : Tournament 8 where
  beats := qr7ExtBeats
  irrefl := by decide
  asym := by decide
  complete := by decide

/-- **Main Theorem M8 (`paley_qr7_tight_witness_and_directed_gap`)**:
1. **Exact Megiddo–Vishkin Tightness on `QR_7` (`n = 7`)**:
   `TC(QR_7) = Fin 7`, `[2, 1, 0]` syncs to `0` in length `3` (exact `2^3 = 7 + 1`),
   and no word of length `≤ 2` synchronizes `QR_7` (`rt^+(QR_7) = γ(QR_7) = 3`).
2. **Strict Directed Gap on `QR_7 + 7` (`n = 8`)**:
   `7 ∈ TC(QR_7 + 7)`, global `rt^+(QR_7 + 7) = 3` (`[2, 1, 0]` syncs to `0`, no length `≤ 2` sync word),
   yet directed `rt^+(QR_7 + 7, 7) = 4 > 3` (`[1, 2, 0, 7]` syncs to `7`, no length `≤ 3` word syncs to `7`).
3. **Formal Mechanism Witness (`{1, 2, 7}`)**:
   `D127 = {1, 2, 7}` IS a 3-element dominating set of `QR_7 + 7` containing `7`, yet
   `7 ∉ TC((QR_7 + 7)[{1, 2, 7}])` — formally demonstrating why mere membership in a minimum
   dominating set does not suffice without the induced top-cycle condition! -/
theorem paley_qr7_tight_witness_and_directed_gap :
    (∀ w : Fin 7, InSmithSet qr7.toDigraph w) ∧
    SyncsTo qr7.toDigraph [2, 1, 0] 0 ∧
    (∀ w : List (Fin 7), w.length ≤ 2 → ¬ IsSyncWord qr7.toDigraph w) ∧
    InSmithSet qr7Ext.toDigraph 7 ∧
    SyncsTo qr7Ext.toDigraph [2, 1, 0] 0 ∧
    (∀ w : List (Fin 8), w.length ≤ 2 → ¬ IsSyncWord qr7Ext.toDigraph w) ∧
    SyncsTo qr7Ext.toDigraph [1, 2, 0, 7] 7 ∧
    (∀ w : List (Fin 8), w.length ≤ 3 → ¬ SyncsTo qr7Ext.toDigraph w 7) ∧
    (let D127 : Finset (Fin 8) := {1, 2, 7};
     D127.card = 3 ∧ IsDomSet qr7Ext.toDigraph D127 ∧ (7 : Fin 8) ∈ D127 ∧
     ¬ InTopCycleIn qr7Ext.toDigraph (fun x => x ∈ D127) 7) := by
  have hqr7_uc : ∀ w : Fin 7, InUncoveredSet qr7.toDigraph w := by
    have hdec : ∀ w u : Fin 7, u = w ∨ qr7Beats w u = true ∨
        ∃ z : Fin 7, qr7Beats w z = true ∧ qr7Beats z u = true := by decide
    exact hdec
  have hqr7_sm : ∀ w : Fin 7, InSmithSet qr7.toDigraph w := fun w =>
    (king_and_smith_nonempty (by omega) qr7).2.1 w (hqr7_uc w)
  have hqr7_sync3 : SyncsTo qr7.toDigraph [2, 1, 0] 0 :=
    ⟨List.cons_ne_nil _ _, by decide⟩
  have hqr7_no2 : ∀ w : List (Fin 7), w.length ≤ 2 → ¬ IsSyncWord qr7.toDigraph w := by
    have hno_dom2 : ∀ a b : Fin 7, ∃ x : Fin 7, x ≠ a ∧ x ≠ b ∧
        qr7.beats a x = false ∧ qr7.beats b x = false := by decide
    intro w hlen ⟨target, hsync⟩
    have hdom := (syncsTo_implies_topDomSet hsync).1
    cases w with
    | nil => exact hsync.1 rfl
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨x, hxa, _, hax, _⟩ := hno_dom2 a a
        rcases hdom.2 x with hx | ⟨d, hd, hdx⟩
        · exact hxa (by simpa [List.mem_toFinset] using hx)
        · have hda : d = a := by simpa [List.mem_toFinset] using hd
          rw [hda] at hdx; rw [hdx] at hax; cases hax
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          obtain ⟨x, hxa, hxb, hax, hbx⟩ := hno_dom2 a b
          rcases hdom.2 x with hx | ⟨d, hd, hdx⟩
          · rcases (by simpa [List.mem_toFinset] using hx : x = a ∨ x = b) with rfl | rfl
            · exact hxa rfl
            · exact hxb rfl
          · rcases (by simpa [List.mem_toFinset] using hd : d = a ∨ d = b) with rfl | rfl
            · rw [hdx] at hax; cases hax
            · rw [hdx] at hbx; cases hbx
        | cons _ _ => simp at hlen
  have hext_7_sm : InSmithSet qr7Ext.toDigraph 7 := by
    refine ⟨trivial, fun u _ => ?_⟩
    by_cases hu7 : u = 7
    · rw [hu7]; exact ReachIn.refl trivial
    · have h70 : qr7Ext.beats 7 0 = true := by decide
      have h0u : ∀ u : Fin 8, u ≠ 7 →
          u = 0 ∨ qr7Ext.beats 0 u = true ∨
          ∃ z : Fin 8, qr7Ext.beats 0 z = true ∧ qr7Ext.beats z u = true := by decide
      rcases h0u u hu7 with rfl | h0u_t | ⟨z, h0z, hzu⟩
      · exact ReachIn.step trivial h70 (ReachIn.refl trivial)
      · exact ReachIn.step trivial h70 (ReachIn.step trivial h0u_t (ReachIn.refl trivial))
      · exact ReachIn.step trivial h70 (ReachIn.step trivial h0z (ReachIn.step trivial hzu (ReachIn.refl trivial)))
  have hext_sync3 : SyncsTo qr7Ext.toDigraph [2, 1, 0] 0 :=
    ⟨List.cons_ne_nil _ _, by decide⟩
  have hext_no2 : ∀ w : List (Fin 8), w.length ≤ 2 → ¬ IsSyncWord qr7Ext.toDigraph w := by
    have hno_dom2 : ∀ a b : Fin 8, ∃ x : Fin 8, x ≠ a ∧ x ≠ b ∧
        qr7Ext.beats a x = false ∧ qr7Ext.beats b x = false := by decide
    intro w hlen ⟨target, hsync⟩
    have hdom := (syncsTo_implies_topDomSet hsync).1
    cases w with
    | nil => exact hsync.1 rfl
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨x, hxa, _, hax, _⟩ := hno_dom2 a a
        rcases hdom.2 x with hx | ⟨d, hd, hdx⟩
        · exact hxa (by simpa [List.mem_toFinset] using hx)
        · have hda : d = a := by simpa [List.mem_toFinset] using hd
          rw [hda] at hdx; rw [hdx] at hax; cases hax
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          obtain ⟨x, hxa, hxb, hax, hbx⟩ := hno_dom2 a b
          rcases hdom.2 x with hx | ⟨d, hd, hdx⟩
          · rcases (by simpa [List.mem_toFinset] using hx : x = a ∨ x = b) with rfl | rfl
            · exact hxa rfl
            · exact hxb rfl
          · rcases (by simpa [List.mem_toFinset] using hd : d = a ∨ d = b) with rfl | rfl
            · rw [hdx] at hax; cases hax
            · rw [hdx] at hbx; cases hbx
        | cons _ _ => simp at hlen
  have hext_sync4_7 : SyncsTo qr7Ext.toDigraph [1, 2, 0, 7] 7 :=
    ⟨List.cons_ne_nil _ _, by decide⟩
  have h7_only0 : ∀ y : Fin 8, qr7Ext.beats 7 y = true → y = 0 := by decide
  have hext_no3_7 : ∀ w : List (Fin 8), w.length ≤ 3 → ¬ SyncsTo qr7Ext.toDigraph w 7 := by
    have hno_dom_07a : ∀ a : Fin 8, ∃ x : Fin 8, x ≠ 0 ∧ x ≠ a ∧ x ≠ 7 ∧
        qr7Ext.beats 0 x = false ∧ qr7Ext.beats a x = false ∧
        qr7Ext.beats 7 x = false := by decide
    intro w hlen hsync
    have htd := syncsTo_implies_topDomSet hsync
    have h7mem : (7 : Fin 8) ∈ w := List.mem_toFinset.mp htd.2.1
    have h0mem : (0 : Fin 8) ∈ w := by
      have hex_ne7 : ∃ u ∈ w.toFinset, u ≠ (7 : Fin 8) := by
        by_contra hno
        have h1 := htd.1.2 1
        rcases h1 with hm1 | ⟨d, hd, hd1⟩
        · exact hno ⟨1, hm1, by decide⟩
        · have hd7 : d = 7 := by by_contra hne; exact hno ⟨d, hd, hne⟩
          rw [hd7] at hd1; revert hd1; decide
      obtain ⟨u, huw, hune7⟩ := hex_ne7
      have hr : ReachIn qr7Ext.toDigraph (fun z => z ∈ w.toFinset) 7 u := htd.2.2 u huw
      cases hr with
      | refl _ => exact absurd rfl hune7
      | step _ h7y hrest =>
        rename_i y _
        have hy0 : y = 0 := h7_only0 y h7y
        have hyw : y ∈ w.toFinset := by
          cases hrest with
          | refl hm => exact hm
          | step hm _ _ => exact hm
        exact List.mem_toFinset.mp (hy0 ▸ hyw)
    have hex_a : ∃ a : Fin 8, ∀ d ∈ w.toFinset, d = 0 ∨ d = a ∨ d = 7 := by
      cases w with
      | nil => cases h7mem
      | cons c1 r1 =>
        cases r1 with
        | nil => exact ⟨c1, fun d hd => Or.inr (Or.inl (by simpa [List.mem_toFinset] using hd))⟩
        | cons c2 r2 =>
          cases r2 with
          | nil =>
            have hmem12 : ∀ d ∈ ([c1, c2] : List (Fin 8)), d = c1 ∨ d = c2 := by simp
            rcases hmem12 _ h7mem with h7c1 | h7c2
            · refine ⟨c2, fun d hd => ?_⟩
              rcases hmem12 d (List.mem_toFinset.mp hd) with rfl | rfl
              · exact Or.inr (Or.inr h7c1.symm)
              · exact Or.inr (Or.inl rfl)
            · refine ⟨c1, fun d hd => ?_⟩
              rcases hmem12 d (List.mem_toFinset.mp hd) with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr h7c2.symm)
          | cons c3 r3 =>
            cases r3 with
            | nil =>
              have hmem123 : ∀ d ∈ ([c1, c2, c3] : List (Fin 8)), d = c1 ∨ d = c2 ∨ d = c3 := by simp
              have h07 : (0 : Fin 8) ≠ 7 := by decide
              rcases hmem123 _ h0mem with h01 | h02 | h03 <;>
              rcases hmem123 _ h7mem with h71 | h72 | h73
              · exact absurd (h01.trans h71.symm) h07
              · exact ⟨c3, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inl h01.symm | exact Or.inr (Or.inr h72.symm) | exact Or.inr (Or.inl rfl)⟩
              · exact ⟨c2, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inl h01.symm | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr h73.symm)⟩
              · exact ⟨c3, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inr (Or.inr h71.symm) | exact Or.inl h02.symm | exact Or.inr (Or.inl rfl)⟩
              · exact absurd (h02.trans h72.symm) h07
              · exact ⟨c1, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inr (Or.inl rfl) | exact Or.inl h02.symm | exact Or.inr (Or.inr h73.symm)⟩
              · exact ⟨c2, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inr (Or.inr h71.symm) | exact Or.inr (Or.inl rfl) | exact Or.inl h03.symm⟩
              · exact ⟨c1, fun d hd => by rcases hmem123 d (List.mem_toFinset.mp hd) with rfl | rfl | rfl <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr h72.symm) | exact Or.inl h03.symm⟩
              · exact absurd (h03.trans h73.symm) h07
            | cons _ _ => simp at hlen
    obtain ⟨a, ha⟩ := hex_a
    obtain ⟨x, hx0, hxa, hx7, h0x, hax, h7x⟩ := hno_dom_07a a
    rcases htd.1.2 x with hx | ⟨d, hd, hdx⟩
    · rcases ha x hx with rfl | rfl | rfl
      · exact hx0 rfl
      · exact hxa rfl
      · exact hx7 rfl
    · rcases ha d hd with rfl | rfl | rfl
      · rw [hdx] at h0x; cases h0x
      · rw [hdx] at hax; cases hax
      · rw [hdx] at h7x; cases h7x
  -- Formal verification of the `{1, 2, 7}` mechanism witness!
  have hD127 : let D127 : Finset (Fin 8) := {1, 2, 7};
      D127.card = 3 ∧ IsDomSet qr7Ext.toDigraph D127 ∧ (7 : Fin 8) ∈ D127 ∧
      ¬ InTopCycleIn qr7Ext.toDigraph (fun x => x ∈ D127) 7 := by
    dsimp only
    refine ⟨by decide, ⟨by decide, fun x => ?_⟩, by decide, ?_⟩
    · fin_cases x <;> decide
    · intro htc
      have h1in : (1 : Fin 8) ∈ ({1, 2, 7} : Finset (Fin 8)) := by decide
      have hr := htc.2 1 h1in
      cases hr with
      | step _ h7y hrest =>
        rename_i y _
        have hy0 : y = 0 := h7_only0 y h7y
        have hy_in : y ∈ ({1, 2, 7} : Finset (Fin 8)) := by
          cases hrest with
          | refl hm => exact hm
          | step hm _ _ => exact hm
        rw [hy0] at hy_in
        revert hy_in; decide
  exact ⟨hqr7_sm, hqr7_sync3, hqr7_no2, hext_7_sm, hext_sync3, hext_no2, hext_sync4_7, hext_no3_7, hD127⟩

/-- 3-vertex weak tie digraph: `0 ≻ 1`, while `2` ties with both `0` and `1`. -/
def weakTie3 : Digraph 3 where
  beats i j := i.val == 0 && j.val == 1
  irrefl := by decide

/-- Incomplete directed 4-cycle `C_4`: `0 ≻ 1 ≻ 2 ≻ 3 ≻ 0`. -/
def cycleC4 : Digraph 4 where
  beats i j := (i.val + 1) % 4 == j.val
  irrefl := by decide

/-- Condorcet 3-cycle `C_3`: `0 ≻ 1 ≻ 2 ≻ 0`. -/
def cycleC3 : Tournament 3 where
  beats i j := (i.val + 1) % 3 == j.val
  irrefl := by decide
  asym := by decide
  complete := by decide

/-- **Main Theorem M9 (`boundary_failures_weak_and_incomplete`)**:
1. **Weak-tournament tie boundary**: `weakTie3` is unsynchronizable (no word of any length syncs it).
2. **Incomplete supermajority boundary (`C_4`)**: `{0, 2}` dominates `C_4` (`card = 2`), yet no word
   of length `≤ 2` synchronizes `A(C_4)`, while `[2, 1, 0]` synchronizes `C_4` to `0` (`rt^+(C_4) = 3 > 2`).
3. **Non-endomorphism boundary (`C_3`)**: on `C_3`, `1 ≻ 2` yet `step C_3 2 0 ≻ step C_3 1 0`,
   proving `R_0` reverses beating edges and is not a tournament endomorphism. -/
theorem boundary_failures_weak_and_incomplete :
    (∀ w : List (Fin 3), ¬ IsSyncWord weakTie3 w) ∧
    (IsDomSet cycleC4 {0, 2} ∧ ({0, 2} : Finset (Fin 4)).card = 2) ∧
    (∀ w : List (Fin 4), w.length ≤ 2 → ¬ IsSyncWord cycleC4 w) ∧
    SyncsTo cycleC4 [2, 1, 0] 0 ∧
    (cycleC3.beats 1 2 = true ∧
     cycleC3.beats (step cycleC3.toDigraph 1 0) (step cycleC3.toDigraph 2 0) = false ∧
     cycleC3.beats (step cycleC3.toDigraph 2 0) (step cycleC3.toDigraph 1 0) = true) := by
  have hweak_no : ∀ w : List (Fin 3), ¬ IsSyncWord weakTie3 w := by
    have h0b : ∀ b : Fin 3, weakTie3.beats b 0 = false := by decide
    have h2b : ∀ b : Fin 3, weakTie3.beats b 2 = false := by decide
    have hfix0 : ∀ w : List (Fin 3), runWord weakTie3 0 w = 0 :=
      fun w => runWord_unchanged_of_unbeaten weakTie3 0 fun b _ => h0b b
    have hfix2 : ∀ w : List (Fin 3), runWord weakTie3 2 w = 2 :=
      fun w => runWord_unchanged_of_unbeaten weakTie3 2 fun b _ => h2b b
    intro w ⟨target, _, hall⟩
    have heq : (0 : Fin 3) = 2 := ((hfix0 w).symm.trans (hall 0)).trans ((hfix2 w).symm.trans (hall 2)).symm
    revert heq; decide
  have hc4_dom : IsDomSet cycleC4 {0, 2} ∧ ({0, 2} : Finset (Fin 4)).card = 2 := by
    refine ⟨⟨by decide, fun x => ?_⟩, by decide⟩
    fin_cases x <;> decide
  have hc4_no2 : ∀ w : List (Fin 4), w.length ≤ 2 → ¬ IsSyncWord cycleC4 w := by
    have hno1 : ∀ a : Fin 4, ∃ x y : Fin 4, runWord cycleC4 x [a] ≠ runWord cycleC4 y [a] := by decide
    have hno2 : ∀ a b : Fin 4, ∃ x y : Fin 4, runWord cycleC4 x [a, b] ≠ runWord cycleC4 y [a, b] := by decide
    intro w hlen ⟨target, hne, hall⟩
    cases w with
    | nil => exact hne rfl
    | cons a rest =>
      cases rest with
      | nil =>
        obtain ⟨x, y, hxy⟩ := hno1 a
        exact hxy ((hall x).trans (hall y).symm)
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          obtain ⟨x, y, hxy⟩ := hno2 a b
          exact hxy ((hall x).trans (hall y).symm)
        | cons _ _ => simp at hlen
  have hc4_sync3 : SyncsTo cycleC4 [2, 1, 0] 0 := ⟨List.cons_ne_nil _ _, by decide⟩
  exact ⟨hweak_no, hc4_dom, hc4_no2, hc4_sync3, by decide, by decide, by decide⟩

end TournamentAmendmentDFA
