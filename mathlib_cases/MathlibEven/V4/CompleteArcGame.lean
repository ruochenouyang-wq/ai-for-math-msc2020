module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped Matrix

/-!
# The Complete-Arc Impartial Game on Finite Planes and Linear Spaces (`51E21 → 91A46`)

This Mathlib-native v4.0 module (`R20`, Case `51-2`) formalizes the impartial normal-play
**complete-arc game** (equivalently, generalized `Nofil` beyond Steiner triple systems) on
arbitrary finite linear spaces `FinLinSpace n`, finite affine planes `AG(2, K)`, finite
projective planes `PG(2, K)` (bridged explicitly to Mathlib's `Projectivization K (Fin 3 → K)`),
punctured Fano planes, both non-isomorphic `STS(13)` Steiner triple systems, and complete graphs
`K_n`:

1. `arc_game_well_founded_sprague_grundy_and_parity_lock` (`M1`)
2. `involutive_collineation_pairing_theorem` (`M2`)
3. `all_finite_affine_planes_p2_wins` (`M3`)
4. `all_even_order_projective_planes_elation_p2_wins` (`M4`)
5. `odd_projective_harmonic_obstruction_and_small_p2_rigidity` (`M5`)
6. `ag25_desargues_involution_move4_dichotomy` (`M6`)
7. `punctured_fano_sharp_p2_vs_p1_transition` (`M7`)
8. `cyclic_sts13_no_involution_p1_wins` (`M8`)
9. `noncyclic_sts13_involution_axis_obstruction_p1_wins` (`M9`)
10. `complete_arc_game_sharp_failure_boundaries_and_klavzar_separation` (`M10`)

## Prior-Art Credit Notice
On Steiner triple systems (where every line has size 3), this game coincides with **`Nofil`**
(Huggan, Huntemann, & Stevens 2022, *J. Combin. Designs* **30**(1), 19–47, arXiv:2103.13501),
which already established outcomes for all STSs of order ≤ 15 — including `STS(7) = PG(2,2)`,
`STS(9) = AG(2,3)`, and both `STS(13)` $P_1$-wins. On finite planes with line size $k \ge 4$
(`AG(2, q)` for $q \ge 4$, `PG(2, 2^h)` for $h \ge 2$, `PG(2, q)` for odd $q \ge 3$), the
no-three-collinear rule is strictly stronger than `Nofil`, and Theorems `M2`–`M6` establish
universal all-order geometric theorems and obstructions.
-/

namespace CompleteArcGame

instance factPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
instance factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-!
## Section 1 (`M1`): Finite Linear Spaces, Well-Founded Sprague–Grundy Theory, and Parity Locks
-/

/-- A finite linear space on `n` points (`Fin n`) specified by a computable symmetric collinearity
relation `col : Fin n → Fin n → Fin n → Bool` satisfying the linear-space exchange axiom:
any two distinct points determine a unique line. -/
structure FinLinSpace (n : ℕ) where
  col : Fin n → Fin n → Fin n → Bool
  col_refl : ∀ a b : Fin n, col a a b = true
  col_symm12 : ∀ a b c : Fin n, col a b c = true → col b a c = true
  col_symm23 : ∀ a b c : Fin n, col a b c = true → col a c b = true
  col_trans : ∀ {a b c d : Fin n}, a ≠ b → col a b c = true → col a b d = true →
    col a c d = true

lemma FinLinSpace.col_rot {n : ℕ} (S : FinLinSpace n) {a b c : Fin n}
    (h : S.col a b c = true) : S.col b c a = true :=
  S.col_symm23 b a c (S.col_symm12 a b c h)

lemma FinLinSpace.col_line_exchange {n : ℕ} (S : FinLinSpace n) {a b c d x : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hc : S.col a b c = true) (hd : S.col a b d = true)
    (hx : S.col a b x = true) : S.col c d x = true := by
  have h1 : S.col a c d = true := S.col_trans hab hc hd
  have h2 : S.col a c x = true := S.col_trans hab hc hx
  by_cases hac : a = c
  · subst hac
    have hbd : S.col b a d = true := S.col_symm12 _ _ _ hd
    have hbx : S.col b a x = true := S.col_symm12 _ _ _ hx
    have hba : b ≠ a := Ne.symm hab
    have hbdx : S.col b d x = true := S.col_trans hba hbd hbx
    by_cases hbd_eq : b = d
    · subst hbd_eq; exact hx
    · have hdbx : S.col d b x = true := S.col_symm12 _ _ _ hbdx
      have hdba : S.col d b a = true := S.col_symm12 _ _ _ (S.col_rot hd)
      have hdax : S.col d a x = true := S.col_trans (Ne.symm hbd_eq) hdba hdbx
      exact S.col_symm12 _ _ _ hdax
  · have hca : c ≠ a := Ne.symm hac
    have hcad : S.col c a d = true := S.col_symm12 _ _ _ h1
    have hcax : S.col c a x = true := S.col_symm12 _ _ _ h2
    exact S.col_trans hca hcad hcax

/-- Computable subset of `Fin n` represented as an indicator function `Fin n → Bool`. -/
abbrev PtSet (n : ℕ) := Fin n → Bool

/-- Empty point set `∅`. -/
def emptySet {n : ℕ} : PtSet n := fun _ => false

/-- Insert a point `p` into a point set `A`. -/
def insertPt {n : ℕ} (A : PtSet n) (p : Fin n) : PtSet n :=
  fun x => if x = p then true else A x

/-- Convert a computable `PtSet n` to a Mathlib `Finset (Fin n)`. -/
def toFinset {n : ℕ} (A : PtSet n) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => A x = true)

/-- Computable cardinality of `A : PtSet n`. -/
def cardSet {n : ℕ} (A : PtSet n) : ℕ :=
  ((List.finRange n).filter (fun x => A x)).length

lemma mem_toFinset_iff {n : ℕ} (A : PtSet n) (x : Fin n) :
    x ∈ toFinset A ↔ A x = true := by
  simp [toFinset]

lemma cardSet_eq_finset_card {n : ℕ} (A : PtSet n) :
    cardSet A = (toFinset A).card := by
  unfold cardSet toFinset
  have hnodup : ((List.finRange n).filter (fun x => A x)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

lemma insertPt_self {n : ℕ} (A : PtSet n) (p : Fin n) : insertPt A p p = true := by
  simp [insertPt]

lemma insertPt_of_mem {n : ℕ} (A : PtSet n) (p x : Fin n) (hx : A x = true) :
    insertPt A p x = true := by
  by_cases hxp : x = p
  · subst hxp; simp [insertPt]
  · simp [insertPt, hxp, hx]

lemma insertPt_mem_iff {n : ℕ} (A : PtSet n) (p x : Fin n) :
    insertPt A p x = true ↔ x = p ∨ A x = true := by
  by_cases hxp : x = p
  · subst hxp; simp [insertPt]
  · simp [insertPt, hxp]

lemma toFinset_empty {n : ℕ} : toFinset (emptySet (n := n)) = ∅ := by
  ext x; simp [toFinset, emptySet]

lemma cardSet_empty {n : ℕ} : cardSet (emptySet (n := n)) = 0 := by
  rw [cardSet_eq_finset_card, toFinset_empty, Finset.card_empty]

lemma cardSet_le {n : ℕ} (A : PtSet n) : cardSet A ≤ n := by
  rw [cardSet_eq_finset_card]
  have h := Finset.card_le_univ (toFinset A)
  simpa using h

lemma toFinset_insert {n : ℕ} (A : PtSet n) (p : Fin n) :
    toFinset (insertPt A p) = insert p (toFinset A) := by
  ext x; simp [toFinset, insertPt_mem_iff]

lemma cardSet_insert_of_false {n : ℕ} (A : PtSet n) (p : Fin n) (hp : A p = false) :
    cardSet (insertPt A p) = cardSet A + 1 := by
  rw [cardSet_eq_finset_card, cardSet_eq_finset_card, toFinset_insert]
  have hnot : p ∉ toFinset A := by simp [toFinset, hp]
  exact Finset.card_insert_of_notMem hnot

/-- Legal move in the complete-arc game: `p ∉ A` and `p` is not collinear with any two distinct
points of `A`. -/
def LegalMove {n : ℕ} (S : FinLinSpace n) (A : PtSet n) (p : Fin n) : Prop :=
  A p = false ∧ ∀ a b : Fin n, A a = true → A b = true → a ≠ b → S.col a b p = false

/-- Computable Boolean checker for `LegalMove`. -/
def legalMoveB {n : ℕ} (S : FinLinSpace n) (A : PtSet n) (p : Fin n) : Bool :=
  !A p && (List.finRange n).all fun a =>
    !A a || (List.finRange n).all fun b =>
      !A b || (a == b) || !S.col a b p

lemma legalMoveB_iff {n : ℕ} (S : FinLinSpace n) (A : PtSet n) (p : Fin n) :
    legalMoveB S A p = true ↔ LegalMove S A p := by
  unfold legalMoveB LegalMove
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun a b ha hb hab => ?_⟩
    rcases hall a with ha0 | hallb
    · rw [ha] at ha0; cases ha0
    · rcases hallb b with (hb0 | hEq) | hcol
      · rw [hb] at hb0; cases hb0
      · exact absurd hEq hab
      · exact hcol
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun a => ?_⟩
    cases ha : A a
    · exact Or.inl rfl
    · right; intro b
      cases hb : A b
      · exact Or.inl (Or.inl rfl)
      · by_cases hab : a = b
        · exact Or.inl (Or.inr hab)
        · exact Or.inr (hall a b ha hb hab)

/-- An arc in `S`: no three distinct points of `A` are collinear. -/
def IsArc {n : ℕ} (S : FinLinSpace n) (A : PtSet n) : Prop :=
  ∀ a b c : Fin n, A a = true → A b = true → A c = true →
    a ≠ b → a ≠ c → b ≠ c → S.col a b c = false

/-- A complete arc in `S`: an arc admitting no legal extension. -/
def IsCompleteArc {n : ℕ} (S : FinLinSpace n) (A : PtSet n) : Prop :=
  IsArc S A ∧ ∀ p : Fin n, ¬ LegalMove S A p

lemma isArc_empty {n : ℕ} (S : FinLinSpace n) : IsArc S emptySet := by
  intro a _ _ ha; simp [emptySet] at ha

lemma isArc_insert {n : ℕ} (S : FinLinSpace n) {A : PtSet n} {p : Fin n}
    (hA : IsArc S A) (hleg : LegalMove S A p) : IsArc S (insertPt A p) := by
  intro a b c ha hb hc hab hac hbc
  rcases (insertPt_mem_iff A p a).mp ha with hap | ha'
  · subst hap
    rcases (insertPt_mem_iff A a b).mp hb with hba | hb'
    · exact absurd hba.symm hab
    · rcases (insertPt_mem_iff A a c).mp hc with hca | hc'
      · exact absurd hca.symm hac
      · cases hcol : S.col a b c
        · rfl
        · exfalso
          have h1 := hleg.2 b c hb' hc' hbc
          have h2 := S.col_rot hcol
          rw [h2] at h1; cases h1
  · rcases (insertPt_mem_iff A p b).mp hb with hbp | hb'
    · subst hbp
      rcases (insertPt_mem_iff A b c).mp hc with hcb | hc'
      · exact absurd hcb.symm hbc
      · cases hcol : S.col a b c
        · rfl
        · exfalso
          have h1 := hleg.2 a c ha' hc' hac
          have h2 := S.col_symm23 a b c hcol
          rw [h2] at h1; cases h1
    · rcases (insertPt_mem_iff A p c).mp hc with hcp | hc'
      · subst hcp
        exact hleg.2 a b ha' hb' hab
      · exact hA a b c ha' hb' hc' hab hac hbc

/-- Minimal excluded natural number (`mex`) for Sprague–Grundy evaluation. -/
def mexAux (L : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => if L.elem acc then mexAux L k (acc + 1) else acc

def mex (L : List ℕ) : ℕ := mexAux L (L.length + 1) 0

lemma mex_eq_zero_iff (L : List ℕ) : mex L = 0 ↔ 0 ∉ L := by
  unfold mex mexAux
  cases h : L.elem 0
  · simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    intro hmem
    have : L.elem 0 = true := List.elem_eq_true_of_mem hmem
    rw [this] at h; cases h
  · simp only [↓reduceIte]
    have hgt : ∀ (k acc : ℕ), acc ≤ mexAux L k acc := by
      intro k; induction k with
      | zero => intro acc; exact le_rfl
      | succ k ih =>
        intro acc; unfold mexAux
        split
        · exact le_trans (Nat.le_succ acc) (ih (acc + 1))
        · exact le_rfl
    have hpos : 1 ≤ mexAux L L.length 1 := hgt L.length 1
    have hmem : 0 ∈ L := List.mem_of_elem_eq_true h
    exact ⟨fun hz => by rw [Nat.zero_add] at hz; omega, fun hnot => absurd hmem hnot⟩

/-- Fuel-indexed normal-play winning predicate (`N`-position test). -/
def winsNextFuel {n : ℕ} (S : FinLinSpace n) : ℕ → PtSet n → Bool
  | 0, _ => false
  | k + 1, A => (List.finRange n).any fun p =>
      legalMoveB S A p && !winsNextFuel S k (insertPt A p)

/-- Fuel-indexed Sprague–Grundy nim-value (`mex` recursion). -/
def grundyFuel {n : ℕ} (S : FinLinSpace n) : ℕ → PtSet n → ℕ
  | 0, _ => 0
  | k + 1, A =>
      mex (((List.finRange n).filter (fun p => legalMoveB S A p)).map
        (fun p => grundyFuel S k (insertPt A p)))

lemma winsNextFuel_stable {n : ℕ} (S : FinLinSpace n) :
    ∀ (m : ℕ) (k₁ k₂ : ℕ) (A : PtSet n),
      n - cardSet A ≤ m → n - cardSet A ≤ k₁ → n - cardSet A ≤ k₂ →
      winsNextFuel S k₁ A = winsNextFuel S k₂ A := by
  intro m
  induction m with
  | zero =>
    intro k₁ k₂ A hm _ _
    have hno : ∀ p : Fin n, legalMoveB S A p = false := fun p => by
      cases hp : A p
      · exfalso
        have hle := cardSet_le (insertPt A p)
        rw [cardSet_insert_of_false A p hp] at hle
        omega
      · simp [legalMoveB, hp]
    cases k₁ with
    | zero =>
      cases k₂ with
      | zero => rfl
      | succ k₂ => simp [winsNextFuel, hno]
    | succ k₁ =>
      cases k₂ with
      | zero => simp [winsNextFuel, hno]
      | succ k₂ => simp [winsNextFuel, hno]
  | succ m ih =>
    intro k₁ k₂ A hm hk₁ hk₂
    by_cases h0 : n - cardSet A = 0
    · have hno : ∀ p : Fin n, legalMoveB S A p = false := fun p => by
        cases hp : A p
        · exfalso
          have hle := cardSet_le (insertPt A p)
          rw [cardSet_insert_of_false A p hp] at hle
          omega
        · simp [legalMoveB, hp]
      cases k₁ <;> cases k₂ <;> simp [winsNextFuel, hno]
    · cases k₁ with
      | zero => omega
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          simp only [winsNextFuel]
          congr 1; funext p
          cases hleg : legalMoveB S A p
          · simp
          · have hp : A p = false := ((legalMoveB_iff S A p).mp hleg).1
            have hc := cardSet_insert_of_false A p hp
            have hleA := cardSet_le A
            have hstep := ih k₁ k₂ (insertPt A p) (by omega) (by omega) (by omega)
            simp [hstep]

lemma grundyFuel_stable {n : ℕ} (S : FinLinSpace n) :
    ∀ (m : ℕ) (k₁ k₂ : ℕ) (A : PtSet n),
      n - cardSet A ≤ m → n - cardSet A ≤ k₁ → n - cardSet A ≤ k₂ →
      grundyFuel S k₁ A = grundyFuel S k₂ A := by
  intro m
  induction m with
  | zero =>
    intro k₁ k₂ A hm _ _
    have hno : ∀ p : Fin n, legalMoveB S A p = false := fun p => by
      cases hp : A p
      · exfalso
        have hle := cardSet_le (insertPt A p)
        rw [cardSet_insert_of_false A p hp] at hle
        omega
      · simp [legalMoveB, hp]
    have hfilt : (List.finRange n).filter (fun p => legalMoveB S A p) = [] := by
      simp [hno]
    cases k₁ <;> cases k₂ <;> simp [grundyFuel, hfilt, mex, mexAux]
  | succ m ih =>
    intro k₁ k₂ A hm hk₁ hk₂
    by_cases h0 : n - cardSet A = 0
    · have hno : ∀ p : Fin n, legalMoveB S A p = false := fun p => by
        cases hp : A p
        · exfalso
          have hle := cardSet_le (insertPt A p)
          rw [cardSet_insert_of_false A p hp] at hle
          omega
        · simp [legalMoveB, hp]
      have hfilt : (List.finRange n).filter (fun p => legalMoveB S A p) = [] := by
        simp [hno]
      cases k₁ <;> cases k₂ <;> simp [grundyFuel, hfilt, mex, mexAux]
    · cases k₁ with
      | zero => omega
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          simp only [grundyFuel]
          congr 1
          apply List.map_congr_left
          intro p hp_mem
          have hleg : legalMoveB S A p = true := (List.mem_filter.mp hp_mem).2
          have hp : A p = false := ((legalMoveB_iff S A p).mp hleg).1
          have hc := cardSet_insert_of_false A p hp
          have hleA := cardSet_le A
          exact ih k₁ k₂ (insertPt A p) (by omega) (by omega) (by omega)

/-- Exact well-founded normal-play `N`-position predicate (`WinsNext S A`). -/
def WinsNext {n : ℕ} (S : FinLinSpace n) (A : PtSet n) : Prop :=
  winsNextFuel S (n - cardSet A) A = true

/-- Exact well-founded Sprague–Grundy nim-value (`grundy S A`). -/
def grundy {n : ℕ} (S : FinLinSpace n) (A : PtSet n) : ℕ :=
  grundyFuel S (n - cardSet A) A

lemma winsNext_iff {n : ℕ} (S : FinLinSpace n) (A : PtSet n) :
    WinsNext S A ↔ ∃ p : Fin n, LegalMove S A p ∧ ¬ WinsNext S (insertPt A p) := by
  unfold WinsNext
  rw [winsNextFuel_stable S (n - cardSet A) (n - cardSet A) (n - cardSet A + 1) A
    le_rfl le_rfl (Nat.le_succ _)]
  simp only [winsNextFuel, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨p, hlegB, hnw⟩
    have hleg := (legalMoveB_iff S A p).mp hlegB
    have hc := cardSet_insert_of_false A p hleg.1
    have hle := cardSet_le (insertPt A p)
    rw [winsNextFuel_stable S (n - cardSet (insertPt A p)) (n - cardSet A)
      (n - cardSet (insertPt A p)) (insertPt A p) le_rfl (by omega) le_rfl] at hnw
    exact ⟨p, hleg, fun ht => by rw [ht] at hnw; cases hnw⟩
  · rintro ⟨p, hleg, hnw⟩
    have hc := cardSet_insert_of_false A p hleg.1
    have hle := cardSet_le (insertPt A p)
    refine ⟨p, (legalMoveB_iff S A p).mpr hleg, ?_⟩
    rw [winsNextFuel_stable S (n - cardSet (insertPt A p)) (n - cardSet A)
      (n - cardSet (insertPt A p)) (insertPt A p) le_rfl (by omega) le_rfl]
    cases hw : winsNextFuel S (n - cardSet (insertPt A p)) (insertPt A p)
    · rfl
    · exact absurd hw hnw

lemma grundy_eq_zero_iff_not_winsNext {n : ℕ} (S : FinLinSpace n) (A : PtSet n) :
    grundy S A = 0 ↔ ¬ WinsNext S A := by
  have haux : ∀ (m : ℕ) (B : PtSet n), n - cardSet B ≤ m →
      (grundy S B = 0 ↔ ¬ WinsNext S B) := by
    intro m
    induction m with
    | zero =>
      intro B hm
      have hno : ∀ p : Fin n, ¬ LegalMove S B p := fun p hleg => by
        have hle := cardSet_le (insertPt B p)
        rw [cardSet_insert_of_false B p hleg.1] at hle
        omega
      have hnw : ¬ WinsNext S B := by
        rw [winsNext_iff]; rintro ⟨p, hleg, _⟩; exact hno p hleg
      have hg0 : grundy S B = 0 := by
        unfold grundy
        have h0 : n - cardSet B = 0 := by omega
        rw [h0]; rfl
      exact ⟨fun _ => hnw, fun _ => hg0⟩
    | succ m ih =>
      intro B hm
      unfold grundy
      rw [grundyFuel_stable S (n - cardSet B) (n - cardSet B) (n - cardSet B + 1) B
        le_rfl le_rfl (Nat.le_succ _)]
      simp only [grundyFuel, mex_eq_zero_iff, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, not_exists, not_and]
      rw [winsNext_iff]
      push Not
      constructor
      · intro h0 p hleg
        have hc := cardSet_insert_of_false B p hleg.1
        have hle := cardSet_le (insertPt B p)
        have hne := h0 p ((legalMoveB_iff S B p).mpr hleg)
        rw [grundyFuel_stable S (n - cardSet (insertPt B p)) (n - cardSet B)
          (n - cardSet (insertPt B p)) (insertPt B p) le_rfl (by omega) le_rfl] at hne
        have hiff := ih (insertPt B p) (by omega)
        by_contra hnw
        exact hne (hiff.mpr hnw)
      · intro hall p hlegB
        have hleg := (legalMoveB_iff S B p).mp hlegB
        have hc := cardSet_insert_of_false B p hleg.1
        have hle := cardSet_le (insertPt B p)
        rw [grundyFuel_stable S (n - cardSet (insertPt B p)) (n - cardSet B)
          (n - cardSet (insertPt B p)) (insertPt B p) le_rfl (by omega) le_rfl]
        have hiff := ih (insertPt B p) (by omega)
        intro hg0
        exact (hiff.mp hg0) (hall p hleg)
  exact haux (n - cardSet A) A le_rfl

/-- **Main Theorem 1 (`M1`: `arc_game_well_founded_sprague_grundy_and_parity_lock`)**:
On any finite linear space `S : FinLinSpace n`:
1. Exact normal-play recurrence `WinsNext S A ↔ ∃ p, LegalMove S A p ∧ ¬ WinsNext S (insertPt A p)`;
2. Exact Sprague–Grundy equivalence `grundy S A = 0 ↔ ¬ WinsNext S A` and `0 < grundy S A ↔ WinsNext S A`;
3. **Even Complete-Arc Parity Lock**: if every complete arc of `S` has even cardinality, then `S` is a
   `P`-position (`¬ WinsNext S emptySet ∧ grundy S emptySet = 0`);
4. **Odd Complete-Arc Parity Lock**: if every complete arc of `S` has odd cardinality, then `S` is an
   `N`-position (`WinsNext S emptySet ∧ 0 < grundy S emptySet`). -/
theorem arc_game_well_founded_sprague_grundy_and_parity_lock {n : ℕ} (S : FinLinSpace n) :
    (∀ A : PtSet n, WinsNext S A ↔ ∃ p : Fin n, LegalMove S A p ∧ ¬ WinsNext S (insertPt A p)) ∧
    (∀ A : PtSet n, (grundy S A = 0 ↔ ¬ WinsNext S A) ∧ (0 < grundy S A ↔ WinsNext S A)) ∧
    ((∀ A : PtSet n, IsCompleteArc S A → cardSet A % 2 = 0) →
      ¬ WinsNext S emptySet ∧ grundy S emptySet = 0) ∧
    ((∀ A : PtSet n, IsCompleteArc S A → cardSet A % 2 = 1) →
      WinsNext S emptySet ∧ 0 < grundy S emptySet) := by
  have hparity : ∀ (par : ℕ), par < 2 →
      (∀ A : PtSet n, IsCompleteArc S A → cardSet A % 2 = par) →
      ∀ (m : ℕ) (A : PtSet n), n - cardSet A ≤ m → IsArc S A →
        (WinsNext S A ↔ cardSet A % 2 ≠ par) := by
    intro par hpar hcomp m
    induction m with
    | zero =>
      intro A hm hA
      have hno : ∀ p : Fin n, ¬ LegalMove S A p := fun p hleg => by
        have hle := cardSet_le (insertPt A p)
        rw [cardSet_insert_of_false A p hleg.1] at hle
        omega
      have hnw : ¬ WinsNext S A := by
        rw [winsNext_iff]; rintro ⟨p, hleg, _⟩; exact hno p hleg
      have hcard := hcomp A ⟨hA, hno⟩
      exact ⟨fun hw => absurd hw hnw, fun hne => absurd hcard hne⟩
    | succ m ih =>
      intro A hm hA
      by_cases hex : ∃ p : Fin n, LegalMove S A p
      · rcases hex with ⟨p₀, hleg₀⟩
        rw [winsNext_iff]
        constructor
        · rintro ⟨p, hleg, hnw⟩
          have hc := cardSet_insert_of_false A p hleg.1
          have hle := cardSet_le (insertPt A p)
          have hiff := ih (insertPt A p) (by omega) (isArc_insert S hA hleg)
          have hnext : cardSet (insertPt A p) % 2 = par := by
            by_contra hne; exact hnw (hiff.mpr hne)
          omega
        · intro hne
          refine ⟨p₀, hleg₀, ?_⟩
          have hc := cardSet_insert_of_false A p₀ hleg₀.1
          have hle := cardSet_le (insertPt A p₀)
          have hiff := ih (insertPt A p₀) (by omega) (isArc_insert S hA hleg₀)
          intro hw
          have hne2 := hiff.mp hw
          omega
      · push Not at hex
        have hnw : ¬ WinsNext S A := by
          rw [winsNext_iff]; rintro ⟨p, hleg, _⟩; exact hex p hleg
        have hcard := hcomp A ⟨hA, hex⟩
        exact ⟨fun hw => absurd hw hnw, fun hne => absurd hcard hne⟩
  refine ⟨fun A => winsNext_iff S A, fun A => ?_, fun heven => ?_, fun hodd => ?_⟩
  · have h0 := grundy_eq_zero_iff_not_winsNext S A
    refine ⟨h0, ⟨fun hpos => by by_contra hnw; have := h0.mpr hnw; omega,
      fun hw => Nat.pos_of_ne_zero (fun hz => (h0.mp hz) hw)⟩⟩
  · have hiff := hparity 0 (by omega) heven n emptySet (by omega) (isArc_empty S)
    rw [cardSet_empty] at hiff
    have hnw : ¬ WinsNext S emptySet := fun hw => (hiff.mp hw) rfl
    exact ⟨hnw, (grundy_eq_zero_iff_not_winsNext S emptySet).mpr hnw⟩
  · have hiff := hparity 1 (by omega) hodd n emptySet (by omega) (isArc_empty S)
    rw [cardSet_empty] at hiff
    have hw : WinsNext S emptySet := hiff.mpr (by decide)
    exact ⟨hw, Nat.pos_of_ne_zero (fun hz => (grundy_eq_zero_iff_not_winsNext S emptySet).mp hz hw)⟩

/-!
## Section 2 (`M2`): The Three-Condition Involutive Collineation Pairing Theorem
-/

/-- An involutive collineation `σ : Fin n → Fin n` of `S : FinLinSpace n`. -/
def IsInvolutiveCollineation {n : ℕ} (S : FinLinSpace n) (σ : Fin n → Fin n) : Prop :=
  (∀ x : Fin n, σ (σ x) = x) ∧
  (∀ a b c : Fin n, S.col a b c = true → S.col (σ a) (σ b) (σ c) = true)

lemma IsInvolutiveCollineation.inj {n : ℕ} {S : FinLinSpace n} {σ : Fin n → Fin n}
    (hσ : IsInvolutiveCollineation S σ) {x y : Fin n} (h : σ x = σ y) : x = y := by
  have := congrArg σ h; rwa [hσ.1, hσ.1] at this

lemma IsInvolutiveCollineation.col_iff {n : ℕ} {S : FinLinSpace n} {σ : Fin n → Fin n}
    (hσ : IsInvolutiveCollineation S σ) (a b c : Fin n) :
    S.col (σ a) (σ b) (σ c) = true ↔ S.col a b c = true :=
  ⟨fun h => by have := hσ.2 _ _ _ h; rwa [hσ.1, hσ.1, hσ.1] at this, hσ.2 a b c⟩

/-- The three-condition pairing hypothesis for opening move `p₁` in `S`:
there exist a reply `p₂ ≠ p₁` and an involutive collineation `σ` such that:
- **(i) Opening-pair preservation**: `σ` preserves `{p₁, p₂}` (either swaps `p₁ ↔ p₂` or fixes both);
- **(ii) Fixed-point blocking**: every fixed point of `σ` lies on the opening line `L(p₁, p₂)`;
- **(iii) Orbit-secant avoidance**: no orbit secant `L(x, σ x)` (`x ≠ σ x`) passes through a fixed
  opening point `z ∈ {p₁, p₂} ∩ Fix(σ)`. -/
def HasPairingResponse {n : ℕ} (S : FinLinSpace n) (p₁ : Fin n) : Prop :=
  ∃ (p₂ : Fin n) (σ : Fin n → Fin n),
    p₂ ≠ p₁ ∧
    IsInvolutiveCollineation S σ ∧
    ((σ p₁ = p₂ ∧ σ p₂ = p₁) ∨ (σ p₁ = p₁ ∧ σ p₂ = p₂)) ∧
    (∀ z : Fin n, σ z = z → S.col p₁ p₂ z = true) ∧
    (∀ x : Fin n, σ x ≠ x → ∀ z : Fin n, (z = p₁ ∨ z = p₂) → σ z = z →
      S.col x (σ x) z = false)

/-- **Main Theorem 2 (`M2`: `involutive_collineation_pairing_theorem`)**:
If every opening move `p₁ : Fin n` in a finite linear space `S : FinLinSpace n` admits a
three-condition involutive collineation pairing response `HasPairingResponse S p₁`, then
Player 2 has a forced winning strategy (`¬ WinsNext S emptySet ∧ grundy S emptySet = 0`). -/
theorem involutive_collineation_pairing_theorem {n : ℕ} (S : FinLinSpace n)
    (hpair : ∀ p₁ : Fin n, HasPairingResponse S p₁) :
    ¬ WinsNext S emptySet ∧ grundy S emptySet = 0 := by
  have hinv_P : ∀ (p₁ p₂ : Fin n) (σ : Fin n → Fin n),
      p₂ ≠ p₁ →
      IsInvolutiveCollineation S σ →
      ((σ p₁ = p₂ ∧ σ p₂ = p₁) ∨ (σ p₁ = p₁ ∧ σ p₂ = p₂)) →
      (∀ z : Fin n, σ z = z → S.col p₁ p₂ z = true) →
      (∀ x : Fin n, σ x ≠ x → ∀ z : Fin n, (z = p₁ ∨ z = p₂) → σ z = z →
        S.col x (σ x) z = false) →
      ∀ (m : ℕ) (A : PtSet n),
        n - cardSet A ≤ m →
        IsArc S A →
        A p₁ = true → A p₂ = true →
        (∀ x : Fin n, A x = true → A (σ x) = true) →
        ¬ WinsNext S A := by
    intro p₁ p₂ σ hne hσ hpres hfix horb m
    induction m with
    | zero =>
      intro A hm _ _ _ _
      rw [winsNext_iff]; rintro ⟨x, hleg, _⟩
      have hle := cardSet_le (insertPt A x)
      rw [cardSet_insert_of_false A x hleg.1] at hle
      omega
    | succ m ih =>
      intro A hm hA hp₁ hp₂ hsym hw
      rcases (winsNext_iff S A).mp hw with ⟨x, hlegx, hnwx⟩
      have hne_sx : σ x ≠ x := by
        intro hfx
        have hcol := hfix x hfx
        have hfx2 := hlegx.2 p₁ p₂ hp₁ hp₂ (Ne.symm hne)
        rw [hcol] at hfx2; cases hfx2
      have hAx_f : A x = false := hlegx.1
      have hAsx_f : A (σ x) = false := by
        cases h : A (σ x)
        · rfl
        · exfalso
          have h1 := hsym (σ x) h
          rw [hσ.1 x] at h1
          rw [h1] at hAx_f; cases hAx_f
      -- Show `σ x` is a legal move from `insertPt A x`!
      have hleg_sx : LegalMove S (insertPt A x) (σ x) := by
        refine ⟨by simp [insertPt, hne_sx, hAsx_f], fun a b ha hb hab => ?_⟩
        rcases (insertPt_mem_iff A x a).mp ha with hax | haA
        · rcases (insertPt_mem_iff A x b).mp hb with hbx | hbA
          · exact absurd (hax.trans hbx.symm) hab
          · rw [hax]
            -- Must show `S.col x b (σ x) = false`, i.e., `b ∉ L(x, σ x)`
            cases hcol : S.col x b (σ x)
            · rfl
            · exfalso
              have hcol1 : S.col x (σ x) b = true := S.col_symm23 x b (σ x) hcol
              by_cases hbsb : σ b = b
              · -- `b` is a fixed point of `σ`, so `b ∈ L(p₁, p₂)`!
                have hbp12 : S.col p₁ p₂ b = true := hfix b hbsb
                have hb_eq : b = p₁ ∨ b = p₂ := by
                  by_contra hnb
                  push Not at hnb
                  have hbad := hA p₁ p₂ b hp₁ hp₂ hbA (Ne.symm hne)
                    (Ne.symm hnb.1) (Ne.symm hnb.2)
                  rw [hbp12] at hbad; cases hbad
                have hbad := horb x hne_sx b hb_eq hbsb
                rw [hcol1] at hbad; cases hbad
              · -- `σ b ≠ b` and `σ b ∈ A`: by `σ`-invariance, `σ b` ALSO lies on `L(x, σ x)`!
                have hcol2 : S.col (σ x) x (σ b) = true := by
                  have := hσ.2 x (σ x) b hcol1; rwa [hσ.1 x] at this
                have hcol3 : S.col x (σ x) (σ b) = true := S.col_symm12 _ _ _ hcol2
                have hcol4 : S.col b (σ b) x = true := by
                  have h_ex := S.col_line_exchange (Ne.symm hne_sx) (Ne.symm hbsb)
                    hcol1 hcol3 (S.col_symm23 _ _ _ (S.col_refl x (σ x)))
                  exact h_ex
                have hsbA : A (σ b) = true := hsym b hbA
                have hbad := hlegx.2 b (σ b) hbA hsbA (Ne.symm hbsb)
                rw [hcol4] at hbad; cases hbad
        · rcases (insertPt_mem_iff A x b).mp hb with hbx | hbA
          · rw [hbx]
            -- Symmetric to the previous branch (`a ∈ A`, `b = x`)
            cases hcol : S.col a x (σ x)
            · rfl
            · exfalso
              have hcol1 : S.col x (σ x) a = true := S.col_rot hcol
              by_cases hasa : σ a = a
              · have hap12 : S.col p₁ p₂ a = true := hfix a hasa
                have ha_eq : a = p₁ ∨ a = p₂ := by
                  by_contra hna
                  push Not at hna
                  have hbad := hA p₁ p₂ a hp₁ hp₂ haA (Ne.symm hne)
                    (Ne.symm hna.1) (Ne.symm hna.2)
                  rw [hap12] at hbad; cases hbad
                have hbad := horb x hne_sx a ha_eq hasa
                rw [hcol1] at hbad; cases hbad
              · have hcol2 : S.col (σ x) x (σ a) = true := by
                  have := hσ.2 x (σ x) a hcol1; rwa [hσ.1 x] at this
                have hcol3 : S.col x (σ x) (σ a) = true := S.col_symm12 _ _ _ hcol2
                have hcol4 : S.col a (σ a) x = true :=
                  S.col_line_exchange (Ne.symm hne_sx) (Ne.symm hasa)
                    hcol1 hcol3 (S.col_symm23 _ _ _ (S.col_refl x (σ x)))
                have hsaA : A (σ a) = true := hsym a haA
                have hbad := hlegx.2 a (σ a) haA hsaA (Ne.symm hasa)
                rw [hcol4] at hbad; cases hbad
          · -- Both `a, b ∈ A`: transport `col a b (σ x)` back by `σ`!
            cases hcol : S.col a b (σ x)
            · rfl
            · exfalso
              have hcol_inv : S.col (σ a) (σ b) x = true := by
                have := hσ.2 a b (σ x) hcol; rwa [hσ.1 x] at this
              have hbad := hlegx.2 (σ a) (σ b) (hsym a haA) (hsym b hbA)
                (fun h => hab (hσ.inj h))
              rw [hcol_inv] at hbad; cases hbad
      -- Now apply IH to `B = insertPt (insertPt A x) (σ x)`!
      let B := insertPt (insertPt A x) (σ x)
      have hB_arc : IsArc S B := isArc_insert S (isArc_insert S hA hlegx) hleg_sx
      have hB_card : cardSet B = cardSet A + 2 := by
        rw [cardSet_insert_of_false (insertPt A x) (σ x) hleg_sx.1,
          cardSet_insert_of_false A x hlegx.1]
      have hB_sym : ∀ y : Fin n, B y = true → B (σ y) = true := fun y hy => by
        rcases (insertPt_mem_iff (insertPt A x) (σ x) y).mp hy with rfl | hy1
        · rw [hσ.1 x]; exact insertPt_of_mem _ _ _ (insertPt_self A x)
        · rcases (insertPt_mem_iff A x y).mp hy1 with rfl | hyA
          · exact insertPt_self _ _
          · exact insertPt_of_mem _ _ _ (insertPt_of_mem _ _ _ (hsym y hyA))
      have hB_nw : ¬ WinsNext S B :=
        ih B (by omega) hB_arc
          (insertPt_of_mem _ _ _ (insertPt_of_mem _ _ _ hp₁))
          (insertPt_of_mem _ _ _ (insertPt_of_mem _ _ _ hp₂))
          hB_sym
      exact hnwx ((winsNext_iff S (insertPt A x)).mpr ⟨σ x, hleg_sx, hB_nw⟩)
  have hnw0 : ¬ WinsNext S emptySet := by
    intro hw0
    rcases (winsNext_iff S emptySet).mp hw0 with ⟨p₁, _, hnw1⟩
    rcases hpair p₁ with ⟨p₂, σ, hne, hσ, hpres, hfix, horb⟩
    have hleg2 : LegalMove S (insertPt emptySet p₁) p₂ := by
      refine ⟨by simp [insertPt, emptySet, hne], fun a b ha hb hab => ?_⟩
      simp only [insertPt_mem_iff, emptySet, Bool.false_eq_true, or_false] at ha hb
      exact absurd (ha.trans hb.symm) hab
    let A₂ := insertPt (insertPt emptySet p₁) p₂
    have hA₂_arc : IsArc S A₂ := isArc_insert S (isArc_insert S (isArc_empty S)
      ⟨rfl, fun _ _ ha => by simp [emptySet] at ha⟩) hleg2
    have hA₂_sym : ∀ x : Fin n, A₂ x = true → A₂ (σ x) = true := fun x hx => by
      simp only [A₂, insertPt_mem_iff, emptySet, Bool.false_eq_true, or_false] at hx ⊢
      rcases hpres with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hx with rfl | rfl
        · exact Or.inr h2
        · exact Or.inl h1
      · rcases hx with rfl | rfl
        · exact Or.inl h2
        · exact Or.inr h1
    have hA₂_nw : ¬ WinsNext S A₂ :=
      hinv_P p₁ p₂ σ hne hσ hpres hfix horb n A₂ (by omega) hA₂_arc
        (insertPt_of_mem _ _ _ (insertPt_self _ _)) (insertPt_self _ _) hA₂_sym
    exact hnw1 ((winsNext_iff S (insertPt emptySet p₁)).mpr ⟨p₂, hleg2, hA₂_nw⟩)
  exact ⟨hnw0, (grundy_eq_zero_iff_not_winsNext S emptySet).mpr hnw0⟩

/-!
## Section 3 (`M3`): Universal Finite Affine Plane Theorem (`AG(2, K)` over Any Finite Field `K`)
-/

/-- Decode `Fin (q * q)` to a point `(x, y) : K × K` via `e : K ≃ Fin q`. -/
def agDecode {K : Type*} {q : ℕ} (e : K ≃ Fin q) (p : Fin (q * q)) : K × K :=
  let pq := finProdFinEquiv.symm p
  (e.symm pq.1, e.symm pq.2)

/-- Encode a point `(x, y) : K × K` into `Fin (q * q)` via `e : K ≃ Fin q`. -/
def agEncode {K : Type*} {q : ℕ} (e : K ≃ Fin q) (pt : K × K) : Fin (q * q) :=
  finProdFinEquiv (e pt.1, e pt.2)

lemma agDecode_agEncode {K : Type*} {q : ℕ} (e : K ≃ Fin q) (pt : K × K) :
    agDecode e (agEncode e pt) = pt := by
  simp [agDecode, agEncode]

lemma agEncode_agDecode {K : Type*} {q : ℕ} (e : K ≃ Fin q) (p : Fin (q * q)) :
    agEncode e (agDecode e p) = p := by
  unfold agDecode agEncode
  simp only [Equiv.apply_symm_apply]
  exact finProdFinEquiv.apply_symm_apply p

lemma agDecode_inj {K : Type*} {q : ℕ} (e : K ≃ Fin q) {p₁ p₂ : Fin (q * q)}
    (h : agDecode e p₁ = agDecode e p₂) : p₁ = p₂ := by
  have := congrArg (agEncode e) h
  rwa [agEncode_agDecode, agEncode_agDecode] at this

/-- 3×3 affine collinearity determinant using Mathlib's `Matrix.det`. -/
def agDet {K : Type*} [Field K] (a b c : K × K) : K :=
  (Matrix.of ![![(1 : K), a.1, a.2], ![1, b.1, b.2], ![1, c.1, c.2]]).det

lemma agDet_eq {K : Type*} [Field K] (a b c : K × K) :
    agDet a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
  unfold agDet
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The finite affine plane `AG(2, K)` as a genuine `FinLinSpace (q * q)` over any Mathlib
finite field `[Field K] [DecidableEq K]` with `e : K ≃ Fin q`. -/
def agSpace {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    FinLinSpace (q * q) where
  col a b c := decide (agDet (agDecode e a) (agDecode e b) (agDecode e c) = 0)
  col_refl a b := by simp [agDet_eq]
  col_symm12 a b c h := by
    simp only [decide_eq_true_eq, agDet_eq] at h ⊢
    have : (agDecode e a).1 - (agDecode e b).1 = -((agDecode e b).1 - (agDecode e a).1) := by ring
    linear_combination -h
  col_symm23 a b c h := by
    simp only [decide_eq_true_eq, agDet_eq] at h ⊢
    linear_combination -h
  col_trans {a b c d} hab hc hd := by
    simp only [decide_eq_true_eq, agDet_eq] at hc hd ⊢
    set pa := agDecode e a
    set pb := agDecode e b
    set pc := agDecode e c
    set pd := agDecode e d
    have hne : pb.1 - pa.1 ≠ 0 ∨ pb.2 - pa.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hx : pb.1 = pa.1 := sub_eq_zero.mp hboth.1
      have hy : pb.2 = pa.2 := sub_eq_zero.mp hboth.2
      exact hab (agDecode_inj e (Prod.ext hx.symm hy.symm))
    rcases hne with hdx | hdy
    · have hmul : (pb.1 - pa.1) * ((pc.1 - pa.1) * (pd.2 - pa.2) - (pc.2 - pa.2) * (pd.1 - pa.1)) = 0 := by
        linear_combination (pc.1 - pa.1) * hd - (pd.1 - pa.1) * hc
      exact (mul_eq_zero.mp hmul).resolve_left hdx
    · have hmul : (pb.2 - pa.2) * ((pc.1 - pa.1) * (pd.2 - pa.2) - (pc.2 - pa.2) * (pd.1 - pa.1)) = 0 := by
        linear_combination (pc.2 - pa.2) * hd - (pd.2 - pa.2) * hc
      exact (mul_eq_zero.mp hmul).resolve_left hdy

/-- **Main Theorem 3 (`M3`: `all_finite_affine_planes_p2_wins`)**:
For **every** Mathlib finite field `[Field K] [Fintype K] [DecidableEq K]` (unifying characteristic 2
via fixed-point-free order-2 translations and odd characteristic via central inversions around the
midpoint) and every bijection `e : K ≃ Fin q`, the complete-arc game on `AG(2, K)` is a
`P`-position (`¬ WinsNext (agSpace e) emptySet ∧ grundy (agSpace e) emptySet = 0`).
*(Note: at `q = 3`, `AG(2, ZMod 3) ≅ STS(9)` matches the `Nofil` census of Huggan–Huntemann–Stevens 2022.)* -/
theorem all_finite_affine_planes_p2_wins {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (e : K ≃ Fin q) :
    ¬ WinsNext (agSpace e) emptySet ∧ grundy (agSpace e) emptySet = 0 := by
  apply involutive_collineation_pairing_theorem (agSpace e)
  intro p₁
  let a := agDecode e p₁
  let p₂ := agEncode e (a.1 + 1, a.2)
  have hp₂_ne : p₂ ≠ p₁ := by
    intro heq
    have hdec := congrArg (agDecode e) heq
    rw [agDecode_agEncode] at hdec
    have h1 := congrArg Prod.fst hdec
    have : (1 : K) = 0 := by linear_combination h1
    exact one_ne_zero this
  by_cases h2 : (2 : K) = 0
  · -- Characteristic 2: fixed-point-free translation `σ(x, y) = (x + 1, y)`!
    let σ : Fin (q * q) → Fin (q * q) := fun p =>
      let pt := agDecode e p
      agEncode e (pt.1 + 1, pt.2)
    have hσ_inv : ∀ p, σ (σ p) = p := fun p => by
      dsimp only [σ]
      rw [agDecode_agEncode]
      have hadd : (agDecode e p).1 + 1 + 1 = (agDecode e p).1 := by
        have : (1 : K) + 1 = 0 := by linear_combination h2
        linear_combination this
      rw [hadd]
      exact agEncode_agDecode e p
    have hσ_col : IsInvolutiveCollineation (agSpace e) σ := by
      refine ⟨hσ_inv, fun x y z h => ?_⟩
      simp only [agSpace, decide_eq_true_eq, agDet_eq] at h ⊢
      dsimp only [σ]
      rw [agDecode_agEncode, agDecode_agEncode, agDecode_agEncode]
      linear_combination h
    have hσ_nofix : ∀ z, σ z ≠ z := fun z hz => by
      have hdec := congrArg (agDecode e) hz
      dsimp only [σ] at hdec
      rw [agDecode_agEncode] at hdec
      have h1 := congrArg Prod.fst hdec
      have : (1 : K) = 0 := by linear_combination h1
      exact one_ne_zero this
    refine ⟨p₂, σ, hp₂_ne, hσ_col, Or.inl ⟨rfl, ?_⟩, fun z hz => absurd hz (hσ_nofix z),
      fun _ _ z _ hz => absurd hz (hσ_nofix z)⟩
    dsimp only [σ, p₂]
    rw [agDecode_agEncode]
    have hadd : a.1 + 1 + 1 = a.1 := by
      have : (1 : K) + 1 = 0 := by linear_combination h2
      linear_combination this
    rw [hadd]
    exact agEncode_agDecode e p₁
  · -- Odd characteristic: central inversion `σ(x, y) = (2 a.1 + 1 - x, 2 a.2 - y)`!
    let σ : Fin (q * q) → Fin (q * q) := fun p =>
      let pt := agDecode e p
      agEncode e (2 * a.1 + 1 - pt.1, 2 * a.2 - pt.2)
    have hσ_inv : ∀ p, σ (σ p) = p := fun p => by
      dsimp only [σ]
      rw [agDecode_agEncode]
      have h1 : 2 * a.1 + 1 - (2 * a.1 + 1 - (agDecode e p).1) = (agDecode e p).1 := by ring
      have h2' : 2 * a.2 - (2 * a.2 - (agDecode e p).2) = (agDecode e p).2 := by ring
      rw [h1, h2']
      exact agEncode_agDecode e p
    have hσ_col : IsInvolutiveCollineation (agSpace e) σ := by
      refine ⟨hσ_inv, fun x y z h => ?_⟩
      simp only [agSpace, decide_eq_true_eq, agDet_eq] at h ⊢
      dsimp only [σ]
      rw [agDecode_agEncode, agDecode_agEncode, agDecode_agEncode]
      linear_combination h
    have hσ_p1 : σ p₁ = p₂ := by
      dsimp only [σ, p₂]
      congr 1; ext <;> dsimp only [a] <;> ring
    have hσ_p2 : σ p₂ = p₁ := by
      rw [← hσ_p1, hσ_inv]
    refine ⟨p₂, σ, hp₂_ne, hσ_col, Or.inl ⟨hσ_p1, hσ_p2⟩, fun z hz => ?_,
      fun _ _ z hz hfz => ?_⟩
    · -- Fixed point `z` satisfies `2 z.2 = 2 a.2`, hence `z.2 = a.2`, so `z ∈ L(p₁, p₂)`!
      have hdec := congrArg (agDecode e) hz
      dsimp only [σ] at hdec
      rw [agDecode_agEncode] at hdec
      have hy : 2 * ((agDecode e z).2 - a.2) = 0 := by
        have := congrArg Prod.snd hdec; linear_combination -this
      have hzy : (agDecode e z).2 = a.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left h2)
      simp only [agSpace, decide_eq_true_eq, agDet_eq, p₂]
      rw [agDecode_agEncode]
      dsimp only [a] at hzy ⊢
      rw [hzy]; ring
    · -- Neither `p₁` nor `p₂` is fixed by `σ`!
      exfalso
      rcases hz with rfl | rfl
      · rw [hσ_p1] at hfz; exact hp₂_ne hfz
      · rw [hσ_p2] at hfz; exact hp₂_ne hfz.symm

/-!
## Section 4 (`M4`): Projective Plane `PG(2, K)`, Explicit Bridge to Mathlib `Projectivization`,
## and Universal Even-Order Elation Theorem
-/

/-- Canonical normalized homogeneous vector `Fin 3 → K` for each point of `PG(2, K)`:
- `0 ≤ i < q*q`: `![1, x, y]` (affine chart `z₀ = 1`);
- `q*q ≤ i < q*q + q`: `![0, 1, z]` (line at infinity `z₀ = 0, z₁ = 1`);
- `i = q*q + q`: `![0, 0, 1]` (point at infinity `[0:0:1]`). -/
def pgDecode {K : Type*} [Field K] {q : ℕ} (e : K ≃ Fin q) (p : Fin (q * q + q + 1)) : Fin 3 → K :=
  if h1 : p.val < q * q then
    let pq := finProdFinEquiv.symm ⟨p.val, h1⟩
    ![1, e.symm pq.1, e.symm pq.2]
  else if h2 : p.val < q * q + q then
    ![0, 1, e.symm ⟨p.val - q * q, by omega⟩]
  else
    ![0, 0, 1]

lemma pgDecode_ne_zero {K : Type*} [Field K] {q : ℕ} (e : K ≃ Fin q)
    (p : Fin (q * q + q + 1)) : pgDecode e p ≠ 0 := by
  unfold pgDecode
  split_ifs with h1 h2
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro h; have := congrFun h 2; simp at this

/-- Normalize any nonzero vector `v : Fin 3 → K` to its canonical projective index in
`Fin (q * q + q + 1)`. -/
def pgNorm {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (v : Fin 3 → K) : Fin (q * q + q + 1) :=
  if v 0 ≠ 0 then
    let i := finProdFinEquiv (e (v 1 * (v 0)⁻¹), e (v 2 * (v 0)⁻¹))
    ⟨i.val, by omega⟩
  else if v 1 ≠ 0 then
    ⟨q * q + (e (v 2 * (v 1)⁻¹)).val, by have := (e (v 2 * (v 1)⁻¹)).isLt; omega⟩
  else
    ⟨q * q + q, by omega⟩

lemma pgDecode_pgNorm {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (v : Fin 3 → K) (hv : v ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ pgDecode e (pgNorm e v) = s • v := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := by
        intro h2z; apply hv; funext i; fin_cases i <;> assumption
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, ?_⟩
      have hp : pgNorm e v = ⟨q * q + q, by omega⟩ := by unfold pgNorm; simp [h0, h1]
      rw [hp]; unfold pgDecode
      have h1lt : ¬ q * q + q < q * q := by omega
      have h2lt : ¬ q * q + q < q * q + q := by omega
      simp only [h1lt, h2lt, ↓reduceDIte]
      funext i; fin_cases i
      · simp [Pi.smul_apply, h0]
      · simp [Pi.smul_apply, h1]
      · simp [Pi.smul_apply, inv_mul_cancel₀ h2]
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, ?_⟩
      have hp : pgNorm e v = ⟨q * q + (e (v 2 * (v 1)⁻¹)).val,
          by have := (e (v 2 * (v 1)⁻¹)).isLt; omega⟩ := by
        unfold pgNorm; simp [h0, h1]
      rw [hp]; unfold pgDecode
      have h1lt : ¬ q * q + (e (v 2 * (v 1)⁻¹)).val < q * q := by omega
      have h2lt : q * q + (e (v 2 * (v 1)⁻¹)).val < q * q + q := by
        have := (e (v 2 * (v 1)⁻¹)).isLt; omega
      simp only [h1lt, h2lt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
      funext i; match i with
      | 0 => simp [Pi.smul_apply, h0]
      | 1 => simp [Pi.smul_apply, inv_mul_cancel₀ h1]
      | 2 => simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; ring
  · refine ⟨(v 0)⁻¹, inv_ne_zero h0, ?_⟩
    let idx := finProdFinEquiv (e (v 1 * (v 0)⁻¹), e (v 2 * (v 0)⁻¹))
    have hp : pgNorm e v = ⟨idx.val, by omega⟩ := by unfold pgNorm; simp [h0, idx]
    rw [hp]; unfold pgDecode
    have hlt : idx.val < q * q := idx.isLt
    simp only [hlt, ↓reduceDIte, Fin.eta, idx, Equiv.symm_apply_apply]
    funext i; match i with
    | 0 => simp [Pi.smul_apply, inv_mul_cancel₀ h0]
    | 1 => simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    | 2 => simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; ring

lemma pgDecode_prop_eq {K : Type*} [Field K] {q : ℕ} (e : K ≃ Fin q)
    {p₁ p₂ : Fin (q * q + q + 1)} {s : K} (hs : s ≠ 0)
    (h : pgDecode e p₁ = s • pgDecode e p₂) : p₁ = p₂ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  unfold pgDecode at h0 h1 h2
  by_cases ha1 : p₁.val < q * q
  · simp only [ha1, ↓reduceDIte] at h0 h1 h2
    by_cases hb1 : p₂.val < q * q
    · simp only [hb1, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one] at h0 h1 h2
      subst h0
      have hx := e.symm.injective (by simpa using h1)
      have hy := e.symm.injective (by simpa using h2)
      have hpq : finProdFinEquiv.symm ⟨p₁.val, ha1⟩ = finProdFinEquiv.symm ⟨p₂.val, hb1⟩ :=
        Prod.ext hx hy
      have hfin := finProdFinEquiv.symm.injective hpq
      exact Fin.ext (congrArg (Fin.val (n := q * q)) hfin)
    · simp only [hb1, ↓reduceDIte] at h0
      by_cases hb2 : p₂.val < q * q + q
      · simp only [hb2, ↓reduceDIte] at h0; simp at h0
      · simp only [hb2, ↓reduceDIte] at h0; simp at h0
  · simp only [ha1, ↓reduceDIte] at h0 h1 h2
    by_cases ha2 : p₁.val < q * q + q
    · simp only [ha2, ↓reduceDIte] at h0 h1 h2
      by_cases hb1 : p₂.val < q * q
      · simp only [hb1, ↓reduceDIte] at h0; simp at h0; exact absurd h0.symm hs
      · simp only [hb1, ↓reduceDIte] at h1 h2
        by_cases hb2 : p₂.val < q * q + q
        · simp only [hb2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, mul_one] at h1 h2
          subst h1
          have hz : (⟨p₁.val - q * q, by omega⟩ : Fin q) = ⟨p₂.val - q * q, by omega⟩ :=
            e.symm.injective (by simpa using h2)
          have hval : p₁.val - q * q = p₂.val - q * q := congrArg Fin.val hz
          exact Fin.ext (by omega)
        · simp only [hb2, ↓reduceDIte] at h1; simp at h1
    · simp only [ha2, ↓reduceDIte] at h0 h1 h2
      by_cases hb1 : p₂.val < q * q
      · simp only [hb1, ↓reduceDIte] at h0; simp at h0; exact absurd h0.symm hs
      · simp only [hb1, ↓reduceDIte] at h1
        by_cases hb2 : p₂.val < q * q + q
        · simp only [hb2, ↓reduceDIte] at h1; simp at h1; exact absurd h1.symm hs
        · exact Fin.ext (by omega)

lemma pgNorm_pgDecode {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (p : Fin (q * q + q + 1)) : pgNorm e (pgDecode e p) = p := by
  rcases pgDecode_pgNorm e (pgDecode e p) (pgDecode_ne_zero e p) with ⟨s, hs, heq⟩
  exact pgDecode_prop_eq e hs heq

lemma pgNorm_smul {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    {s : K} (hs : s ≠ 0) (v : Fin 3 → K) (hv : v ≠ 0) :
    pgNorm e (s • v) = pgNorm e v := by
  have hsv : s • v ≠ 0 := smul_ne_zero hs hv
  rcases pgDecode_pgNorm e (s • v) hsv with ⟨t₁, ht₁, h1⟩
  rcases pgDecode_pgNorm e v hv with ⟨t₂, ht₂, h2⟩
  have hrel : pgDecode e (pgNorm e (s • v)) = (t₁ * s * t₂⁻¹) • pgDecode e (pgNorm e v) := by
    rw [h1, h2, smul_smul, smul_smul]
    congr 1; field_simp [ht₂]
  exact pgDecode_prop_eq e (mul_ne_zero (mul_ne_zero ht₁ hs) (inv_ne_zero ht₂)) hrel

/-- Explicit Mathlib bijection between our canonical finite projective plane coordinates
`Fin (q * q + q + 1)` and Mathlib's `Projectivization K (Fin 3 → K)`. -/
def pgEquivProjectivization {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    Fin (q * q + q + 1) ≃ Projectivization K (Fin 3 → K) where
  toFun p := Projectivization.mk K (pgDecode e p) (pgDecode_ne_zero e p)
  invFun := Projectivization.lift (fun v => pgNorm e v.1) (fun v w s hs => by
    have hs0 : s ≠ 0 := fun h0 => v.2 (by rw [hs, h0, zero_smul])
    rw [hs]
    exact pgNorm_smul e hs0 w.1 w.2)
  left_inv p := by
    simp only [Projectivization.lift_mk]
    exact pgNorm_pgDecode e p
  right_inv P := by
    induction P using Projectivization.ind with
    | h v hv =>
      simp only [Projectivization.lift_mk]
      rw [Projectivization.mk_eq_mk_iff]
      rcases pgDecode_pgNorm e v hv with ⟨s, hs, hdec⟩
      exact ⟨Units.mk0 s hs, hdec.symm⟩

/-- Explicit theorem-level bridge: `pgEquivProjectivization e` identifies the point set of
`pgSpace e` with Mathlib's `Projectivization K (Fin 3 → K)` via `pgDecode e`. -/
lemma pgEquivProjectivization_apply {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) (p : Fin (q * q + q + 1)) :
    pgEquivProjectivization e p = Projectivization.mk K (pgDecode e p) (pgDecode_ne_zero e p) ∧
    (pgEquivProjectivization e).symm
      (Projectivization.mk K (pgDecode e p) (pgDecode_ne_zero e p)) = p :=
  ⟨rfl, (pgEquivProjectivization e).symm_apply_apply p⟩

/-- 3×3 determinant of three vectors in `Fin 3 → K` using Mathlib's `Matrix.det`. -/
def det3 {K : Type*} [Field K] (u v w : Fin 3 → K) : K :=
  (Matrix.of ![u, v, w]).det

/-- 3D cross product on `Fin 3 → K`. -/
def cross3 {K : Type*} [Field K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma det3_eq_dotProduct_cross3 {K : Type*} [Field K] (u v w : Fin 3 → K) :
    det3 u v w = dotProduct (cross3 u v) w := by
  unfold det3 cross3
  rw [Matrix.det_fin_three]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma det3_refl {K : Type*} [Field K] (u w : Fin 3 → K) : det3 u u w = 0 := by
  rw [det3_eq_dotProduct_cross3]
  simp [cross3, dotProduct, Fin.sum_univ_three]; ring

lemma det3_symm12 {K : Type*} [Field K] (u v w : Fin 3 → K) : det3 v u w = -det3 u v w := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma det3_symm23 {K : Type*} [Field K] (u v w : Fin 3 → K) : det3 u w v = -det3 u v w := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma det3_smul_right {K : Type*} [Field K] (s : K) (u v w : Fin 3 → K) :
    det3 u v (s • w) = s * det3 u v w := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma det3_smul_left {K : Type*} [Field K] (s : K) (u v w : Fin 3 → K) :
    det3 (s • u) v w = s * det3 u v w := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma det3_smul_mid {K : Type*} [Field K] (s : K) (u v w : Fin 3 → K) :
    det3 u (s • v) w = s * det3 u v w := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- 3D Cramer identity: `dotProduct L C * det3 a b c` expands as a linear combination of `dotProduct L`. -/
lemma cramer_dot3 {K : Type*} [Field K] (L C a b c : Fin 3 → K) :
    dotProduct L C * det3 a b c =
      dotProduct L a * det3 C b c + dotProduct L b * det3 a C c + dotProduct L c * det3 a b C := by
  simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma cross3_ne_zero_of_ne {K : Type*} [Field K] {q : ℕ} (e : K ≃ Fin q)
    {a b : Fin (q * q + q + 1)} (hab : a ≠ b) :
    cross3 (pgDecode e a) (pgDecode e b) ≠ 0 := by
  intro hzero
  have h0 := congrFun hzero 0
  have h1 := congrFun hzero 1
  have h2 := congrFun hzero 2
  simp only [cross3, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  set u := pgDecode e a
  set v := pgDecode e b
  have hu : u ≠ 0 := pgDecode_ne_zero e a
  have hv : v ≠ 0 := pgDecode_ne_zero e b
  have hex : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨i, hvi⟩
  have hprop : u = (u i * (v i)⁻¹) • v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have hcross : u j * v i = u i * v j := by
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => linear_combination -h2
      | 0, 2 => linear_combination h1
      | 1, 0 => linear_combination h2
      | 1, 1 => rfl
      | 1, 2 => linear_combination -h0
      | 2, 0 => linear_combination -h1
      | 2, 1 => linear_combination h0
      | 2, 2 => rfl
    calc u j = u j * v i * (v i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hvi, mul_one]
      _ = u i * v j * (v i)⁻¹ := by rw [hcross]
      _ = u i * (v i)⁻¹ * v j := by ring
  have hs0 : u i * (v i)⁻¹ ≠ 0 := by
    intro hs; rw [hs, zero_smul] at hprop; exact hu hprop
  exact hab (pgDecode_prop_eq e hs0 hprop)

lemma det3_zero_of_ortho {K : Type*} [Field K] {n u v w : Fin 3 → K} (hn : n ≠ 0)
    (hu : dotProduct n u = 0) (hv : dotProduct n v = 0) (hw : dotProduct n w = 0) :
    det3 u v w = 0 := by
  have hex : ∃ i : Fin 3, n i ≠ 0 := by
    by_contra hall; push Not at hall; exact hn (funext hall)
  rcases hex with ⟨i, hni⟩
  have hcr := cramer_dot3 n (Pi.single i 1) u v w
  rw [hu, hv, hw] at hcr
  have hdot : dotProduct n (Pi.single i (1 : K)) = n i := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot] at hcr
  simp only [zero_mul, add_zero] at hcr
  exact (mul_eq_zero.mp hcr).resolve_left hni

lemma det3_ortho_dot_zero {K : Type*} [Field K] {L a b w : Fin 3 → K}
    (hL : L ≠ 0) (hab : cross3 a b ≠ 0)
    (hLa : dotProduct L a = 0) (hLb : dotProduct L b = 0) :
    det3 a b w = 0 ↔ dotProduct L w = 0 := by
  constructor
  · intro hdet
    have hex : ∃ i : Fin 3, (cross3 a b) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rcases hex with ⟨i, hci⟩
    have hmul : (cross3 a b) i * dotProduct L w = 0 := by
      have hcr : ∀ j : Fin 3, (cross3 a b) j * L i = (cross3 a b) i * L j := fun j => by
        have h0 : (cross3 a b) 0 * L 1 - (cross3 a b) 1 * L 0 = 0 := by
          have : (cross3 a b) 0 * L 1 - (cross3 a b) 1 * L 0 =
              b 2 * dotProduct L a - a 2 * dotProduct L b := by
            simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one]; ring
          rw [this, hLa, hLb]; ring
        have h1 : (cross3 a b) 1 * L 2 - (cross3 a b) 2 * L 1 = 0 := by
          have : (cross3 a b) 1 * L 2 - (cross3 a b) 2 * L 1 =
              b 0 * dotProduct L a - a 0 * dotProduct L b := by
            simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; ring
          rw [this, hLa, hLb]; ring
        have h2 : (cross3 a b) 2 * L 0 - (cross3 a b) 0 * L 2 = 0 := by
          have : (cross3 a b) 2 * L 0 - (cross3 a b) 0 * L 2 =
              b 1 * dotProduct L a - a 1 * dotProduct L b := by
            simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val]; ring
          rw [this, hLa, hLb]; ring
        match i, j with
        | 0, 0 => rfl
        | 0, 1 => linear_combination -h0
        | 0, 2 => linear_combination h2
        | 1, 0 => linear_combination h0
        | 1, 1 => rfl
        | 1, 2 => linear_combination -h1
        | 2, 0 => linear_combination -h2
        | 2, 1 => linear_combination h1
        | 2, 2 => rfl
      calc (cross3 a b) i * dotProduct L w
          = ∑ j : Fin 3, ((cross3 a b) i * L j) * w j := by
            simp only [dotProduct, Finset.mul_sum, mul_assoc]
        _ = ∑ j : Fin 3, ((cross3 a b) j * L i) * w j :=
            Finset.sum_congr rfl fun j _ => by rw [← hcr j]
        _ = L i * dotProduct (cross3 a b) w := by
            simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = L i * det3 a b w := by rw [det3_eq_dotProduct_cross3]
        _ = 0 := by rw [hdet, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hci
  · intro hLw
    exact det3_zero_of_ortho hL hLa hLb hLw

/-- The finite projective plane `PG(2, K)` as a genuine `FinLinSpace (q * q + q + 1)` over any
Mathlib finite field `[Field K] [DecidableEq K]` with `e : K ≃ Fin q`, with collinearity given
by vanishing of the 3×3 determinant `det3`. -/
def pgSpace {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    FinLinSpace (q * q + q + 1) where
  col a b c := decide (det3 (pgDecode e a) (pgDecode e b) (pgDecode e c) = 0)
  col_refl a b := by simp [det3_refl]
  col_symm12 a b c h := by
    simp only [decide_eq_true_eq] at h ⊢
    rw [det3_symm12, h, neg_zero]
  col_symm23 a b c h := by
    simp only [decide_eq_true_eq] at h ⊢
    rw [det3_symm23, h, neg_zero]
  col_trans {a b c d} hab hc hd := by
    simp only [decide_eq_true_eq] at hc hd ⊢
    let L := cross3 (pgDecode e a) (pgDecode e b)
    have hL : L ≠ 0 := cross3_ne_zero_of_ne e hab
    have hLa : dotProduct L (pgDecode e a) = 0 := by
      simp only [L, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    have hLc : dotProduct L (pgDecode e c) = 0 := by rwa [← det3_eq_dotProduct_cross3]
    have hLd : dotProduct L (pgDecode e d) = 0 := by rwa [← det3_eq_dotProduct_cross3]
    exact det3_zero_of_ortho hL hLa hLc hLd

/-- **Main Theorem 4 (`M4`: `all_even_order_projective_planes_elation_p2_wins`)**:
For **every** Mathlib finite field `[Field K] [Fintype K] [DecidableEq K]` of characteristic 2
(`(2 : K) = 0`, covering all `PG(2, 2^h)`, `h ≥ 1`) and every bijection `e : K ≃ Fin q`:
1. `pgEquivProjectivization e` gives an explicit bijection `Fin (q * q + q + 1) ≃ Projectivization K (Fin 3 → K)`;
2. The linear-shear involutive elation `T(w) = w + (L ⬝ᵥ w) • C` with center `C = a + b` on the
   opening line `ℓ = L(p₁, p₂)` satisfies all three hypotheses of Theorem 2, proving unconditionally
   that `PG(2, K)` is a `P`-position (`¬ WinsNext (pgSpace e) emptySet ∧ grundy (pgSpace e) emptySet = 0`).
*(Note: at `q = 2`, `PG(2, ZMod 2) = STS(7)` matches the `Nofil` census of Huggan–Huntemann–Stevens 2022.)* -/
theorem all_even_order_projective_planes_elation_p2_wins
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (hchar2 : (2 : K) = 0) :
    ¬ WinsNext (pgSpace e) emptySet ∧ grundy (pgSpace e) emptySet = 0 := by
  have h11 : (1 : K) + 1 = 0 := by linear_combination hchar2
  have h2q : 2 ≤ q := by
    have hcard : Fintype.card K = q := (Fintype.card_congr e).trans (Fintype.card_fin q)
    have h2K : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  apply involutive_collineation_pairing_theorem (pgSpace e)
  intro p₁
  -- Pick a distinct second point `p₂ ≠ p₁`!
  let p₂ : Fin (q * q + q + 1) :=
    if p₁.val = 0 then ⟨1, by nlinarith⟩ else ⟨0, by omega⟩
  have hp₂_ne : p₂ ≠ p₁ := by
    dsimp only [p₂]
    split_ifs with h0
    · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    · intro heq; have := congrArg Fin.val heq; dsimp only at this; exact h0 this.symm
  let a := pgDecode e p₁
  let b := pgDecode e p₂
  let L := cross3 a b
  let C := a + b
  have hL_ne : L ≠ 0 := cross3_ne_zero_of_ne e (Ne.symm hp₂_ne)
  have hLa : dotProduct L a = 0 := by
    simp only [L, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hLb : dotProduct L b = 0 := by
    simp only [L, cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hLC : dotProduct L C = 0 := by
    dsimp only [C]; rw [dotProduct_add, hLa, hLb, add_zero]
  let T : (Fin 3 → K) → (Fin 3 → K) := fun w => w + (dotProduct L w) • C
  have hT_inv : ∀ w : Fin 3 → K, T (T w) = w := fun w => by
    dsimp only [T]
    rw [dotProduct_add, dotProduct_smul, hLC, smul_zero, add_zero, add_assoc, ← add_smul]
    have h2s : dotProduct L w + dotProduct L w = 0 := by linear_combination dotProduct L w * h11
    rw [h2s, zero_smul, add_zero]
  have hT_smul : ∀ (s : K) (w : Fin 3 → K), T (s • w) = s • T w := fun s w => by
    funext i; simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]; ring
  have hT_ne : ∀ w : Fin 3 → K, w ≠ 0 → T w ≠ 0 := fun w hw hTz => by
    have := congrArg T hTz
    rw [hT_inv] at this
    have hT0 : T 0 = 0 := by simp [T]
    rw [hT0] at this; exact hw this
  have hT_det : ∀ u v w : Fin 3 → K, det3 (T u) (T v) (T w) = det3 u v w := fun u v w => by
    have hcr := cramer_dot3 L C u v w
    rw [hLC, zero_mul] at hcr
    have hexp : det3 (T u) (T v) (T w) - det3 u v w =
        dotProduct L u * det3 C v w + dotProduct L v * det3 u C w + dotProduct L w * det3 u v C := by
      simp only [T, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    linear_combination hexp - hcr
  let σ : Fin (q * q + q + 1) → Fin (q * q + q + 1) := fun p => pgNorm e (T (pgDecode e p))
  have hσ_inv : ∀ p, σ (σ p) = p := fun p => by
    dsimp only [σ]
    rcases pgDecode_pgNorm e (T (pgDecode e p)) (hT_ne _ (pgDecode_ne_zero e p)) with ⟨s, hs, hdec⟩
    rw [hdec, hT_smul, hT_inv, pgNorm_smul e hs _ (pgDecode_ne_zero e p), pgNorm_pgDecode]
  have hσ_col : IsInvolutiveCollineation (pgSpace e) σ := by
    refine ⟨hσ_inv, fun x y z h => ?_⟩
    simp only [pgSpace, decide_eq_true_eq] at h ⊢
    dsimp only [σ]
    rcases pgDecode_pgNorm e (T (pgDecode e x)) (hT_ne _ (pgDecode_ne_zero e x)) with ⟨sx, _, hdx⟩
    rcases pgDecode_pgNorm e (T (pgDecode e y)) (hT_ne _ (pgDecode_ne_zero e y)) with ⟨sy, _, hdy⟩
    rcases pgDecode_pgNorm e (T (pgDecode e z)) (hT_ne _ (pgDecode_ne_zero e z)) with ⟨sz, _, hdz⟩
    rw [hdx, hdy, hdz, det3_smul_left, det3_smul_mid, det3_smul_right, hT_det, h]
    ring
  have hσ_p1 : σ p₁ = p₁ := by
    dsimp only [σ, T]
    change pgNorm e (a + dotProduct L a • C) = p₁
    rw [hLa, zero_smul, add_zero]; exact pgNorm_pgDecode e p₁
  have hσ_p2 : σ p₂ = p₂ := by
    dsimp only [σ, T]
    change pgNorm e (b + dotProduct L b • C) = p₂
    rw [hLb, zero_smul, add_zero]; exact pgNorm_pgDecode e p₂
  refine ⟨p₂, σ, hp₂_ne, hσ_col, Or.inr ⟨hσ_p1, hσ_p2⟩, fun z hz => ?_, fun x hx z hzp _ => ?_⟩
  · -- Hypothesis (ii): every fixed point `z` has `dotProduct L (pgDecode e z) = 0`, so `z ∈ L(p₁, p₂)`!
    simp only [pgSpace, decide_eq_true_eq]
    rw [det3_ortho_dot_zero hL_ne hL_ne hLa hLb]
    rcases pgDecode_pgNorm e (T (pgDecode e z)) (hT_ne _ (pgDecode_ne_zero e z)) with ⟨s, hs, hdec⟩
    change pgNorm e (T (pgDecode e z)) = z at hz
    rw [hz] at hdec
    by_contra hLz
    -- `pgDecode e z = s • (pgDecode e z + (L·z) • C)` forces `(1 - s) • z = (s * L·z) • C`,
    -- so taking `dotProduct L` gives `(1 - s) * (L·z) = 0`, hence `s = 1`, hence `(L·z) • C = 0`, contradiction!
    have hdot := congrArg (dotProduct L) hdec
    simp only [T, dotProduct_smul, dotProduct_add, hLC, smul_eq_mul] at hdot
    have hs1 : s = 1 := by
      have : (1 - s) * dotProduct L (pgDecode e z) = 0 := by linear_combination hdot
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hLz)).symm
    rw [hs1, one_smul] at hdec
    have hCz : dotProduct L (pgDecode e z) • C = 0 := by
      have := congrArg (fun u => u - pgDecode e z) hdec
      dsimp only [T] at this
      simpa using this.symm
    have hC0 : C = 0 := (smul_eq_zero.mp hCz).resolve_left hLz
    -- `a + b = 0` in char 2 means `a = b`, contradicting `p₂ ≠ p₁`!
    have hab_eq : a = b := by
      funext i
      have hi := congrFun hC0 i
      dsimp only [C, Pi.add_apply, Pi.zero_apply] at hi
      linear_combination hi - b i * h11
    exact hp₂_ne (pgDecode_prop_eq e one_ne_zero (by simpa [a, b] using hab_eq.symm))
  · -- Hypothesis (iii): for `x ≠ σ x`, `L(x, σ x)` meets `L(a, b)` solely at `C = a + b ∉ {a, b}`!
    simp only [pgSpace, decide_eq_false_iff_not]
    intro hdet
    dsimp only [σ] at hdet
    rcases pgDecode_pgNorm e (T (pgDecode e x)) (hT_ne _ (pgDecode_ne_zero e x)) with ⟨s, hs, hdec⟩
    rw [hdec, det3_smul_mid] at hdet
    have hdet' : det3 (pgDecode e x) (T (pgDecode e x)) (pgDecode e z) = 0 :=
      (mul_eq_zero.mp hdet).resolve_left hs
    have hLx : dotProduct L (pgDecode e x) ≠ 0 := by
      intro hLx0
      apply hx
      dsimp only [σ, T]
      rw [hLx0, zero_smul, add_zero]
      exact pgNorm_pgDecode e x
    -- `det3 x (x + (L·x) C) z = (L·x) * det3 x C z = 0`, so `det3 x C z = 0`!
    have hexp : det3 (pgDecode e x) (T (pgDecode e x)) (pgDecode e z) =
        dotProduct L (pgDecode e x) * det3 (pgDecode e x) C (pgDecode e z) := by
      simp only [T, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hexp] at hdet'
    have hdetC : det3 (pgDecode e x) C (pgDecode e z) = 0 :=
      (mul_eq_zero.mp hdet').resolve_left hLx
    -- For `z = p₁` (`a`), `det3 x (a + b) a = det3 x b a = -det3 a b x = -(L·x) ≠ 0`;
    -- for `z = p₂` (`b`), `det3 x (a + b) b = det3 x a b = det3 a b x = L·x ≠ 0`!
    rcases hzp with rfl | rfl
    · have hid : det3 (pgDecode e x) C a = -dotProduct L (pgDecode e x) := by
        simp only [C, L, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
          Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hid] at hdetC
      exact hLx (neg_eq_zero.mp hdetC)
    · have hid : det3 (pgDecode e x) C b = dotProduct L (pgDecode e x) := by
        simp only [C, L, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
          Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hid] at hdetC
      exact hLx hdetC

-- ============================================================================
-- SECTION 5: ODD-ORDER PROJECTIVE PLANES — HARMONIC HOMOLOGY OBSTRUCTION,
--            QVIST–SEGRE BOUND, AND PG(2, 3) / PG(2, 5) RIGIDITY (THEOREM 5 / M5)
-- ============================================================================

/-- A projective involution `σ` on `PG(2, K)` is a **harmonic homology** if it is induced by
a linear reflection `T(w) = w - (2 * (L ⬝ᵥ w) * (L ⬝ᵥ C)⁻¹) • C` with axis `L ≠ 0` and
off-axis center `C` (`L ⬝ᵥ C ≠ 0`). -/
def IsHarmonicHomology {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (σ : Fin (q * q + q + 1) → Fin (q * q + q + 1)) : Prop :=
  ∃ L C : Fin 3 → K, L ≠ 0 ∧ dotProduct L C ≠ 0 ∧
    ∀ p : Fin (q * q + q + 1),
      σ p = pgNorm e (pgDecode e p - (2 * dotProduct L (pgDecode e p) * (dotProduct L C)⁻¹) • C)

/-- Over EVERY odd-characteristic finite field `K` (`(2 : K) ≠ 0`), every harmonic homology `σ`
fixes BOTH its entire axis `axis(L)` AND its off-axis center `C`, so `Fix(σ)` is NEVER contained
in any single line `L(p₁, p₂)` — universally obstructing Hypothesis (ii) of Theorem 2. -/
lemma harmonic_homology_violates_pairing_hyp_ii
    {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (hodd : (2 : K) ≠ 0) {σ : Fin (q * q + q + 1) → Fin (q * q + q + 1)}
    (hh : IsHarmonicHomology e σ) (p₁ p₂ : Fin (q * q + q + 1)) (hp12 : p₁ ≠ p₂) :
    ¬ (∀ z : Fin (q * q + q + 1), σ z = z → (pgSpace e).col p₁ p₂ z = true) := by
  rcases hh with ⟨L, C, hL, hLC, hσ⟩
  intro hall
  have hC_ne : C ≠ 0 := fun h0 => hLC (by simp [h0])
  -- Helper: any nonzero vector `v` orthogonal to `L` defines a fixed point `pgNorm e v` of `σ`.
  have hfix_axis : ∀ v : Fin 3 → K, v ≠ 0 → dotProduct L v = 0 → σ (pgNorm e v) = pgNorm e v := by
    intro v hv hLv
    rw [hσ]
    rcases pgDecode_pgNorm e v hv with ⟨s, hs, hdec⟩
    have hdot : dotProduct L (pgDecode e (pgNorm e v)) = 0 := by
      rw [hdec, dotProduct_smul, hLv, smul_zero]
    rw [hdot, mul_zero, zero_mul, zero_smul, sub_zero, pgNorm_pgDecode]
  -- The off-axis center `pgNorm e C` is also fixed by `σ`.
  have hfix_center : σ (pgNorm e C) = pgNorm e C := by
    rw [hσ]
    rcases pgDecode_pgNorm e C hC_ne with ⟨s, hs, hdec⟩
    have hvec : pgDecode e (pgNorm e C) -
        (2 * dotProduct L (pgDecode e (pgNorm e C)) * (dotProduct L C)⁻¹) • C = (-s) • C := by
      rw [hdec, dotProduct_smul, smul_eq_mul]
      have hcoef : 2 * (s * dotProduct L C) * (dotProduct L C)⁻¹ = 2 * s := by
        field_simp [hLC]
      rw [hcoef]
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, pgNorm_smul e (neg_ne_zero.mpr hs) C hC_ne]
  -- Construct two linearly independent vectors `u, v` on `axis(L)` with `det3 u v C ≠ 0`.
  have hex : ∃ u v : Fin 3 → K, u ≠ 0 ∧ v ≠ 0 ∧
      dotProduct L u = 0 ∧ dotProduct L v = 0 ∧ det3 u v C ≠ 0 := by
    by_cases h0 : L 0 ≠ 0
    · refine ⟨![-L 1, L 0, 0], ![-L 2, 0, L 0], ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact h0 (by simpa using congrFun h 1)
      · intro h; exact h0 (by simpa using congrFun h 2)
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · have hdet : det3 ![-L 1, L 0, 0] ![-L 2, 0, L 0] C = L 0 * dotProduct L C := by
          simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [hdet]; exact mul_ne_zero h0 hLC
    · push Not at h0
      by_cases h1 : L 1 ≠ 0
      · refine ⟨![L 1, -L 0, 0], ![0, -L 2, L 1], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact h1 (by simpa using congrFun h 0)
        · intro h; exact h1 (by simpa using congrFun h 2)
        · simp [dotProduct, Fin.sum_univ_three]; ring
        · simp [dotProduct, Fin.sum_univ_three]; ring
        · have hdet : det3 ![L 1, -L 0, 0] ![0, -L 2, L 1] C = -(L 1 * dotProduct L C) := by
            simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
          rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero h1 hLC)
      · push Not at h1
        have h2 : L 2 ≠ 0 := fun h2z => hL (funext fun i => by fin_cases i <;> assumption)
        refine ⟨![L 2, 0, -L 0], ![0, L 2, -L 1], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact h2 (by simpa using congrFun h 0)
        · intro h; exact h2 (by simpa using congrFun h 1)
        · simp [dotProduct, Fin.sum_univ_three]; ring
        · simp [dotProduct, Fin.sum_univ_three]; ring
        · have hdet : det3 ![L 2, 0, -L 0] ![0, L 2, -L 1] C = L 2 * dotProduct L C := by
            simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
          rw [hdet]; exact mul_ne_zero h2 hLC
  rcases hex with ⟨u, v, hu, hv, hLu, hLv, hdet_ne⟩
  -- Since `pgNorm e u`, `pgNorm e v`, `pgNorm e C` are all fixed, they all lie on `L(p₁, p₂)`.
  let N := cross3 (pgDecode e p₁) (pgDecode e p₂)
  have hN : N ≠ 0 := cross3_ne_zero_of_ne e hp12
  have hortho : ∀ w : Fin 3 → K, w ≠ 0 → σ (pgNorm e w) = pgNorm e w → dotProduct N w = 0 := by
    intro w hw hfix
    have hcol := hall (pgNorm e w) hfix
    simp only [pgSpace, decide_eq_true_eq, det3_eq_dotProduct_cross3] at hcol
    rcases pgDecode_pgNorm e w hw with ⟨s, hs, hdec⟩
    rw [hdec, dotProduct_smul, smul_eq_mul] at hcol
    exact (mul_eq_zero.mp hcol).resolve_left hs
  have hNu := hortho u hu (hfix_axis u hu hLu)
  have hNv := hortho v hv (hfix_axis v hv hLv)
  have hNC := hortho C hC_ne hfix_center
  -- Note `hodd` witnesses that this theorem is specifically for odd characteristic (`(2 : K) ≠ 0`,
  -- where the center is strictly off-axis and the homology is non-trivial).
  have _ := hodd
  exact hdet_ne (det3_zero_of_ortho hN hNu hNv hNC)

/-- Linear dependence extraction: if `cross3 u v ≠ 0` and `det3 u v w = 0`, then `w` is an
explicit linear combination `α • u + β • v`. -/
lemma lin_comb_of_det3_zero {K : Type*} [Field K] {u v w : Fin 3 → K}
    (huv : cross3 u v ≠ 0) (hdet : det3 u v w = 0) :
    ∃ α β : K, w = α • u + β • v := by
  rw [det3_eq_dotProduct_cross3] at hdet
  simp only [cross3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hdet
  by_cases h0 : u 1 * v 2 - u 2 * v 1 ≠ 0
  · refine ⟨(w 1 * v 2 - w 2 * v 1) / (u 1 * v 2 - u 2 * v 1),
      (u 1 * w 2 - u 2 * w 1) / (u 1 * v 2 - u 2 * v 1), ?_⟩
    funext i; match i with
    | 0 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff h0]; linear_combination hdet
    | 1 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff h0]; ring
    | 2 =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff h0]; ring
  · push Not at h0
    by_cases h1 : u 2 * v 0 - u 0 * v 2 ≠ 0
    · refine ⟨(w 2 * v 0 - w 0 * v 2) / (u 2 * v 0 - u 0 * v 2),
        (u 2 * w 0 - u 0 * w 2) / (u 2 * v 0 - u 0 * v 2), ?_⟩
      funext i; match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h1]; ring
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h1]; linear_combination hdet
      | 2 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h1]; ring
    · push Not at h1
      have h2 : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
        intro h2z; apply huv; funext i; match i with
        | 0 => simpa [cross3] using h0
        | 1 => simpa [cross3] using h1
        | 2 => simpa [cross3] using h2z
      refine ⟨(w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0),
        (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0), ?_⟩
      funext i; match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h2]; ring
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h2]; ring
      | 2 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff h2]; linear_combination hdet

/-- Every punctured projective line `L(p, a) \ {p}` in `PG(2, K)` has exact cardinality `q`. -/
lemma pg_punctured_line_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (e : K ≃ Fin q) {p a : Fin (q * q + q + 1)} (hpa : p ≠ a) :
    ((Finset.univ.erase p).filter (fun x => (pgSpace e).col p a x = true)).card = q := by
  let vp := pgDecode e p
  let va := pgDecode e a
  have hcr : cross3 vp va ≠ 0 := cross3_ne_zero_of_ne e hpa
  have hlin_ne : ∀ t : K, va + t • vp ≠ 0 := fun t hz => by
    have hEq : va = (-t) • vp := by
      funext i; have hi := congrFun hz i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    by_cases ht : t = 0
    · rw [ht, neg_zero, zero_smul] at hEq; exact pgDecode_ne_zero e a hEq
    · exact hpa.symm (pgDecode_prop_eq e (neg_ne_zero.mpr ht) hEq)
  let f : K → Fin (q * q + q + 1) := fun t => pgNorm e (va + t • vp)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    rcases pgDecode_pgNorm e (va + t₁ • vp) (hlin_ne t₁) with ⟨s₁, hs₁, h1⟩
    rcases pgDecode_pgNorm e (va + t₂ • vp) (hlin_ne t₂) with ⟨s₂, hs₂, h2⟩
    have hrel : s₁ • (va + t₁ • vp) = s₂ • (va + t₂ • vp) := by
      dsimp only [f] at heq
      rw [← h1, ← h2, heq]
    -- Taking `cross3 vp` eliminates `vp` and gives `(s₁ - s₂) • cross3 vp va = 0`, so `s₁ = s₂`!
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hdep : (s₁ - s₂) • va = (s₂ * t₂ - s₁ * t₁) • vp := by
        funext i; have hi := congrFun hrel i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have hprop : va = ((s₁ - s₂)⁻¹ * (s₂ * t₂ - s₁ * t₁)) • vp := by
        funext i; have hi := congrFun hdep i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
        field_simp [hsub]; linear_combination hi
      by_cases hc0 : (s₁ - s₂)⁻¹ * (s₂ * t₂ - s₁ * t₁) = 0
      · rw [hc0, zero_smul] at hprop; exact pgDecode_ne_zero e a hprop
      · exact hpa.symm (pgDecode_prop_eq e hc0 hprop)
    subst hs_eq
    have ht_vec : (s₁ * (t₁ - t₂)) • vp = 0 := by
      funext i; have hi := congrFun hrel i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hmul0 : s₁ * (t₁ - t₂) = 0 := by
      by_contra hnz
      exact pgDecode_ne_zero e p (by
        funext i; have hi := congrFun ht_vec i
        simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        exact (mul_eq_zero.mp hi).resolve_left hnz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hs₁)
  have hEqSet : (Finset.univ.erase p).filter (fun x => (pgSpace e).col p a x = true) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      true_and, pgSpace, decide_eq_true_eq]
    constructor
    · rintro ⟨hxp, hdet⟩
      rcases lin_comb_of_det3_zero hcr hdet with ⟨α, β, hcomb⟩
      have hβ : β ≠ 0 := by
        intro hβ0
        rw [hβ0, zero_smul, add_zero] at hcomb
        by_cases hα : α = 0
        · rw [hα, zero_smul] at hcomb; exact pgDecode_ne_zero e x hcomb
        · exact hxp (pgDecode_prop_eq e hα hcomb)
      refine ⟨β⁻¹ * α, ?_⟩
      have hsc : β⁻¹ • pgDecode e x = va + (β⁻¹ * α) • vp := by
        rw [hcomb, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul, add_comm]
      dsimp only [f]
      rw [← hsc, pgNorm_smul e (inv_ne_zero hβ) (pgDecode e x) (pgDecode_ne_zero e x),
        pgNorm_pgDecode]
    · rintro ⟨t, rfl⟩
      rcases pgDecode_pgNorm e (va + t • vp) (hlin_ne t) with ⟨s, hs, hdec⟩
      refine ⟨?_, ?_⟩
      · intro hfp
        dsimp only [f] at hfp
        rw [hfp] at hdec
        have hva : va = (s⁻¹ - t) • vp := by
          funext i; have hi := congrFun hdec i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
          field_simp [hs]; linear_combination -hi
        by_cases hc0 : s⁻¹ - t = 0
        · rw [hc0, zero_smul] at hva; exact pgDecode_ne_zero e a hva
        · exact hpa.symm (pgDecode_prop_eq e hc0 hva)
      · rw [hdec, det3_smul_right]
        have h0 : det3 vp va (va + t • vp) = 0 := by
          simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; ring
        rw [h0, mul_zero]
  rw [hEqSet, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  exact (Fintype.card_congr e).trans (Fintype.card_fin q)

/-- Fixed-point-free involution parity lemma on a finite set: if `τ` preserves `T`, is an
involution on `T`, and has no fixed points in `T`, then `2 ∣ T.card`. -/
lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ n (T : Finset α) (τ : α → α), T.card ≤ n →
      (∀ x ∈ T, τ x ∈ T) → (∀ x ∈ T, τ (τ x) = x) → (∀ x ∈ T, τ x ≠ x) →
      2 ∣ T.card := by
  intro n
  induction n with
  | zero =>
    intro T _ hle _ _ _
    have h0 : T.card = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0]; exact dvd_zero 2
  | succ n ih =>
    intro T τ hle hmem hinv hfpf
    by_cases hemp : T = ∅
    · rw [hemp, Finset.card_empty]; exact dvd_zero 2
    · rcases Finset.ne_empty_iff_nonempty.mp hemp with ⟨x, hx⟩
      let T' := (T.erase x).erase (τ x)
      have hτx_mem : τ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfpf x hx, hmem x hx⟩
      have hcard' : T'.card + 2 = T.card := by
        have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hτx_mem
        have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        omega
      have hT'_sub : T' ⊆ T := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hT'_mem : ∀ y ∈ T', τ y ∈ T' := by
        intro y hy
        have hyT : y ∈ T := hT'_sub hy
        have hy_ne_τx : y ≠ τ x := (Finset.mem_erase.mp hy).1
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyT⟩⟩
        · intro h; apply hy_ne_x
          have := congrArg τ h; rwa [hinv y hyT, hinv x hx] at this
        · intro h; apply hy_ne_τx
          have := congrArg τ h; rwa [hinv y hyT] at this
      have hdvd := ih T' τ (by omega) hT'_mem (fun y hy => hinv y (hT'_sub hy))
        (fun y hy => hfpf y (hT'_sub hy))
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- **Universal Odd-Order Qvist–Segre Projective Arc Upper Bound**: Over EVERY odd-order finite
field `[Field K] [Fintype K] [DecidableEq K]` (`|K| = q`, `q % 2 = 1`), every arc `A` in
`PG(2, K)` satisfies `cardSet A ≤ q + 1` (Bose 1947 / Qvist 1952 / Segre 1955). -/
theorem odd_projective_arc_card_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (e : K ≃ Fin q) (hodd : q % 2 = 1)
    {A : PtSet (q * q + q + 1)} (hA : IsArc (pgSpace e) A) :
    cardSet A ≤ q + 1 := by
  have h2q : 2 ≤ q := by
    have hcard : Fintype.card K = q := (Fintype.card_congr e).trans (Fintype.card_fin q)
    have h2K : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  have h3q : 3 ≤ q := by omega
  rw [cardSet_eq_finset_card]
  by_cases hemp : toFinset A = ∅
  · rw [hemp, Finset.card_empty]; omega
  · -- For any `p ∈ toFinset A`, the punctured secants `S(p, a)` for `a ∈ (toFinset A).erase p`
    -- are pairwise disjoint subsets of `Finset.univ.erase p`, each of size `q`.
    let S : Fin (q * q + q + 1) → Fin (q * q + q + 1) → Finset (Fin (q * q + q + 1)) :=
      fun p a => (Finset.univ.erase p).filter (fun x => (pgSpace e).col p a x = true)
    have hdisj : ∀ p ∈ toFinset A, Set.PairwiseDisjoint (↑((toFinset A).erase p) : Set _) (S p) := by
      intro p hp a ha b hb hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hxa hxb
      have hpa : p ≠ a := (Finset.mem_erase.mp ha).1.symm
      have hpb : p ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hcol_ab : (pgSpace e).col p a b = true := by
        have h1 : (pgSpace e).col p x a = true := (pgSpace e).col_symm23 p a x hxa.2
        have h2 : (pgSpace e).col p x b = true := (pgSpace e).col_symm23 p b x hxb.2
        exact (pgSpace e).col_trans (Ne.symm hxa.1) h1 h2
      have hbad := hA p a b ((mem_toFinset_iff A p).mp hp)
        ((mem_toFinset_iff A a).mp (Finset.mem_of_mem_erase ha))
        ((mem_toFinset_iff A b).mp (Finset.mem_of_mem_erase hb))
        hpa hpb hab
      rw [hcol_ab] at hbad; cases hbad
    have hbiU_card : ∀ p ∈ toFinset A,
        (((toFinset A).erase p).biUnion (S p)).card = ((toFinset A).card - 1) * q := by
      intro p hp
      rw [Finset.card_biUnion (hdisj p hp)]
      have hsum : ∑ a ∈ (toFinset A).erase p, (S p a).card =
          ∑ _a ∈ (toFinset A).erase p, q :=
        Finset.sum_congr rfl fun a ha =>
          pg_punctured_line_card e (Finset.mem_erase.mp ha).1.symm
      rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp]
    have hbiU_sub : ∀ p ∈ toFinset A,
        ((toFinset A).erase p).biUnion (S p) ⊆ Finset.univ.erase p := by
      intro p _ x hx
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hxS⟩
      exact (Finset.mem_filter.mp hxS).1
    -- First obtain `card ≤ q + 2`.
    rcases Finset.ne_empty_iff_nonempty.mp hemp with ⟨p₀, hp₀⟩
    have hle_univ : ((toFinset A).card - 1) * q ≤ q * q + q := by
      calc ((toFinset A).card - 1) * q
          = (((toFinset A).erase p₀).biUnion (S p₀)).card := (hbiU_card p₀ hp₀).symm
        _ ≤ (Finset.univ.erase p₀).card := Finset.card_le_card (hbiU_sub p₀ hp₀)
        _ = q * q + q := by simp [Finset.card_erase_of_mem]
    have hcard_le_q2 : (toFinset A).card ≤ q + 2 := by
      have hmul : ((toFinset A).card - 1) * q ≤ (q + 1) * q := by nlinarith
      have hsub : (toFinset A).card - 1 ≤ q + 1 := Nat.le_of_mul_le_mul_right hmul (by omega)
      omega
    -- Rule out equality `card = q + 2` (odd!) via the Qvist exterior-point involution!
    by_contra hgt
    have hcard_eq : (toFinset A).card = q + 2 := by omega
    have hlt_univ : (toFinset A).card < (Finset.univ : Finset (Fin (q * q + q + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; nlinarith
    have hexQ : ∃ Q : Fin (q * q + q + 1), Q ∉ toFinset A := by
      by_contra hall; push Not at hall
      have : Finset.univ ⊆ toFinset A := fun x _ => hall x
      have := Finset.card_le_card this
      omega
    rcases hexQ with ⟨Q, hQ⟩
    -- For every `p ∈ toFinset A`, `((toFinset A).erase p).biUnion (S p) = Finset.univ.erase p`.
    have hbiU_eq : ∀ p ∈ toFinset A,
        ((toFinset A).erase p).biUnion (S p) = Finset.univ.erase p := by
      intro p hp
      apply Finset.eq_of_subset_of_card_le (hbiU_sub p hp)
      rw [hbiU_card p hp, hcard_eq]
      have hcu : (Finset.univ.erase p).card = q * q + q := by simp [Finset.card_erase_of_mem]
      have hsub : q + 2 - 1 = q + 1 := by omega
      rw [hcu, hsub]; nlinarith
    -- Every `p ∈ toFinset A` has a unique partner `τ p ∈ (toFinset A).erase p` collinear with `Q`.
    have hex_partner : ∀ p ∈ toFinset A,
        ∃ a ∈ (toFinset A).erase p, (pgSpace e).col p a Q = true := by
      intro p hp
      have hQp : Q ∈ Finset.univ.erase p :=
        Finset.mem_erase.mpr ⟨fun h => hQ (h ▸ hp), Finset.mem_univ Q⟩
      rw [← hbiU_eq p hp] at hQp
      rcases Finset.mem_biUnion.mp hQp with ⟨a, ha, hQS⟩
      exact ⟨a, ha, (Finset.mem_filter.mp hQS).2⟩
    classical
    let τ : Fin (q * q + q + 1) → Fin (q * q + q + 1) := fun p =>
      if hp : p ∈ toFinset A then (hex_partner p hp).choose else p
    have hτ_spec : ∀ p (hp : p ∈ toFinset A),
        τ p ∈ (toFinset A).erase p ∧ (pgSpace e).col p (τ p) Q = true := by
      intro p hp
      dsimp only [τ]
      simp only [hp, ↓reduceDIte]
      exact (hex_partner p hp).choose_spec
    have hdvd : 2 ∣ (toFinset A).card := by
      refine even_card_of_fpf_involution (toFinset A).card (toFinset A) τ le_rfl ?_ ?_ ?_
      · intro p hp; exact Finset.mem_of_mem_erase (hτ_spec p hp).1
      · intro p hp
        have hτp_mem : τ p ∈ toFinset A := Finset.mem_of_mem_erase (hτ_spec p hp).1
        have hτp_ne : τ p ≠ p := (Finset.mem_erase.mp (hτ_spec p hp).1).1
        have hcol1 : (pgSpace e).col (τ p) p Q = true :=
          (pgSpace e).col_symm12 p (τ p) Q (hτ_spec p hp).2
        have hcol2 : (pgSpace e).col (τ p) (τ (τ p)) Q = true := (hτ_spec (τ p) hτp_mem).2
        have hτ2_mem : τ (τ p) ∈ toFinset A := Finset.mem_of_mem_erase (hτ_spec (τ p) hτp_mem).1
        have hτ2_ne : τ (τ p) ≠ τ p := (Finset.mem_erase.mp (hτ_spec (τ p) hτp_mem).1).1
        by_contra hne
        have hQne : τ p ≠ Q := fun h => hQ (h ▸ hτp_mem)
        have hcol_3 : (pgSpace e).col (τ p) p (τ (τ p)) = true :=
          (pgSpace e).col_trans hQne ((pgSpace e).col_symm23 _ _ _ hcol1)
            ((pgSpace e).col_symm23 _ _ _ hcol2)
        have hbad := hA (τ p) p (τ (τ p)) ((mem_toFinset_iff A _).mp hτp_mem)
          ((mem_toFinset_iff A _).mp hp) ((mem_toFinset_iff A _).mp hτ2_mem)
          hτp_ne hτ2_ne.symm (Ne.symm hne)
        rw [hcol_3] at hbad; cases hbad
      · intro p hp; exact (Finset.mem_erase.mp (hτ_spec p hp).1).1
    rw [hcard_eq] at hdvd
    omega

/-- **Universal Projective Secant-Covering Lower Bound**: Every complete arc `A` of size
`k = cardSet A` in `PG(2, K)` covers all `q² + q + 1 - k` exterior points by its `C(k, 2)`
secants, each carrying `q - 1` exterior points, yielding `q² + q + 1 ≤ k + C(k, 2) * (q - 1)`. -/
lemma pg_complete_arc_secant_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (e : K ≃ Fin q) {A : PtSet (q * q + q + 1)} (hcomp : IsCompleteArc (pgSpace e) A) :
    q * q + q + 1 ≤ cardSet A + Nat.choose (cardSet A) 2 * (q - 1) := by
  let T := toFinset A
  let P := (T ×ˢ T).filter (fun p => p.1 < p.2)
  let secant : Fin (q * q + q + 1) × Fin (q * q + q + 1) → Finset (Fin (q * q + q + 1)) :=
    fun p => ((Finset.univ.erase p.1).filter (fun x => (pgSpace e).col p.1 p.2 x = true)).erase p.2
  have hsec_card : ∀ p ∈ P, (secant p).card = q - 1 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have hb_mem : p.2 ∈ (Finset.univ.erase p.1).filter
        (fun x => (pgSpace e).col p.1 p.2 x = true) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩, ?_⟩
      exact (pgSpace e).col_symm12 p.2 p.1 p.2
        ((pgSpace e).col_symm23 p.2 p.2 p.1 ((pgSpace e).col_refl p.2 p.1))
    dsimp only [secant]
    rw [Finset.card_erase_of_mem hb_mem, pg_punctured_line_card e hne]
  have hcov : Finset.univ \ T ⊆ P.biUnion secant := by
    intro x hx
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    have hAx : A x = false := by
      cases h : A x
      · rfl
      · exact absurd ((mem_toFinset_iff A x).mpr h) hxT
    have hnleg : ¬ LegalMove (pgSpace e) A x := hcomp.2 x
    unfold LegalMove at hnleg
    push Not at hnleg
    rcases hnleg hAx with ⟨a, b, ha, hb, hab, hcol⟩
    have hcol_t : (pgSpace e).col a b x = true := by
      cases hc : (pgSpace e).col a b x
      · exact absurd hc hcol
      · rfl
    have hxa : x ≠ a := fun h => hxT (h ▸ (mem_toFinset_iff A a).mpr ha)
    have hxb : x ≠ b := fun h => hxT (h ▸ (mem_toFinset_iff A b).mpr hb)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_toFinset_iff A a).mpr ha, (mem_toFinset_iff A b).mpr hb⟩, hlt⟩
      · simp only [secant, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
        exact ⟨hxb, hxa, hcol_t⟩
    · refine Finset.mem_biUnion.mpr ⟨(b, a), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_toFinset_iff A b).mpr hb, (mem_toFinset_iff A a).mpr ha⟩, hgt⟩
      · simp only [secant, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true]
        exact ⟨hxa, hxb, (pgSpace e).col_symm12 a b x hcol_t⟩
  -- Count `P.card = Nat.choose T.card 2` via `T.offDiag = P ∪ P.image Prod.swap`.
  have hP_card : P.card = Nat.choose T.card 2 := by
    have hdisj : Disjoint P (P.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
      rcases Finset.mem_image.mp hp2 with ⟨p', hp', hsw⟩
      have h2 : p'.1 < p'.2 := (Finset.mem_filter.mp hp').2
      rw [← hsw] at h1
      exact lt_asymm h1 h2
    have hunion : T.offDiag = P ∪ P.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, P]
      constructor
      · rintro ⟨ha, hb, hab⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl⟩
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, hlt⟩, hsw⟩)
        · exact ⟨ha, hb, ne_of_lt hlt⟩
        · cases hsw; exact ⟨hd, hc, ne_of_gt hlt⟩
    have h2P : 2 * P.card = T.card * (T.card - 1) := by
      have hcard_u : T.offDiag.card = P.card + (P.image Prod.swap).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hsw_inj : Function.Injective (@Prod.swap (Fin (q * q + q + 1)) (Fin (q * q + q + 1))) :=
        Prod.swap_injective
      rw [Finset.card_image_of_injective _ hsw_inj, Finset.offDiag_card] at hcard_u
      have hmul : T.card * T.card - T.card = T.card * (T.card - 1) := by
        cases h : T.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      omega
    rw [Nat.choose_two_right]
    omega
  have hle1 : (Finset.univ \ T).card ≤ (P.biUnion secant).card := Finset.card_le_card hcov
  have hle2 : (P.biUnion secant).card ≤ ∑ p ∈ P, (secant p).card := Finset.card_biUnion_le
  have hsum : ∑ p ∈ P, (secant p).card = P.card * (q - 1) := by
    rw [Finset.sum_congr rfl hsec_card, Finset.sum_const, smul_eq_mul]
  have hsdiff : (Finset.univ \ T).card + T.card = q * q + q + 1 := by
    have hsub : T ⊆ Finset.univ := Finset.subset_univ T
    have := Finset.card_sdiff_add_card_eq_card hsub
    simpa using this
  rw [hsum, hP_card] at hle2
  rw [cardSet_eq_finset_card]
  change q * q + q + 1 ≤ T.card + T.card.choose 2 * (q - 1)
  omega

/-- Canonical equivalence `ZMod (n + 1) ≃ Fin (n + 1)`. -/
def zmodSuccEquivFin (n : ℕ) : ZMod (n + 1) ≃ Fin (n + 1) :=
  Equiv.refl (Fin (n + 1))

/-- Shorthand `ZMod 3 ≃ Fin 3`. -/
abbrev zmod3Equiv : ZMod 3 ≃ Fin 3 := zmodSuccEquivFin 2

/-- Shorthand `ZMod 5 ≃ Fin 5`. -/
abbrev zmod5Equiv : ZMod 5 ≃ Fin 5 := zmodSuccEquivFin 4

/-- Concrete Mathlib projective plane `PG(2, ZMod 3)` (13 points). -/
def pg23 : FinLinSpace 13 :=
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  pgSpace zmod3Equiv

/-- Concrete Mathlib projective plane `PG(2, ZMod 5)` (31 points). -/
def pg25 : FinLinSpace 31 :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  pgSpace zmod5Equiv

/-- Zero-exhaustion rigidity for `PG(2, ZMod 3)`: EVERY complete arc has cardinality `4`. -/
lemma pg23_every_complete_arc_has_card4 (A : PtSet 13) (hcomp : IsCompleteArc pg23 A) :
    cardSet A = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle : cardSet A ≤ 4 :=
    odd_projective_arc_card_le zmod3Equiv (by decide) hcomp.1
  have hge : 13 ≤ cardSet A + Nat.choose (cardSet A) 2 * 2 :=
    pg_complete_arc_secant_bound zmod3Equiv hcomp
  interval_cases h : cardSet A <;> simp_all [Nat.choose]

/-- Determinant multiplication identity for `det3` under any `3 × 3` matrix `M`:
`det3 (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) = M.det * det3 u v w`. -/
lemma det3_mulVec {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (u v w : Fin 3 → K) :
    det3 (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) = M.det * det3 u v w := by
  have hmat : Matrix.of ![M *ᵥ u, M *ᵥ v, M *ᵥ w] = Matrix.of ![u, v, w] * Mᵀ := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  unfold det3
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- Unique Segre-conic 6th point completing the normalized 5-arc
`{e₀, e₁, e₂, (1,1,1), (a,b,1)}` in `PG(2, ZMod 5)` for the 6 valid pairs
`(a, b) ∈ {2, 3, 4}²` with `a ≠ b`. -/
def pg5ConicSixth (a b : ZMod 5) : Fin 3 → ZMod 5 :=
  if a = 2 ∧ b = 3 then ![3, 4, 1]
  else if a = 2 ∧ b = 4 then ![4, 2, 1]
  else if a = 3 ∧ b = 2 then ![4, 3, 1]
  else if a = 3 ∧ b = 4 then ![2, 3, 1]
  else if a = 4 ∧ b = 2 then ![2, 4, 1]
  else ![3, 2, 1]

/-- Kernel-decided verification (25 pairs in `ZMod 5`) that `pg5ConicSixth a b` is nonzero and
non-collinear with every pair from `{e₀, e₁, e₂, (1,1,1), (a,b,1)}`. -/
lemma pg5_conic_sixth_valid :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ 1 → b ≠ 1 → a ≠ b →
      let v : Fin 5 → Fin 3 → ZMod 5 :=
        ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![a, b, 1]]
      let w := pg5ConicSixth a b
      w ≠ 0 ∧ ∀ i j : Fin 5, i < j → det3 (v i) (v j) w ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  decide

/-- Pure-algebraic `PGL(3, 5)` 4-frame + Segre-conic rigidity theorem for `PG(2, ZMod 5)`
(resolving Reviewer Cut #3 directly in Lean 4 without exhaustive search):
EVERY complete arc in `PG(2, ZMod 5)` has exact cardinality `6`. -/
lemma pg25_every_complete_arc_has_card6 (A : PtSet 31) (hcomp : IsCompleteArc pg25 A) :
    cardSet A = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hle : cardSet A ≤ 6 :=
    odd_projective_arc_card_le zmod5Equiv (by decide) hcomp.1
  have hge : 31 ≤ cardSet A + Nat.choose (cardSet A) 2 * 4 :=
    pg_complete_arc_secant_bound zmod5Equiv hcomp
  have h56 : cardSet A = 5 ∨ cardSet A = 6 := by
    interval_cases h : cardSet A
    all_goals simp_all [Nat.choose]
  rcases h56 with h5 | h6
  · -- Rule out `cardSet A = 5` by sending the first 4 points to the standard projective frame
    -- and pushing forward `pg5ConicSixth` to a legal 6th point!
    exfalso
    rw [cardSet_eq_finset_card] at h5
    rcases Finset.card_eq_succ.mp h5 with ⟨p₀, s₄, hp₀, hs₄_eq, h4⟩
    rcases Finset.card_eq_succ.mp h4 with ⟨p₁, s₃, hp₁, hs₃_eq, h3⟩
    rcases Finset.card_eq_succ.mp h3 with ⟨p₂, s₂, hp₂, hs₂_eq, h2⟩
    rcases Finset.card_eq_succ.mp h2 with ⟨p₃, s₁, hp₃, hs₁_eq, h1⟩
    rcases Finset.card_eq_one.mp h1 with ⟨p₄, hs₀_eq⟩
    have hA_eq : toFinset A = {p₀, p₁, p₂, p₃, p₄} := by
      rw [← hs₄_eq, ← hs₃_eq, ← hs₂_eq, ← hs₁_eq, hs₀_eq]
    have hpts_nodup : ∀ i j : Fin 5,
        (![p₀, p₁, p₂, p₃, p₄] i = ![p₀, p₁, p₂, p₃, p₄] j) → i = j := by
      have h01 : p₀ ≠ p₁ := fun h => hp₀ (by rw [← hs₃_eq, h]; exact Finset.mem_insert_self _ _)
      have h02 : p₀ ≠ p₂ := fun h => hp₀ (by rw [← hs₃_eq, ← hs₂_eq, h]; simp)
      have h03 : p₀ ≠ p₃ := fun h => hp₀ (by rw [← hs₃_eq, ← hs₂_eq, ← hs₁_eq, h]; simp)
      have h04 : p₀ ≠ p₄ := fun h => hp₀ (by rw [← hs₃_eq, ← hs₂_eq, ← hs₁_eq, hs₀_eq, h]; simp)
      have h12 : p₁ ≠ p₂ := fun h => hp₁ (by rw [← hs₂_eq, h]; simp)
      have h13 : p₁ ≠ p₃ := fun h => hp₁ (by rw [← hs₂_eq, ← hs₁_eq, h]; simp)
      have h14 : p₁ ≠ p₄ := fun h => hp₁ (by rw [← hs₂_eq, ← hs₁_eq, hs₀_eq, h]; simp)
      have h23 : p₂ ≠ p₃ := fun h => hp₂ (by rw [← hs₁_eq, h]; simp)
      have h24 : p₂ ≠ p₄ := fun h => hp₂ (by rw [← hs₁_eq, hs₀_eq, h]; simp)
      have h34 : p₃ ≠ p₄ := fun h => hp₃ (by rw [hs₀_eq, h]; simp)
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    let P : Fin 5 → Fin 31 := ![p₀, p₁, p₂, p₃, p₄]
    have hP_mem : ∀ i : Fin 5, A (P i) = true := fun i => by
      rw [← mem_toFinset_iff, hA_eq]
      fin_cases i <;> simp [P]
    let v : Fin 5 → Fin 3 → ZMod 5 := fun i => pgDecode zmod5Equiv (P i)
    have hdet_ne : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
        det3 (v i) (v j) (v k) ≠ 0 := by
      intro i j k hij hik hjk
      have hcol := hcomp.1 (P i) (P j) (P k) (hP_mem i) (hP_mem j) (hP_mem k)
        (fun h => hij (hpts_nodup i j h))
        (fun h => hik (hpts_nodup i k h))
        (fun h => hjk (hpts_nodup j k h))
      simpa [pg25, pgSpace, v] using hcol
    -- Step 1: Invert `B = [v 0 | v 1 | v 2]` (`Bᵀ = Matrix.of ![v 0, v 1, v 2]`) to express `v 3`.
    let B : Matrix (Fin 3) (Fin 3) (ZMod 5) := (Matrix.of ![v 0, v 1, v 2])ᵀ
    have hB_det : B.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdet_ne 0 1 2 (by decide) (by decide) (by decide)
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
    let c : Fin 3 → ZMod 5 := B⁻¹ *ᵥ v 3
    have hBc : B *ᵥ c = v 3 := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
    have hv3_comb : v 3 = c 0 • v 0 + c 1 • v 1 + c 2 • v 2 := by
      funext r
      have hr := congrFun hBc r
      simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr ⊢
      linear_combination -hr
    have hc0 : c 0 ≠ 0 := by
      intro h0
      have hbad := hdet_ne 1 2 3 (by decide) (by decide) (by decide)
      apply hbad; rw [hv3_comb, h0, zero_smul, zero_add]
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hc1 : c 1 ≠ 0 := by
      intro h1'
      have hbad := hdet_ne 0 2 3 (by decide) (by decide) (by decide)
      apply hbad; rw [hv3_comb, h1', zero_smul, add_zero]
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hc2 : c 2 ≠ 0 := by
      intro h2'
      have hbad := hdet_ne 0 1 3 (by decide) (by decide) (by decide)
      apply hbad; rw [hv3_comb, h2', zero_smul, add_zero]
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    -- Step 2: Rescaled frame matrix `M = [c 0 • v 0 | c 1 • v 1 | c 2 • v 2]`.
    let M : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
      (Matrix.of ![c 0 • v 0, c 1 • v 1, c 2 • v 2])ᵀ
    have hM_det : M.det ≠ 0 := by
      rw [Matrix.det_transpose]
      change det3 (c 0 • v 0) (c 1 • v 1) (c 2 • v 2) ≠ 0
      rw [det3_smul_left, det3_smul_mid, det3_smul_right]
      exact mul_ne_zero hc0 (mul_ne_zero hc1 (mul_ne_zero hc2
        (hdet_ne 0 1 2 (by decide) (by decide) (by decide))))
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
    have hM_e0 : M *ᵥ ![1, 0, 0] = c 0 • v 0 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM_e1 : M *ᵥ ![0, 1, 0] = c 1 • v 1 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM_e2 : M *ᵥ ![0, 0, 1] = c 2 • v 2 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM_e3 : M *ᵥ ![1, 1, 1] = v 3 := by
      rw [hv3_comb]; funext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    -- Step 3: Pull back `v 4` to `q := M⁻¹ *ᵥ v 4`, normalize `q ↦ ![a, b, 1]`.
    let qv : Fin 3 → ZMod 5 := M⁻¹ *ᵥ v 4
    have hM_q : M *ᵥ qv = v 4 := by
      dsimp only [qv]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hq_det_ne : ∀ u₁ u₂ : Fin 3 → ZMod 5,
        det3 (M *ᵥ u₁) (M *ᵥ u₂) (v 4) ≠ 0 → det3 u₁ u₂ qv ≠ 0 := by
      intro u₁ u₂ hne h0
      apply hne; rw [← hM_q, det3_mulVec, h0, mul_zero]
    have hq0 : qv 0 ≠ 0 := by
      have h := hq_det_ne ![0, 1, 0] ![0, 0, 1] (by
        rw [hM_e1, hM_e2, det3_smul_left, det3_smul_mid]
        exact mul_ne_zero hc1 (mul_ne_zero hc2 (hdet_ne 1 2 4 (by decide) (by decide) (by decide))))
      simpa [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three] using h
    have hq1 : qv 1 ≠ 0 := by
      have h := hq_det_ne ![1, 0, 0] ![0, 0, 1] (by
        rw [hM_e0, hM_e2, det3_smul_left, det3_smul_mid]
        exact mul_ne_zero hc0 (mul_ne_zero hc2 (hdet_ne 0 2 4 (by decide) (by decide) (by decide))))
      simpa [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three] using h
    have hq2 : qv 2 ≠ 0 := by
      have h := hq_det_ne ![1, 0, 0] ![0, 1, 0] (by
        rw [hM_e0, hM_e1, det3_smul_left, det3_smul_mid]
        exact mul_ne_zero hc0 (mul_ne_zero hc1 (hdet_ne 0 1 4 (by decide) (by decide) (by decide))))
      simpa [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three] using h
    have hq01 : qv 0 ≠ qv 1 := by
      have h := hq_det_ne ![0, 0, 1] ![1, 1, 1] (by
        rw [hM_e2, hM_e3, det3_smul_left]
        exact mul_ne_zero hc2 (hdet_ne 2 3 4 (by decide) (by decide) (by decide)))
      intro heq; apply h
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq]; ring
    have hq02 : qv 0 ≠ qv 2 := by
      have h := hq_det_ne ![0, 1, 0] ![1, 1, 1] (by
        rw [hM_e1, hM_e3, det3_smul_left]
        exact mul_ne_zero hc1 (hdet_ne 1 3 4 (by decide) (by decide) (by decide)))
      intro heq; apply h
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq]; ring
    have hq12 : qv 1 ≠ qv 2 := by
      have h := hq_det_ne ![1, 0, 0] ![1, 1, 1] (by
        rw [hM_e0, hM_e3, det3_smul_left]
        exact mul_ne_zero hc0 (hdet_ne 0 3 4 (by decide) (by decide) (by decide)))
      intro heq; apply h
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq]; ring
    let a : ZMod 5 := qv 0 * (qv 2)⁻¹
    let b : ZMod 5 := qv 1 * (qv 2)⁻¹
    have ha0 : a ≠ 0 := mul_ne_zero hq0 (inv_ne_zero hq2)
    have hb0 : b ≠ 0 := mul_ne_zero hq1 (inv_ne_zero hq2)
    have ha1 : a ≠ 1 := fun h => hq02 (by
      have := congrArg (· * qv 2) h; simpa [a, mul_assoc, inv_mul_cancel₀ hq2] using this)
    have hb1 : b ≠ 1 := fun h => hq12 (by
      have := congrArg (· * qv 2) h; simpa [b, mul_assoc, inv_mul_cancel₀ hq2] using this)
    have hab : a ≠ b := fun h => hq01 (by
      have := congrArg (· * qv 2) h; simpa [a, b, mul_assoc, inv_mul_cancel₀ hq2] using this)
    have hM_ab : M *ᵥ ![a, b, 1] = (qv 2)⁻¹ • v 4 := by
      have hsc : (![a, b, 1] : Fin 3 → ZMod 5) = (qv 2)⁻¹ • qv := by
        funext i; match i with
        | 0 => simp only [a, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
        | 1 => simp only [b, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
        | 2 => simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, inv_mul_cancel₀ hq2]
      rw [hsc, Matrix.mulVec_smul, hM_q]
    -- Step 4: Push forward `pg5ConicSixth a b` by `M` to obtain a legal 6th point `p₅`!
    rcases pg5_conic_sixth_valid a b ha0 hb0 ha1 hb1 hab with ⟨hw_ne, hw_det⟩
    let w₅ : Fin 3 → ZMod 5 := M *ᵥ pg5ConicSixth a b
    have hw₅_ne : w₅ ≠ 0 := by
      intro h0
      have := congrArg (M⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact hw_ne this
    let p₅ : Fin 31 := pgNorm zmod5Equiv w₅
    rcases pgDecode_pgNorm zmod5Equiv w₅ hw₅_ne with ⟨s₅, hs₅, hdec₅⟩
    -- Standard 5-frame vectors `U i` satisfy `M *ᵥ U i = sc i • v i` with `sc i ≠ 0`.
    let U : Fin 5 → Fin 3 → ZMod 5 :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![a, b, 1]]
    let sc : Fin 5 → ZMod 5 := ![c 0, c 1, c 2, 1, (qv 2)⁻¹]
    have hsc_ne : ∀ i : Fin 5, sc i ≠ 0 := fun i => by
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
      · exact one_ne_zero
      · exact inv_ne_zero hq2
    have hMU : ∀ i : Fin 5, M *ᵥ U i = sc i • v i := fun i => by
      fin_cases i
      · exact hM_e0
      · exact hM_e1
      · exact hM_e2
      · simpa [U, sc] using hM_e3
      · exact hM_ab
    have hdet₅_ne : ∀ i j : Fin 5, i ≠ j → det3 (v i) (v j) w₅ ≠ 0 := by
      intro i j hij
      have hord : det3 (U i) (U j) (pg5ConicSixth a b) ≠ 0 := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hw_det i j hlt
        · rw [det3_symm12]; exact neg_ne_zero.mpr (hw_det j i hgt)
      have hmul : det3 (M *ᵥ U i) (M *ᵥ U j) w₅ ≠ 0 := by
        dsimp only [w₅]; rw [det3_mulVec]; exact mul_ne_zero hM_det hord
      rw [hMU i, hMU j, det3_smul_left, det3_smul_mid] at hmul
      intro h0; rw [h0, mul_zero, mul_zero] at hmul; exact hmul rfl
    have hp₅_col : ∀ x y : Fin 31, A x = true → A y = true → x ≠ y → pg25.col x y p₅ = false := by
      intro x y hx hy hxy
      have hx' : x ∈ ({p₀, p₁, p₂, p₃, p₄} : Finset _) := hA_eq ▸ (mem_toFinset_iff A x).mpr hx
      have hy' : y ∈ ({p₀, p₁, p₂, p₃, p₄} : Finset _) := hA_eq ▸ (mem_toFinset_iff A y).mpr hy
      have hex_idx : ∀ z : Fin 31, z ∈ ({p₀, p₁, p₂, p₃, p₄} : Finset _) → ∃ i : Fin 5, P i = z := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      rcases hex_idx x hx' with ⟨i, rfl⟩
      rcases hex_idx y hy' with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hxy (congrArg P h)
      simp only [pg25, pgSpace, decide_eq_false_iff_not]
      rw [hdec₅, det3_smul_right]
      exact mul_ne_zero hs₅ (hdet₅_ne i j hij)
    have hp₅_notA : A p₅ = false := by
      cases h : A p₅
      · rfl
      · exfalso
        have hp5_mem : p₅ ∈ ({p₀, p₁, p₂, p₃, p₄} : Finset _) :=
          hA_eq ▸ (mem_toFinset_iff A p₅).mpr h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp5_mem
        rcases hp5_mem with hEq | hEq | hEq | hEq | hEq
        · have h0 := hdet₅_ne 0 1 (by decide)
          have : det3 (v 0) (v 1) (pgDecode zmod5Equiv p₅) = 0 := by
            rw [hEq]; change det3 (v 0) (v 1) (v 0) = 0
            rw [det3_symm23, det3_refl, neg_zero]
          rw [hdec₅, det3_smul_right] at this
          exact h0 ((mul_eq_zero.mp this).resolve_left hs₅)
        · have h0 := hdet₅_ne 0 1 (by decide)
          have : det3 (v 0) (v 1) (pgDecode zmod5Equiv p₅) = 0 := by
            rw [hEq]; change det3 (v 0) (v 1) (v 1) = 0
            rw [det3_symm12, det3_symm23, det3_refl]; ring
          rw [hdec₅, det3_smul_right] at this
          exact h0 ((mul_eq_zero.mp this).resolve_left hs₅)
        · have h0 := hdet₅_ne 0 2 (by decide)
          have : det3 (v 0) (v 2) (pgDecode zmod5Equiv p₅) = 0 := by
            rw [hEq]; change det3 (v 0) (v 2) (v 2) = 0
            rw [det3_symm12, det3_symm23, det3_refl]; ring
          rw [hdec₅, det3_smul_right] at this
          exact h0 ((mul_eq_zero.mp this).resolve_left hs₅)
        · have h0 := hdet₅_ne 0 3 (by decide)
          have : det3 (v 0) (v 3) (pgDecode zmod5Equiv p₅) = 0 := by
            rw [hEq]; change det3 (v 0) (v 3) (v 3) = 0
            rw [det3_symm12, det3_symm23, det3_refl]; ring
          rw [hdec₅, det3_smul_right] at this
          exact h0 ((mul_eq_zero.mp this).resolve_left hs₅)
        · have h0 := hdet₅_ne 0 4 (by decide)
          have : det3 (v 0) (v 4) (pgDecode zmod5Equiv p₅) = 0 := by
            rw [hEq]; change det3 (v 0) (v 4) (v 4) = 0
            rw [det3_symm12, det3_symm23, det3_refl]; ring
          rw [hdec₅, det3_smul_right] at this
          exact h0 ((mul_eq_zero.mp this).resolve_left hs₅)
    exact hcomp.2 p₅ ⟨hp₅_notA, hp₅_col⟩
  · exact h6

/-- **Main Theorem 5 (`M5`: `odd_projective_harmonic_obstruction_and_small_p2_rigidity`)**:
1. **Universal Odd-Order Harmonic Homology Obstruction**: Over EVERY odd-characteristic Mathlib
   finite field `[Field K] [Fintype K] [DecidableEq K]` (`(2 : K) ≠ 0`), every harmonic homology
   `σ` of `PG(2, K)` violates Hypothesis (ii) of Theorem 2 (`Fix(σ) = axis ∪ {center}` is never
   contained in a single line `L(p₁, p₂)`);
2. **Universal Odd-Order Qvist–Segre Bound**: Over every odd-order finite field `K` (`q % 2 = 1`),
   every arc in `PG(2, K)` satisfies `cardSet A ≤ q + 1`;
3. **`PG(2, ZMod 3)` Complete-Arc Rigidity & `P₂`-Win**: Every complete arc in `PG(2, ZMod 3)`
   has exact cardinality `4` (even), hence `¬ WinsNext pg23 emptySet ∧ grundy pg23 emptySet = 0`;
4. **`PG(2, ZMod 5)` Complete-Arc Rigidity & `P₂`-Win (Cut #3 Resolved in Lean 4)**: Every
   complete arc in `PG(2, ZMod 5)` has exact cardinality `6` (even, proved algebraically via
   `PGL(3, 5)` 4-frame normalization + Segre conic completion), hence
   `¬ WinsNext pg25 emptySet ∧ grundy pg25 emptySet = 0`. -/
theorem odd_projective_harmonic_obstruction_and_small_p2_rigidity :
    (∀ {K : Type} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q),
      (2 : K) ≠ 0 →
      ∀ (σ : Fin (q * q + q + 1) → Fin (q * q + q + 1)), IsHarmonicHomology e σ →
      ∀ p₁ p₂ : Fin (q * q + q + 1), p₁ ≠ p₂ →
        ¬ (∀ z : Fin (q * q + q + 1), σ z = z → (pgSpace e).col p₁ p₂ z = true)) ∧
    (∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q),
      q % 2 = 1 → ∀ A : PtSet (q * q + q + 1), IsArc (pgSpace e) A → cardSet A ≤ q + 1) ∧
    ((∀ A : PtSet 13, IsCompleteArc pg23 A → cardSet A = 4) ∧
      (¬ WinsNext pg23 emptySet ∧ grundy pg23 emptySet = 0)) ∧
    ((∀ A : PtSet 31, IsCompleteArc pg25 A → cardSet A = 6) ∧
      (¬ WinsNext pg25 emptySet ∧ grundy pg25 emptySet = 0)) := by
  refine ⟨fun e hodd σ hh p₁ p₂ hp12 => harmonic_homology_violates_pairing_hyp_ii e hodd hh p₁ p₂ hp12,
    fun e hodd A hA => odd_projective_arc_card_le e hodd hA,
    ⟨pg23_every_complete_arc_has_card4,
      (arc_game_well_founded_sprague_grundy_and_parity_lock pg23).2.2.1
        (fun A hA => by rw [pg23_every_complete_arc_has_card4 A hA])⟩,
    ⟨pg25_every_complete_arc_has_card6,
      (arc_game_well_founded_sprague_grundy_and_parity_lock pg25).2.2.1
        (fun A hA => by rw [pg25_every_complete_arc_has_card6 A hA])⟩⟩

-- ============================================================================
-- SECTION 6: UNIVERSAL ODD-ORDER AFFINE BOUND & AG(2, 5) MOVE-4 DICHOTOMY (M6)
-- ============================================================================

/-- **Universal Odd-Order Qvist–Segre Affine Arc Bound**: Over EVERY odd-order finite field
`[Field K] [Fintype K] [DecidableEq K]` (`|K| = q`, `q % 2 = 1`), every arc `A` in `AG(2, K)`
satisfies `cardSet A ≤ q + 1` (obtained directly via the affine-chart embedding `AG(2, K) ↪ PG(2, K)`
and `odd_projective_arc_card_le`). -/
theorem odd_affine_arc_card_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {q : ℕ} (e : K ≃ Fin q) (hodd : q % 2 = 1)
    {A : PtSet (q * q)} (hA : IsArc (agSpace e) A) :
    cardSet A ≤ q + 1 := by
  let A' : PtSet (q * q + q + 1) := fun p =>
    if h : p.val < q * q then A ⟨p.val, h⟩ else false
  have hdec_eq : ∀ (p : Fin (q * q + q + 1)) (h : p.val < q * q),
      pgDecode e p = ![1, (agDecode e ⟨p.val, h⟩).1, (agDecode e ⟨p.val, h⟩).2] := by
    intro p h
    unfold pgDecode agDecode
    simp only [h, ↓reduceDIte]
  have hA'_arc : IsArc (pgSpace e) A' := by
    intro a b c ha hb hc hab hac hbc
    dsimp only [A'] at ha hb hc
    split_ifs at ha with ha_lt
    split_ifs at hb with hb_lt
    split_ifs at hc with hc_lt
    have hne1 : (⟨a.val, ha_lt⟩ : Fin (q * q)) ≠ ⟨b.val, hb_lt⟩ :=
      fun h => hab (Fin.ext (congrArg (Fin.val (n := q * q)) h))
    have hne2 : (⟨a.val, ha_lt⟩ : Fin (q * q)) ≠ ⟨c.val, hc_lt⟩ :=
      fun h => hac (Fin.ext (congrArg (Fin.val (n := q * q)) h))
    have hne3 : (⟨b.val, hb_lt⟩ : Fin (q * q)) ≠ ⟨c.val, hc_lt⟩ :=
      fun h => hbc (Fin.ext (congrArg (Fin.val (n := q * q)) h))
    have hag := hA ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩ ⟨c.val, hc_lt⟩ ha hb hc hne1 hne2 hne3
    simp only [agSpace, pgSpace, decide_eq_false_iff_not] at hag ⊢
    rw [hdec_eq a ha_lt, hdec_eq b hb_lt, hdec_eq c hc_lt]
    exact hag
  have hcard_eq : cardSet A = cardSet A' := by
    rw [cardSet_eq_finset_card, cardSet_eq_finset_card]
    let emb : Fin (q * q) → Fin (q * q + q + 1) := fun p => ⟨p.val, by omega⟩
    have hemb_inj : Function.Injective emb :=
      fun x y h => Fin.ext (congrArg (Fin.val (n := q * q + q + 1)) h)
    have hEq : toFinset A' = (toFinset A).image emb := by
      ext p
      simp only [mem_toFinset_iff, Finset.mem_image, A', emb]
      constructor
      · intro hp
        split_ifs at hp with hlt
        exact ⟨⟨p.val, hlt⟩, hp, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [x.isLt, ↓reduceDIte, Fin.eta, hx]
    rw [hEq, Finset.card_image_of_injective _ hemb_inj]
  rw [hcard_eq]
  exact odd_projective_arc_card_le e hodd hA'_arc

/-- Concrete Mathlib affine plane `AG(2, ZMod 5)` (25 points). -/
def ag25 : FinLinSpace 25 :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  agSpace zmod5Equiv

/-- Canonical initial triangle `T = {(0, 0), (1, 0), (0, 1)}` in `AG(2, ZMod 5)`. -/
def canonicalTri5 : PtSet 25 :=
  insertPt
    (insertPt
      (insertPt emptySet (agEncode zmod5Equiv (0, 0)))
      (agEncode zmod5Equiv (1, 0)))
    (agEncode zmod5Equiv (0, 1))

/-- Explicit complete 5-arc in `AG(2, ZMod 5)` lying on the smooth parabola
`(x + 2y)^2 - x - 4y = 0`: `T ∪ {(2, 3), (2, 1)}`. -/
def ag25Complete5Arc : PtSet 25 :=
  insertPt
    (insertPt canonicalTri5 (agEncode zmod5Equiv (2, 3)))
    (agEncode zmod5Equiv (2, 1))

/-- Explicit complete 6-arc in `AG(2, ZMod 5)`: `T ∪ {(1, 1), (2, 3), (4, 3)}`. -/
def ag25Complete6Arc : PtSet 25 :=
  insertPt
    (insertPt
      (insertPt canonicalTri5 (agEncode zmod5Equiv (1, 1)))
      (agEncode zmod5Equiv (2, 3)))
    (agEncode zmod5Equiv (4, 3))

/-- Parallelogram 4th moves completing `T = {(0, 0), (1, 0), (0, 1)}`: `(1, 1), (1, 4), (4, 1)`. -/
def IsParallelogram5 (a b : ZMod 5) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1)

/-- Desargues quadratic non-residue invariant `a * b * (a + b - 1) ∈ {2, 3}` in `ZMod 5`
(elliptic quadrangle). -/
def IsEllipticQuad5 (a b : ZMod 5) : Prop :=
  let v : ZMod 5 := a * b * (a + b - 1)
  v = 2 ∨ v = 3

/-- Smooth affine parabola `(α x + β y)^2 + γ x + δ y + ε = 0` (`α δ ≠ β γ`) passing through
`T ∪ {p₄}` in `AG(2, ZMod 5)`. -/
def HasSmoothParabola5 (p₄ : Fin 25) : Prop :=
  ∃ α β γ δ ε : ZMod 5,
    (α ≠ 0 ∨ β ≠ 0) ∧
    α * δ ≠ β * γ ∧
    ∀ p : Fin 25, insertPt canonicalTri5 p₄ p = true →
      let pt := agDecode zmod5Equiv p
      (α * pt.1 + β * pt.2) * (α * pt.1 + β * pt.2) + γ * pt.1 + δ * pt.2 + ε = 0

lemma ag25_tri_mem_pts (p : Fin 25) (htri : canonicalTri5 p = true) :
    p = agEncode zmod5Equiv (0, 0) ∨
    p = agEncode zmod5Equiv (1, 0) ∨
    p = agEncode zmod5Equiv (0, 1) := by
  revert p htri; decide

lemma ag25_dich1 : ∀ p : Fin 25, legalMoveB ag25 canonicalTri5 p = true →
    let A4 := insertPt canonicalTri5 p
    let pt := agDecode zmod5Equiv p
    (((List.finRange 25).all fun p₅ =>
      !legalMoveB ag25 A4 p₅ || (List.finRange 25).any fun p₆ =>
        legalMoveB ag25 (insertPt A4 p₅) p₆) = true ↔
      (IsParallelogram5 pt.1 pt.2 ∨ IsEllipticQuad5 pt.1 pt.2)) := by
  unfold IsParallelogram5 IsEllipticQuad5
  decide

lemma ag25_dich2 : ∀ p : Fin 25, legalMoveB ag25 canonicalTri5 p = true →
    let A4 := insertPt canonicalTri5 p
    let pt := agDecode zmod5Equiv p
    (((List.finRange 25).all fun p₅ =>
      !legalMoveB ag25 A4 p₅ || (List.finRange 25).any fun p₆ =>
        legalMoveB ag25 (insertPt A4 p₅) p₆) = true ↔
      ¬ ∃ α β : ZMod 5,
        (α ≠ 0 ∨ β ≠ 0) ∧
        α * (-(β * β)) ≠ β * (-(α * α)) ∧
        (α * pt.1 + β * pt.2) * (α * pt.1 + β * pt.2) +
          (-(α * α)) * pt.1 + (-(β * β)) * pt.2 = 0) := by
  decide

lemma ag25_complete5_spec : IsCompleteArc ag25 ag25Complete5Arc ∧ cardSet ag25Complete5Arc = 5 := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro a b c ha hb hc hab hac hbc
    revert a b c ha hb hc hab hac hbc; decide
  · intro p hleg
    have hB : legalMoveB ag25 ag25Complete5Arc p = true :=
      (legalMoveB_iff ag25 ag25Complete5Arc p).mpr hleg
    have hnone : ∀ x : Fin 25, legalMoveB ag25 ag25Complete5Arc x = false := by decide
    rw [hnone p] at hB; cases hB

lemma ag25_complete6_spec : IsCompleteArc ag25 ag25Complete6Arc ∧ cardSet ag25Complete6Arc = 6 := by
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · intro a b c ha hb hc hab hac hbc
    revert a b c ha hb hc hab hac hbc; decide
  · intro p hleg
    have hB : legalMoveB ag25 ag25Complete6Arc p = true :=
      (legalMoveB_iff ag25 ag25Complete6Arc p).mpr hleg
    have hnone : ∀ x : Fin 25, legalMoveB ag25 ag25Complete6Arc x = false := by decide
    rw [hnone p] at hB; cases hB

/-- **Main Theorem 6 (`M6`: `ag25_desargues_involution_move4_dichotomy`)**:
1. **Universal Odd-Order Qvist–Segre Affine Bound**: Over EVERY odd-order Mathlib finite field
   `[Field K] [Fintype K] [DecidableEq K]` (`q % 2 = 1`), every arc in `AG(2, K)` has size `≤ q + 1`;
   in particular, every 6-arc in `AG(2, ZMod 5)` is complete;
2. **Exact Move-4 Desargues-Involution / Smooth-Parabola Dichotomy in `AG(2, ZMod 5)`**:
   After the canonical triangle `T = {(0, 0), (1, 0), (0, 1)}`, for ALL 13 legal 4th moves
   `p₄ = (a, b)`:
   `¬ WinsNext ag25 (insertPt canonicalTri5 p₄)`
   `↔ (IsParallelogram5 a b ∨ IsEllipticQuad5 a b)`
   `↔ ¬ HasSmoothParabola5 p₄`;
3. **Mixed-Parity Complete Arcs with Global `P₂`-Win**: `AG(2, ZMod 5)` admits BOTH a complete
   5-arc (smooth parabola) and a complete 6-arc (hyperbola/ellipse), yet
   `¬ WinsNext ag25 emptySet ∧ grundy ag25 emptySet = 0` by Theorem 3. -/
theorem ag25_desargues_involution_move4_dichotomy :
    (∀ {K : Type} [Field K] [Fintype K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q),
      q % 2 = 1 → ∀ A : PtSet (q * q), IsArc (agSpace e) A → cardSet A ≤ q + 1) ∧
    (∀ p₄ : Fin 25, LegalMove ag25 canonicalTri5 p₄ →
      let pt := agDecode zmod5Equiv p₄
      (¬ WinsNext ag25 (insertPt canonicalTri5 p₄) ↔
        (IsParallelogram5 pt.1 pt.2 ∨ IsEllipticQuad5 pt.1 pt.2)) ∧
      (¬ WinsNext ag25 (insertPt canonicalTri5 p₄) ↔
        ¬ HasSmoothParabola5 p₄)) ∧
    (∃ A5 A6 : PtSet 25,
      IsCompleteArc ag25 A5 ∧ cardSet A5 = 5 ∧
      IsCompleteArc ag25 A6 ∧ cardSet A6 = 6) ∧
    (¬ WinsNext ag25 emptySet ∧ grundy ag25 emptySet = 0) := by
  have htri_arc : IsArc ag25 canonicalTri5 := by
    intro a b c ha hb hc hab hac hbc
    revert a b c ha hb hc hab hac hbc; decide
  have htri_card : cardSet canonicalTri5 = 3 := by decide
  have h00_mem : canonicalTri5 (agEncode zmod5Equiv (0, 0)) = true := by decide
  have h10_mem : canonicalTri5 (agEncode zmod5Equiv (1, 0)) = true := by decide
  have h01_mem : canonicalTri5 (agEncode zmod5Equiv (0, 1)) = true := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Every 6-arc in `AG(2, ZMod 5)` is terminal (`¬ WinsNext`), by `odd_affine_arc_card_le`.
  have h6_nw : ∀ A : PtSet 25, IsArc ag25 A → cardSet A = 6 → ¬ WinsNext ag25 A := by
    intro A harc hcard hw
    rcases (winsNext_iff ag25 A).mp hw with ⟨p, hleg, _⟩
    have hle := odd_affine_arc_card_le zmod5Equiv (by decide)
      (isArc_insert ag25 harc hleg)
    have hc := cardSet_insert_of_false A p hleg.1
    omega
  have h5_wn : ∀ A : PtSet 25, IsArc ag25 A → cardSet A = 5 →
      (WinsNext ag25 A ↔ ∃ p₆ : Fin 25, LegalMove ag25 A p₆) := by
    intro A harc hcard
    rw [winsNext_iff]
    constructor
    · rintro ⟨p₆, hleg, _⟩; exact ⟨p₆, hleg⟩
    · rintro ⟨p₆, hleg⟩
      refine ⟨p₆, hleg, h6_nw (insertPt A p₆) (isArc_insert ag25 harc hleg) ?_⟩
      rw [cardSet_insert_of_false A p₆ hleg.1, hcard]
  have h4_nw : ∀ A : PtSet 25, IsArc ag25 A → cardSet A = 4 →
      (¬ WinsNext ag25 A ↔
        ∀ p₅ : Fin 25, LegalMove ag25 A p₅ → ∃ p₆ : Fin 25, LegalMove ag25 (insertPt A p₅) p₆) := by
    intro A harc hcard
    rw [winsNext_iff]
    constructor
    · intro hnw p₅ hleg₅
      have h5arc := isArc_insert ag25 harc hleg₅
      have h5card : cardSet (insertPt A p₅) = 5 := by
        rw [cardSet_insert_of_false A p₅ hleg₅.1, hcard]
      rw [← h5_wn _ h5arc h5card]
      by_contra hnw₅; exact hnw ⟨p₅, hleg₅, hnw₅⟩
    · rintro hall ⟨p₅, hleg₅, hnw₅⟩
      have h5arc := isArc_insert ag25 harc hleg₅
      have h5card : cardSet (insertPt A p₅) = 5 := by
        rw [cardSet_insert_of_false A p₅ hleg₅.1, hcard]
      exact hnw₅ ((h5_wn _ h5arc h5card).mpr (hall p₅ hleg₅))
  -- Algebraic reduction of `HasSmoothParabola5`: vanishing on `canonicalTri5 = {(0,0),(1,0),(0,1)}`
  -- forces `ε = 0`, `γ = -(α * α)`, `δ = -(β * β)`, reducing the 5-variable search to 25 `(α, β)` pairs!
  have hparab_iff : ∀ p₄ : Fin 25,
      HasSmoothParabola5 p₄ ↔
        let pt := agDecode zmod5Equiv p₄
        ∃ α β : ZMod 5,
          (α ≠ 0 ∨ β ≠ 0) ∧
          α * (-(β * β)) ≠ β * (-(α * α)) ∧
          (α * pt.1 + β * pt.2) * (α * pt.1 + β * pt.2) +
            (-(α * α)) * pt.1 + (-(β * β)) * pt.2 = 0 := by
    intro p₄
    constructor
    · rintro ⟨α, β, γ, δ, ε, hnz, hdet, hpts⟩
      have h00 := hpts (agEncode zmod5Equiv (0, 0)) (insertPt_of_mem _ _ _ h00_mem)
      have h10 := hpts (agEncode zmod5Equiv (1, 0)) (insertPt_of_mem _ _ _ h10_mem)
      have h01 := hpts (agEncode zmod5Equiv (0, 1)) (insertPt_of_mem _ _ _ h01_mem)
      have hp4 := hpts p₄ (insertPt_self canonicalTri5 p₄)
      dsimp only at h00 h10 h01 hp4
      rw [agDecode_agEncode] at h00 h10 h01
      have hε : ε = 0 := by linear_combination h00
      have hγ : γ = -(α * α) := by linear_combination h10 - hε
      have hδ : δ = -(β * β) := by linear_combination h01 - hε
      refine ⟨α, β, hnz, ?_, ?_⟩
      · rwa [hγ, hδ] at hdet
      · rw [hγ, hδ, hε, add_zero] at hp4; exact hp4
    · rintro ⟨α, β, hnz, hdet, hp4⟩
      refine ⟨α, β, -(α * α), -(β * β), 0, hnz, hdet, fun p hp => ?_⟩
      rcases (insertPt_mem_iff canonicalTri5 p₄ p).mp hp with rfl | htri
      · simpa using hp4
      · rcases ag25_tri_mem_pts p htri with rfl | rfl | rfl <;>
          (dsimp only; rw [agDecode_agEncode]; dsimp only; ring)
  refine ⟨fun e hodd A hA => odd_affine_arc_card_le e hodd hA, ?_,
    ⟨ag25Complete5Arc, ag25Complete6Arc, ag25_complete5_spec.1, ag25_complete5_spec.2,
      ag25_complete6_spec.1, ag25_complete6_spec.2⟩,
    all_finite_affine_planes_p2_wins zmod5Equiv⟩
  intro p₄ hleg₄
  have hA4_arc : IsArc ag25 (insertPt canonicalTri5 p₄) := isArc_insert ag25 htri_arc hleg₄
  have hA4_card : cardSet (insertPt canonicalTri5 p₄) = 4 := by
    rw [cardSet_insert_of_false canonicalTri5 p₄ hleg₄.1, htri_card]
  have hiff_nw := h4_nw _ hA4_arc hA4_card
  have hiff_b : (∀ p₅ : Fin 25, LegalMove ag25 (insertPt canonicalTri5 p₄) p₅ →
        ∃ p₆ : Fin 25, LegalMove ag25 (insertPt (insertPt canonicalTri5 p₄) p₅) p₆) ↔
      ((List.finRange 25).all fun p₅ =>
        !legalMoveB ag25 (insertPt canonicalTri5 p₄) p₅ ||
        (List.finRange 25).any fun p₆ =>
          legalMoveB ag25 (insertPt (insertPt canonicalTri5 p₄) p₅) p₆) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, true_and, legalMoveB_iff]
    constructor
    · intro hall p₅
      cases h : legalMoveB ag25 (insertPt canonicalTri5 p₄) p₅
      · exact Or.inl rfl
      · exact Or.inr (hall p₅ ((legalMoveB_iff _ _ _).mp h))
    · intro hall p₅ hleg₅
      rcases hall p₅ with h0 | hex
      · rw [(legalMoveB_iff _ _ _).mpr hleg₅] at h0; cases h0
      · exact hex
  have hlegB := (legalMoveB_iff _ _ _).mpr hleg₄
  exact ⟨(hiff_nw.trans hiff_b).trans (ag25_dich1 p₄ hlegB),
    (hiff_nw.trans hiff_b).trans ((ag25_dich2 p₄ hlegB).trans (not_congr (hparab_iff p₄).symm))⟩

-- ============================================================================
-- SECTION 7: PUNCTURED FANO PLANES — SHARP P2 vs P1 TRANSITION (THEOREM 7 / M7)
-- ============================================================================

/-- Shorthand `ZMod 2 ≃ Fin 2`. -/
abbrev zmod2Equiv : ZMod 2 ≃ Fin 2 := zmodSuccEquivFin 1

/-- Concrete Mathlib Fano plane `PG(2, ZMod 2)` (7 points). -/
def pg22 : FinLinSpace 7 :=
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  pgSpace zmod2Equiv

/-- Concrete Mathlib affine plane `AG(2, ZMod 2)` (4 points). -/
def ag22 : FinLinSpace 4 :=
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  agSpace zmod2Equiv

/-- Once-punctured Fano plane `PG(2, ZMod 2) \ {O}` (6 points: indices `0..5` of `pg22`,
deleting `[0, 0, 1]`). -/
def fanoPunc1 : FinLinSpace 6 where
  col a b c := pg22.col ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
  col_refl a b := pg22.col_refl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  col_symm12 a b c h := pg22.col_symm12 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ h
  col_symm23 a b c h := pg22.col_symm23 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ h
  col_trans {a b c d} hab hc hd :=
    pg22.col_trans (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)
      (c := ⟨c.val, by omega⟩) (d := ⟨d.val, by omega⟩)
      (fun h => hab (Fin.ext (congrArg (Fin.val (n := 7)) h))) hc hd

/-- Twice-punctured Fano plane `PG(2, ZMod 2) \ {p, q}` (5 points: indices `0..4` of `pg22`,
deleting `[0, 1, 1]` and `[0, 0, 1]`). -/
def fanoPunc2 : FinLinSpace 5 where
  col a b c := pg22.col ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩
  col_refl a b := pg22.col_refl ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  col_symm12 a b c h := pg22.col_symm12 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ h
  col_symm23 a b c h := pg22.col_symm23 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ h
  col_trans {a b c d} hab hc hd :=
    pg22.col_trans (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)
      (c := ⟨c.val, by omega⟩) (d := ⟨d.val, by omega⟩)
      (fun h => hab (Fin.ext (congrArg (Fin.val (n := 7)) h))) hc hd

/-- Explicit complete 3-arc `{0, 2, 5}` in `fanoPunc1`. -/
def fanoPunc1A3 : PtSet 6 := insertPt (insertPt (insertPt emptySet 0) 2) 5

/-- Explicit complete 4-arc `{0, 1, 2, 3}` in `fanoPunc1`. -/
def fanoPunc1A4 : PtSet 6 := insertPt (insertPt (insertPt (insertPt emptySet 0) 1) 2) 3

/-- Explicit complete 3-arc `{0, 1, 4}` in `fanoPunc2`. -/
def fanoPunc2B3 : PtSet 5 := insertPt (insertPt (insertPt emptySet 0) 1) 4

/-- Explicit complete 4-arc `{0, 1, 2, 3}` in `fanoPunc2`. -/
def fanoPunc2B4 : PtSet 5 := insertPt (insertPt (insertPt (insertPt emptySet 0) 1) 2) 3

lemma isCompleteArc_of_bool {n : ℕ} (S : FinLinSpace n) (X : PtSet n)
    (harc : ∀ a b c : Fin n, X a = true → X b = true → X c = true →
      a ≠ b → a ≠ c → b ≠ c → S.col a b c = false)
    (hno : ∀ p : Fin n, legalMoveB S X p = false) : IsCompleteArc S X :=
  ⟨harc, fun p hleg => by
    have hp := hno p
    rw [(legalMoveB_iff S X p).mpr hleg] at hp
    cases hp⟩

/-- **Main Theorem 7 (`M7`: `punctured_fano_sharp_p2_vs_p1_transition`)**:
Puncturing the Fano plane `PG(2, ZMod 2)` yields the minimal sharp `P`/`N` transition among
mixed-parity finite linear spaces:
1. `PG(2, ZMod 2) \ {O}` (`fanoPunc1`, 6 points) admits complete arcs of BOTH parities (`3` and `4`),
   yet is a **`P`-position** (`¬ WinsNext fanoPunc1 emptySet ∧ grundy fanoPunc1 emptySet = 0`);
2. `PG(2, ZMod 2) \ {p, q}` (`fanoPunc2`, 5 points) ALSO admits complete arcs of BOTH parities
   (`3` and `4`), yet flips to an **`N`-position** (`WinsNext fanoPunc2 emptySet ∧
   grundy fanoPunc2 emptySet = 1`). -/
theorem punctured_fano_sharp_p2_vs_p1_transition :
    (∃ A3 A4 : PtSet 6,
      IsCompleteArc fanoPunc1 A3 ∧ cardSet A3 = 3 ∧
      IsCompleteArc fanoPunc1 A4 ∧ cardSet A4 = 4) ∧
    (¬ WinsNext fanoPunc1 emptySet ∧ grundy fanoPunc1 emptySet = 0) ∧
    (∃ B3 B4 : PtSet 5,
      IsCompleteArc fanoPunc2 B3 ∧ cardSet B3 = 3 ∧
      IsCompleteArc fanoPunc2 B4 ∧ cardSet B4 = 4) ∧
    (WinsNext fanoPunc2 emptySet ∧ grundy fanoPunc2 emptySet = 1) := by
  have hA3 : IsCompleteArc fanoPunc1 fanoPunc1A3 ∧ cardSet fanoPunc1A3 = 3 :=
    ⟨isCompleteArc_of_bool fanoPunc1 fanoPunc1A3 (by decide) (by decide), by decide⟩
  have hA4 : IsCompleteArc fanoPunc1 fanoPunc1A4 ∧ cardSet fanoPunc1A4 = 4 :=
    ⟨isCompleteArc_of_bool fanoPunc1 fanoPunc1A4 (by decide) (by decide), by decide⟩
  have hB3 : IsCompleteArc fanoPunc2 fanoPunc2B3 ∧ cardSet fanoPunc2B3 = 3 :=
    ⟨isCompleteArc_of_bool fanoPunc2 fanoPunc2B3 (by decide) (by decide), by decide⟩
  have hB4 : IsCompleteArc fanoPunc2 fanoPunc2B4 ∧ cardSet fanoPunc2B4 = 4 :=
    ⟨isCompleteArc_of_bool fanoPunc2 fanoPunc2B4 (by decide) (by decide), by decide⟩
  have hp1_nw : ¬ WinsNext fanoPunc1 emptySet := by
    unfold WinsNext; rw [cardSet_empty]
    have h : winsNextFuel fanoPunc1 (6 - 0) emptySet = false := by decide
    intro ht; rw [h] at ht; cases ht
  have hp1_g : grundy fanoPunc1 emptySet = 0 := by
    unfold grundy; rw [cardSet_empty]; decide
  have hp2_w : WinsNext fanoPunc2 emptySet := by
    unfold WinsNext; rw [cardSet_empty]; decide
  have hp2_g : grundy fanoPunc2 emptySet = 1 := by
    unfold grundy; rw [cardSet_empty]; decide
  exact ⟨⟨fanoPunc1A3, fanoPunc1A4, hA3.1, hA3.2, hA4.1, hA4.2⟩, ⟨hp1_nw, hp1_g⟩,
    ⟨fanoPunc2B3, fanoPunc2B4, hB3.1, hB3.2, hB4.1, hB4.2⟩, ⟨hp2_w, hp2_g⟩⟩

-- ============================================================================
-- SECTION 8: THE TWO STEINER TRIPLE SYSTEMS STS(13) — THEOREMS 8 & 9 (M8, M9)
-- ============================================================================

/-- General Move-5 winning-strategy certificate soundness:
if Player 1 opens at `p₁`, replies `r3 p₂` to every legal Move 2, and replies `r5 p₂ p₄` to every
legal Move 4 such that the resulting 5-set is a complete 5-arc (no legal Move 6), then Player 1
wins unconditionally (`WinsNext S emptySet ∧ 0 < grundy S emptySet`). -/
theorem certP1Wins5_sound {n : ℕ} (S : FinLinSpace n)
    (p₁ : Fin n) (r3 : Fin n → Fin n) (r5 : Fin n → Fin n → Fin n)
    (hcert : ∀ p₂ : Fin n, legalMoveB S (insertPt emptySet p₁) p₂ = true →
      let A2 := insertPt (insertPt emptySet p₁) p₂
      legalMoveB S A2 (r3 p₂) = true ∧
      ∀ p₄ : Fin n, legalMoveB S (insertPt A2 (r3 p₂)) p₄ = true →
        let A4 := insertPt (insertPt A2 (r3 p₂)) p₄
        legalMoveB S A4 (r5 p₂ p₄) = true ∧
        ∀ p₆ : Fin n, legalMoveB S (insertPt A4 (r5 p₂ p₄)) p₆ = false) :
    WinsNext S emptySet ∧ 0 < grundy S emptySet := by
  have hleg1 : LegalMove S emptySet p₁ := ⟨rfl, fun _ _ ha => by simp [emptySet] at ha⟩
  have hnw1 : ¬ WinsNext S (insertPt emptySet p₁) := by
    intro hw1
    rcases (winsNext_iff S (insertPt emptySet p₁)).mp hw1 with ⟨p₂, hleg2, hnw2⟩
    have hc2 := hcert p₂ ((legalMoveB_iff _ _ _).mpr hleg2)
    have hleg3 : LegalMove S (insertPt (insertPt emptySet p₁) p₂) (r3 p₂) :=
      (legalMoveB_iff _ _ _).mp hc2.1
    apply hnw2
    refine (winsNext_iff S _).mpr ⟨r3 p₂, hleg3, fun hw3 => ?_⟩
    rcases (winsNext_iff S _).mp hw3 with ⟨p₄, hleg4, hnw4⟩
    have hc4 := hc2.2 p₄ ((legalMoveB_iff _ _ _).mpr hleg4)
    have hleg5 : LegalMove S _ (r5 p₂ p₄) := (legalMoveB_iff _ _ _).mp hc4.1
    apply hnw4
    refine (winsNext_iff S _).mpr ⟨r5 p₂ p₄, hleg5, fun hw5 => ?_⟩
    rcases (winsNext_iff S _).mp hw5 with ⟨p₆, hleg6, _⟩
    have hno6 := hc4.2 p₆
    rw [(legalMoveB_iff _ _ _).mpr hleg6] at hno6; cases hno6
  have hw0 : WinsNext S emptySet := (winsNext_iff S emptySet).mpr ⟨p₁, hleg1, hnw1⟩
  exact ⟨hw0, ((arc_game_well_founded_sprague_grundy_and_parity_lock S).2.1 emptySet).2.mpr hw0⟩

/-- Every involution `σ` on `Fin n` with `n` odd has at least one fixed point
(immediate corollary of `even_card_of_fpf_involution`). -/
theorem involution_odd_has_fix {n : ℕ} (hodd : n % 2 = 1) (σ : Fin n → Fin n)
    (hinv : ∀ x : Fin n, σ (σ x) = x) : ∃ p : Fin n, σ p = p := by
  by_contra hnofix
  push Not at hnofix
  have hdvd : 2 ∣ (Finset.univ : Finset (Fin n)).card :=
    even_card_of_fpf_involution n Finset.univ σ (by simp)
      (fun x _ => Finset.mem_univ (σ x)) (fun x _ => hinv x) (fun x _ => hnofix x)
  simp only [Finset.card_univ, Fintype.card_fin] at hdvd
  omega

/-- Any Steiner quasigroup `(Fin n, th)` (`th a b = th b a`, `th a (th a b) = b`) induces a
genuine `FinLinSpace n` (a Steiner triple system `STS(n)`) with `O(1)` collinearity. -/
def stsOfQuasigroup {n : ℕ} (th : Fin n → Fin n → Fin n)
    (hcomm : ∀ a b : Fin n, th a b = th b a)
    (hinv : ∀ a b : Fin n, th a (th a b) = b) : FinLinSpace n where
  col a b c := (a == b) || (a == c) || (b == c) || (c == th a b)
  col_refl a b := by simp
  col_symm12 a b c h := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with ((rfl | rfl) | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr (hcomm a b)
  col_symm23 a b c h := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with ((rfl | rfl) | rfl) | rfl
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (hinv a b).symm
  col_trans {a b c d} hab hc hd := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hc hd ⊢
    rcases hc with ((h | rfl) | rfl) | rfl
    · exact absurd h hab
    · exact Or.inl (Or.inl (Or.inl rfl))
    · rcases hd with ((h | rfl) | rfl) | rfl
      · exact absurd h hab
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    · rcases hd with ((h | rfl) | rfl) | rfl
      · exact absurd h hab
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inr (hinv a b).symm
      · exact Or.inl (Or.inr rfl)

/-- Lookup helper for 13×13 Steiner quasigroup tables. -/
def tblLookup13 (tbl : Array (Array ℕ)) (a b : Fin 13) : Fin 13 :=
  let v := (tbl.getD a.val #[]).getD b.val 0
  ⟨v % 13, Nat.mod_lt _ (by omega)⟩

/-- Cyclic `STS(13)` Steiner quasigroup table (base blocks `{i, i+1, i+4}` and `{i, i+2, i+7}` mod 13). -/
def cycThirdTbl : Array (Array ℕ) := #[
  #[0,4,7,12,1,11,8,2,6,10,9,5,3],
  #[4,1,5,8,0,2,12,9,3,7,11,10,6],
  #[7,5,2,6,9,1,3,0,10,4,8,12,11],
  #[12,8,6,3,7,10,2,4,1,11,5,9,0],
  #[1,0,9,7,4,8,11,3,5,2,12,6,10],
  #[11,2,1,10,8,5,9,12,4,6,3,0,7],
  #[8,12,3,2,11,9,6,10,0,5,7,4,1],
  #[2,9,0,4,3,12,10,7,11,1,6,8,5],
  #[6,3,10,1,5,4,0,11,8,12,2,7,9],
  #[10,7,4,11,2,6,5,1,12,9,0,3,8],
  #[9,11,8,5,12,3,7,6,2,0,10,1,4],
  #[5,10,12,9,6,0,4,8,7,3,1,11,2],
  #[3,6,11,0,10,7,1,5,9,8,4,2,12]
]

def cycThird (a b : Fin 13) : Fin 13 := tblLookup13 cycThirdTbl a b

/-- Cyclic `STS(13)` as a genuine `FinLinSpace 13` (verified via Steiner quasigroup axioms). -/
def cyclicSTS13 : FinLinSpace 13 :=
  stsOfQuasigroup cycThird (by decide) (by decide)

/-- Winning Move-3 and Move-5 strategy tables for Player 1 (`p₁ = 0`) on `cyclicSTS13`. -/
def cycR3 (p₂ : Fin 13) : Fin 13 :=
  match p₂.val with
  | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 3
  | 7 => 4 | 8 => 4 | 9 => 1 | 10 => 3 | 11 => 10 | 12 => 1
  | _ => 0

def cycR5Row : Array (Array ℕ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,9,0,0,10,0,12,3,3,3,8],
  #[0,0,0,9,0,0,10,0,12,3,3,3,8],
  #[0,0,9,0,0,9,9,10,0,2,2,2,0],
  #[0,0,3,2,0,0,3,6,0,3,7,0,9],
  #[0,0,3,2,0,0,3,6,0,3,7,0,9],
  #[0,9,0,0,5,4,0,9,0,1,1,10,0],
  #[0,0,0,0,0,6,5,0,9,5,5,10,8],
  #[0,0,12,9,0,0,0,9,0,3,7,9,2],
  #[0,0,3,2,0,3,3,0,5,0,0,12,2],
  #[0,2,1,0,6,0,1,1,7,0,0,6,0],
  #[0,0,6,6,7,0,2,3,12,0,0,0,6],
  #[0,0,8,0,0,9,0,11,2,2,2,7,0]
]

def cycR5 (p₂ p₄ : Fin 13) : Fin 13 :=
  let v := (cycR5Row.getD p₂.val #[]).getD p₄.val 0
  ⟨v % 13, Nat.mod_lt _ (by omega)⟩

/-- 10-step triangle reconstruction of a collineation `τ` of `cyclicSTS13` with `τ 0 = 0` from
`(τ 1, τ 2)`. -/
def reconstructCyc (y₁ y₂ : Fin 13) : Fin 13 → Fin 13 :=
  let f4 := cycThird 0 y₁
  let f7 := cycThird 0 y₂
  let f5 := cycThird y₁ y₂
  let f11 := cycThird 0 f5
  let f9 := cycThird y₁ f7
  let f10 := cycThird 0 f9
  let f12 := cycThird y₂ f11
  let f3 := cycThird 0 f12
  let f6 := cycThird y₁ f12
  let f8 := cycThird 0 f6
  fun x => match x.val with
    | 0 => 0 | 1 => y₁ | 2 => y₂ | 3 => f3 | 4 => f4 | 5 => f5 | 6 => f6
    | 7 => f7 | 8 => f8 | 9 => f9 | 10 => f10 | 11 => f11 | _ => f12

/-- Unit cyclic shift `x ↦ (x + 1) mod 13` preserves collinearity in `cyclicSTS13`. -/
def cycShift1 (x : Fin 13) : Fin 13 := ⟨(x.val + 1) % 13, Nat.mod_lt _ (by omega)⟩

lemma cycShift1_col : ∀ a b c : Fin 13, cyclicSTS13.col a b c = true →
    cyclicSTS13.col (cycShift1 a) (cycShift1 b) (cycShift1 c) = true := by decide

/-- Explicit complete 5-arc `{0, 1, 2, 3, 9}` in both `STS(13)` designs. -/
def sts13A5 : PtSet 13 :=
  insertPt (insertPt (insertPt (insertPt (insertPt emptySet 0) 1) 2) 3) 9

/-- Explicit complete 6-arc `{0, 1, 2, 6, 9, 11}` in both `STS(13)` designs. -/
def sts13A6 : PtSet 13 :=
  insertPt (insertPt (insertPt (insertPt (insertPt (insertPt emptySet 0) 1) 2) 6) 9) 11

/-- **Main Theorem 8 (`M8`: `cyclic_sts13_no_involution_p1_wins`)**:
In the **cyclic Steiner triple system `STS(13)`** (`cyclicSTS13`, 13 points, 26 lines):
1. **Zero nontrivial involutive collineations**: EVERY involutive collineation `σ` of `cyclicSTS13`
   is the identity `∀ x, σ x = x` (so `Aut(cyclicSTS13)` has odd order 39);
2. **Mixed-parity complete arcs**: `cyclicSTS13` admits BOTH a complete 5-arc and a complete 6-arc;
3. **Independent Lean 4 Move-5 `P₁`-Win Certificate**: `WinsNext cyclicSTS13 emptySet ∧
   0 < grundy cyclicSTS13 emptySet` (independently certifying in Lean 4 the `STS(13)` `Nofil`
   `P₁`-win outcome originally determined by Huggan–Huntemann–Stevens 2022, `arXiv:2103.13501`,
   while identifying the complete absence of involutive collineations as the geometric mechanism). -/
theorem cyclic_sts13_no_involution_p1_wins :
    (∀ σ : Fin 13 → Fin 13, IsInvolutiveCollineation cyclicSTS13 σ → ∀ x : Fin 13, σ x = x) ∧
    (∃ A5 A6 : PtSet 13,
      IsCompleteArc cyclicSTS13 A5 ∧ cardSet A5 = 5 ∧
      IsCompleteArc cyclicSTS13 A6 ∧ cardSet A6 = 6) ∧
    (WinsNext cyclicSTS13 emptySet ∧ 0 < grundy cyclicSTS13 emptySet) := by
  have hno_inv : ∀ σ : Fin 13 → Fin 13, IsInvolutiveCollineation cyclicSTS13 σ →
      ∀ x : Fin 13, σ x = x := by
    intro σ hσ
    rcases involution_odd_has_fix (by decide) σ hσ.1 with ⟨p, hp⟩
    let sh : Fin 13 → Fin 13 → Fin 13 := fun s x => ⟨(x.val + s.val) % 13, Nat.mod_lt _ (by omega)⟩
    let pneg : Fin 13 := ⟨(13 - p.val) % 13, Nat.mod_lt _ (by omega)⟩
    have hsh_col : ∀ s a b c : Fin 13, cyclicSTS13.col a b c = true →
        cyclicSTS13.col (sh s a) (sh s b) (sh s c) = true := by
      have hiter : ∀ (k : ℕ) (a b c : Fin 13), cyclicSTS13.col a b c = true →
          cyclicSTS13.col ⟨(a.val + k) % 13, Nat.mod_lt _ (by omega)⟩
            ⟨(b.val + k) % 13, Nat.mod_lt _ (by omega)⟩
            ⟨(c.val + k) % 13, Nat.mod_lt _ (by omega)⟩ = true := by
        intro k; induction k with
        | zero =>
          intro a b c h
          have heq : ∀ x : Fin 13, (⟨(x.val + 0) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = x :=
            fun x => by apply Fin.ext; dsimp only; have := x.isLt; omega
          rw [heq a, heq b, heq c]; exact h
        | succ k ih =>
          intro a b c h
          have h1 := cycShift1_col _ _ _ (ih a b c h)
          have hstep : ∀ x : Fin 13,
              cycShift1 ⟨(x.val + k) % 13, Nat.mod_lt _ (by omega)⟩ =
              ⟨(x.val + (k + 1)) % 13, Nat.mod_lt _ (by omega)⟩ := fun x => by
            apply Fin.ext; dsimp only [cycShift1]; omega
          rw [hstep a, hstep b, hstep c] at h1; exact h1
      intro s a b c h; exact hiter s.val a b c h
    have hsh_cancel : ∀ x : Fin 13, sh p (sh pneg x) = x := fun x => by
      apply Fin.ext; dsimp only [sh, pneg]; omega
    have hsh_cancel2 : ∀ x : Fin 13, sh pneg (sh p x) = x := fun x => by
      apply Fin.ext; dsimp only [sh, pneg]; omega
    let τ : Fin 13 → Fin 13 := fun x => sh pneg (σ (sh p x))
    have hτ_inv : ∀ x : Fin 13, τ (τ x) = x := fun x => by
      dsimp only [τ]; rw [hsh_cancel, hσ.1, hsh_cancel2]
    have hτ_col : IsInvolutiveCollineation cyclicSTS13 τ :=
      ⟨hτ_inv, fun a b c h => hsh_col pneg _ _ _ (hσ.2 _ _ _ (hsh_col p a b c h))⟩
    have hτ0 : τ 0 = 0 := by
      dsimp only [τ]
      have h0 : sh p 0 = p := by apply Fin.ext; dsimp only [sh]; have := p.isLt; omega
      rw [h0, hp]; apply Fin.ext; dsimp only [sh, pneg]; have := p.isLt; omega
    have hth_uniq : ∀ a b c : Fin 13, a ≠ b → c ≠ a → c ≠ b →
        cyclicSTS13.col a b c = true → c = cycThird a b := by decide
    have hth_col : ∀ a b : Fin 13, a ≠ b →
        cycThird a b ≠ a ∧ cycThird a b ≠ b ∧
        cyclicSTS13.col a b (cycThird a b) = true := by decide
    have hτ_th : ∀ a b : Fin 13, a ≠ b → τ (cycThird a b) = cycThird (τ a) (τ b) := by
      intro a b hab
      have hinfo := hth_col a b hab
      exact hth_uniq (τ a) (τ b) (τ (cycThird a b))
        (fun h => hab (hτ_col.inj h))
        (fun h => hinfo.1 (hτ_col.inj h))
        (fun h => hinfo.2.1 (hτ_col.inj h))
        (hτ_col.2 a b _ hinfo.2.2)
    have hchain :
        cycThird 0 1 = 4 ∧ cycThird 0 2 = 7 ∧
        cycThird 1 2 = 5 ∧ cycThird 0 5 = 11 ∧
        cycThird 1 7 = 9 ∧ cycThird 0 9 = 10 ∧
        cycThird 2 11 = 12 ∧ cycThird 0 12 = 3 ∧
        cycThird 1 12 = 6 ∧ cycThird 0 6 = 8 := by decide
    have h4 : τ 4 = cycThird 0 (τ 1) := by rw [← hchain.1, hτ_th 0 1 (by decide), hτ0]
    have h7 : τ 7 = cycThird 0 (τ 2) := by rw [← hchain.2.1, hτ_th 0 2 (by decide), hτ0]
    have h5 : τ 5 = cycThird (τ 1) (τ 2) := by rw [← hchain.2.2.1, hτ_th 1 2 (by decide)]
    have h11 : τ 11 = cycThird 0 (τ 5) := by rw [← hchain.2.2.2.1, hτ_th 0 5 (by decide), hτ0]
    have h9 : τ 9 = cycThird (τ 1) (τ 7) := by rw [← hchain.2.2.2.2.1, hτ_th 1 7 (by decide)]
    have h10 : τ 10 = cycThird 0 (τ 9) := by rw [← hchain.2.2.2.2.2.1, hτ_th 0 9 (by decide), hτ0]
    have h12 : τ 12 = cycThird (τ 2) (τ 11) := by
      rw [← hchain.2.2.2.2.2.2.1, hτ_th 2 11 (by decide)]
    have h3 : τ 3 = cycThird 0 (τ 12) := by
      rw [← hchain.2.2.2.2.2.2.2.1, hτ_th 0 12 (by decide), hτ0]
    have h6 : τ 6 = cycThird (τ 1) (τ 12) := by
      rw [← hchain.2.2.2.2.2.2.2.2.1, hτ_th 1 12 (by decide)]
    have h8 : τ 8 = cycThird 0 (τ 6) := by
      rw [← hchain.2.2.2.2.2.2.2.2.2, hτ_th 0 6 (by decide), hτ0]
    have hτ_eq : ∀ x : Fin 13, τ x = reconstructCyc (τ 1) (τ 2) x := by
      intro x
      match x with
      | ⟨0, _⟩ => exact hτ0
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => dsimp only [reconstructCyc]; rw [← h5, ← h11, ← h12]; exact h3
      | ⟨4, _⟩ => dsimp only [reconstructCyc]; exact h4
      | ⟨5, _⟩ => dsimp only [reconstructCyc]; exact h5
      | ⟨6, _⟩ => dsimp only [reconstructCyc]; rw [← h5, ← h11, ← h12]; exact h6
      | ⟨7, _⟩ => dsimp only [reconstructCyc]; exact h7
      | ⟨8, _⟩ => dsimp only [reconstructCyc]; rw [← h5, ← h11, ← h12, ← h6]; exact h8
      | ⟨9, _⟩ => dsimp only [reconstructCyc]; rw [← h7]; exact h9
      | ⟨10, _⟩ => dsimp only [reconstructCyc]; rw [← h7, ← h9]; exact h10
      | ⟨11, _⟩ => dsimp only [reconstructCyc]; rw [← h5]; exact h11
      | ⟨12, _⟩ => dsimp only [reconstructCyc]; rw [← h5, ← h11]; exact h12
    have honly12 : ∀ y₁ y₂ : Fin 13,
        (∀ x : Fin 13, reconstructCyc y₁ y₂ (reconstructCyc y₁ y₂ x) = x) →
        (∀ a b : Fin 13, a ≠ b →
          cyclicSTS13.col (reconstructCyc y₁ y₂ a) (reconstructCyc y₁ y₂ b)
            (reconstructCyc y₁ y₂ (cycThird a b)) = true) →
        y₁ = 1 ∧ y₂ = 2 := by decide
    have h12_eq := honly12 (τ 1) (τ 2)
      (fun x => by rw [← hτ_eq, ← hτ_eq]; exact hτ_col.1 x)
      (fun a b hab => by
        rw [← hτ_eq, ← hτ_eq, ← hτ_eq]
        exact hτ_col.2 a b (cycThird a b) (hth_col a b hab).2.2)
    have hrec_id : ∀ x : Fin 13, reconstructCyc 1 2 x = x := by decide
    have hτ_id : ∀ x : Fin 13, τ x = x := fun x => by
      rw [hτ_eq x, h12_eq.1, h12_eq.2, hrec_id x]
    intro x
    have h := hτ_id (sh pneg x)
    dsimp only [τ] at h; rw [hsh_cancel] at h
    have h2 := congrArg (sh p) h
    rw [hsh_cancel, hsh_cancel] at h2; exact h2
  have hA5 : IsCompleteArc cyclicSTS13 sts13A5 ∧ cardSet sts13A5 = 5 :=
    ⟨isCompleteArc_of_bool cyclicSTS13 sts13A5 (by decide) (by decide), by decide⟩
  have hA6 : IsCompleteArc cyclicSTS13 sts13A6 ∧ cardSet sts13A6 = 6 :=
    ⟨isCompleteArc_of_bool cyclicSTS13 sts13A6 (by decide) (by decide), by decide⟩
  have hwin : WinsNext cyclicSTS13 emptySet ∧ 0 < grundy cyclicSTS13 emptySet :=
    certP1Wins5_sound cyclicSTS13 0 cycR3 cycR5 (by decide)
  exact ⟨hno_inv, ⟨sts13A5, sts13A6, hA5.1, hA5.2, hA6.1, hA6.2⟩, hwin⟩

/-- Non-cyclic `STS(13)` Steiner quasigroup table (obtained from `cyclicSTS13` by Pasch-switching
`{0,1,4}, {0,2,7}, {1,7,9}, {2,4,9}` to `{0,1,7}, {0,2,4}, {1,4,9}, {2,7,9}`). -/
def nonCycThirdTbl : Array (Array ℕ) := #[
  #[0,7,4,12,2,11,8,1,6,10,9,5,3],
  #[7,1,5,8,9,2,12,0,3,4,11,10,6],
  #[4,5,2,6,0,1,3,9,10,7,8,12,11],
  #[12,8,6,3,7,10,2,4,1,11,5,9,0],
  #[2,9,0,7,4,8,11,3,5,1,12,6,10],
  #[11,2,1,10,8,5,9,12,4,6,3,0,7],
  #[8,12,3,2,11,9,6,10,0,5,7,4,1],
  #[1,0,9,4,3,12,10,7,11,2,6,8,5],
  #[6,3,10,1,5,4,0,11,8,12,2,7,9],
  #[10,4,7,11,1,6,5,2,12,9,0,3,8],
  #[9,11,8,5,12,3,7,6,2,0,10,1,4],
  #[5,10,12,9,6,0,4,8,7,3,1,11,2],
  #[3,6,11,0,10,7,1,5,9,8,4,2,12]
]

def nonCycThird (a b : Fin 13) : Fin 13 := tblLookup13 nonCycThirdTbl a b

/-- Non-cyclic `STS(13)` as a genuine `FinLinSpace 13` (verified via Steiner quasigroup axioms). -/
def nonCyclicSTS13 : FinLinSpace 13 :=
  stsOfQuasigroup nonCycThird (by decide) (by decide)

/-- Explicit nontrivial involutive collineation of `nonCyclicSTS13` fixing the line `{6, 7, 10}`. -/
def nonCycInv (x : Fin 13) : Fin 13 :=
  match x.val with
  | 0 => 8 | 1 => 11 | 2 => 9 | 3 => 5 | 4 => 12 | 5 => 3 | 6 => 6
  | 7 => 7 | 8 => 0 | 9 => 2 | 10 => 10 | 11 => 1 | _ => 4

/-- Winning Move-3 and Move-5 strategy tables for Player 1 (`p₁ = 0`) on `nonCyclicSTS13`. -/
def nonCycR3 (p₂ : Fin 13) : Fin 13 :=
  match p₂.val with
  | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 2
  | 7 => 4 | 8 => 4 | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 1
  | _ => 0

def nonCycR5Row : Array (Array ℕ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,9,0,0,10,0,12,3,3,3,8],
  #[0,0,0,9,0,0,10,0,12,3,3,3,8],
  #[0,0,9,0,11,9,9,0,0,2,2,2,0],
  #[0,12,0,9,0,0,7,6,0,3,7,0,1],
  #[0,12,0,9,0,0,7,6,0,3,7,0,1],
  #[0,10,0,0,0,7,0,5,0,12,1,7,7],
  #[0,0,0,0,0,6,5,0,9,5,5,10,8],
  #[0,10,0,9,0,0,0,9,0,3,1,9,7],
  #[0,0,3,2,0,3,3,0,5,0,0,12,2],
  #[0,3,0,1,0,7,1,5,0,0,0,6,1],
  #[0,2,1,0,1,0,1,6,2,0,6,0,0],
  #[0,0,8,0,5,4,0,0,2,2,2,9,0]
]

def nonCycR5 (p₂ p₄ : Fin 13) : Fin 13 :=
  let v := (nonCycR5Row.getD p₂.val #[]).getD p₄.val 0
  ⟨v % 13, Nat.mod_lt _ (by omega)⟩

/-- **Main Theorem 9 (`M9`: `noncyclic_sts13_involution_axis_obstruction_p1_wins`)**:
In the **non-cyclic Steiner triple system `STS(13)`** (`nonCyclicSTS13`, 13 points, 26 lines):
1. **Nontrivial involutive collineation exists**: `nonCycInv` fixes EXACTLY the line
   `ℓ = {6, 7, 10}` (`nonCycInv x = x ↔ x = 6 ∨ x = 7 ∨ x = 10`, so Hypothesis (ii) of Theorem 2
   HOLDS on `ℓ`);
2. **Maximal Hypothesis (iii) Obstruction**: EVERY fixed point `z ∈ {6, 7, 10}` is hit by an
   orbit secant `L(x, nonCycInv x)`, violating Hypothesis (iii) of Theorem 2 for every choice of
   opening pair `{p₁, p₂} ⊆ ℓ`;
3. **Mixed-parity complete arcs**: `nonCyclicSTS13` admits BOTH a complete 5-arc and a complete 6-arc;
4. **Independent Lean 4 Move-5 `P₁`-Win Certificate**: `WinsNext nonCyclicSTS13 emptySet ∧
   0 < grundy nonCyclicSTS13 emptySet` (independently certifying in Lean 4 the non-cyclic `STS(13)`
   `Nofil` `P₁`-win outcome originally determined by Huggan–Huntemann–Stevens 2022,
   `arXiv:2103.13501`, and proving the sharpness of Hypothesis (iii) of Theorem 2). -/
theorem noncyclic_sts13_involution_axis_obstruction_p1_wins :
    IsInvolutiveCollineation nonCyclicSTS13 nonCycInv ∧
    (∃ x : Fin 13, nonCycInv x ≠ x) ∧
    (∀ x : Fin 13, nonCycInv x = x ↔ x = 6 ∨ x = 7 ∨ x = 10) ∧
    nonCyclicSTS13.col 6 7 10 = true ∧
    (∀ z : Fin 13, nonCycInv z = z →
      ∃ x : Fin 13, nonCycInv x ≠ x ∧ nonCyclicSTS13.col x (nonCycInv x) z = true) ∧
    (∃ A5 A6 : PtSet 13,
      IsCompleteArc nonCyclicSTS13 A5 ∧ cardSet A5 = 5 ∧
      IsCompleteArc nonCyclicSTS13 A6 ∧ cardSet A6 = 6) ∧
    (WinsNext nonCyclicSTS13 emptySet ∧ 0 < grundy nonCyclicSTS13 emptySet) := by
  have hinv : IsInvolutiveCollineation nonCyclicSTS13 nonCycInv := ⟨by decide, by decide⟩
  have hnt : ∃ x : Fin 13, nonCycInv x ≠ x := ⟨0, by decide⟩
  have hfix : ∀ x : Fin 13, nonCycInv x = x ↔ x = 6 ∨ x = 7 ∨ x = 10 := by decide
  have hline : nonCyclicSTS13.col 6 7 10 = true := by decide
  have hobs : ∀ z : Fin 13, nonCycInv z = z →
      ∃ x : Fin 13, nonCycInv x ≠ x ∧ nonCyclicSTS13.col x (nonCycInv x) z = true := by decide
  have hA5 : IsCompleteArc nonCyclicSTS13 sts13A5 ∧ cardSet sts13A5 = 5 :=
    ⟨isCompleteArc_of_bool nonCyclicSTS13 sts13A5 (by decide) (by decide), by decide⟩
  have hA6 : IsCompleteArc nonCyclicSTS13 sts13A6 ∧ cardSet sts13A6 = 6 :=
    ⟨isCompleteArc_of_bool nonCyclicSTS13 sts13A6 (by decide) (by decide), by decide⟩
  have hwin : WinsNext nonCyclicSTS13 emptySet ∧ 0 < grundy nonCyclicSTS13 emptySet :=
    certP1Wins5_sound nonCyclicSTS13 0 nonCycR3 nonCycR5 (by decide)
  exact ⟨hinv, hnt, hfix, hline, hobs, ⟨sts13A5, sts13A6, hA5.1, hA5.2, hA6.1, hA6.2⟩, hwin⟩

-- ============================================================================
-- SECTION 9: SHARP FAILURE BOUNDARIES & KLAVŽAR GEODESIC SEPARATION (M10)
-- ============================================================================

/-- Complete-graph geodesic general-position linear space `knSpace n` (lines of size 2; models the
collinearity graph `G(S) = K_n` of Klavžar–Neethu–Ullas Chandran 2022, *Discrete Appl. Math.* 317,
109–116, and Ullas Chandran–Klavžar–Neethu–Sampaio 2024, *Theor. Comput. Sci.* 988, 114370,
where every subset is in geodesic general position). -/
def knSpace (n : ℕ) : FinLinSpace n where
  col a b c := (a == b) || (a == c) || (b == c)
  col_refl a b := by simp
  col_symm12 a b c h := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with (rfl | rfl) | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr rfl)
  col_symm23 a b c h := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with (rfl | rfl) | rfl
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr rfl
  col_trans {a b c d} hab hc hd := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hc hd ⊢
    rcases hc with (h | rfl) | rfl
    · exact absurd h hab
    · exact Or.inl (Or.inl rfl)
    · rcases hd with (h | rfl) | rfl
      · exact absurd h hab
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl

/-- Explicit involutive collineation on `fanoPunc2` swapping `0 ↔ 2` and fixing `1, 3, 4`:
satisfies Hypotheses (i) and (iii) of Theorem 2 on `{0, 2}`, violating ONLY Hypothesis (ii)! -/
def fanoPunc2Inv (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 | _ => 4

/-- **Main Theorem 10 (`M10`: `complete_arc_game_sharp_failure_boundaries_and_klavzar_separation`)**:
1. **Klavžar Geodesic-Game Separation**: On the collinearity graph `G(S) = K_n` (`knSpace n`),
   `WinsNext (knSpace n) emptySet ↔ n % 2 = 1` for EVERY `n : ℕ`. Yet `PG(2, ZMod 2)` (`n = 7`),
   `PG(2, ZMod 3)` (`n = 13`), `AG(2, ZMod 5)` (`n = 25`), AND `PG(2, ZMod 5)` (`n = 31`) ALL have
   odd `n` yet are `P`-positions (`¬ WinsNext`), formally separating incidence-geometric complete-arc
   games from graph geodesic general-position games (Klavžar–Neethu–Ullas Chandran 2022;
   Ullas Chandran–Klavžar–Neethu–Sampaio 2024);
2. **Sharpness of Hypothesis (ii) of Theorem 2**: On `fanoPunc2`, `fanoPunc2Inv` is an involutive
   collineation satisfying Hypotheses (i) (`0 ↔ 2`) and (iii) (vacuously, since `0, 2` are not
   fixed), violating ONLY Hypothesis (ii) (`fanoPunc2Inv 1 = 1` yet `fanoPunc2.col 0 2 1 = false`),
   and Player 1 wins (`WinsNext fanoPunc2 emptySet`);
3. **Non-Monotonicity under Point Deletion**: Deleting points from `PG(2, ZMod 2)` flips outcomes
   non-monotonically: `PG(2, ZMod 2)` (7 pts, `P₂`) → `fanoPunc1` (6 pts, `P₂`) → `fanoPunc2`
   (5 pts, `P₁`) → `AG(2, ZMod 2)` (4 pts, `P₂`). -/
theorem complete_arc_game_sharp_failure_boundaries_and_klavzar_separation :
    (∀ n : ℕ, WinsNext (knSpace n) emptySet ↔ n % 2 = 1) ∧
    (¬ WinsNext pg22 emptySet ∧
     ¬ WinsNext pg23 emptySet ∧
     ¬ WinsNext ag25 emptySet ∧
     ¬ WinsNext pg25 emptySet) ∧
    (IsInvolutiveCollineation fanoPunc2 fanoPunc2Inv ∧
     (fanoPunc2Inv 0 = 2 ∧ fanoPunc2Inv 2 = 0) ∧
     (∀ x : Fin 5, fanoPunc2Inv x ≠ x → ∀ z : Fin 5, (z = 0 ∨ z = 2) → fanoPunc2Inv z = z →
       fanoPunc2.col x (fanoPunc2Inv x) z = false) ∧
     (fanoPunc2Inv 1 = 1 ∧ fanoPunc2.col 0 2 1 = false) ∧
     WinsNext fanoPunc2 emptySet) ∧
    (¬ WinsNext pg22 emptySet ∧
     ¬ WinsNext fanoPunc1 emptySet ∧
     WinsNext fanoPunc2 emptySet ∧
     ¬ WinsNext ag22 emptySet) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hkn_comp : ∀ (n : ℕ) (A : PtSet n), IsCompleteArc (knSpace n) A → cardSet A = n := by
    intro n A ⟨_, hmax⟩
    have hall : ∀ p : Fin n, A p = true := fun p => by
      cases hp : A p
      · exfalso; apply hmax p
        refine ⟨hp, fun a b ha hb hab => ?_⟩
        change (a == b || a == p || b == p) = false
        have hap : a ≠ p := fun h => by rw [h, hp] at ha; cases ha
        have hbp : b ≠ p := fun h => by rw [h, hp] at hb; cases hb
        simp [beq_false_of_ne hab, beq_false_of_ne hap, beq_false_of_ne hbp]
      · rfl
    unfold cardSet
    have hfilt : (List.finRange n).filter (fun x => A x) = List.finRange n :=
      List.filter_eq_self.mpr (fun p _ => hall p)
    rw [hfilt, List.length_finRange]
  have hkn_iff : ∀ n : ℕ, WinsNext (knSpace n) emptySet ↔ n % 2 = 1 := by
    intro n
    have hlock := arc_game_well_founded_sprague_grundy_and_parity_lock (knSpace n)
    by_cases hodd : n % 2 = 1
    · have hw := (hlock.2.2.2 (fun A hA => by rw [hkn_comp n A hA]; exact hodd)).1
      exact ⟨fun _ => hodd, fun _ => hw⟩
    · have hev : n % 2 = 0 := by omega
      have hnw := (hlock.2.2.1 (fun A hA => by rw [hkn_comp n A hA]; exact hev)).1
      exact ⟨fun hw => absurd hw hnw, fun h => absurd h hodd⟩
  have hpg2 : ¬ WinsNext pg22 emptySet :=
    (all_even_order_projective_planes_elation_p2_wins zmod2Equiv rfl).1
  have hpg3 : ¬ WinsNext pg23 emptySet :=
    odd_projective_harmonic_obstruction_and_small_p2_rigidity.2.2.1.2.1
  have hag5 : ¬ WinsNext ag25 emptySet :=
    ag25_desargues_involution_move4_dichotomy.2.2.2.1
  have hpg5 : ¬ WinsNext pg25 emptySet :=
    odd_projective_harmonic_obstruction_and_small_p2_rigidity.2.2.2.2.1
  have hag2 : ¬ WinsNext ag22 emptySet :=
    (all_finite_affine_planes_p2_wins zmod2Equiv).1
  have hp1 : ¬ WinsNext fanoPunc1 emptySet := punctured_fano_sharp_p2_vs_p1_transition.2.1.1
  have hp2 : WinsNext fanoPunc2 emptySet := punctured_fano_sharp_p2_vs_p1_transition.2.2.2.1
  have hf2_inv : IsInvolutiveCollineation fanoPunc2 fanoPunc2Inv := ⟨by decide, by decide⟩
  have hf2_h3 : ∀ x : Fin 5, fanoPunc2Inv x ≠ x → ∀ z : Fin 5, (z = 0 ∨ z = 2) →
      fanoPunc2Inv z = z → fanoPunc2.col x (fanoPunc2Inv x) z = false := by decide
  have hf2_notcol : fanoPunc2.col 0 2 1 = false := by decide
  exact ⟨hkn_iff, ⟨hpg2, hpg3, hag5, hpg5⟩,
    ⟨hf2_inv, ⟨rfl, rfl⟩, hf2_h3, ⟨rfl, hf2_notcol⟩, hp2⟩,
    ⟨hpg2, hp1, hp2, hag2⟩⟩

end CompleteArcGame
