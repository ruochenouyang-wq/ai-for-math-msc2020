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
11. `odd_projective_pg27_and_pg29_p2_wins` (`M11`)

## Prior-Art Credit Notice
On Steiner triple systems (line size 3), this game coincides with **`Nofil`** (Huggan, Huntemann,
& Stevens 2022, *J. Combin. Designs* **30**(1), 19–47, arXiv:2103.13501), which established outcomes
for all STSs of order ≤ 15 (`STS(7) = PG(2,2)`, `STS(9) = AG(2,3)`, both `STS(13)`). On planes with
line size $k \ge 4$ (`AG(2, q)` $q \ge 4$, `PG(2, 2^h)` $h \ge 2$, odd `PG(2, q)` $q \ge 3$), the
no-three-collinear rule is strictly stronger than `Nofil`, and `M2`–`M6`, `M11` prove universal
all-order theorems, obstructions, and pure-kernel resolutions of `PG(2, 5)`, `PG(2, 7)`, `PG(2, 9)`.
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

/-- Pure-algebraic `PGL(3, 5)` 4-frame + Segre-conic rigidity theorem for `PG(2, ZMod 5)`:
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
4. **`PG(2, ZMod 5)` Complete-Arc Rigidity & `P₂`-Win**: Every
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

/-- Explicit complete 5-arc in `AG(2, ZMod 5)`: `T ∪ {(2, 3), (2, 1)}`. -/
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

/-- Exact count of legal 4th moves after `canonicalTri5` in `AG(2, ZMod 5)`: `13`. -/
lemma ag25_legal4_card :
    ((List.finRange 25).filter (legalMoveB ag25 canonicalTri5)).length = 13 := by
  decide

/-- **Main Theorem 6 (`M6`: `ag25_desargues_involution_move4_dichotomy`)**:
1. **Universal Odd-Order Qvist–Segre Affine Bound**: Over EVERY odd-order Mathlib finite field
   `[Field K] [Fintype K] [DecidableEq K]` (`q % 2 = 1`), every arc in `AG(2, K)` has size `≤ q + 1`;
   in particular, every 6-arc in `AG(2, ZMod 5)` is complete;
2. **Exact Move-4 Desargues-Involution / Smooth-Parabola Dichotomy in `AG(2, ZMod 5)`**:
   After the canonical triangle `T = {(0, 0), (1, 0), (0, 1)}`, for ALL 13 legal 4th moves
   (`ag25_legal4_card`) `p₄ = (a, b)`:
   `¬ WinsNext ag25 (insertPt canonicalTri5 p₄)`
   `↔ (IsParallelogram5 a b ∨ IsEllipticQuad5 a b)`
   `↔ ¬ HasSmoothParabola5 p₄`;
3. **Mixed-Parity Complete Arcs with Global `P₂`-Win**: `AG(2, ZMod 5)` admits BOTH a complete
   5-arc and a complete 6-arc, yet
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
Puncturing the Fano plane `PG(2, ZMod 2)` yields a sharp `P`/`N` transition among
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
In the **cyclic Steiner triple system `STS(13)`** (`cyclicSTS13`, 13 points):
1. **Zero nontrivial involutive collineations**: EVERY involutive collineation `σ` of `cyclicSTS13`
   is the identity `∀ x, σ x = x`;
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
In the **non-cyclic Steiner triple system `STS(13)`** (`nonCyclicSTS13`, 13 points):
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
   `arXiv:2103.13501`, and providing a local fixed-line obstruction witness to Hypothesis (iii) of
   Theorem 2 on `{6, 7, 10}`). -/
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

/-- Size-2-line linear space `knSpace n` (combinatorial analogue of `K_n` geodesic general position
in Klavžar–Neethu–Ullas Chandran 2022, *Discrete Appl. Math.* 317, 109–116, and Ullas
Chandran–Klavžar–Neethu–Sampaio 2024, *Theor. Comput. Sci.* 988, 114370; formalized as a
`FinLinSpace n` without a `SimpleGraph` construction). -/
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
1. **Size-2-Line / Klavžar Geodesic-Game Separation**: On the size-2-line space `knSpace n`,
   `WinsNext (knSpace n) emptySet ↔ n % 2 = 1` for EVERY `n : ℕ`. Yet `PG(2, ZMod 2)` (`n = 7`),
   `PG(2, ZMod 3)` (`n = 13`), `AG(2, ZMod 5)` (`n = 25`), AND `PG(2, ZMod 5)` (`n = 31`) ALL have
   odd `n` yet are `P`-positions (`¬ WinsNext`), separating incidence-geometric complete-arc games
   from the `knSpace n` parity law (Klavžar–Neethu–Ullas Chandran 2022;
   Ullas Chandran–Klavžar–Neethu–Sampaio 2024);
2. **Local Single-Involution Obstruction for Hypothesis (ii) of Theorem 2**: On `fanoPunc2`,
   `fanoPunc2Inv` is an involutive collineation satisfying Hypotheses (i) (`0 ↔ 2`) and (iii)
   (vacuously, since `0, 2` are not fixed) on the opening pair `{0, 2}`, violating ONLY Hypothesis
   (ii) (`fanoPunc2Inv 1 = 1` yet `fanoPunc2.col 0 2 1 = false`), while Player 1 wins
   (`WinsNext fanoPunc2 emptySet`);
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


-- ============================================================================
-- SECTION 11: UNIVERSAL PGL(3, K) 4-FRAME REDUCTION, PG(2, 7) EVEN-PARITY LOCK,
-- AND PG(2, 9) CONSTRUCTIVE MOVE-6 CONIC-COMPLETION WINNING STRATEGY (M11)
-- ============================================================================

/-! ### 11A. Universal Collineation Invariance & `PGL(3, K)` 4-Frame Reduction -/

/-- Pullback of a point set along a bijection `φ : Fin n ≃ Fin n`. -/
def pullbackPtSet {n : ℕ} (φ : Fin n ≃ Fin n) (A : PtSet n) : PtSet n :=
  fun p => A (φ p)

lemma cardSet_pullbackPtSet {n : ℕ} (φ : Fin n ≃ Fin n) (A : PtSet n) :
    cardSet (pullbackPtSet φ A) = cardSet A := by
  rw [cardSet_eq_finset_card, cardSet_eq_finset_card]
  refine Finset.card_bij (fun p _ => φ p) ?_ ?_ ?_
  · intro p hp
    rw [mem_toFinset_iff] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact φ.injective h
  · intro q hq
    refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
    rw [mem_toFinset_iff] at hq ⊢
    simpa [pullbackPtSet] using hq

lemma insertPt_pullbackPtSet {n : ℕ} (φ : Fin n ≃ Fin n) (A : PtSet n) (p : Fin n) :
    insertPt (pullbackPtSet φ A) p = pullbackPtSet φ (insertPt A (φ p)) := by
  funext x
  simp only [insertPt, pullbackPtSet]
  by_cases h : x = p
  · subst h; simp
  · have hφ : φ x ≠ φ p := fun heq => h (φ.injective heq)
    simp [h, hφ]

lemma legalMove_pullbackPtSet_iff {n : ℕ} {S : FinLinSpace n} (φ : Fin n ≃ Fin n)
    (hcol : ∀ a b c : Fin n, S.col (φ a) (φ b) (φ c) = S.col a b c)
    (A : PtSet n) (p : Fin n) :
    LegalMove S (pullbackPtSet φ A) p ↔ LegalMove S A (φ p) := by
  constructor
  · rintro ⟨hp, hnc⟩
    refine ⟨hp, fun a b ha hb hab => ?_⟩
    have ha' : pullbackPtSet φ A (φ.symm a) = true := by simpa [pullbackPtSet] using ha
    have hb' : pullbackPtSet φ A (φ.symm b) = true := by simpa [pullbackPtSet] using hb
    have hne : φ.symm a ≠ φ.symm b := fun h => hab (by simpa using congrArg φ h)
    have h := hnc (φ.symm a) (φ.symm b) ha' hb' hne
    rw [← hcol (φ.symm a) (φ.symm b) p, φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h
  · rintro ⟨hp, hnc⟩
    refine ⟨hp, fun a b ha hb hab => ?_⟩
    have hne : φ a ≠ φ b := fun h => hab (φ.injective h)
    rw [← hcol a b p]
    exact hnc (φ a) (φ b) ha hb hne

lemma isArc_pullbackPtSet_iff {n : ℕ} {S : FinLinSpace n} (φ : Fin n ≃ Fin n)
    (hcol : ∀ a b c : Fin n, S.col (φ a) (φ b) (φ c) = S.col a b c)
    (A : PtSet n) :
    IsArc S (pullbackPtSet φ A) ↔ IsArc S A := by
  constructor
  · intro hA a b c ha hb hc hab hac hbc
    have h := hA (φ.symm a) (φ.symm b) (φ.symm c)
      (by simpa [pullbackPtSet] using ha)
      (by simpa [pullbackPtSet] using hb)
      (by simpa [pullbackPtSet] using hc)
      (fun h => hab (by simpa using congrArg φ h))
      (fun h => hac (by simpa using congrArg φ h))
      (fun h => hbc (by simpa using congrArg φ h))
    rw [← hcol (φ.symm a) (φ.symm b) (φ.symm c),
      φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h
  · intro hA a b c ha hb hc hab hac hbc
    rw [← hcol a b c]
    exact hA (φ a) (φ b) (φ c) ha hb hc
      (fun h => hab (φ.injective h))
      (fun h => hac (φ.injective h))
      (fun h => hbc (φ.injective h))

lemma isCompleteArc_pullbackPtSet_iff {n : ℕ} {S : FinLinSpace n} (φ : Fin n ≃ Fin n)
    (hcol : ∀ a b c : Fin n, S.col (φ a) (φ b) (φ c) = S.col a b c)
    (A : PtSet n) :
    IsCompleteArc S (pullbackPtSet φ A) ↔ IsCompleteArc S A := by
  refine ⟨fun ⟨harc, hmax⟩ => ⟨(isArc_pullbackPtSet_iff φ hcol A).mp harc, fun q hq => ?_⟩,
          fun ⟨harc, hmax⟩ => ⟨(isArc_pullbackPtSet_iff φ hcol A).mpr harc, fun p hp => ?_⟩⟩
  · exact hmax (φ.symm q) ((legalMove_pullbackPtSet_iff φ hcol A (φ.symm q)).mpr (by simpa using hq))
  · exact hmax (φ p) ((legalMove_pullbackPtSet_iff φ hcol A p).mp hp)

/-- Any collineation automorphism `φ : Fin n ≃ Fin n` preserves `WinsNext` identically. -/
theorem collineation_winsNext_iff {n : ℕ} {S : FinLinSpace n} (φ : Fin n ≃ Fin n)
    (hcol : ∀ a b c : Fin n, S.col (φ a) (φ b) (φ c) = S.col a b c)
    (A : PtSet n) :
    WinsNext S (pullbackPtSet φ A) ↔ WinsNext S A := by
  suffices h : ∀ k : ℕ, ∀ B : PtSet n, n - cardSet B = k →
      (WinsNext S (pullbackPtSet φ B) ↔ WinsNext S B) from h (n - cardSet A) A rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro B hk
    rw [winsNext_iff, winsNext_iff]
    constructor
    · rintro ⟨p, hp, hnw⟩
      refine ⟨φ p, (legalMove_pullbackPtSet_iff φ hcol B p).mp hp, ?_⟩
      have hcard_lt : n - cardSet (insertPt B (φ p)) < k := by
        have hlt := cardSet_insert_of_false B (φ p) ((legalMove_pullbackPtSet_iff φ hcol B p).mp hp).1
        have hle := cardSet_le (insertPt B (φ p))
        omega
      rw [insertPt_pullbackPtSet] at hnw
      exact fun hw => hnw ((ih _ hcard_lt (insertPt B (φ p)) rfl).mpr hw)
    · rintro ⟨q, hq, hnw⟩
      refine ⟨φ.symm q, (legalMove_pullbackPtSet_iff φ hcol B (φ.symm q)).mpr (by simpa using hq), ?_⟩
      have hcard_lt : n - cardSet (insertPt B q) < k := by
        have hlt := cardSet_insert_of_false B q hq.1
        have hle := cardSet_le (insertPt B q)
        omega
      rw [insertPt_pullbackPtSet, φ.apply_symm_apply]
      exact fun hw => hnw ((ih _ hcard_lt (insertPt B q) rfl).mp hw)

lemma FinLinSpace.col_symm12_eq {n : ℕ} (S : FinLinSpace n) (a b c : Fin n) :
    S.col a b c = S.col b a c := by
  cases h1 : S.col a b c <;> cases h2 : S.col b a c
  · rfl
  · exfalso; have := S.col_symm12 b a c h2; rw [h1] at this; cases this
  · exfalso; have := S.col_symm12 a b c h1; rw [h2] at this; cases this
  · rfl

lemma FinLinSpace.col_symm23_eq {n : ℕ} (S : FinLinSpace n) (a b c : Fin n) :
    S.col a b c = S.col a c b := by
  cases h1 : S.col a b c <;> cases h2 : S.col a c b
  · rfl
  · exfalso; have := S.col_symm23 a c b h2; rw [h1] at this; cases this
  · exfalso; have := S.col_symm23 a b c h1; rw [h2] at this; cases this
  · rfl

/-- Projective collineation `pgMatAut e M hM : Fin (q*q+q+1) ≃ Fin (q*q+q+1)` induced by
any invertible `3 × 3` matrix `M ∈ GL(3, K)` over an arbitrary finite field `K`. -/
noncomputable def pgMatAut {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0) :
    Fin (q * q + q + 1) ≃ Fin (q * q + q + 1) where
  toFun p := pgNorm e (M *ᵥ pgDecode e p)
  invFun p := pgNorm e (M⁻¹ *ᵥ pgDecode e p)
  left_inv p := by
    have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    have hMv_ne : M *ᵥ pgDecode e p ≠ 0 := by
      intro h0
      have h1 := congrArg (M⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact pgDecode_ne_zero e p h1
    rcases pgDecode_pgNorm e (M *ᵥ pgDecode e p) hMv_ne with ⟨s, hs, hdec⟩
    dsimp only
    rw [hdec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu,
      Matrix.one_mulVec, pgNorm_smul e hs _ (pgDecode_ne_zero e p), pgNorm_pgDecode]
  right_inv p := by
    have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    have hMinv_ne : M⁻¹ *ᵥ pgDecode e p ≠ 0 := by
      intro h0
      have h1 := congrArg (M *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact pgDecode_ne_zero e p h1
    rcases pgDecode_pgNorm e (M⁻¹ *ᵥ pgDecode e p) hMinv_ne with ⟨s, hs, hdec⟩
    dsimp only
    rw [hdec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMu,
      Matrix.one_mulVec, pgNorm_smul e hs _ (pgDecode_ne_zero e p), pgNorm_pgDecode]

lemma pgMatAut_col {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0) (a b c : Fin (q * q + q + 1)) :
    (pgSpace e).col (pgMatAut e M hM a) (pgMatAut e M hM b) (pgMatAut e M hM c) =
      (pgSpace e).col a b c := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hne : ∀ x : Fin (q * q + q + 1), M *ᵥ pgDecode e x ≠ 0 := fun x h0 => by
    have h1 := congrArg (M⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact pgDecode_ne_zero e x h1
  rcases pgDecode_pgNorm e (M *ᵥ pgDecode e a) (hne a) with ⟨sa, hsa, hda⟩
  rcases pgDecode_pgNorm e (M *ᵥ pgDecode e b) (hne b) with ⟨sb, hsb, hdb⟩
  rcases pgDecode_pgNorm e (M *ᵥ pgDecode e c) (hne c) with ⟨sc, hsc, hdc⟩
  simp only [pgSpace, pgMatAut, Equiv.coe_fn_mk, hda, hdb, hdc,
    det3_smul_left, det3_smul_mid, det3_smul_right, det3_mulVec]
  by_cases h0 : det3 (pgDecode e a) (pgDecode e b) (pgDecode e c) = 0
  · simp [h0]
  · simp [h0, hsa, hsb, hsc, hM]

/-- The 4 homogeneous vectors of the standard projective frame. -/
def stdFrameVec {K : Type*} [Field K] : Fin 4 → Fin 3 → K
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![1, 1, 1]

/-- The 4 points of the standard projective frame `{[1:0:0], [0:1:0], [0:0:1], [1:1:1]}`. -/
def stdFramePts {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    Fin 4 → Fin (q * q + q + 1)
  | ⟨0, _⟩ => pgNorm e ![1, 0, 0]
  | ⟨1, _⟩ => pgNorm e ![0, 1, 0]
  | ⟨2, _⟩ => pgNorm e ![0, 0, 1]
  | ⟨3, _⟩ => pgNorm e ![1, 1, 1]

/-- Standard 4-point projective frame as a `PtSet`. -/
def stdFrame {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    PtSet (q * q + q + 1) :=
  insertPt (insertPt (insertPt (insertPt emptySet (stdFramePts e 0)) (stdFramePts e 1))
    (stdFramePts e 2)) (stdFramePts e 3)

lemma stdFrame_mem_iff {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (p : Fin (q * q + q + 1)) :
    stdFrame e p = true ↔ ∃ i : Fin 4, stdFramePts e i = p := by
  simp only [stdFrame, insertPt_mem_iff, emptySet, Bool.false_eq_true, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

lemma stdFramePts_vec_ne_zero {K : Type*} [Field K] :
    (![1, 0, 0] : Fin 3 → K) ≠ 0 ∧ (![0, 1, 0] : Fin 3 → K) ≠ 0 ∧
    (![0, 0, 1] : Fin 3 → K) ≠ 0 ∧ (![1, 1, 1] : Fin 3 → K) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro h; have := congrFun h 2; simp at this
  · intro h; have := congrFun h 0; simp at this

lemma stdFrameVec_ne_zero {K : Type*} [Field K] (i : Fin 4) : stdFrameVec (K := K) i ≠ 0 := by
  rcases stdFramePts_vec_ne_zero (K := K) with ⟨he0, he1, he2, he3⟩
  fin_cases i <;> assumption

lemma stdFramePts_eq_norm {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (i : Fin 4) : stdFramePts e i = pgNorm e (stdFrameVec i) := by
  fin_cases i <;> rfl

lemma stdFramePts_inj {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    ∀ i j : Fin 4, i ≠ j → stdFramePts e i ≠ stdFramePts e j := by
  have hprop : ∀ u v : Fin 3 → K, u ≠ 0 → v ≠ 0 → pgNorm e u = pgNorm e v →
      ∃ s : K, s ≠ 0 ∧ u = s • v := by
    intro u v hu hv hnorm
    rcases pgDecode_pgNorm e u hu with ⟨su, hsu, hdu⟩
    rcases pgDecode_pgNorm e v hv with ⟨sv, hsv, hdv⟩
    rw [hnorm, hdv] at hdu
    refine ⟨su⁻¹ * sv, mul_ne_zero (inv_ne_zero hsu) hsv, ?_⟩
    have := congrArg (su⁻¹ • ·) hdu
    simpa [smul_smul, inv_mul_cancel₀ hsu] using this.symm
  intro i j hij heq
  rw [stdFramePts_eq_norm, stdFramePts_eq_norm] at heq
  rcases hprop _ _ (stdFrameVec_ne_zero i) (stdFrameVec_ne_zero j) heq with ⟨s, hs, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [stdFrameVec, Pi.smul_apply, smul_eq_mul, mul_zero, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2;
       first
       | exact one_ne_zero h0
       | exact one_ne_zero h1
       | exact one_ne_zero h2
       | exact hs h0.symm
       | exact hs h1.symm)

lemma stdFrame_isArc {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    IsArc (pgSpace e) (stdFrame e) := by
  intro a b c ha hb hc hab hac hbc
  rcases (stdFrame_mem_iff e a).mp ha with ⟨i, rfl⟩
  rcases (stdFrame_mem_iff e b).mp hb with ⟨j, rfl⟩
  rcases (stdFrame_mem_iff e c).mp hc with ⟨k, rfl⟩
  have hij : i ≠ j := fun h => hab (congrArg _ h)
  have hik : i ≠ k := fun h => hac (congrArg _ h)
  have hjk : j ≠ k := fun h => hbc (congrArg _ h)
  rcases pgDecode_pgNorm e (stdFrameVec i) (stdFrameVec_ne_zero i) with ⟨si, hsi, hdi⟩
  rcases pgDecode_pgNorm e (stdFrameVec j) (stdFrameVec_ne_zero j) with ⟨sj, hsj, hdj⟩
  rcases pgDecode_pgNorm e (stdFrameVec k) (stdFrameVec_ne_zero k) with ⟨sk, hsk, hdk⟩
  rw [stdFramePts_eq_norm, stdFramePts_eq_norm, stdFramePts_eq_norm]
  simp only [pgSpace, decide_eq_false_iff_not, hdi, hdj, hdk,
    det3_smul_left, det3_smul_mid, det3_smul_right]
  refine mul_ne_zero hsk (mul_ne_zero hsj (mul_ne_zero hsi ?_))
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (simp only [stdFrameVec, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
       intro h0
       first
       | exact one_ne_zero (by linear_combination h0)
       | exact one_ne_zero (by linear_combination -h0))

lemma stdFrame_card {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q) :
    cardSet (stdFrame e) = 4 := by
  rw [cardSet_eq_finset_card]
  have h4 : toFinset (stdFrame e) =
      {stdFramePts e 0, stdFramePts e 1, stdFramePts e 2, stdFramePts e 3} := by
    ext x
    simp only [mem_toFinset_iff, stdFrame_mem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hne := stdFramePts_inj e
  rw [h4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne 2 3 (by decide)]
  · simp [hne 1 2 (by decide), hne 1 3 (by decide)]
  · simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]

/-- Universal `PGL(3, K)` 4-frame transitivity matrix: given any 4 points forming a 4-arc in
`PG(2, K)`, there exists `M ∈ GL(3, K)` sending `stdFramePts e i ↦ P i` for all `i : Fin 4`. -/
lemma pg_four_frame_matrix {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (P : Fin 4 → Fin (q * q + q + 1))
    (hdet : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      det3 (pgDecode e (P i)) (pgDecode e (P j)) (pgDecode e (P k)) ≠ 0) :
    ∃ (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det ≠ 0),
      ∀ i : Fin 4, pgMatAut e M hM (stdFramePts e i) = P i := by
  let v : Fin 4 → Fin 3 → K := fun i => pgDecode e (P i)
  let B : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![v 0, v 1, v 2])ᵀ
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet 0 1 2 (by decide) (by decide) (by decide)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  let c : Fin 3 → K := B⁻¹ *ᵥ v 3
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
    apply hdet 1 2 3 (by decide) (by decide) (by decide)
    change det3 (v 1) (v 2) (v 3) = 0
    rw [hv3_comb, h0, zero_smul, zero_add]
    simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hc1 : c 1 ≠ 0 := by
    intro h1
    apply hdet 0 2 3 (by decide) (by decide) (by decide)
    change det3 (v 0) (v 2) (v 3) = 0
    rw [hv3_comb, h1, zero_smul, add_zero]
    simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  have hc2 : c 2 ≠ 0 := by
    intro h2
    apply hdet 0 1 3 (by decide) (by decide) (by decide)
    change det3 (v 0) (v 1) (v 3) = 0
    rw [hv3_comb, h2, zero_smul, add_zero]
    simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![c 0 • v 0, c 1 • v 1, c 2 • v 2])ᵀ
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    change det3 (c 0 • v 0) (c 1 • v 1) (c 2 • v 2) ≠ 0
    rw [det3_smul_left, det3_smul_mid, det3_smul_right]
    exact mul_ne_zero hc0 (mul_ne_zero hc1 (mul_ne_zero hc2
      (hdet 0 1 2 (by decide) (by decide) (by decide))))
  refine ⟨M, hM_det, fun i => ?_⟩
  rcases stdFramePts_vec_ne_zero (K := K) with ⟨he0, he1, he2, he3⟩
  fin_cases i
  · rcases pgDecode_pgNorm e ![1, 0, 0] he0 with ⟨s, hs, hdec⟩
    simp only [pgMatAut, Equiv.coe_fn_mk, stdFramePts, hdec, Matrix.mulVec_smul]
    have hMe : M *ᵥ ![1, 0, 0] = c 0 • v 0 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hMe, smul_smul, pgNorm_smul e (mul_ne_zero hs hc0) _ (pgDecode_ne_zero e (P 0)), pgNorm_pgDecode]; rfl
  · rcases pgDecode_pgNorm e ![0, 1, 0] he1 with ⟨s, hs, hdec⟩
    simp only [pgMatAut, Equiv.coe_fn_mk, stdFramePts, hdec, Matrix.mulVec_smul]
    have hMe : M *ᵥ ![0, 1, 0] = c 1 • v 1 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hMe, smul_smul, pgNorm_smul e (mul_ne_zero hs hc1) _ (pgDecode_ne_zero e (P 1)), pgNorm_pgDecode]; rfl
  · rcases pgDecode_pgNorm e ![0, 0, 1] he2 with ⟨s, hs, hdec⟩
    simp only [pgMatAut, Equiv.coe_fn_mk, stdFramePts, hdec, Matrix.mulVec_smul]
    have hMe : M *ᵥ ![0, 0, 1] = c 2 • v 2 := by
      funext r; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hMe, smul_smul, pgNorm_smul e (mul_ne_zero hs hc2) _ (pgDecode_ne_zero e (P 2)), pgNorm_pgDecode]; rfl
  · rcases pgDecode_pgNorm e ![1, 1, 1] he3 with ⟨s, hs, hdec⟩
    simp only [pgMatAut, Equiv.coe_fn_mk, stdFramePts, hdec, Matrix.mulVec_smul]
    have hMe : M *ᵥ ![1, 1, 1] = v 3 := by
      rw [hv3_comb]; funext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hMe, pgNorm_smul e hs _ (pgDecode_ne_zero e (P 3)), pgNorm_pgDecode]; rfl

lemma pg_exists_collineation_containing_stdFrame {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) {A : PtSet (q * q + q + 1)} (harc : IsArc (pgSpace e) A)
    (hcard : 4 ≤ cardSet A) :
    ∃ φ : Fin (q * q + q + 1) ≃ Fin (q * q + q + 1),
      (∀ a b c, (pgSpace e).col (φ a) (φ b) (φ c) = (pgSpace e).col a b c) ∧
      (∀ i : Fin 4, pullbackPtSet φ A (stdFramePts e i) = true) := by
  rw [cardSet_eq_finset_card] at hcard
  obtain ⟨s4, hs4_sub, hs4_card⟩ := Finset.exists_subset_card_eq hcard
  rcases Finset.card_eq_succ.mp hs4_card with ⟨p₀, s3, hp₀, hs3_eq, h3⟩
  rcases Finset.card_eq_succ.mp h3 with ⟨p₁, s2, hp₁, hs2_eq, h2⟩
  rcases Finset.card_eq_succ.mp h2 with ⟨p₂, s1, hp₂, hs1_eq, h1⟩
  rcases Finset.card_eq_one.mp h1 with ⟨p₃, hs0_eq⟩
  let P : Fin 4 → Fin (q * q + q + 1) := ![p₀, p₁, p₂, p₃]
  have hP_mem : ∀ i : Fin 4, A (P i) = true := fun i => by
    rw [← mem_toFinset_iff]
    apply hs4_sub
    rw [← hs3_eq, ← hs2_eq, ← hs1_eq, hs0_eq]
    fin_cases i <;> simp [P]
  have hP_inj : ∀ i j : Fin 4, P i = P j → i = j := by
    have h01 : p₀ ≠ p₁ := fun h => hp₀ (by rw [← hs2_eq, h]; simp)
    have h02 : p₀ ≠ p₂ := fun h => hp₀ (by rw [← hs2_eq, ← hs1_eq, h]; simp)
    have h03 : p₀ ≠ p₃ := fun h => hp₀ (by rw [← hs2_eq, ← hs1_eq, hs0_eq, h]; simp)
    have h12 : p₁ ≠ p₂ := fun h => hp₁ (by rw [← hs1_eq, h]; simp)
    have h13 : p₁ ≠ p₃ := fun h => hp₁ (by rw [← hs1_eq, hs0_eq, h]; simp)
    have h23 : p₂ ≠ p₃ := fun h => hp₂ (by rw [hs0_eq, h]; simp)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [P]
  have hdet : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      det3 (pgDecode e (P i)) (pgDecode e (P j)) (pgDecode e (P k)) ≠ 0 := by
    intro i j k hij hik hjk
    have hc := harc (P i) (P j) (P k) (hP_mem i) (hP_mem j) (hP_mem k)
      (fun h => hij (hP_inj i j h)) (fun h => hik (hP_inj i k h)) (fun h => hjk (hP_inj j k h))
    simpa [pgSpace] using hc
  rcases pg_four_frame_matrix e P hdet with ⟨M, hM, hmap⟩
  refine ⟨pgMatAut e M hM, pgMatAut_col e M hM, fun i => ?_⟩
  simp only [pullbackPtSet, hmap i]
  exact hP_mem i

lemma pg_exists_collineation_eq_stdFrame {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) {A : PtSet (q * q + q + 1)} (harc : IsArc (pgSpace e) A)
    (hcard : cardSet A = 4) :
    ∃ φ : Fin (q * q + q + 1) ≃ Fin (q * q + q + 1),
      (∀ a b c, (pgSpace e).col (φ a) (φ b) (φ c) = (pgSpace e).col a b c) ∧
      pullbackPtSet φ A = stdFrame e := by
  rcases pg_exists_collineation_containing_stdFrame e harc (le_of_eq hcard.symm) with ⟨φ, hcol, hsub⟩
  refine ⟨φ, hcol, ?_⟩
  have hsub_fin : toFinset (stdFrame e) ⊆ toFinset (pullbackPtSet φ A) := by
    intro x hx
    rw [mem_toFinset_iff] at hx ⊢
    rcases (stdFrame_mem_iff e x).mp hx with ⟨i, rfl⟩
    exact hsub i
  have hstd_card : (toFinset (stdFrame e)).card = 4 := by
    rw [← cardSet_eq_finset_card, stdFrame_card]
  have hpb_card : (toFinset (pullbackPtSet φ A)).card = 4 := by
    rw [← cardSet_eq_finset_card, cardSet_pullbackPtSet, hcard]
  have hfin_eq : toFinset (stdFrame e) = toFinset (pullbackPtSet φ A) :=
    Finset.eq_of_subset_of_card_le hsub_fin (by omega)
  funext x
  cases h1 : pullbackPtSet φ A x <;> cases h2 : stdFrame e x
  · rfl
  · exfalso; have hx := (mem_toFinset_iff _ x).mpr h2; rw [hfin_eq, mem_toFinset_iff] at hx; rw [h1] at hx; cases hx
  · exfalso; have hx := (mem_toFinset_iff _ x).mpr h1; rw [← hfin_eq, mem_toFinset_iff] at hx; rw [h2] at hx; cases hx
  · rfl

lemma pg_three_arc_has_legalMove {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) {A : PtSet (q * q + q + 1)} (harc : IsArc (pgSpace e) A)
    (hcard : cardSet A = 3) :
    ∃ p : Fin (q * q + q + 1), LegalMove (pgSpace e) A p := by
  rw [cardSet_eq_finset_card] at hcard
  rcases Finset.card_eq_succ.mp hcard with ⟨p₀, s2, hp₀, hs2_eq, h2⟩
  rcases Finset.card_eq_succ.mp h2 with ⟨p₁, s1, hp₁, hs1_eq, h1⟩
  rcases Finset.card_eq_one.mp h1 with ⟨p₂, hs0_eq⟩
  have hA_eq : toFinset A = {p₀, p₁, p₂} := by rw [← hs2_eq, ← hs1_eq, hs0_eq]
  have h01 : p₀ ≠ p₁ := fun h => hp₀ (by rw [← hs1_eq, h]; simp)
  have h02 : p₀ ≠ p₂ := fun h => hp₀ (by rw [← hs1_eq, hs0_eq, h]; simp)
  have h12 : p₁ ≠ p₂ := fun h => hp₁ (by rw [hs0_eq, h]; simp)
  have hm0 : A p₀ = true := (mem_toFinset_iff A p₀).mp (by rw [hA_eq]; simp)
  have hm1 : A p₁ = true := (mem_toFinset_iff A p₁).mp (by rw [hA_eq]; simp)
  have hm2 : A p₂ = true := (mem_toFinset_iff A p₂).mp (by rw [hA_eq]; simp)
  let v0 := pgDecode e p₀; let v1 := pgDecode e p₁; let v2 := pgDecode e p₂
  have hdet012 : det3 v0 v1 v2 ≠ 0 := by
    have := harc p₀ p₁ p₂ hm0 hm1 hm2 h01 h02 h12
    simpa [pgSpace, v0, v1, v2] using this
  let w : Fin 3 → K := v0 + v1 + v2
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hdet012
    have hv2 : v2 = -(v0 + v1) := eq_neg_of_add_eq_zero_right (by simpa [w] using h0)
    rw [hv2]
    simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.add_apply]; ring
  let p₃ : Fin (q * q + q + 1) := pgNorm e w
  rcases pgDecode_pgNorm e w hw_ne with ⟨s, hs, hdec⟩
  have hd01 : det3 v0 v1 w ≠ 0 := by
    have : det3 v0 v1 w = det3 v0 v1 v2 := by
      simp only [w, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring
    rw [this]; exact hdet012
  have hd02 : det3 v0 v2 w ≠ 0 := by
    have : det3 v0 v2 w = -det3 v0 v1 v2 := by
      simp only [w, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring
    rw [this]; exact neg_ne_zero.mpr hdet012
  have hd12 : det3 v1 v2 w ≠ 0 := by
    have : det3 v1 v2 w = det3 v0 v1 v2 := by
      simp only [w, det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply]; ring
    rw [this]; exact hdet012
  have hp3_notA : A p₃ = false := by
    cases hp : A p₃
    · rfl
    · exfalso
      have hmem : p₃ ∈ ({p₀, p₁, p₂} : Finset _) := hA_eq ▸ (mem_toFinset_iff A p₃).mpr hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hEq | hEq | hEq
      · have : det3 v0 v1 (pgDecode e p₃) = 0 := by
          rw [hEq]; change det3 v0 v1 v0 = 0; rw [det3_symm23, det3_refl, neg_zero]
        rw [hdec, det3_smul_right] at this
        exact hd01 ((mul_eq_zero.mp this).resolve_left hs)
      · have : det3 v0 v1 (pgDecode e p₃) = 0 := by
          rw [hEq]; change det3 v0 v1 v1 = 0; rw [det3_symm12, det3_symm23, det3_refl]; ring
        rw [hdec, det3_smul_right] at this
        exact hd01 ((mul_eq_zero.mp this).resolve_left hs)
      · have : det3 v0 v2 (pgDecode e p₃) = 0 := by
          rw [hEq]; change det3 v0 v2 v2 = 0; rw [det3_symm12, det3_symm23, det3_refl]; ring
        rw [hdec, det3_smul_right] at this
        exact hd02 ((mul_eq_zero.mp this).resolve_left hs)
  refine ⟨p₃, hp3_notA, fun a b ha hb hab => ?_⟩
  have ha' : a ∈ ({p₀, p₁, p₂} : Finset _) := hA_eq ▸ (mem_toFinset_iff A a).mpr ha
  have hb' : b ∈ ({p₀, p₁, p₂} : Finset _) := hA_eq ▸ (mem_toFinset_iff A b).mpr hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  simp only [pgSpace, decide_eq_false_iff_not]
  rw [show pgDecode e p₃ = s • w from hdec, det3_smul_right]
  rcases ha' with ha_eq | ha_eq | ha_eq <;> rcases hb' with hb_eq | hb_eq | hb_eq
  · exact absurd (ha_eq.trans hb_eq.symm) hab
  · rw [ha_eq, hb_eq]; exact mul_ne_zero hs hd01
  · rw [ha_eq, hb_eq]; exact mul_ne_zero hs hd02
  · rw [ha_eq, hb_eq, show det3 v1 v0 w = -det3 v0 v1 w from det3_symm12 v0 v1 w]
    exact mul_ne_zero hs (neg_ne_zero.mpr hd01)
  · exact absurd (ha_eq.trans hb_eq.symm) hab
  · rw [ha_eq, hb_eq]; exact mul_ne_zero hs hd12
  · rw [ha_eq, hb_eq, show det3 v2 v0 w = -det3 v0 v2 w from det3_symm12 v0 v2 w]
    exact mul_ne_zero hs (neg_ne_zero.mpr hd02)
  · rw [ha_eq, hb_eq, show det3 v2 v1 w = -det3 v1 v2 w from det3_symm12 v1 v2 w]
    exact mul_ne_zero hs (neg_ne_zero.mpr hd12)
  · exact absurd (ha_eq.trans hb_eq.symm) hab

/-- **Universal 4-Frame Reduction Theorem**: Over EVERY finite field `K` (`e : K ≃ Fin q`),
if the standard 4-frame `stdFrame e` is a `𝒫`-position (`¬ WinsNext (pgSpace e) (stdFrame e)`),
then `emptySet` is automatically a `𝒫`-position (`¬ WinsNext (pgSpace e) emptySet ∧ grundy = 0`). -/
theorem pg_p2_wins_of_not_winsNext_stdFrame {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) (hstd : ¬ WinsNext (pgSpace e) (stdFrame e)) :
    ¬ WinsNext (pgSpace e) emptySet ∧ grundy (pgSpace e) emptySet = 0 := by
  have h4 : ∀ A : PtSet (q * q + q + 1), IsArc (pgSpace e) A → cardSet A = 4 →
      ¬ WinsNext (pgSpace e) A := by
    intro A harc hcard
    rcases pg_exists_collineation_eq_stdFrame e harc hcard with ⟨φ, hcol, hpb⟩
    rw [← collineation_winsNext_iff φ hcol A, hpb]
    exact hstd
  have h3 : ∀ A : PtSet (q * q + q + 1), IsArc (pgSpace e) A → cardSet A = 3 →
      WinsNext (pgSpace e) A := by
    intro A harc hcard
    rcases pg_three_arc_has_legalMove e harc hcard with ⟨p, hp⟩
    rw [winsNext_iff]
    exact ⟨p, hp, h4 _ (isArc_insert _ harc hp) (by rw [cardSet_insert_of_false _ _ hp.1, hcard])⟩
  have h2 : ∀ A : PtSet (q * q + q + 1), IsArc (pgSpace e) A → cardSet A = 2 →
      ¬ WinsNext (pgSpace e) A := by
    intro A harc hcard hw
    rw [winsNext_iff] at hw
    rcases hw with ⟨p, hp, hnw⟩
    exact hnw (h3 _ (isArc_insert _ harc hp) (by rw [cardSet_insert_of_false _ _ hp.1, hcard]))
  have hq2 : 2 ≤ q := by
    have h01 : (0 : K) ≠ 1 := zero_ne_one
    have hne : e 0 ≠ e 1 := fun h => h01 (e.injective h)
    have hlt0 := (e 0).isLt
    have hlt1 := (e 1).isLt
    omega
  have h1 : ∀ A : PtSet (q * q + q + 1), IsArc (pgSpace e) A → cardSet A = 1 →
      WinsNext (pgSpace e) A := by
    intro A harc hcard
    rw [cardSet_eq_finset_card] at hcard
    rcases Finset.card_eq_one.mp hcard with ⟨p₀, hp₀⟩
    have hp₀_mem : ∀ x, A x = true ↔ x = p₀ := fun x => by
      rw [← mem_toFinset_iff, hp₀, Finset.mem_singleton]
    let p₁ : Fin (q * q + q + 1) := if p₀.val = 0 then ⟨1, by nlinarith⟩ else ⟨0, by nlinarith⟩
    have hp1_ne : p₁ ≠ p₀ := by
      dsimp only [p₁]; split_ifs with h0
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; exact h0 (congrArg Fin.val h).symm
    have hp1_legal : LegalMove (pgSpace e) A p₁ := by
      refine ⟨by cases h : A p₁; rfl; exact absurd ((hp₀_mem p₁).mp h) hp1_ne, ?_⟩
      intro a b ha hb hab
      exact absurd (((hp₀_mem a).mp ha).trans ((hp₀_mem b).mp hb).symm) hab
    rw [winsNext_iff]
    exact ⟨p₁, hp1_legal, h2 _ (isArc_insert _ harc hp1_legal) (by
      rw [cardSet_insert_of_false _ _ hp1_legal.1, cardSet_eq_finset_card, hp₀, Finset.card_singleton])⟩
  have h0 : ¬ WinsNext (pgSpace e) emptySet := by
    intro hw
    rw [winsNext_iff] at hw
    rcases hw with ⟨p, hp, hnw⟩
    exact hnw (h1 _ (isArc_insert _ (isArc_empty _) hp) (by
      rw [cardSet_insert_of_false _ _ hp.1, cardSet_empty]))
  exact ⟨h0, (grundy_eq_zero_iff_not_winsNext (pgSpace e) emptySet).mpr h0⟩

/-- Exact determinant formulas for `![1, a, b]` against the 4 standard frame vectors and triples. -/
lemma det3_one_a_b_frame {K : Type*} [Field K] (a₁ b₁ a₂ b₂ a₃ b₃ : K) :
    det3 ![1, 0, 0] ![1, a₁, b₁] ![1, a₂, b₂] = a₁ * b₂ - b₁ * a₂ ∧
    det3 ![0, 1, 0] ![1, a₁, b₁] ![1, a₂, b₂] = b₁ - b₂ ∧
    det3 ![0, 0, 1] ![1, a₁, b₁] ![1, a₂, b₂] = a₂ - a₁ ∧
    det3 ![1, 1, 1] ![1, a₁, b₁] ![1, a₂, b₂] = (a₁ - 1) * (b₂ - 1) - (b₁ - 1) * (a₂ - 1) ∧
    det3 ![1, a₁, b₁] ![1, a₂, b₂] ![1, a₃, b₃] = (a₂ - a₁) * (b₃ - b₁) - (b₂ - b₁) * (a₃ - a₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

lemma pgDecode_pgNorm_one_a_b {K : Type*} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q)
    (a b : K) : pgDecode e (pgNorm e ![1, a, b]) = ![1, a, b] := by
  have hne : (![1, a, b] : Fin 3 → K) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  rcases pgDecode_pgNorm e ![1, a, b] hne with ⟨s, hs, hdec⟩
  have h0 : pgDecode e (pgNorm e ![1, a, b]) 0 = 1 := by
    have hp : (pgNorm e ![1, a, b]).val < q * q := by
      simp only [pgNorm, Matrix.cons_val_zero, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      exact (finProdFinEquiv (e (a * 1⁻¹), e (b * 1⁻¹))).isLt
    simp only [pgDecode, hp, ↓reduceDIte, Matrix.cons_val_zero]
  have hs1 : s = 1 := by
    have := congrFun hdec 0
    simp only [h0, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at this
    exact this.symm
  rw [hdec, hs1, one_smul]

/-- Every legal move from `stdFrame e` has canonical form `pgNorm e ![1, a, b]` with
`a, b ∈ K \ {0, 1}` and `a ≠ b`. -/
lemma pg_legal_stdFrame_eq_one_a_b {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) {p : Fin (q * q + q + 1)} (hl : LegalMove (pgSpace e) (stdFrame e) p) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧
      pgDecode e p = ![1, a, b] ∧ p = pgNorm e ![1, a, b] := by
  rcases stdFramePts_vec_ne_zero (K := K) with ⟨he0, he1, he2, he3⟩
  have hmem : ∀ i : Fin 4, stdFrame e (stdFramePts e i) = true := fun i =>
    (stdFrame_mem_iff e _).mpr ⟨i, rfl⟩
  have hdet_pair : ∀ i j : Fin 4, i < j →
      det3 (pgDecode e (stdFramePts e i)) (pgDecode e (stdFramePts e j)) (pgDecode e p) ≠ 0 := by
    intro i j hij
    have hnc := hl.2 (stdFramePts e i) (stdFramePts e j) (hmem i) (hmem j)
      (stdFramePts_inj e i j (ne_of_lt hij))
    simpa [pgSpace] using hnc
  rcases pgDecode_pgNorm e ![1, 0, 0] he0 with ⟨s0, hs0, hd0⟩
  rcases pgDecode_pgNorm e ![0, 1, 0] he1 with ⟨s1, hs1, hd1⟩
  rcases pgDecode_pgNorm e ![0, 0, 1] he2 with ⟨s2, hs2, hd2⟩
  rcases pgDecode_pgNorm e ![1, 1, 1] he3 with ⟨s3, hs3, hd3⟩
  let v := pgDecode e p
  have hv0 : v 0 ≠ 0 := by
    have h := hdet_pair 1 2 (by decide)
    simp only [stdFramePts, hd1, hd2, det3_smul_left, det3_smul_mid] at h
    intro h0; apply h
    have : det3 ![0, 1, 0] ![0, 0, 1] v = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0]; ring
    simp [v, this]
  have hp_lt : p.val < q * q := by
    by_contra hge
    have : pgDecode e p 0 = 0 := by
      simp only [pgDecode, hge, ↓reduceDIte]
      split_ifs <;> rfl
    exact hv0 this
  have hv0_eq : v 0 = 1 := by simp only [v, pgDecode, hp_lt, ↓reduceDIte, Matrix.cons_val_zero]
  let a : K := v 1
  let b : K := v 2
  have hv_eq : pgDecode e p = ![1, a, b] := by
    funext i; fin_cases i
    · exact hv0_eq
    · rfl
    · rfl
  have ha0 : a ≠ 0 := by
    have h := hdet_pair 0 2 (by decide)
    simp only [stdFramePts, hd0, hd2, hv_eq, det3_smul_left, det3_smul_mid] at h
    intro h0; apply h
    have : det3 ![1, 0, 0] ![0, 0, 1] ![1, a, b] = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0]; ring
    simp [this]
  have hb0 : b ≠ 0 := by
    have h := hdet_pair 0 1 (by decide)
    simp only [stdFramePts, hd0, hd1, hv_eq, det3_smul_left, det3_smul_mid] at h
    intro h0; apply h
    have : det3 ![1, 0, 0] ![0, 1, 0] ![1, a, b] = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0]; ring
    simp [this]
  have ha1 : a ≠ 1 := by
    have h := hdet_pair 2 3 (by decide)
    simp only [stdFramePts, hd2, hd3, hv_eq, det3_smul_left, det3_smul_mid] at h
    intro h1; apply h
    have : det3 ![0, 0, 1] ![1, 1, 1] ![1, a, b] = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1]; ring
    simp [this]
  have hb1 : b ≠ 1 := by
    have h := hdet_pair 1 3 (by decide)
    simp only [stdFramePts, hd1, hd3, hv_eq, det3_smul_left, det3_smul_mid] at h
    intro h1; apply h
    have : det3 ![0, 1, 0] ![1, 1, 1] ![1, a, b] = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1]; ring
    simp [this]
  have hab : a ≠ b := by
    have h := hdet_pair 0 3 (by decide)
    simp only [stdFramePts, hd0, hd3, hv_eq, det3_smul_left, det3_smul_mid] at h
    intro heq; apply h
    have : det3 ![1, 0, 0] ![1, 1, 1] ![1, a, b] = 0 := by
      simp only [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq]; ring
    simp [this]
  refine ⟨a, b, ha0, hb0, ha1, hb1, hab, hv_eq, ?_⟩
  rw [← hv_eq, pgNorm_pgDecode]

/-- Algebraic condition for `pgNorm e ![1, a, b]` to be legal with `stdFrame e`. -/
lemma pg_one_a_b_legal_stdFrame {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (hab : a ≠ b) :
    LegalMove (pgSpace e) (stdFrame e) (pgNorm e ![1, a, b]) := by
  rcases stdFramePts_vec_ne_zero (K := K) with ⟨he0, he1, he2, he3⟩
  rcases pgDecode_pgNorm e ![1, 0, 0] he0 with ⟨s0, hs0, hd0⟩
  rcases pgDecode_pgNorm e ![0, 1, 0] he1 with ⟨s1, hs1, hd1⟩
  rcases pgDecode_pgNorm e ![0, 0, 1] he2 with ⟨s2, hs2, hd2⟩
  rcases pgDecode_pgNorm e ![1, 1, 1] he3 with ⟨s3, hs3, hd3⟩
  have hdec := pgDecode_pgNorm_one_a_b e a b
  have hnot_mem : stdFrame e (pgNorm e ![1, a, b]) = false := by
    cases h : stdFrame e (pgNorm e ![1, a, b])
    · rfl
    · exfalso
      rcases (stdFrame_mem_iff e _).mp h with ⟨i, hi⟩
      have hdi := congrArg (pgDecode e) hi
      rw [hdec] at hdi
      fin_cases i
      · change pgDecode e (pgNorm e ![1, 0, 0]) = ![1, a, b] at hdi; rw [hd0] at hdi
        have h1 := congrFun hdi 1; simp at h1; exact ha0 h1.symm
      · change pgDecode e (pgNorm e ![0, 1, 0]) = ![1, a, b] at hdi; rw [hd1] at hdi
        have h0 := congrFun hdi 0; simp at h0
      · change pgDecode e (pgNorm e ![0, 0, 1]) = ![1, a, b] at hdi; rw [hd2] at hdi
        have h0 := congrFun hdi 0; simp at h0
      · change pgDecode e (pgNorm e ![1, 1, 1]) = ![1, a, b] at hdi; rw [hd3] at hdi
        have h0 := congrFun hdi 0; have h1 := congrFun hdi 1; simp at h0 h1
        exact ha1 (by rw [← h1, h0])
  refine ⟨hnot_mem, fun x y hx hy hxy => ?_⟩
  rcases (stdFrame_mem_iff e x).mp hx with ⟨i, rfl⟩
  rcases (stdFrame_mem_iff e y).mp hy with ⟨j, rfl⟩
  have hij : i ≠ j := fun h => hxy (congrArg _ h)
  simp only [pgSpace, decide_eq_false_iff_not, hdec]
  have hsub : ∀ i' j' : Fin 4, i' < j' →
      det3 (pgDecode e (stdFramePts e i')) (pgDecode e (stdFramePts e j')) ![1, a, b] ≠ 0 := by
    intro i' j' hlt
    fin_cases i' <;> fin_cases j'
    all_goals first
      | (exfalso; revert hlt; decide)
      | (change det3 (pgDecode e (pgNorm e ![1, 0, 0])) (pgDecode e (pgNorm e ![0, 1, 0])) ![1, a, b] ≠ 0;
         rw [hd0, hd1, det3_smul_left, det3_smul_mid];
         have : det3 ![1, 0, 0] ![0, 1, 0] ![1, a, b] = b := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three];
         rw [this]; exact mul_ne_zero hs0 (mul_ne_zero hs1 hb0))
      | (change det3 (pgDecode e (pgNorm e ![1, 0, 0])) (pgDecode e (pgNorm e ![0, 0, 1])) ![1, a, b] ≠ 0;
         rw [hd0, hd2, det3_smul_left, det3_smul_mid];
         have : det3 ![1, 0, 0] ![0, 0, 1] ![1, a, b] = -a := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three];
         rw [this]; exact mul_ne_zero hs0 (mul_ne_zero hs2 (neg_ne_zero.mpr ha0)))
      | (change det3 (pgDecode e (pgNorm e ![1, 0, 0])) (pgDecode e (pgNorm e ![1, 1, 1])) ![1, a, b] ≠ 0;
         rw [hd0, hd3, det3_smul_left, det3_smul_mid];
         have : det3 ![1, 0, 0] ![1, 1, 1] ![1, a, b] = b - a := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three]; ring;
         rw [this]; exact mul_ne_zero hs0 (mul_ne_zero hs3 (sub_ne_zero.mpr hab.symm)))
      | (change det3 (pgDecode e (pgNorm e ![0, 1, 0])) (pgDecode e (pgNorm e ![0, 0, 1])) ![1, a, b] ≠ 0;
         rw [hd1, hd2, det3_smul_left, det3_smul_mid];
         have : det3 ![0, 1, 0] ![0, 0, 1] ![1, a, b] = 1 := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three];
         rw [this]; exact mul_ne_zero hs1 (mul_ne_zero hs2 one_ne_zero))
      | (change det3 (pgDecode e (pgNorm e ![0, 1, 0])) (pgDecode e (pgNorm e ![1, 1, 1])) ![1, a, b] ≠ 0;
         rw [hd1, hd3, det3_smul_left, det3_smul_mid];
         have : det3 ![0, 1, 0] ![1, 1, 1] ![1, a, b] = 1 - b := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three]; ring;
         rw [this]; exact mul_ne_zero hs1 (mul_ne_zero hs3 (sub_ne_zero.mpr hb1.symm)))
      | (change det3 (pgDecode e (pgNorm e ![0, 0, 1])) (pgDecode e (pgNorm e ![1, 1, 1])) ![1, a, b] ≠ 0;
         rw [hd2, hd3, det3_smul_left, det3_smul_mid];
         have : det3 ![0, 0, 1] ![1, 1, 1] ![1, a, b] = a - 1 := by
           simp [det3_eq_dotProduct_cross3, cross3, dotProduct, Fin.sum_univ_three]; ring;
         rw [this]; exact mul_ne_zero hs2 (mul_ne_zero hs3 (sub_ne_zero.mpr ha1)))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hsub i j hlt
  · rw [det3_symm12]; exact neg_ne_zero.mpr (hsub j i hgt)

/-- Algebraic pairwise compatibility criterion with `stdFrame e` for two points `![1, a₁, b₁]`
and `![1, a₂, b₂]`: they are non-collinear with all 4 frame points iff `a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
a₁*b₂ ≠ b₁*a₂ ∧ (a₁ - 1)*(b₂ - 1) ≠ (b₁ - 1)*(a₂ - 1)`. -/
lemma pg_frame_compat_iff {K : Type*} [Field K] [DecidableEq K] {q : ℕ}
    (e : K ≃ Fin q) (a₁ b₁ a₂ b₂ : K) :
    (∀ i : Fin 4, (pgSpace e).col (stdFramePts e i) (pgNorm e ![1, a₁, b₁]) (pgNorm e ![1, a₂, b₂]) = false) ↔
      (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ * b₂ - b₁ * a₂ ≠ 0 ∧ (a₁ - 1) * (b₂ - 1) - (b₁ - 1) * (a₂ - 1) ≠ 0) := by
  rcases stdFramePts_vec_ne_zero (K := K) with ⟨he0, he1, he2, he3⟩
  rcases pgDecode_pgNorm e ![1, 0, 0] he0 with ⟨s0, hs0, hd0⟩
  rcases pgDecode_pgNorm e ![0, 1, 0] he1 with ⟨s1, hs1, hd1⟩
  rcases pgDecode_pgNorm e ![0, 0, 1] he2 with ⟨s2, hs2, hd2⟩
  rcases pgDecode_pgNorm e ![1, 1, 1] he3 with ⟨s3, hs3, hd3⟩
  have hdec1 := pgDecode_pgNorm_one_a_b e a₁ b₁
  have hdec2 := pgDecode_pgNorm_one_a_b e a₂ b₂
  rcases det3_one_a_b_frame a₁ b₁ a₂ b₂ a₁ b₁ with ⟨h0, h1, h2, h3, _⟩
  constructor
  · intro hall
    have hc0 := hall 0; have hc1 := hall 1; have hc2 := hall 2; have hc3 := hall 3
    simp only [pgSpace, decide_eq_false_iff_not, stdFramePts, hd0, hd1, hd2, hd3, hdec1, hdec2,
      det3_smul_left, h0, h1, h2, h3] at hc0 hc1 hc2 hc3
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; apply hc2; simp [heq]
    · intro heq; apply hc1; simp [heq]
    · intro heq; apply hc0; simp [heq]
    · intro heq; apply hc3; simp [heq]
  · rintro ⟨ha, hb, hab, h11⟩ i
    simp only [pgSpace, decide_eq_false_iff_not, hdec1, hdec2]
    fin_cases i
    · change det3 (pgDecode e (pgNorm e ![1, 0, 0])) ![1, a₁, b₁] ![1, a₂, b₂] ≠ 0
      rw [hd0, det3_smul_left, h0]; exact mul_ne_zero hs0 hab
    · change det3 (pgDecode e (pgNorm e ![0, 1, 0])) ![1, a₁, b₁] ![1, a₂, b₂] ≠ 0
      rw [hd1, det3_smul_left, h1]; exact mul_ne_zero hs1 (sub_ne_zero.mpr hb)
    · change det3 (pgDecode e (pgNorm e ![0, 0, 1])) ![1, a₁, b₁] ![1, a₂, b₂] ≠ 0
      rw [hd2, det3_smul_left, h2]; exact mul_ne_zero hs2 (sub_ne_zero.mpr ha.symm)
    · change det3 (pgDecode e (pgNorm e ![1, 1, 1])) ![1, a₁, b₁] ![1, a₂, b₂] ≠ 0
      rw [hd3, det3_smul_left, h3]; exact mul_ne_zero hs3 h11

/-! ### 11B. `PG(2, 7)` (`ZMod 7`, 57 Points): Even-Parity Lock & `P₂` Win -/

instance factPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit equivalence `ZMod 7 ≃ Fin 7`. -/
abbrev zmod7Equiv : ZMod 7 ≃ Fin 7 := zmodSuccEquivFin 6

/-- The 57-point projective plane `PG(2, ZMod 7)`. -/
def pg27 : FinLinSpace 57 := pgSpace zmod7Equiv

/-- The 20 pairs `(a, b) ∈ {2..6}²` (`a ≠ b`) parameterizing points legal with `stdFrame zmod7Equiv`. -/
def pg7RemNat (i : Fin 20) : Nat × Nat :=
  let a := i.val / 4 + 2
  let r := i.val % 4
  let b := if r + 2 < a then r + 2 else r + 3
  (a, b)

/-- Canonical point in `PG(2, 7)` for each of the 20 remaining indices `i : Fin 20`. -/
def pg7RemPt (i : Fin 20) : Fin 57 :=
  pgNorm zmod7Equiv ![1, ((pg7RemNat i).1 : ZMod 7), ((pg7RemNat i).2 : ZMod 7)]

/-- Fast pure-`Nat` frame-compatibility check on `Fin 20` in `PG(2, 7)`. -/
def pg7CompatB (i j : Fin 20) : Bool :=
  let (a1, b1) := pg7RemNat i
  let (a2, b2) := pg7RemNat j
  a1 != a2 && b1 != b2 &&
  (a1 * b2 + 7 - (b1 * a2) % 7) % 7 != 0 &&
  ((a1 - 1) * (b2 - 1) + 7 - ((b1 - 1) * (a2 - 1)) % 7) % 7 != 0

/-- Fast pure-`Nat` triple non-collinearity check on `Fin 20` in `PG(2, 7)`. -/
def pg7NoncolB (i j k : Fin 20) : Bool :=
  let (a1, b1) := pg7RemNat i
  let (a2, b2) := pg7RemNat j
  let (a3, b3) := pg7RemNat k
  let da2 := (a2 + 7 - a1) % 7
  let db3 := (b3 + 7 - b1) % 7
  let db2 := (b2 + 7 - b1) % 7
  let da3 := (a3 + 7 - a1) % 7
  (da2 * db3 + 7 - (db2 * da3) % 7) % 7 != 0

def pg7Reply5 (i : Fin 20) : Fin 20 :=
  match i.val with
  | 0 => 4
  | 1 => 4
  | 2 => 7
  | 3 => 6
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 3
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 3
  | 14 => 2
  | 15 => 0
  | 16 => 2
  | 17 => 1
  | 18 => 2
  | 19 => 0
  | _ => 0

def pg7Reply7 (i j k : ℕ) : Fin 20 :=
  match i, j, k with
  | 0, 4, 15 => 19
  | 0, 4, 19 => 15
  | 0, 15, 19 => 4
  | 1, 11, 12 => 17
  | 1, 11, 17 => 12
  | 1, 12, 17 => 11
  | 2, 7, 8 => 18
  | 2, 7, 18 => 8
  | 2, 8, 18 => 7
  | 3, 6, 9 => 14
  | 3, 6, 14 => 9
  | 3, 9, 14 => 6
  | 4, 15, 19 => 0
  | 5, 10, 13 => 16
  | 5, 10, 16 => 13
  | 5, 13, 16 => 10
  | 6, 9, 14 => 3
  | 7, 8, 18 => 2
  | 10, 13, 16 => 5
  | 11, 12, 17 => 1
  | _, _, _ => 0


lemma pg7_remNat_bounds : ∀ i : Fin 20,
    2 ≤ (pg7RemNat i).1 ∧ (pg7RemNat i).1 < 7 ∧
    2 ≤ (pg7RemNat i).2 ∧ (pg7RemNat i).2 < 7 ∧
    (pg7RemNat i).1 ≠ (pg7RemNat i).2 := by decide

lemma pg7_remNat_surj : ∀ a b : ZMod 7,
    a ≠ 0 → b ≠ 0 → a ≠ 1 → b ≠ 1 → a ≠ b →
    ∃ i : Fin 20, ((pg7RemNat i).1 : ZMod 7) = a ∧ ((pg7RemNat i).2 : ZMod 7) = b := by decide

lemma pg7_remNat_inj : ∀ i j : Fin 20,
    ((pg7RemNat i).1 : ZMod 7) = ((pg7RemNat j).1 : ZMod 7) →
    ((pg7RemNat i).2 : ZMod 7) = ((pg7RemNat j).2 : ZMod 7) → i = j := by decide

lemma pg7_remPt_inj {i j : Fin 20} (h : pg7RemPt i = pg7RemPt j) : i = j := by
  have hd := congrArg (pgDecode zmod7Equiv) h
  simp only [pg7RemPt, pgDecode_pgNorm_one_a_b] at hd
  exact pg7_remNat_inj i j (congrFun hd 1) (congrFun hd 2)

lemma pg7_remPt_legal_stdFrame (i : Fin 20) : LegalMove pg27 (stdFrame zmod7Equiv) (pg7RemPt i) := by
  have hb := pg7_remNat_bounds i
  have h1 : ((pg7RemNat i).1 : ZMod 7) ≠ 0 ∧ ((pg7RemNat i).2 : ZMod 7) ≠ 0 ∧
      ((pg7RemNat i).1 : ZMod 7) ≠ 1 ∧ ((pg7RemNat i).2 : ZMod 7) ≠ 1 ∧
      ((pg7RemNat i).1 : ZMod 7) ≠ ((pg7RemNat i).2 : ZMod 7) := by
    revert i; decide
  exact pg_one_a_b_legal_stdFrame zmod7Equiv h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2

lemma pg7CompatB_iff (i j : Fin 20) :
    pg7CompatB i j = true ↔
      (∀ f : Fin 4, pg27.col (stdFramePts zmod7Equiv f) (pg7RemPt i) (pg7RemPt j) = false) := by
  rw [pg7RemPt, pg7RemPt, pg27, pg_frame_compat_iff zmod7Equiv]
  revert i j; decide

lemma pg7NoncolB_iff (i j k : Fin 20) :
    pg7NoncolB i j k = true ↔ pg27.col (pg7RemPt i) (pg7RemPt j) (pg7RemPt k) = false := by
  simp only [pg27, pgSpace, decide_eq_false_iff_not, pg7RemPt, pgDecode_pgNorm_one_a_b,
    (det3_one_a_b_frame _ _ _ _ _ _).2.2.2.2]
  have hmod : ∀ x y : Fin 7, (((x.val + 7 - y.val) % 7 : Nat) : ZMod 7) =
      (x.val : ZMod 7) - (y.val : ZMod 7) := by decide
  have hmul_sub : ∀ p q r s : Fin 7,
      (((p.val * q.val + 7 - (r.val * s.val) % 7) % 7 != 0) = true ↔
        ((p.val : ZMod 7) * (q.val : ZMod 7) - (r.val : ZMod 7) * (s.val : ZMod 7) ≠ 0)) := by decide
  rcases pg7_remNat_bounds i with ⟨_, ha1, _, hb1, _⟩
  rcases pg7_remNat_bounds j with ⟨_, ha2, _, hb2, _⟩
  rcases pg7_remNat_bounds k with ⟨_, ha3, _, hb3, _⟩
  unfold pg7NoncolB
  set a1 := (pg7RemNat i).1; set b1 := (pg7RemNat i).2
  set a2 := (pg7RemNat j).1; set b2 := (pg7RemNat j).2
  set a3 := (pg7RemNat k).1; set b3 := (pg7RemNat k).2
  have hda2 := hmod ⟨a2, ha2⟩ ⟨a1, ha1⟩
  have hdb3 := hmod ⟨b3, hb3⟩ ⟨b1, hb1⟩
  have hdb2 := hmod ⟨b2, hb2⟩ ⟨b1, hb1⟩
  have hda3 := hmod ⟨a3, ha3⟩ ⟨a1, ha1⟩
  have hms := hmul_sub ⟨(a2 + 7 - a1) % 7, Nat.mod_lt _ (by omega)⟩
    ⟨(b3 + 7 - b1) % 7, Nat.mod_lt _ (by omega)⟩
    ⟨(b2 + 7 - b1) % 7, Nat.mod_lt _ (by omega)⟩
    ⟨(a3 + 7 - a1) % 7, Nat.mod_lt _ (by omega)⟩
  dsimp only at hda2 hdb3 hdb2 hda3 hms
  rw [hms, hda2, hdb3, hdb2, hda3]

lemma pg7_ext5_cert : ∀ i : Fin 20, pg7CompatB i (pg7Reply5 i) = true := by decide

lemma pg7_ext7_cert : ∀ i j : Fin 20, i.val < j.val → pg7CompatB i j = true →
    ∀ k : Fin 20, j.val < k.val → pg7CompatB i k = true → pg7CompatB j k = true →
    pg7NoncolB i j k = true →
    let l := pg7Reply7 i.val j.val k.val
    pg7CompatB i l = true ∧ pg7CompatB j l = true ∧ pg7CompatB k l = true ∧
    pg7NoncolB i j l = true ∧ pg7NoncolB i k l = true ∧ pg7NoncolB j k l = true := by decide

/-- Pure-kernel classification of complete-arc sizes in `PG(2, 7)`:
every complete arc in `PG(2, ZMod 7)` has even size (`6` or `8`). -/
theorem pg27_every_complete_arc_is_even (A : PtSet 57) (hcomp : IsCompleteArc pg27 A) :
    cardSet A = 6 ∨ cardSet A = 8 := by
  have hle : cardSet A ≤ 8 :=
    odd_projective_arc_card_le zmod7Equiv (by decide) hcomp.1
  have hge : 57 ≤ cardSet A + Nat.choose (cardSet A) 2 * 6 :=
    pg_complete_arc_secant_bound zmod7Equiv hcomp
  have hcases : cardSet A = 5 ∨ cardSet A = 6 ∨ cardSet A = 7 ∨ cardSet A = 8 := by
    interval_cases h : cardSet A
    all_goals simp_all [Nat.choose]
  rcases hcases with h5 | h6 | h7 | h8
  · -- Rule out complete 5-arc via 4-frame normalization + `pg7_ext5_cert`!
    exfalso
    rcases pg_exists_collineation_containing_stdFrame zmod7Equiv hcomp.1 (by omega) with ⟨φ, hcol, hsub⟩
    let B := pullbackPtSet φ A
    have hB_comp : IsCompleteArc pg27 B := (isCompleteArc_pullbackPtSet_iff φ hcol A).mpr hcomp
    have hB_card : cardSet B = 5 := by rw [cardSet_pullbackPtSet, h5]
    have hF_sub : toFinset (stdFrame zmod7Equiv) ⊆ toFinset B := fun x hx => by
      rw [mem_toFinset_iff] at hx ⊢
      rcases (stdFrame_mem_iff zmod7Equiv x).mp hx with ⟨i, rfl⟩; exact hsub i
    have hF_card : (toFinset (stdFrame zmod7Equiv)).card = 4 := by
      rw [← cardSet_eq_finset_card, stdFrame_card]
    have hdiff_card : (toFinset B \ toFinset (stdFrame zmod7Equiv)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub, ← cardSet_eq_finset_card, hB_card, hF_card]
    rcases Finset.card_eq_one.mp hdiff_card with ⟨p, hp_eq⟩
    have hp_B : B p = true := (mem_toFinset_iff B p).mp (Finset.sdiff_subset (hp_eq ▸ Finset.mem_singleton_self p))
    have hp_notF : stdFrame zmod7Equiv p = false := by
      have hnm : p ∉ toFinset (stdFrame zmod7Equiv) :=
        (Finset.mem_sdiff.mp (hp_eq ▸ Finset.mem_singleton_self p)).2
      cases h : stdFrame zmod7Equiv p
      · rfl
      · exact absurd ((mem_toFinset_iff _ p).mpr h) hnm
    have hp_leg : LegalMove pg27 (stdFrame zmod7Equiv) p := by
      refine ⟨hp_notF, fun x y hx hy hxy => ?_⟩
      have hxB := hF_sub ((mem_toFinset_iff _ x).mpr hx)
      have hyB := hF_sub ((mem_toFinset_iff _ y).mpr hy)
      have hxp : x ≠ p := fun h => by subst h; rw [hp_notF] at hx; cases hx
      have hyp : y ≠ p := fun h => by subst h; rw [hp_notF] at hy; cases hy
      exact hB_comp.1 x y p ((mem_toFinset_iff B x).mp hxB) ((mem_toFinset_iff B y).mp hyB) hp_B hxy hxp hyp
    rcases pg_legal_stdFrame_eq_one_a_b zmod7Equiv hp_leg with ⟨a, b, ha0, hb0, ha1, hb1, hab, _, hp_norm⟩
    rcases pg7_remNat_surj a b ha0 hb0 ha1 hb1 hab with ⟨i, ha_eq, hb_eq⟩
    have hp_i : p = pg7RemPt i := by rw [hp_norm, pg7RemPt, ha_eq, hb_eq]
    let j := pg7Reply5 i
    have hcomp_ij := (pg7CompatB_iff i j).mp (pg7_ext5_cert i)
    have hj_legF := pg7_remPt_legal_stdFrame j
    have hij : i ≠ j := by
      have hne : ∀ u v : Fin 20, pg7CompatB u v = true → u ≠ v := by decide
      exact hne i j (pg7_ext5_cert i)
    have hj_notB : B (pg7RemPt j) = false := by
      cases h : B (pg7RemPt j)
      · rfl
      · exfalso
        have hmem : pg7RemPt j ∈ toFinset B \ toFinset (stdFrame zmod7Equiv) :=
          Finset.mem_sdiff.mpr ⟨(mem_toFinset_iff B _).mpr h, fun hf => by
            have := (mem_toFinset_iff _ _).mp hf; rw [hj_legF.1] at this; cases this⟩
        rw [hp_eq, Finset.mem_singleton, hp_i] at hmem
        exact hij (pg7_remPt_inj hmem).symm
    apply hB_comp.2 (pg7RemPt j)
    refine ⟨hj_notB, fun x y hx hy hxy => ?_⟩
    have hx_split : stdFrame zmod7Equiv x = true ∨ x = pg7RemPt i := by
      by_cases hf : stdFrame zmod7Equiv x = true
      · exact Or.inl hf
      · right
        have hmem : x ∈ toFinset B \ toFinset (stdFrame zmod7Equiv) :=
          Finset.mem_sdiff.mpr ⟨(mem_toFinset_iff B x).mpr hx, fun h' => hf ((mem_toFinset_iff _ x).mp h')⟩
        rw [hp_eq, Finset.mem_singleton, hp_i] at hmem; exact hmem
    have hy_split : stdFrame zmod7Equiv y = true ∨ y = pg7RemPt i := by
      by_cases hf : stdFrame zmod7Equiv y = true
      · exact Or.inl hf
      · right
        have hmem : y ∈ toFinset B \ toFinset (stdFrame zmod7Equiv) :=
          Finset.mem_sdiff.mpr ⟨(mem_toFinset_iff B y).mpr hy, fun h' => hf ((mem_toFinset_iff _ y).mp h')⟩
        rw [hp_eq, Finset.mem_singleton, hp_i] at hmem; exact hmem
    rcases hx_split with hxF | rfl <;> rcases hy_split with hyF | rfl
    · exact hj_legF.2 x y hxF hyF hxy
    · rcases (stdFrame_mem_iff zmod7Equiv x).mp hxF with ⟨f, rfl⟩
      exact hcomp_ij f
    · rcases (stdFrame_mem_iff zmod7Equiv y).mp hyF with ⟨f, rfl⟩
      rw [pg27.col_symm12_eq]; exact hcomp_ij f
    · exact absurd rfl hxy
  · exact Or.inl h6
  · -- Rule out complete 7-arc via 4-frame normalization + `pg7_ext7_cert`!
    exfalso
    rcases pg_exists_collineation_containing_stdFrame zmod7Equiv hcomp.1 (by omega) with ⟨φ, hcol, hsub⟩
    let B := pullbackPtSet φ A
    have hB_comp : IsCompleteArc pg27 B := (isCompleteArc_pullbackPtSet_iff φ hcol A).mpr hcomp
    have hB_card : cardSet B = 7 := by rw [cardSet_pullbackPtSet, h7]
    have hF_sub : toFinset (stdFrame zmod7Equiv) ⊆ toFinset B := fun x hx => by
      rw [mem_toFinset_iff] at hx ⊢
      rcases (stdFrame_mem_iff zmod7Equiv x).mp hx with ⟨i, rfl⟩; exact hsub i
    have hF_card : (toFinset (stdFrame zmod7Equiv)).card = 4 := by
      rw [← cardSet_eq_finset_card, stdFrame_card]
    have hdiff_card : (toFinset B \ toFinset (stdFrame zmod7Equiv)).card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub, ← cardSet_eq_finset_card, hB_card, hF_card]
    rcases Finset.card_eq_succ.mp hdiff_card with ⟨q₀, s2, hq₀, hs2, h2⟩
    rcases Finset.card_eq_succ.mp h2 with ⟨q₁, s1, hq₁, hs1, h1⟩
    rcases Finset.card_eq_one.mp h1 with ⟨q₂, hs0⟩
    have hdiff_eq : toFinset B \ toFinset (stdFrame zmod7Equiv) = {q₀, q₁, q₂} := by
      rw [← hs2, ← hs1, hs0]
    have htoIdx : ∀ q ∈ toFinset B \ toFinset (stdFrame zmod7Equiv), ∃ i : Fin 20, q = pg7RemPt i := by
      intro q hq
      have hqB : B q = true := (mem_toFinset_iff B q).mp (Finset.mem_sdiff.mp hq).1
      have hq_notF : stdFrame zmod7Equiv q = false := by
        cases h : stdFrame zmod7Equiv q
        · rfl
        · exact absurd ((mem_toFinset_iff _ q).mpr h) (Finset.mem_sdiff.mp hq).2
      have hq_leg : LegalMove pg27 (stdFrame zmod7Equiv) q := by
        refine ⟨hq_notF, fun x y hx hy hxy => ?_⟩
        have hxB := hF_sub ((mem_toFinset_iff _ x).mpr hx)
        have hyB := hF_sub ((mem_toFinset_iff _ y).mpr hy)
        have hxq : x ≠ q := fun h => by subst h; rw [hq_notF] at hx; cases hx
        have hyq : y ≠ q := fun h => by subst h; rw [hq_notF] at hy; cases hy
        exact hB_comp.1 x y q ((mem_toFinset_iff B x).mp hxB) ((mem_toFinset_iff B y).mp hyB) hqB hxy hxq hyq
      rcases pg_legal_stdFrame_eq_one_a_b zmod7Equiv hq_leg with ⟨a, b, ha0, hb0, ha1, hb1, hab, _, hq_norm⟩
      rcases pg7_remNat_surj a b ha0 hb0 ha1 hb1 hab with ⟨i, ha_eq, hb_eq⟩
      exact ⟨i, by rw [hq_norm, pg7RemPt, ha_eq, hb_eq]⟩
    rcases htoIdx q₀ (hdiff_eq ▸ by simp) with ⟨i₀, rfl⟩
    rcases htoIdx q₁ (hdiff_eq ▸ by simp) with ⟨i₁, rfl⟩
    rcases htoIdx q₂ (hdiff_eq ▸ by simp) with ⟨i₂, rfl⟩
    -- Sort `{i₀, i₁, i₂}` into `i < j < k`!
    have h01 : i₀ ≠ i₁ := fun h => hq₀ (by rw [← hs1, h]; simp)
    have h02 : i₀ ≠ i₂ := fun h => hq₀ (by rw [← hs1, hs0, h]; simp)
    have h12 : i₁ ≠ i₂ := fun h => hq₁ (by rw [hs0, h]; simp)
    have hsort : ∃ i j k : Fin 20, i.val < j.val ∧ j.val < k.val ∧
        ({pg7RemPt i₀, pg7RemPt i₁, pg7RemPt i₂} : Finset _) = {pg7RemPt i, pg7RemPt j, pg7RemPt k} := by
      have hne01 : i₀.val ≠ i₁.val := fun h => h01 (Fin.ext h)
      have hne02 : i₀.val ≠ i₂.val := fun h => h02 (Fin.ext h)
      have hne12 : i₁.val ≠ i₂.val := fun h => h12 (Fin.ext h)
      rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01
      · rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
        · exact ⟨i₀, i₁, i₂, hlt01, hlt12, rfl⟩
        · rcases lt_or_gt_of_ne hne02 with hlt02 | hgt02
          · exact ⟨i₀, i₂, i₁, hlt02, hgt12, by ext x; simp; tauto⟩
          · exact ⟨i₂, i₀, i₁, hgt02, hlt01, by ext x; simp; tauto⟩
      · rcases lt_or_gt_of_ne hne02 with hlt02 | hgt02
        · exact ⟨i₁, i₀, i₂, hgt01, hlt02, by ext x; simp; tauto⟩
        · rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
          · exact ⟨i₁, i₂, i₀, hlt12, hgt02, by ext x; simp; tauto⟩
          · exact ⟨i₂, i₁, i₀, hgt12, hgt01, by ext x; simp; tauto⟩
    rcases hsort with ⟨i, j, k, hij_lt, hjk_lt, hset_eq⟩
    rw [hset_eq] at hdiff_eq
    have hi_B : B (pg7RemPt i) = true := (mem_toFinset_iff B _).mp (Finset.sdiff_subset (by rw [hdiff_eq]; simp))
    have hj_B : B (pg7RemPt j) = true := (mem_toFinset_iff B _).mp (Finset.sdiff_subset (by rw [hdiff_eq]; simp))
    have hk_B : B (pg7RemPt k) = true := (mem_toFinset_iff B _).mp (Finset.sdiff_subset (by rw [hdiff_eq]; simp))
    have hcomp_of_B : ∀ u v : Fin 20, B (pg7RemPt u) = true → B (pg7RemPt v) = true → u ≠ v →
        pg7CompatB u v = true := fun u v hu hv huv => (pg7CompatB_iff u v).mpr fun f => by
      have hfB := hsub f
      have hfu : stdFramePts zmod7Equiv f ≠ pg7RemPt u := fun heq => by
        have hleg := pg7_remPt_legal_stdFrame u
        have hfmem := (stdFrame_mem_iff zmod7Equiv _).mpr ⟨f, rfl⟩
        rw [heq, hleg.1] at hfmem; cases hfmem
      have hfv : stdFramePts zmod7Equiv f ≠ pg7RemPt v := fun heq => by
        have hleg := pg7_remPt_legal_stdFrame v
        have hfmem := (stdFrame_mem_iff zmod7Equiv _).mpr ⟨f, rfl⟩
        rw [heq, hleg.1] at hfmem; cases hfmem
      exact hB_comp.1 _ _ _ hfB hu hv hfu hfv (fun h => huv (pg7_remPt_inj h))
    have hcij : pg7CompatB i j = true := hcomp_of_B i j hi_B hj_B (fun h => by omega)
    have hcik : pg7CompatB i k = true := hcomp_of_B i k hi_B hk_B (fun h => by omega)
    have hcjk : pg7CompatB j k = true := hcomp_of_B j k hj_B hk_B (fun h => by omega)
    have hnc_ijk : pg7NoncolB i j k = true := (pg7NoncolB_iff i j k).mpr
      (hB_comp.1 _ _ _ hi_B hj_B hk_B (fun h => by have := pg7_remPt_inj h; omega)
        (fun h => by have := pg7_remPt_inj h; omega) (fun h => by have := pg7_remPt_inj h; omega))
    rcases pg7_ext7_cert i j hij_lt hcij k hjk_lt hcik hcjk hnc_ijk with
      ⟨hcil, hcjl, hckl, hnijl, hnikl, hnjkl⟩
    let l := pg7Reply7 i.val j.val k.val
    have hl_legF := pg7_remPt_legal_stdFrame l
    have hcompat_ne : ∀ u v : Fin 20, pg7CompatB u v = true → u ≠ v := by decide
    have hil : i ≠ l := hcompat_ne i l hcil
    have hjl : j ≠ l := hcompat_ne j l hcjl
    have hkl : k ≠ l := hcompat_ne k l hckl
    have hl_notB : B (pg7RemPt l) = false := by
      cases h : B (pg7RemPt l)
      · rfl
      · exfalso
        have hmem : pg7RemPt l ∈ toFinset B \ toFinset (stdFrame zmod7Equiv) :=
          Finset.mem_sdiff.mpr ⟨(mem_toFinset_iff B _).mpr h, fun hf => by
            have := (mem_toFinset_iff _ _).mp hf; rw [hl_legF.1] at this; cases this⟩
        rw [hdiff_eq] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hEq | hEq | hEq
        · exact hil (pg7_remPt_inj hEq).symm
        · exact hjl (pg7_remPt_inj hEq).symm
        · exact hkl (pg7_remPt_inj hEq).symm
    apply hB_comp.2 (pg7RemPt l)
    refine ⟨hl_notB, fun x y hx hy hxy => ?_⟩
    have hsplit : ∀ z : Fin 57, B z = true →
        stdFrame zmod7Equiv z = true ∨ z = pg7RemPt i ∨ z = pg7RemPt j ∨ z = pg7RemPt k := by
      intro z hz
      by_cases hf : stdFrame zmod7Equiv z = true
      · exact Or.inl hf
      · right
        have hmem : z ∈ toFinset B \ toFinset (stdFrame zmod7Equiv) :=
          Finset.mem_sdiff.mpr ⟨(mem_toFinset_iff B z).mpr hz, fun h' => hf ((mem_toFinset_iff _ z).mp h')⟩
        rw [hdiff_eq] at hmem
        simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hcol_il := (pg7CompatB_iff i l).mp hcil
    have hcol_jl := (pg7CompatB_iff j l).mp hcjl
    have hcol_kl := (pg7CompatB_iff k l).mp hckl
    have hnc_ijl := (pg7NoncolB_iff i j l).mp hnijl
    have hnc_ikl := (pg7NoncolB_iff i k l).mp hnikl
    have hnc_jkl := (pg7NoncolB_iff j k l).mp hnjkl
    rcases hsplit x hx with hxF | rfl | rfl | rfl <;> rcases hsplit y hy with hyF | rfl | rfl | rfl
    · exact hl_legF.2 x y hxF hyF hxy
    · rcases (stdFrame_mem_iff zmod7Equiv x).mp hxF with ⟨f, rfl⟩; exact hcol_il f
    · rcases (stdFrame_mem_iff zmod7Equiv x).mp hxF with ⟨f, rfl⟩; exact hcol_jl f
    · rcases (stdFrame_mem_iff zmod7Equiv x).mp hxF with ⟨f, rfl⟩; exact hcol_kl f
    · rcases (stdFrame_mem_iff zmod7Equiv y).mp hyF with ⟨f, rfl⟩; rw [pg27.col_symm12_eq]; exact hcol_il f
    · exact absurd rfl hxy
    · exact hnc_ijl
    · exact hnc_ikl
    · rcases (stdFrame_mem_iff zmod7Equiv y).mp hyF with ⟨f, rfl⟩; rw [pg27.col_symm12_eq]; exact hcol_jl f
    · rw [pg27.col_symm12_eq]; exact hnc_ijl
    · exact absurd rfl hxy
    · exact hnc_jkl
    · rcases (stdFrame_mem_iff zmod7Equiv y).mp hyF with ⟨f, rfl⟩; rw [pg27.col_symm12_eq]; exact hcol_kl f
    · rw [pg27.col_symm12_eq]; exact hnc_ikl
    · rw [pg27.col_symm12_eq]; exact hnc_jkl
    · exact absurd rfl hxy
  · exact Or.inr h8

/-- `P₂` wins the complete-arc game on `PG(2, 7)` via `M1` even-parity lock. -/
theorem pg27_p2_wins : ¬ WinsNext pg27 emptySet ∧ grundy pg27 emptySet = 0 :=
  (arc_game_well_founded_sprague_grundy_and_parity_lock pg27).2.2.1 (fun A hA => by
    rcases pg27_every_complete_arc_is_even A hA with h6 | h8 <;> omega)

/-! ### 11C. `PG(2, 9)` (`F9 = F₃[u]/(u² + 1)`, 91 Points): Constructive Move-6 Conic-Completion Strategy -/

/-- Explicit finite field `𝔽₉ = 𝔽₃[u] / (u² + 1)` represented as `re + im · u` over `ZMod 3`. -/
@[ext]
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Inv F9 := ⟨fun x =>
  let d := x.re * x.re + x.im * x.im
  ⟨x.re * d, -x.im * d⟩⟩
instance : NatCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩
instance : IntCast F9 := ⟨fun z => ⟨(z : ZMod 3), 0⟩⟩

@[simp] lemma F9.zero_re : (0 : F9).re = 0 := rfl
@[simp] lemma F9.zero_im : (0 : F9).im = 0 := rfl
@[simp] lemma F9.one_re : (1 : F9).re = 1 := rfl
@[simp] lemma F9.one_im : (1 : F9).im = 0 := rfl
@[simp] lemma F9.add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] lemma F9.add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] lemma F9.neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] lemma F9.neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] lemma F9.sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] lemma F9.sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] lemma F9.mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma F9.mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma F9.natCast_re (n : ℕ) : (n : F9).re = (n : ZMod 3) := rfl
@[simp] lemma F9.natCast_im (n : ℕ) : (n : F9).im = 0 := rfl
@[simp] lemma F9.intCast_re (z : ℤ) : (z : F9).re = (z : ZMod 3) := rfl
@[simp] lemma F9.intCast_im (z : ℤ) : (z : F9).im = 0 := rfl

/-- Explicit bijection `F9 ≃ Fin 9` sending `⟨re, im⟩ ↦ re + 3 * im` (so `0 ↦ 0, 1 ↦ 1`). -/
def f9Equiv : F9 ≃ Fin 9 where
  toFun x := ⟨x.re.val + 3 * x.im.val, by have := x.re.val_lt; have := x.im.val_lt; omega⟩
  invFun i := ⟨(i.val % 3 : Nat), (i.val / 3 : Nat)⟩
  left_inv := by
    rintro ⟨r, m⟩
    fin_cases r <;> fin_cases m <;> rfl
  right_inv := by
    intro i; fin_cases i <;> rfl

instance : Fintype F9 := Fintype.ofEquiv (Fin 9) f9Equiv.symm

instance : CommRing F9 where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := (-·)
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast n := ⟨(n : ZMod 3), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast z := ⟨(z : ZMod 3), 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

@[simp] lemma F9.inv_re (x : F9) : (x⁻¹).re = x.re * (x.re * x.re + x.im * x.im) := rfl
@[simp] lemma F9.inv_im (x : F9) : (x⁻¹).im = -x.im * (x.re * x.re + x.im * x.im) := rfl

lemma f9_mul_inv_cancel : ∀ x : F9, x ≠ 0 → x * x⁻¹ = 1 := by
  rintro ⟨r, m⟩ hne
  fin_cases r <;> fin_cases m
  · exact absurd rfl hne
  all_goals (ext <;> simp <;> decide)

instance : Field F9 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv := (·⁻¹)
  mul_inv_cancel := f9_mul_inv_cancel
  inv_zero := by ext <;> simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- The 91-point projective plane `PG(2, 𝔽₉)` (bridged to Mathlib `Projectivization F9 (Fin 3 → F9)`
via `pgEquivProjectivization f9Equiv`). -/
def pg29 : FinLinSpace 91 := pgSpace f9Equiv

/-- Fast pure-`Nat` arithmetic in `Fin 9` matching `F9` via `f9Equiv`. -/
def f9SubNat (x y : Fin 9) : Fin 9 :=
  let r := (x.val % 3 + 3 - y.val % 3) % 3
  let m := (x.val / 3 + 3 - y.val / 3) % 3
  ⟨r + 3 * m, by omega⟩

def f9MulNat (x y : Fin 9) : Fin 9 :=
  let r1 := x.val % 3; let m1 := x.val / 3
  let r2 := y.val % 3; let m2 := y.val / 3
  let r := (r1 * r2 + 3 - (m1 * m2) % 3) % 3
  let m := (r1 * m2 + m1 * r2) % 3
  ⟨r + 3 * m, by omega⟩

lemma f9SubNat_eq : ∀ x y : Fin 9,
    f9SubNat x y = f9Equiv (f9Equiv.symm x - f9Equiv.symm y) := by decide

lemma f9MulNat_eq : ∀ x y : Fin 9,
    f9MulNat x y = f9Equiv (f9Equiv.symm x * f9Equiv.symm y) := by decide

lemma f9Equiv_zero : f9Equiv 0 = ⟨0, by omega⟩ := rfl
lemma f9Equiv_one : f9Equiv 1 = ⟨1, by omega⟩ := rfl

/-- The 42 pairs `(a, b) ∈ (𝔽₉ \ {0, 1})²` (`a ≠ b`) parameterizing legal moves from `stdFrame f9Equiv`. -/
def pg9RemNat (i : Fin 42) : Fin 9 × Fin 9 :=
  let a := i.val / 6 + 2
  let r := i.val % 6
  let b := if r + 2 < a then r + 2 else r + 3
  (⟨a, by omega⟩, ⟨b, by dsimp [a, b, r]; split_ifs <;> omega⟩)

/-- Canonical point in `PG(2, 9)` for each of the 42 remaining indices `i : Fin 42`. -/
def pg9RemPt (i : Fin 42) : Fin 91 :=
  pgNorm f9Equiv ![1, f9Equiv.symm (pg9RemNat i).1, f9Equiv.symm (pg9RemNat i).2]

/-- Fast pure-`Nat` frame-compatibility check on `Fin 42` in `PG(2, 9)`. -/
def pg9CompatB (i j : Fin 42) : Bool :=
  let (a1, b1) := pg9RemNat i
  let (a2, b2) := pg9RemNat j
  a1 != a2 && b1 != b2 &&
  f9SubNat (f9MulNat a1 b2) (f9MulNat b1 a2) != ⟨0, by omega⟩ &&
  f9SubNat (f9MulNat (f9SubNat a1 ⟨1, by omega⟩) (f9SubNat b2 ⟨1, by omega⟩))
           (f9MulNat (f9SubNat b1 ⟨1, by omega⟩) (f9SubNat a2 ⟨1, by omega⟩)) != ⟨0, by omega⟩

/-- Fast pure-`Nat` triple non-collinearity check on `Fin 42` in `PG(2, 9)`. -/
def pg9NoncolB (i j k : Fin 42) : Bool :=
  let (a1, b1) := pg9RemNat i
  let (a2, b2) := pg9RemNat j
  let (a3, b3) := pg9RemNat k
  f9SubNat (f9MulNat (f9SubNat a2 a1) (f9SubNat b3 b1))
           (f9MulNat (f9SubNat b2 b1) (f9SubNat a3 a1)) != ⟨0, by omega⟩

def sort2 (a b : Fin 42) : Fin 42 × Fin 42 :=
  if a.val ≤ b.val then (a, b) else (b, a)

def ins3 (a b c : Fin 42) : Fin 42 × Fin 42 × Fin 42 :=
  if c.val ≤ a.val then (c, a, b)
  else if c.val ≤ b.val then (a, c, b)
  else (a, b, c)

def ins4 (a b c d : Fin 42) : Fin 42 × Fin 42 × Fin 42 × Fin 42 :=
  if d.val ≤ a.val then (d, a, b, c)
  else if d.val ≤ b.val then (a, d, b, c)
  else if d.val ≤ c.val then (a, b, d, c)
  else (a, b, c, d)

def ins5 (a b c d e : Fin 42) : Fin 42 × Fin 42 × Fin 42 × Fin 42 × Fin 42 :=
  if e.val ≤ a.val then (e, a, b, c, d)
  else if e.val ≤ b.val then (a, e, b, c, d)
  else if e.val ≤ c.val then (a, b, e, c, d)
  else if e.val ≤ d.val then (a, b, c, e, d)
  else (a, b, c, d, e)

def pg9CanAdd2 (p q x : Fin 42) : Bool :=
  pg9CompatB p x && pg9CompatB q x && pg9NoncolB p q x

def pg9CanAdd3 (a b c x : Fin 42) : Bool :=
  pg9CompatB a x && pg9CompatB b x && pg9CompatB c x &&
  pg9NoncolB a b x && pg9NoncolB a c x && pg9NoncolB b c x

def pg9CanAdd4 (a b c d x : Fin 42) : Bool :=
  pg9CompatB a x && pg9CompatB b x && pg9CompatB c x && pg9CompatB d x &&
  pg9NoncolB a b x && pg9NoncolB a c x && pg9NoncolB a d x &&
  pg9NoncolB b c x && pg9NoncolB b d x && pg9NoncolB c d x

def pg9CanAdd5 (a b c d e x : Fin 42) : Bool :=
  pg9CompatB a x && pg9CompatB b x && pg9CompatB c x && pg9CompatB d x && pg9CompatB e x &&
  pg9NoncolB a b x && pg9NoncolB a c x && pg9NoncolB a d x && pg9NoncolB a e x &&
  pg9NoncolB b c x && pg9NoncolB b d x && pg9NoncolB b e x &&
  pg9NoncolB c d x && pg9NoncolB c e x && pg9NoncolB d e x

def pg9Conic6 (idx : Fin 35) : Fin 42 × Fin 42 :=
  match idx.val with
  | 0 => (0, 11)
  | 1 => (0, 14)
  | 2 => (0, 22)
  | 3 => (0, 30)
  | 4 => (0, 40)
  | 5 => (1, 8)
  | 6 => (1, 17)
  | 7 => (1, 21)
  | 8 => (1, 24)
  | 9 => (1, 41)
  | 10 => (2, 10)
  | 11 => (2, 15)
  | 12 => (2, 25)
  | 13 => (2, 32)
  | 14 => (2, 36)
  | 15 => (3, 12)
  | 16 => (3, 19)
  | 17 => (3, 27)
  | 18 => (3, 35)
  | 19 => (3, 38)
  | 20 => (4, 6)
  | 21 => (4, 20)
  | 22 => (4, 29)
  | 23 => (4, 33)
  | 24 => (4, 37)
  | 25 => (5, 9)
  | 26 => (5, 16)
  | 27 => (5, 18)
  | 28 => (5, 26)
  | 29 => (5, 31)
  | 30 => (7, 13)
  | 31 => (7, 23)
  | 32 => (7, 28)
  | 33 => (7, 34)
  | 34 => (7, 39)
  | _ => (0, 0)

def pg9Reply6 (m5 : Fin 42) : Fin 42 × Fin 35 :=
  match m5.val with
  | 0 => (11, 0)
  | 1 => (8, 5)
  | 2 => (10, 10)
  | 3 => (12, 15)
  | 4 => (6, 20)
  | 5 => (9, 25)
  | 6 => (4, 20)
  | 7 => (13, 30)
  | 8 => (1, 5)
  | 9 => (5, 25)
  | 10 => (2, 10)
  | 11 => (0, 0)
  | 12 => (3, 15)
  | 13 => (7, 30)
  | 14 => (0, 1)
  | 15 => (2, 11)
  | 16 => (5, 26)
  | 17 => (1, 6)
  | 18 => (5, 27)
  | 19 => (3, 16)
  | 20 => (4, 21)
  | 21 => (1, 7)
  | 22 => (0, 2)
  | 23 => (7, 31)
  | 24 => (1, 8)
  | 25 => (2, 12)
  | 26 => (5, 28)
  | 27 => (3, 17)
  | 28 => (7, 32)
  | 29 => (4, 22)
  | 30 => (0, 3)
  | 31 => (5, 29)
  | 32 => (2, 13)
  | 33 => (4, 23)
  | 34 => (7, 33)
  | 35 => (3, 18)
  | 36 => (2, 14)
  | 37 => (4, 24)
  | 38 => (3, 19)
  | 39 => (7, 34)
  | 40 => (0, 4)
  | 41 => (1, 9)
  | _ => (0, 0)

def pg9Chosen8 (idx : Fin 98) : Fin 42 × Fin 42 × Fin 42 × Fin 42 :=
  match idx.val with
  | 0 => (0, 11, 14, 22)
  | 1 => (0, 11, 14, 30)
  | 2 => (0, 11, 14, 40)
  | 3 => (0, 11, 22, 30)
  | 4 => (0, 11, 22, 40)
  | 5 => (0, 11, 30, 40)
  | 6 => (0, 12, 22, 27)
  | 7 => (0, 14, 21, 28)
  | 8 => (0, 14, 29, 36)
  | 9 => (0, 17, 26, 40)
  | 10 => (0, 22, 29, 34)
  | 11 => (0, 23, 26, 30)
  | 12 => (0, 27, 30, 38)
  | 13 => (0, 28, 32, 40)
  | 14 => (1, 6, 21, 33)
  | 15 => (1, 8, 17, 21)
  | 16 => (1, 8, 17, 24)
  | 17 => (1, 8, 17, 41)
  | 18 => (1, 8, 21, 24)
  | 19 => (1, 8, 21, 41)
  | 20 => (1, 8, 22, 34)
  | 21 => (1, 8, 24, 41)
  | 22 => (1, 8, 35, 36)
  | 23 => (1, 11, 31, 41)
  | 24 => (1, 21, 28, 35)
  | 25 => (1, 23, 24, 31)
  | 26 => (1, 24, 33, 37)
  | 27 => (1, 25, 34, 41)
  | 28 => (2, 9, 18, 32)
  | 29 => (2, 10, 15, 25)
  | 30 => (2, 10, 15, 32)
  | 31 => (2, 10, 15, 36)
  | 32 => (2, 10, 17, 19)
  | 33 => (2, 10, 23, 30)
  | 34 => (2, 10, 25, 32)
  | 35 => (2, 10, 25, 36)
  | 36 => (2, 10, 32, 36)
  | 37 => (2, 11, 15, 20)
  | 38 => (2, 15, 23, 24)
  | 39 => (2, 16, 18, 25)
  | 40 => (2, 19, 28, 32)
  | 41 => (2, 20, 25, 34)
  | 42 => (3, 7, 13, 24)
  | 43 => (3, 7, 16, 19)
  | 44 => (3, 7, 25, 39)
  | 45 => (3, 7, 35, 37)
  | 46 => (3, 8, 13, 38)
  | 47 => (3, 8, 18, 35)
  | 48 => (3, 10, 12, 39)
  | 49 => (3, 10, 19, 33)
  | 50 => (3, 11, 12, 22)
  | 51 => (3, 11, 30, 38)
  | 52 => (3, 12, 19, 27)
  | 53 => (3, 12, 19, 35)
  | 54 => (3, 12, 19, 38)
  | 55 => (3, 12, 27, 35)
  | 56 => (3, 12, 27, 38)
  | 57 => (3, 12, 35, 38)
  | 58 => (4, 6, 15, 39)
  | 59 => (4, 6, 17, 21)
  | 60 => (4, 6, 20, 29)
  | 61 => (4, 6, 20, 33)
  | 62 => (4, 6, 20, 37)
  | 63 => (4, 6, 29, 33)
  | 64 => (4, 6, 29, 37)
  | 65 => (4, 6, 33, 37)
  | 66 => (4, 7, 13, 30)
  | 67 => (4, 7, 14, 37)
  | 68 => (4, 9, 13, 20)
  | 69 => (4, 13, 29, 38)
  | 70 => (4, 14, 18, 29)
  | 71 => (4, 15, 20, 27)
  | 72 => (4, 17, 24, 37)
  | 73 => (5, 6, 31, 39)
  | 74 => (5, 7, 16, 40)
  | 75 => (5, 7, 22, 39)
  | 76 => (5, 9, 13, 41)
  | 77 => (5, 9, 16, 18)
  | 78 => (5, 9, 16, 26)
  | 79 => (5, 9, 16, 31)
  | 80 => (5, 9, 18, 26)
  | 81 => (5, 9, 18, 31)
  | 82 => (5, 9, 26, 31)
  | 83 => (5, 9, 32, 36)
  | 84 => (5, 12, 26, 39)
  | 85 => (5, 16, 25, 36)
  | 86 => (5, 26, 33, 40)
  | 87 => (5, 27, 31, 41)
  | 88 => (7, 13, 23, 28)
  | 89 => (7, 13, 23, 34)
  | 90 => (7, 13, 23, 39)
  | 91 => (7, 13, 28, 34)
  | 92 => (7, 13, 28, 39)
  | 93 => (7, 13, 34, 39)
  | 94 => (7, 16, 23, 30)
  | 95 => (7, 17, 27, 34)
  | 96 => (7, 22, 34, 37)
  | 97 => (7, 23, 27, 36)
  | _ => (0, 0, 0, 0)

def pg9Reply8 (a b c : ℕ) : Fin 42 × Fin 98 :=
  match a with
  | 0 => match b, c with
    | 11, 14 => (22, 0)
    | 11, 22 => (14, 0)
    | 11, 30 => (14, 1)
    | 11, 40 => (14, 2)
    | 12, 22 => (27, 6)
    | 14, 21 => (28, 7)
    | 14, 22 => (11, 0)
    | 14, 28 => (21, 7)
    | 14, 29 => (36, 8)
    | 14, 30 => (11, 1)
    | 14, 36 => (29, 8)
    | 14, 40 => (11, 2)
    | 17, 40 => (26, 9)
    | 22, 27 => (12, 6)
    | 22, 29 => (34, 10)
    | 22, 30 => (11, 3)
    | 22, 34 => (29, 10)
    | 22, 40 => (11, 4)
    | 23, 30 => (26, 11)
    | 26, 30 => (23, 11)
    | 26, 40 => (17, 9)
    | 27, 30 => (38, 12)
    | 28, 40 => (32, 13)
    | 30, 38 => (27, 12)
    | 30, 40 => (11, 5)
    | 32, 40 => (28, 13)
    | _, _ => (0, 0)
  | 1 => match b, c with
    | 6, 21 => (33, 14)
    | 8, 17 => (21, 15)
    | 8, 21 => (17, 15)
    | 8, 22 => (34, 20)
    | 8, 24 => (17, 16)
    | 8, 34 => (22, 20)
    | 8, 35 => (36, 22)
    | 8, 36 => (35, 22)
    | 8, 41 => (17, 17)
    | 11, 41 => (31, 23)
    | 17, 21 => (8, 15)
    | 17, 24 => (8, 16)
    | 17, 41 => (8, 17)
    | 21, 24 => (8, 18)
    | 21, 28 => (35, 24)
    | 21, 33 => (6, 14)
    | 21, 35 => (28, 24)
    | 21, 41 => (8, 19)
    | 23, 24 => (31, 25)
    | 24, 31 => (23, 25)
    | 24, 33 => (37, 26)
    | 24, 37 => (33, 26)
    | 24, 41 => (8, 21)
    | 25, 41 => (34, 27)
    | 31, 41 => (11, 23)
    | 34, 41 => (25, 27)
    | _, _ => (0, 0)
  | 2 => match b, c with
    | 9, 32 => (18, 28)
    | 10, 15 => (25, 29)
    | 10, 17 => (19, 32)
    | 10, 19 => (17, 32)
    | 10, 23 => (30, 33)
    | 10, 25 => (15, 29)
    | 10, 30 => (23, 33)
    | 10, 32 => (15, 30)
    | 10, 36 => (15, 31)
    | 11, 15 => (20, 37)
    | 15, 20 => (11, 37)
    | 15, 23 => (24, 38)
    | 15, 24 => (23, 38)
    | 15, 25 => (10, 29)
    | 15, 32 => (10, 30)
    | 15, 36 => (10, 31)
    | 16, 25 => (18, 39)
    | 18, 25 => (16, 39)
    | 18, 32 => (9, 28)
    | 19, 32 => (28, 40)
    | 20, 25 => (34, 41)
    | 25, 32 => (10, 34)
    | 25, 34 => (20, 41)
    | 25, 36 => (10, 35)
    | 28, 32 => (19, 40)
    | 32, 36 => (10, 36)
    | _, _ => (0, 0)
  | 3 => match b, c with
    | 7, 13 => (24, 42)
    | 7, 19 => (16, 43)
    | 7, 35 => (37, 45)
    | 7, 39 => (25, 44)
    | 8, 35 => (18, 47)
    | 8, 38 => (13, 46)
    | 10, 12 => (39, 48)
    | 10, 19 => (33, 49)
    | 11, 12 => (22, 50)
    | 11, 38 => (30, 51)
    | 12, 19 => (27, 52)
    | 12, 22 => (11, 50)
    | 12, 27 => (19, 52)
    | 12, 35 => (19, 53)
    | 12, 38 => (19, 54)
    | 12, 39 => (10, 48)
    | 13, 38 => (8, 46)
    | 16, 19 => (7, 43)
    | 18, 35 => (8, 47)
    | 19, 27 => (12, 52)
    | 19, 33 => (10, 49)
    | 19, 35 => (12, 53)
    | 19, 38 => (12, 54)
    | 27, 35 => (12, 55)
    | 27, 38 => (12, 56)
    | 30, 38 => (11, 51)
    | 35, 37 => (7, 45)
    | 35, 38 => (12, 57)
    | _, _ => (0, 0)
  | 4 => match b, c with
    | 6, 15 => (39, 58)
    | 6, 17 => (21, 59)
    | 6, 20 => (29, 60)
    | 6, 21 => (17, 59)
    | 6, 29 => (20, 60)
    | 6, 33 => (20, 61)
    | 6, 37 => (20, 62)
    | 6, 39 => (15, 58)
    | 7, 13 => (30, 66)
    | 7, 37 => (14, 67)
    | 9, 20 => (13, 68)
    | 13, 20 => (9, 68)
    | 13, 29 => (38, 69)
    | 14, 29 => (18, 70)
    | 14, 37 => (7, 67)
    | 15, 20 => (27, 71)
    | 17, 37 => (24, 72)
    | 18, 29 => (14, 70)
    | 20, 27 => (15, 71)
    | 20, 29 => (6, 60)
    | 20, 33 => (6, 61)
    | 20, 37 => (6, 62)
    | 24, 37 => (17, 72)
    | 29, 33 => (6, 63)
    | 29, 37 => (6, 64)
    | 29, 38 => (13, 69)
    | 33, 37 => (6, 65)
    | _, _ => (0, 0)
  | 5 => match b, c with
    | 6, 31 => (39, 73)
    | 7, 16 => (40, 74)
    | 7, 39 => (22, 75)
    | 9, 13 => (41, 76)
    | 9, 16 => (18, 77)
    | 9, 18 => (16, 77)
    | 9, 26 => (16, 78)
    | 9, 31 => (16, 79)
    | 9, 32 => (36, 83)
    | 9, 36 => (32, 83)
    | 9, 41 => (13, 76)
    | 12, 26 => (39, 84)
    | 16, 18 => (9, 77)
    | 16, 25 => (36, 85)
    | 16, 26 => (9, 78)
    | 16, 31 => (9, 79)
    | 16, 36 => (25, 85)
    | 16, 40 => (7, 74)
    | 18, 26 => (9, 80)
    | 18, 31 => (9, 81)
    | 26, 31 => (9, 82)
    | 26, 33 => (40, 86)
    | 26, 39 => (12, 84)
    | 26, 40 => (33, 86)
    | 27, 31 => (41, 87)
    | 31, 39 => (6, 73)
    | 31, 41 => (27, 87)
    | _, _ => (0, 0)
  | 7 => match b, c with
    | 13, 23 => (28, 88)
    | 13, 24 => (3, 42)
    | 13, 28 => (23, 88)
    | 13, 30 => (4, 66)
    | 13, 34 => (23, 89)
    | 13, 39 => (23, 90)
    | 16, 23 => (30, 94)
    | 17, 34 => (27, 95)
    | 22, 34 => (37, 96)
    | 22, 39 => (5, 75)
    | 23, 27 => (36, 97)
    | 23, 28 => (13, 88)
    | 23, 30 => (16, 94)
    | 23, 34 => (13, 89)
    | 23, 36 => (27, 97)
    | 23, 39 => (13, 90)
    | 25, 39 => (3, 44)
    | 27, 34 => (17, 95)
    | 28, 34 => (13, 91)
    | 28, 39 => (13, 92)
    | 34, 37 => (22, 96)
    | 34, 39 => (13, 93)
    | _, _ => (0, 0)
  | _ => (0, 0)

def pg9Reply10 (a b c d e : ℕ) : Fin 42 :=
  match a, b, c, d, e with
  | 0, 11, 14, 22, 30 => 40
  | 0, 11, 14, 22, 40 => 30
  | 0, 11, 14, 30, 40 => 22
  | 0, 11, 22, 30, 40 => 14
  | 1, 8, 17, 21, 24 => 41
  | 1, 8, 17, 21, 41 => 24
  | 1, 8, 17, 24, 41 => 21
  | 1, 8, 21, 24, 41 => 17
  | 2, 10, 15, 25, 32 => 36
  | 2, 10, 15, 25, 36 => 32
  | 2, 10, 15, 32, 36 => 25
  | 2, 10, 25, 32, 36 => 15
  | 3, 12, 19, 27, 35 => 38
  | 3, 12, 19, 27, 38 => 35
  | 3, 12, 19, 35, 38 => 27
  | 3, 12, 27, 35, 38 => 19
  | 4, 6, 20, 29, 33 => 37
  | 4, 6, 20, 29, 37 => 33
  | 4, 6, 20, 33, 37 => 29
  | 4, 6, 29, 33, 37 => 20
  | 5, 9, 16, 18, 26 => 31
  | 5, 9, 16, 18, 31 => 26
  | 5, 9, 16, 26, 31 => 18
  | 5, 9, 18, 26, 31 => 16
  | 7, 13, 23, 28, 34 => 39
  | 7, 13, 23, 28, 39 => 34
  | 7, 13, 23, 34, 39 => 28
  | 7, 13, 28, 34, 39 => 23
  | _, _, _, _, _ => 0

lemma pg9_remNat_surj : ∀ a b : Fin 9,
    a ≠ ⟨0, by omega⟩ → b ≠ ⟨0, by omega⟩ → a ≠ ⟨1, by omega⟩ → b ≠ ⟨1, by omega⟩ → a ≠ b →
    ∃ i : Fin 42, pg9RemNat i = (a, b) := by decide

lemma pg9_remNat_valid : ∀ i : Fin 42,
    (pg9RemNat i).1 ≠ ⟨0, by omega⟩ ∧ (pg9RemNat i).2 ≠ ⟨0, by omega⟩ ∧
    (pg9RemNat i).1 ≠ ⟨1, by omega⟩ ∧ (pg9RemNat i).2 ≠ ⟨1, by omega⟩ ∧
    (pg9RemNat i).1 ≠ (pg9RemNat i).2 := by decide

lemma pg9_remPt_inj {i j : Fin 42} (h : pg9RemPt i = pg9RemPt j) : i = j := by
  have hd := congrArg (pgDecode f9Equiv) h
  simp only [pg9RemPt, pgDecode_pgNorm_one_a_b] at hd
  have h1 : (pg9RemNat i).1 = (pg9RemNat j).1 := f9Equiv.symm.injective (congrFun hd 1)
  have h2 : (pg9RemNat i).2 = (pg9RemNat j).2 := f9Equiv.symm.injective (congrFun hd 2)
  have hpair : pg9RemNat i = pg9RemNat j := Prod.ext h1 h2
  have hinj : ∀ u v : Fin 42, pg9RemNat u = pg9RemNat v → u = v := by decide
  exact hinj i j hpair

lemma pg9_remPt_legal_stdFrame (i : Fin 42) : LegalMove pg29 (stdFrame f9Equiv) (pg9RemPt i) := by
  rcases pg9_remNat_valid i with ⟨ha0, hb0, ha1, hb1, hab⟩
  refine pg_one_a_b_legal_stdFrame f9Equiv ?_ ?_ ?_ ?_ ?_
  · intro h; apply ha0; simpa [f9Equiv_zero] using congrArg f9Equiv h
  · intro h; apply hb0; simpa [f9Equiv_zero] using congrArg f9Equiv h
  · intro h; apply ha1; simpa [f9Equiv_one] using congrArg f9Equiv h
  · intro h; apply hb1; simpa [f9Equiv_one] using congrArg f9Equiv h
  · intro h; exact hab (f9Equiv.symm.injective h)

lemma pg9CompatB_iff (i j : Fin 42) :
    pg9CompatB i j = true ↔
      (∀ f : Fin 4, pg29.col (stdFramePts f9Equiv f) (pg9RemPt i) (pg9RemPt j) = false) := by
  rw [pg9RemPt, pg9RemPt, pg29, pg_frame_compat_iff f9Equiv]
  unfold pg9CompatB
  set a1 := (pg9RemNat i).1; set b1 := (pg9RemNat i).2
  set a2 := (pg9RemNat j).1; set b2 := (pg9RemNat j).2
  have h1 : f9Equiv.symm ⟨1, by omega⟩ = (1 : F9) := rfl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, f9SubNat_eq, f9MulNat_eq,
    Equiv.symm_apply_apply, h1]
  have heq_iff : ∀ u v : F9, f9Equiv u ≠ f9Equiv v ↔ u ≠ v := fun u v =>
    ⟨fun h heq => h (congrArg f9Equiv heq), fun h heq => h (f9Equiv.injective heq)⟩
  have hz_iff : ∀ u : F9, f9Equiv u ≠ ⟨0, by omega⟩ ↔ u ≠ 0 := fun u => by
    rw [← f9Equiv_zero]; exact heq_iff u 0
  have hsymm_iff : ∀ x y : Fin 9, x ≠ y ↔ f9Equiv.symm x ≠ f9Equiv.symm y := fun x y =>
    ⟨fun h heq => h (f9Equiv.symm.injective heq), fun h heq => h (congrArg f9Equiv.symm heq)⟩
  simp only [hz_iff, ← hsymm_iff, and_assoc, a1, b1, a2, b2, ne_eq]

lemma pg9NoncolB_iff (i j k : Fin 42) :
    pg9NoncolB i j k = true ↔ pg29.col (pg9RemPt i) (pg9RemPt j) (pg9RemPt k) = false := by
  simp only [pg29, pgSpace, decide_eq_false_iff_not, pg9RemPt, pgDecode_pgNorm_one_a_b,
    (det3_one_a_b_frame _ _ _ _ _ _).2.2.2.2]
  unfold pg9NoncolB
  simp only [bne_iff_ne, ne_eq, f9SubNat_eq, f9MulNat_eq, Equiv.symm_apply_apply]
  rw [← f9Equiv_zero]
  exact ⟨fun h heq => h (congrArg f9Equiv heq), fun h heq => h (f9Equiv.injective heq)⟩

lemma pg9_compat_ne (i j : Fin 42) (h : pg9CompatB i j = true) : i ≠ j := by
  have hne : ∀ u v : Fin 42, pg9CompatB u v = true → u ≠ v := by decide
  exact hne i j h

lemma pg9_step6_cert : ∀ m5 : Fin 42,
    let r := pg9Reply6 m5
    pg9CompatB m5 r.1 = true ∧ pg9Conic6 r.2 = sort2 m5 r.1 := by decide

lemma pg9_step8_cert : ∀ idx6 : Fin 35,
    let pq := pg9Conic6 idx6
    ∀ m7 : Fin 42, pg9CanAdd2 pq.1 pq.2 m7 = true →
    let t3 := ins3 pq.1 pq.2 m7
    let r := pg9Reply8 t3.1.val t3.2.1.val t3.2.2.val
    pg9CanAdd3 t3.1 t3.2.1 t3.2.2 r.1 = true ∧
    pg9Chosen8 r.2 = ins4 t3.1 t3.2.1 t3.2.2 r.1 := by decide

lemma pg9_step10_cert : ∀ idx8 : Fin 98,
    let t4 := pg9Chosen8 idx8
    ∀ m9 : Fin 42, pg9CanAdd4 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2 m9 = true →
    let t5 := ins5 t4.1 t4.2.1 t4.2.2.1 t4.2.2.2 m9
    let m10 := pg9Reply10 t5.1.val t5.2.1.val t5.2.2.1.val t5.2.2.2.1.val t5.2.2.2.2.val
    pg9CanAdd5 t5.1 t5.2.1 t5.2.2.1 t5.2.2.2.1 t5.2.2.2.2 m10 = true := by decide

lemma pg9_conic6_valid : ∀ idx6 : Fin 35,
    let pq := pg9Conic6 idx6
    pg9CompatB pq.1 pq.2 = true := by decide

lemma pg9_chosen8_valid : ∀ idx8 : Fin 98,
    let t := pg9Chosen8 idx8
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
    pg9CompatB a b = true ∧ pg9CompatB a c = true ∧ pg9CompatB a d = true ∧
    pg9CompatB b c = true ∧ pg9CompatB b d = true ∧ pg9CompatB c d = true ∧
    pg9NoncolB a b c = true ∧ pg9NoncolB a b d = true ∧
    pg9NoncolB a c d = true ∧ pg9NoncolB b c d = true := by decide

/-- Helper: `stdFrame f9Equiv` augmented by a list of `Fin 42` indices. -/
def frame9Plus (L : List (Fin 42)) : PtSet 91 :=
  L.foldl (fun A i => insertPt A (pg9RemPt i)) (stdFrame f9Equiv)

lemma frame9Plus_mem_iff (L : List (Fin 42)) (p : Fin 91) :
    frame9Plus L p = true ↔ stdFrame f9Equiv p = true ∨ ∃ i ∈ L, pg9RemPt i = p := by
  unfold frame9Plus
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L' x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, insertPt_mem_iff, ih,
      List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | hF | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨x, Or.inr rfl, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨i, Or.inl hi, rfl⟩
    · rintro (hF | ⟨i, hi | rfl, rfl⟩)
      · exact Or.inr (Or.inl hF)
      · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
      · exact Or.inl rfl

lemma frame9Plus_insert (L : List (Fin 42)) (x : Fin 42) :
    insertPt (frame9Plus L) (pg9RemPt x) = frame9Plus (L ++ [x]) := by
  unfold frame9Plus; simp

lemma frame9Plus_eq_of_mem_iff {L₁ L₂ : List (Fin 42)} (h : ∀ i : Fin 42, i ∈ L₁ ↔ i ∈ L₂) :
    frame9Plus L₁ = frame9Plus L₂ := by
  funext p
  cases h1 : frame9Plus L₁ p <;> cases h2 : frame9Plus L₂ p
  · rfl
  · exfalso
    have h2' := (frame9Plus_mem_iff L₂ p).mp h2
    have h1' : frame9Plus L₁ p = true := (frame9Plus_mem_iff L₁ p).mpr (by
      rcases h2' with hF | ⟨i, hi, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨i, (h i).mpr hi, rfl⟩)
    rw [h1] at h1'; cases h1'
  · exfalso
    have h1' := (frame9Plus_mem_iff L₁ p).mp h1
    have h2' : frame9Plus L₂ p = true := (frame9Plus_mem_iff L₂ p).mpr (by
      rcases h1' with hF | ⟨i, hi, rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨i, (h i).mp hi, rfl⟩)
    rw [h2] at h2'; cases h2'
  · rfl

/-- Generic legality bridge: `pg9RemPt x` is legal after `frame9Plus L` iff `x` is compatible
with every `i ∈ L` and non-collinear with every distinct pair `i, j ∈ L`. -/
lemma frame9Plus_legal_of_compat (L : List (Fin 42)) (x : Fin 42)
    (hc : ∀ i ∈ L, pg9CompatB i x = true)
    (hnc : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pg9NoncolB i j x = true) :
    LegalMove pg29 (frame9Plus L) (pg9RemPt x) := by
  have hxF := pg9_remPt_legal_stdFrame x
  have hx_not : frame9Plus L (pg9RemPt x) = false := by
    cases h : frame9Plus L (pg9RemPt x)
    · rfl
    · exfalso
      rcases (frame9Plus_mem_iff L _).mp h with hF | ⟨i, hi, heq⟩
      · rw [hxF.1] at hF; cases hF
      · exact pg9_compat_ne i x (hc i hi) (pg9_remPt_inj heq)
  refine ⟨hx_not, fun u v hu hv huv => ?_⟩
  rcases (frame9Plus_mem_iff L u).mp hu with huF | ⟨i, hi, rfl⟩ <;>
    rcases (frame9Plus_mem_iff L v).mp hv with hvF | ⟨j, hj, rfl⟩
  · exact hxF.2 u v huF hvF huv
  · rcases (stdFrame_mem_iff f9Equiv u).mp huF with ⟨f, rfl⟩
    exact (pg9CompatB_iff j x).mp (hc j hj) f
  · rcases (stdFrame_mem_iff f9Equiv v).mp hvF with ⟨f, rfl⟩
    rw [pg29.col_symm12_eq]; exact (pg9CompatB_iff i x).mp (hc i hi) f
  · exact (pg9NoncolB_iff i j x).mp (hnc i hi j hj (fun h => huv (congrArg pg9RemPt h)))

/-- Converse legality bridge: any legal move `p` from `frame9Plus L` is `pg9RemPt x` for some
`x : Fin 42` satisfying `pg9CompatB i x = true` and `pg9NoncolB i j x = true` for `i ≠ j ∈ L`. -/
lemma frame9Plus_legal_to_idx (L : List (Fin 42)) {p : Fin 91}
    (hl : LegalMove pg29 (frame9Plus L) p) :
    ∃ x : Fin 42, p = pg9RemPt x ∧
      (∀ i ∈ L, pg9CompatB i x = true) ∧
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → pg9NoncolB i j x = true) := by
  have hlF : LegalMove pg29 (stdFrame f9Equiv) p := by
    refine ⟨?_, fun u v hu hv huv => hl.2 u v
      ((frame9Plus_mem_iff L u).mpr (Or.inl hu))
      ((frame9Plus_mem_iff L v).mpr (Or.inl hv)) huv⟩
    cases h : stdFrame f9Equiv p
    · rfl
    · have := (frame9Plus_mem_iff L p).mpr (Or.inl h); rw [hl.1] at this; cases this
  rcases pg_legal_stdFrame_eq_one_a_b f9Equiv hlF with ⟨a, b, ha0, hb0, ha1, hb1, hab, _, hp_norm⟩
  have hne : f9Equiv a ≠ ⟨0, by omega⟩ ∧ f9Equiv b ≠ ⟨0, by omega⟩ ∧
      f9Equiv a ≠ ⟨1, by omega⟩ ∧ f9Equiv b ≠ ⟨1, by omega⟩ ∧ f9Equiv a ≠ f9Equiv b := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← f9Equiv_zero]; exact fun h => ha0 (f9Equiv.injective h)
    · rw [← f9Equiv_zero]; exact fun h => hb0 (f9Equiv.injective h)
    · rw [← f9Equiv_one]; exact fun h => ha1 (f9Equiv.injective h)
    · rw [← f9Equiv_one]; exact fun h => hb1 (f9Equiv.injective h)
    · exact fun h => hab (f9Equiv.injective h)
  rcases pg9_remNat_surj (f9Equiv a) (f9Equiv b) hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2 with ⟨x, hx⟩
  have hp_x : p = pg9RemPt x := by
    rw [hp_norm, pg9RemPt, hx]; simp
  refine ⟨x, hp_x, ?_, ?_⟩
  · intro i hi
    rw [pg9CompatB_iff i x]
    intro f
    have hf_mem : frame9Plus L (stdFramePts f9Equiv f) = true :=
      (frame9Plus_mem_iff L _).mpr (Or.inl ((stdFrame_mem_iff f9Equiv _).mpr ⟨f, rfl⟩))
    have hi_mem : frame9Plus L (pg9RemPt i) = true :=
      (frame9Plus_mem_iff L _).mpr (Or.inr ⟨i, hi, rfl⟩)
    have hfi : stdFramePts f9Equiv f ≠ pg9RemPt i := fun heq => by
      have hleg := pg9_remPt_legal_stdFrame i
      have hfm := (stdFrame_mem_iff f9Equiv _).mpr ⟨f, rfl⟩
      rw [heq, hleg.1] at hfm; cases hfm
    rw [← hp_x]
    exact hl.2 _ _ hf_mem hi_mem hfi
  · intro i hi j hj hij
    rw [pg9NoncolB_iff i j x, ← hp_x]
    exact hl.2 _ _ ((frame9Plus_mem_iff L _).mpr (Or.inr ⟨i, hi, rfl⟩))
      ((frame9Plus_mem_iff L _).mpr (Or.inr ⟨j, hj, rfl⟩)) (fun h => hij (pg9_remPt_inj h))

lemma frame9Plus_isArc_and_card (L : List (Fin 42))
    (hc : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → pg9CompatB i j = true)
    (hnc : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, i ≠ j → i ≠ k → j ≠ k → pg9NoncolB i j k = true)
    (hnodup : L.Nodup) :
    IsArc pg29 (frame9Plus L) ∧ cardSet (frame9Plus L) = 4 + L.length := by
  induction L using List.reverseRecOn with
  | nil =>
    exact ⟨stdFrame_isArc f9Equiv, by simpa [frame9Plus] using stdFrame_card f9Equiv⟩
  | append_singleton L' x ih =>
    have hnd' : L'.Nodup ∧ x ∉ L' := by
      rw [List.nodup_append] at hnodup
      exact ⟨hnodup.1, fun hx => hnodup.2.2 x hx x (List.mem_singleton_self x) rfl⟩
    have hih := ih
      (fun i hi j hj hij => hc i (List.mem_append_left _ hi) j (List.mem_append_left _ hj) hij)
      (fun i hi j hj k hk hij hik hjk => hnc i (List.mem_append_left _ hi)
        j (List.mem_append_left _ hj) k (List.mem_append_left _ hk) hij hik hjk)
      hnd'.1
    have hleg : LegalMove pg29 (frame9Plus L') (pg9RemPt x) :=
      frame9Plus_legal_of_compat L' x
        (fun i hi => hc i (List.mem_append_left _ hi) x (List.mem_append_right _ (by simp))
          (fun h => hnd'.2 (h ▸ hi)))
        (fun i hi j hj hij => hnc i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)
          x (List.mem_append_right _ (by simp)) hij
          (fun h => hnd'.2 (h ▸ hi)) (fun h => hnd'.2 (h ▸ hj)))
    rw [← frame9Plus_insert]
    exact ⟨isArc_insert pg29 hih.1 hleg, by
      rw [cardSet_insert_of_false _ _ hleg.1, hih.2, List.length_append, List.length_singleton]; omega⟩

lemma pg9_compat_symm (i j : Fin 42) (h : pg9CompatB i j = true) : pg9CompatB j i = true := by
  have hs : ∀ u v : Fin 42, pg9CompatB u v = true → pg9CompatB v u = true := by decide
  exact hs i j h

lemma pg9_noncol_perm {i j k : Fin 42} (h : pg9NoncolB i j k = true) :
    pg9NoncolB i k j = true ∧ pg9NoncolB j i k = true ∧ pg9NoncolB j k i = true ∧
    pg9NoncolB k i j = true ∧ pg9NoncolB k j i = true := by
  simp only [pg9NoncolB_iff] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pg29.col_symm23_eq]; exact h
  · rw [pg29.col_symm12_eq]; exact h
  · rw [pg29.col_symm23_eq, pg29.col_symm12_eq]; exact h
  · rw [pg29.col_symm12_eq, pg29.col_symm23_eq]; exact h
  · rw [pg29.col_symm12_eq, pg29.col_symm23_eq, pg29.col_symm12_eq]; exact h

lemma sort2_mem_iff (a b u : Fin 42) :
    u ∈ [(sort2 a b).1, (sort2 a b).2] ↔ u ∈ [a, b] := by
  unfold sort2; split_ifs
  · rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto

lemma ins3_mem_iff (a b x u : Fin 42) :
    u ∈ [(ins3 a b x).1, (ins3 a b x).2.1, (ins3 a b x).2.2] ↔ u ∈ [a, b, x] := by
  unfold ins3; split_ifs
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · rfl

lemma ins4_mem_iff (a b c x u : Fin 42) :
    u ∈ [(ins4 a b c x).1, (ins4 a b c x).2.1, (ins4 a b c x).2.2.1, (ins4 a b c x).2.2.2] ↔
      u ∈ [a, b, c, x] := by
  unfold ins4; split_ifs
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · rfl

lemma ins5_mem_iff (a b c d x u : Fin 42) :
    u ∈ [(ins5 a b c d x).1, (ins5 a b c d x).2.1, (ins5 a b c d x).2.2.1,
      (ins5 a b c d x).2.2.2.1, (ins5 a b c d x).2.2.2.2] ↔ u ∈ [a, b, c, d, x] := by
  unfold ins5; split_ifs
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · rfl

lemma pg9_quad_noncol_all {a b c d : Fin 42}
    (habc : pg9NoncolB a b c = true) (habd : pg9NoncolB a b d = true)
    (hacd : pg9NoncolB a c d = true) (hbcd : pg9NoncolB b c d = true) :
    ∀ u ∈ [a, b, c, d], ∀ v ∈ [a, b, c, d], ∀ w ∈ [a, b, c, d],
      u ≠ v → u ≠ w → v ≠ w → pg9NoncolB u v w = true := by
  intro u hu v hv w hw huv huw hvw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huw
  · exact absurd rfl hvw
  · exact habc
  · exact habd
  · exact absurd rfl huw
  · exact (pg9_noncol_perm habc).1
  · exact absurd rfl hvw
  · exact hacd
  · exact absurd rfl huw
  · exact (pg9_noncol_perm habd).1
  · exact (pg9_noncol_perm hacd).1
  · exact absurd rfl hvw
  · exact absurd rfl hvw
  · exact absurd rfl huw
  · exact (pg9_noncol_perm habc).2.1
  · exact (pg9_noncol_perm habd).2.1
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact (pg9_noncol_perm habc).2.2.1
  · exact absurd rfl huw
  · exact absurd rfl hvw
  · exact hbcd
  · exact (pg9_noncol_perm habd).2.2.1
  · exact absurd rfl huw
  · exact (pg9_noncol_perm hbcd).1
  · exact absurd rfl hvw
  · exact absurd rfl hvw
  · exact (pg9_noncol_perm habc).2.2.2.1
  · exact absurd rfl huw
  · exact (pg9_noncol_perm hacd).2.1
  · exact (pg9_noncol_perm habc).2.2.2.2
  · exact absurd rfl hvw
  · exact absurd rfl huw
  · exact (pg9_noncol_perm hbcd).2.1
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact (pg9_noncol_perm hacd).2.2.1
  · exact (pg9_noncol_perm hbcd).2.2.1
  · exact absurd rfl huw
  · exact absurd rfl hvw
  · exact absurd rfl hvw
  · exact (pg9_noncol_perm habd).2.2.2.1
  · exact (pg9_noncol_perm hacd).2.2.2.1
  · exact absurd rfl huw
  · exact (pg9_noncol_perm habd).2.2.2.2
  · exact absurd rfl hvw
  · exact (pg9_noncol_perm hbcd).2.2.2.1
  · exact absurd rfl huw
  · exact (pg9_noncol_perm hacd).2.2.2.2
  · exact (pg9_noncol_perm hbcd).2.2.2.2
  · exact absurd rfl hvw
  · exact absurd rfl huw
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv
  · exact absurd rfl huv

lemma list_append_mem_iff_of_three {α : Type*} {x₁ x₂ x₃ y₁ y₂ y₃ z u : α}
    (h : u ∈ [x₁, x₂, x₃] ↔ u ∈ [y₁, y₂, y₃]) :
    u ∈ ([y₁, y₂] ++ [y₃]) ++ [z] ↔ u ∈ [x₁, x₂, x₃, z] := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

/-- Step 10 endgame: every chosen 8-arc in `pg9Chosen8` is a `𝒫`-position (`¬ WinsNext`). -/
lemma pg29_not_winsNext_chosen8 (idx8 : Fin 98) :
    let t := pg9Chosen8 idx8
    ¬ WinsNext pg29 (frame9Plus [t.1, t.2.1, t.2.2.1, t.2.2.2]) := by
  intro t hw
  set a := t.1; set b := t.2.1; set c := t.2.2.1; set d := t.2.2.2
  rw [winsNext_iff] at hw
  rcases hw with ⟨p9, hp9, hnw9⟩
  rcases frame9Plus_legal_to_idx [a, b, c, d] hp9 with ⟨m9, rfl, hc9, hnc9⟩
  have hcan4 : pg9CanAdd4 a b c d m9 = true := by
    have hval := pg9_chosen8_valid idx8
    have hab : a ≠ b := pg9_compat_ne a b hval.1
    have hac : a ≠ c := pg9_compat_ne a c hval.2.1
    have had : a ≠ d := pg9_compat_ne a d hval.2.2.1
    have hbc : b ≠ c := pg9_compat_ne b c hval.2.2.2.1
    have hbd : b ≠ d := pg9_compat_ne b d hval.2.2.2.2.1
    have hcd : c ≠ d := pg9_compat_ne c d hval.2.2.2.2.2.1
    simp only [pg9CanAdd4, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc9 a (by simp), hc9 b (by simp)⟩, hc9 c (by simp)⟩, hc9 d (by simp)⟩,
      hnc9 a (by simp) b (by simp) hab⟩, hnc9 a (by simp) c (by simp) hac⟩,
      hnc9 a (by simp) d (by simp) had⟩, hnc9 b (by simp) c (by simp) hbc⟩,
      hnc9 b (by simp) d (by simp) hbd⟩, hnc9 c (by simp) d (by simp) hcd⟩
  have hcert := pg9_step10_cert idx8 m9 hcan4
  set t5 := ins5 a b c d m9
  set m10 := pg9Reply10 t5.1.val t5.2.1.val t5.2.2.1.val t5.2.2.2.1.val t5.2.2.2.2.val
  have ht5_mem : ∀ u : Fin 42, u ∈ [t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2] ↔
      u ∈ [a, b, c, d, m9] := fun u => ins5_mem_iff a b c d m9 u
  have hcan5 : ∀ u ∈ [t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2], pg9CompatB u m10 = true := by
    simp only [pg9CanAdd5, Bool.and_eq_true] at hcert
    intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact hcert.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.1.1.1.1.2
  have hnc5 : ∀ u ∈ [t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2],
      ∀ v ∈ [t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2], u ≠ v → pg9NoncolB u v m10 = true := by
    simp only [pg9CanAdd5, Bool.and_eq_true] at hcert
    intro u hu v hv huv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hcert.1.1.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.1.2
    · exact hcert.1.1.1.1.1.1.2
    · exact (pg9_noncol_perm hcert.1.1.1.1.1.1.1.1.1.2).2.1
    · exact absurd rfl huv
    · exact hcert.1.1.1.1.1.2
    · exact hcert.1.1.1.1.2
    · exact hcert.1.1.1.2
    · exact (pg9_noncol_perm hcert.1.1.1.1.1.1.1.1.2).2.1
    · exact (pg9_noncol_perm hcert.1.1.1.1.1.2).2.1
    · exact absurd rfl huv
    · exact hcert.1.1.2
    · exact hcert.1.2
    · exact (pg9_noncol_perm hcert.1.1.1.1.1.1.1.2).2.1
    · exact (pg9_noncol_perm hcert.1.1.1.1.2).2.1
    · exact (pg9_noncol_perm hcert.1.1.2).2.1
    · exact absurd rfl huv
    · exact hcert.2
    · exact (pg9_noncol_perm hcert.1.1.1.1.1.1.2).2.1
    · exact (pg9_noncol_perm hcert.1.1.1.2).2.1
    · exact (pg9_noncol_perm hcert.1.2).2.1
    · exact (pg9_noncol_perm hcert.2).2.1
    · exact absurd rfl huv
  have h10_leg : LegalMove pg29 (insertPt (frame9Plus [a, b, c, d]) (pg9RemPt m9)) (pg9RemPt m10) := by
    rw [frame9Plus_insert]
    exact frame9Plus_legal_of_compat [a, b, c, d, m9] m10
      (fun u hu => hcan5 u ((ht5_mem u).mpr hu))
      (fun u hu v hv huv => hnc5 u ((ht5_mem u).mpr hu) v ((ht5_mem v).mpr hv) huv)
  -- `A8` is an 8-arc, so `A8 + m9 + m10` is a 10-arc, which has NO legal moves by `odd_projective_arc_card_le`!
  have hA8_spec : IsArc pg29 (frame9Plus [a, b, c, d]) ∧ cardSet (frame9Plus [a, b, c, d]) = 8 := by
    have hval := pg9_chosen8_valid idx8
    have hnd : [a, b, c, d].Nodup := by
      simp [pg9_compat_ne a b hval.1, pg9_compat_ne a c hval.2.1, pg9_compat_ne a d hval.2.2.1,
        pg9_compat_ne b c hval.2.2.2.1, pg9_compat_ne b d hval.2.2.2.2.1, pg9_compat_ne c d hval.2.2.2.2.2.1]
    have hpair : ∀ u ∈ [a, b, c, d], ∀ v ∈ [a, b, c, d], u ≠ v → pg9CompatB u v = true := by
      intro u hu v hv huv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hval.1
      · exact hval.2.1
      · exact hval.2.2.1
      · exact pg9_compat_symm _ _ hval.1
      · exact absurd rfl huv
      · exact hval.2.2.2.1
      · exact hval.2.2.2.2.1
      · exact pg9_compat_symm _ _ hval.2.1
      · exact pg9_compat_symm _ _ hval.2.2.2.1
      · exact absurd rfl huv
      · exact hval.2.2.2.2.2.1
      · exact pg9_compat_symm _ _ hval.2.2.1
      · exact pg9_compat_symm _ _ hval.2.2.2.2.1
      · exact pg9_compat_symm _ _ hval.2.2.2.2.2.1
      · exact absurd rfl huv
    have htri := pg9_quad_noncol_all hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.1
      hval.2.2.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2.2.2
    exact frame9Plus_isArc_and_card [a, b, c, d] hpair htri hnd
  have hA10_arc : IsArc pg29 (insertPt (insertPt (frame9Plus [a, b, c, d]) (pg9RemPt m9)) (pg9RemPt m10)) :=
    isArc_insert pg29 (isArc_insert pg29 hA8_spec.1 hp9) h10_leg
  have hA10_card : cardSet (insertPt (insertPt (frame9Plus [a, b, c, d]) (pg9RemPt m9)) (pg9RemPt m10)) = 10 := by
    rw [cardSet_insert_of_false _ _ h10_leg.1, cardSet_insert_of_false _ _ hp9.1, hA8_spec.2]
  have hnw10 : ¬ WinsNext pg29 (insertPt (insertPt (frame9Plus [a, b, c, d]) (pg9RemPt m9)) (pg9RemPt m10)) := by
    intro hw10
    rw [winsNext_iff] at hw10
    rcases hw10 with ⟨p11, hp11, _⟩
    have h11_le : cardSet (insertPt (insertPt (insertPt (frame9Plus [a, b, c, d]) (pg9RemPt m9)) (pg9RemPt m10)) p11) ≤ 10 :=
      odd_projective_arc_card_le f9Equiv (by decide) (isArc_insert pg29 hA10_arc hp11)
    rw [cardSet_insert_of_false _ _ hp11.1, hA10_card] at h11_le
    omega
  exact hnw9 ((winsNext_iff _ _).mpr ⟨pg9RemPt m10, h10_leg, hnw10⟩)

/-- Step 8 middle layer: every conic 6-arc in `pg9Conic6` is a `𝒫`-position (`¬ WinsNext`). -/
lemma pg29_not_winsNext_conic6 (idx6 : Fin 35) :
    let pq := pg9Conic6 idx6
    ¬ WinsNext pg29 (frame9Plus [pq.1, pq.2]) := by
  intro pq hw
  set p := pq.1; set q := pq.2
  rw [winsNext_iff] at hw
  rcases hw with ⟨p7, hp7, hnw7⟩
  rcases frame9Plus_legal_to_idx [p, q] hp7 with ⟨m7, rfl, hc7, hnc7⟩
  have hpq : p ≠ q := pg9_compat_ne p q (pg9_conic6_valid idx6)
  have hcan2 : pg9CanAdd2 p q m7 = true := by
    simp only [pg9CanAdd2, Bool.and_eq_true]
    exact ⟨⟨hc7 p (by simp), hc7 q (by simp)⟩, hnc7 p (by simp) q (by simp) hpq⟩
  rcases pg9_step8_cert idx6 m7 hcan2 with ⟨hcan3, hchosen_eq⟩
  set t3 := ins3 p q m7
  set r := pg9Reply8 t3.1.val t3.2.1.val t3.2.2.val
  have ht3_mem : ∀ u : Fin 42, u ∈ [t3.1, t3.2.1, t3.2.2] ↔ u ∈ [p, q, m7] :=
    fun u => ins3_mem_iff p q m7 u
  have hm8_leg : LegalMove pg29 (insertPt (frame9Plus [p, q]) (pg9RemPt m7)) (pg9RemPt r.1) := by
    rw [frame9Plus_insert]
    simp only [pg9CanAdd3, Bool.and_eq_true] at hcan3
    refine frame9Plus_legal_of_compat [p, q, m7] r.1 ?_ ?_
    · intro u hu
      have hu' := (ht3_mem u).mpr hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl
      · exact hcan3.1.1.1.1.1
      · exact hcan3.1.1.1.1.2
      · exact hcan3.1.1.1.2
    · intro u hu v hv huv
      have hu' := (ht3_mem u).mpr hu
      have hv' := (ht3_mem v).mpr hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' hv'
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hcan3.1.1.2
      · exact hcan3.1.2
      · exact (pg9_noncol_perm hcan3.1.1.2).2.1
      · exact absurd rfl huv
      · exact hcan3.2
      · exact (pg9_noncol_perm hcan3.1.2).2.1
      · exact (pg9_noncol_perm hcan3.2).2.1
      · exact absurd rfl huv
  have hA8_eq : insertPt (insertPt (frame9Plus [p, q]) (pg9RemPt m7)) (pg9RemPt r.1) =
      frame9Plus [(pg9Chosen8 r.2).1, (pg9Chosen8 r.2).2.1, (pg9Chosen8 r.2).2.2.1, (pg9Chosen8 r.2).2.2.2] := by
    rw [frame9Plus_insert, frame9Plus_insert]
    apply frame9Plus_eq_of_mem_iff
    intro u
    rw [hchosen_eq, ins4_mem_iff t3.1 t3.2.1 t3.2.2 r.1 u]
    exact list_append_mem_iff_of_three (ht3_mem u)
  have hnw8 : ¬ WinsNext pg29 (insertPt (insertPt (frame9Plus [p, q]) (pg9RemPt m7)) (pg9RemPt r.1)) := by
    rw [hA8_eq]; exact pg29_not_winsNext_chosen8 r.2
  exact hnw7 ((winsNext_iff _ _).mpr ⟨pg9RemPt r.1, hm8_leg, hnw8⟩)

/-- Step 6 conic-completion layer: `stdFrame f9Equiv` is a `𝒫`-position (`¬ WinsNext`). -/
lemma pg29_not_winsNext_stdFrame : ¬ WinsNext pg29 (stdFrame f9Equiv) := by
  intro hw
  rw [winsNext_iff] at hw
  rcases hw with ⟨p5, hp5, hnw5⟩
  have hp5' : LegalMove pg29 (frame9Plus []) p5 := hp5
  rcases frame9Plus_legal_to_idx [] hp5' with ⟨m5, rfl, _, _⟩
  rcases pg9_step6_cert m5 with ⟨hcomp, hconic_eq⟩
  set r := pg9Reply6 m5
  have hm6_leg : LegalMove pg29 (insertPt (stdFrame f9Equiv) (pg9RemPt m5)) (pg9RemPt r.1) := by
    have h := frame9Plus_legal_of_compat [m5] r.1
      (fun u hu => by simp at hu; subst hu; exact hcomp)
      (fun u hu v hv huv => by simp at hu hv; exact absurd (hu.trans hv.symm) huv)
    simpa [frame9Plus] using h
  have hA6_eq : insertPt (insertPt (stdFrame f9Equiv) (pg9RemPt m5)) (pg9RemPt r.1) =
      frame9Plus [(pg9Conic6 r.2).1, (pg9Conic6 r.2).2] := by
    have h1 : insertPt (insertPt (stdFrame f9Equiv) (pg9RemPt m5)) (pg9RemPt r.1) =
        frame9Plus [m5, r.1] := rfl
    rw [h1]
    apply frame9Plus_eq_of_mem_iff
    intro u
    rw [hconic_eq]
    exact (sort2_mem_iff m5 r.1 u).symm
  have hnw6 : ¬ WinsNext pg29 (insertPt (insertPt (stdFrame f9Equiv) (pg9RemPt m5)) (pg9RemPt r.1)) := by
    rw [hA6_eq]; exact pg29_not_winsNext_conic6 r.2
  exact hnw5 ((winsNext_iff _ _).mpr ⟨pg9RemPt r.1, hm6_leg, hnw6⟩)

/-- `P₂` wins the complete-arc game on `PG(2, 9)` via `PGL(3, 9)` 4-frame transitivity and the
constructive Move-6 conic-completion winning strategy `(pg9Reply6, pg9Reply8, pg9Reply10)`. -/
theorem pg29_p2_wins : ¬ WinsNext pg29 emptySet ∧ grundy pg29 emptySet = 0 :=
  pg_p2_wins_of_not_winsNext_stdFrame f9Equiv pg29_not_winsNext_stdFrame

/-- **Main Theorem 11 (`M11`: `odd_projective_pg27_and_pg29_p2_wins`)**:
Resolves the odd-order projective plane frontier at `q = 7` and `q = 9` in Lean's pure kernel
(zero `native_decide`, zero `sorry`):
1. Universal `PGL(3, K)` 4-frame reduction (`¬ WinsNext (pgSpace e) (stdFrame e) → P₂ wins`);
2. `PG(2, 7)` (`ZMod 7`, 57 points): every complete arc has even size (`6` or `8`), hence
   `¬ WinsNext pg27 emptySet ∧ grundy pg27 emptySet = 0` by `M1` even-parity lock;
3. `PG(2, 9)` (`F9 = 𝔽₃[u]/(u²+1)`, 91 points, bridged to `Projectivization F9 (Fin 3 → F9)`):
   the constructive Move-6 conic-completion strategy certifies
   `¬ WinsNext pg29 (stdFrame f9Equiv)` and `¬ WinsNext pg29 emptySet ∧ grundy pg29 emptySet = 0`. -/
theorem odd_projective_pg27_and_pg29_p2_wins :
    (∀ {K : Type} [Field K] [DecidableEq K] {q : ℕ} (e : K ≃ Fin q),
      ¬ WinsNext (pgSpace e) (stdFrame e) →
      ¬ WinsNext (pgSpace e) emptySet ∧ grundy (pgSpace e) emptySet = 0) ∧
    ((∀ A : PtSet 57, IsCompleteArc pg27 A → cardSet A = 6 ∨ cardSet A = 8) ∧
      (¬ WinsNext pg27 emptySet ∧ grundy pg27 emptySet = 0)) ∧
    (¬ WinsNext pg29 (stdFrame f9Equiv) ∧
      (¬ WinsNext pg29 emptySet ∧ grundy pg29 emptySet = 0)) :=
  ⟨fun e h => pg_p2_wins_of_not_winsNext_stdFrame e h,
   ⟨pg27_every_complete_arc_is_even, pg27_p2_wins⟩,
   ⟨pg29_not_winsNext_stdFrame, pg29_p2_wins⟩⟩

end CompleteArcGame
