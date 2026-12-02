module

public import Mathlib.Order.Concept
public import Mathlib.Order.ModularLattice
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Concept Lattice Hierarchy of Collinearity in Finite Generalized Quadrangles (`GQ(s, t)`)

Case `R17 (51-1)`: MSC `51E12` (Generalized quadrangles) -> `06A15` (Galois correspondences,
closure operators, formal concept lattices).

Mathlib-integrated Lean 4 (`v4.37.0-rc1`) formalization of the collinearity formal concept lattice
`B(Q) ≃o Concept (Fin v) (Fin v) Q.toSymCtx.Rel` of a finite generalized quadrangle `GQ(s, t)`,
bridging directly to Mathlib4's `Mathlib.Order.Concept`, `Mathlib.Order.ModularLattice`
(`IsModularLattice`, `IsUpperModularLattice`, `IsLowerModularLattice`), and
`Mathlib.Combinatorics.SimpleGraph.StronglyRegular` (`SimpleGraph.IsSRGWith`).

## Main Theorems

1. `gq_basic_counting_srg_and_line_chains`: Exact point/line counts `v = (s+1)(st+1)` and
   `b = (t+1)(st+1)`, point-line duality `FinGQ.dual`, `SimpleGraph.IsSRGWith v (s*(t+1)) (s-1) (t+1)`,
   atomicity of singletons, coatomicity of stars, self-polarity `L⊥ = L` of lines, explicit
   `OrderIso` to `Concept (Fin v) (Fin v) Q.toSymCtx.Rel`, and maximal length-4 flag chains.
2. `gq_trace_span_and_nonregular_chain`: For every non-collinear pair `x ≁ y`,
   `|{x, y}⊥| = t + 1` and `2 ≤ |cl {x, y}| ≤ t + 1`; any non-regular pair yields an explicit
   strict 5-step chain.
3. `gq_regular_iff_height_four_iff_graded`: Tier-1 Equivalence for all finite `GQ(s, t)`:
   `AllRegular Q ↔ HasHeight 4 ↔ IsGraded`.
4. `gq_concept_count_lower_bound_and_equality`: Universal double-counting lower bound
   `(t + 1) * |B(Q)| ≥ (t + 1) * (2 + 2v + b) + s²v` with equality iff `AllRegular Q`, lifted to
   `Fintype.card (Concept (Fin v) (Fin v) Q.toSymCtx.Rel)`.
5. `gq_exterior_defect_identity_and_payne_thas_bound`: Exact exterior span-covering defect
   `|P \ ⋃_{u ∈ T} u⊥| = t(s - t)(s - 1)` for every regular pair, recovering Payne-Thas's
   inequality (`s = 1 ∨ t ≤ s`) and zero-defect equivalence (`s = 1 ∨ s = t`).
6. `gq_modular_iff_semimodular_iff_regular_zero_defect`: Tier-2 five-way equivalence directly on
   Mathlib's `Concept (Fin v) (Fin v) Q.toSymCtx.Rel`:
   `IsModularLattice ↔ IsUpperModularLattice ↔ IsLowerModularLattice ↔ (AllRegular ∧ (s = 1 ∨ s = t))
   ↔ (AllRegular ∧ t(s - t)(s - 1) = 0)`.
7. `gq_antiregular_height_five_and_exact_count`: For every antiregular `GQ(s, s)` (`s ≥ 2`),
   `HasHeight 5`, maximal chain lengths are `{4, 5}` (non-graded, non-modular), and exact count
   `2 + (s³ + 3)(s + 1)(s² + 1)`.
8. `gq_classical_models_and_cospectral_w3_q43_separation`: Explicit `GQ(1, 2)` (`25`),
   `GQ(2, 1)` (`44`), `W(2)` (`67`), plus brute-force-free algebraic separation of cospectral
   `SRG(40, 12, 2, 4)` duals `W(3)` (height 4, graded, modular, `212`) vs `Q(4, 3)` (Plücker +
   Gram-determinant pigeonhole + constructive second center -> height 5, non-graded, `1202`).
9. `gq_extremal_s_sq_height_six_and_q52_h34_duality`: Bose-Shrikhande exact integer variance
   proof for all `GQ(s, s²)` (`s ≥ 2`) yielding `s + 1` triad centers, height `≥ 6`, and
   non-gradedness; exact `GQ(2, 4)` classification (height `6`, `1253` concepts); and duality
   rupture `Q(5, 2)` (height `6`, `1253`) vs `H(3, 4) = Q(5, 2).dual` (height `4`, graded,
   defect `12`, `359`).
10. `non_gq_srg_sharp_failure_boundaries`: Cospectral `SRG(16, 6, 2, 2)` separation
    (`GQ(3, 1)` height 4, graded, `114` vs Shrikhande maximal chains of lengths `4` and `6`),
    triangular graph `T(5)` (graded height `6`, `187`), and Petersen (graded height `4`, `37`).
-/

@[expose] public section

namespace GQConceptLattice

-- ============================================================================
-- Section 1: Finite Sets, Counting, Symmetric Contexts & Concept Lattices
-- ============================================================================

abbrev SetF (n : Nat) := Fin n → Bool

def emptyS {n : Nat} : SetF n := fun _ => false
def fullS {n : Nat} : SetF n := fun _ => true
def singleS {n : Nat} (x : Fin n) : SetF n := fun z => decide (z = x)
def pairS {n : Nat} (x y : Fin n) : SetF n := fun z => decide (z = x ∨ z = y)
def tripleS {n : Nat} (x y w : Fin n) : SetF n := fun z => decide (z = x ∨ z = y ∨ z = w)
def interS {n : Nat} (A B : SetF n) : SetF n := fun z => A z && B z
def unionS {n : Nat} (A B : SetF n) : SetF n := fun z => A z || B z
def complS {n : Nat} (A : SetF n) : SetF n := fun z => !A z
def diffS {n : Nat} (A B : SetF n) : SetF n := fun z => A z && !B z

def subS {n : Nat} (A B : SetF n) : Prop := ∀ x, A x = true → B x = true
def ssubS {n : Nat} (A B : SetF n) : Prop := subS A B ∧ A ≠ B

theorem setF_ext {n : Nat} {A B : SetF n} (h : ∀ x, A x = true ↔ B x = true) : A = B := by
  funext x
  cases hA : A x <;> cases hB : B x
  · rfl
  · have h1 := (h x).mpr hB; rw [hA] at h1; exact Bool.noConfusion h1
  · have h1 := (h x).mp hA; rw [hB] at h1; exact Bool.noConfusion h1
  · rfl

theorem subS_refl {n : Nat} (A : SetF n) : subS A A := fun _ h => h

theorem subS_trans {n : Nat} {A B C : SetF n} (h1 : subS A B) (h2 : subS B C) : subS A C :=
  fun x hx => h2 x (h1 x hx)

theorem subS_antisymm {n : Nat} {A B : SetF n} (h1 : subS A B) (h2 : subS B A) : A = B :=
  setF_ext (fun x => ⟨h1 x, h2 x⟩)

theorem ssubS_exists {n : Nat} {A B : SetF n} (h : ssubS A B) :
    ∃ x, B x = true ∧ A x = false := by
  rcases h with ⟨hsub, hne⟩
  exact Classical.byContradiction fun hno => hne <| subS_antisymm hsub fun x hx => by
    cases hAx : A x
    · exact False.elim (hno ⟨x, hx, hAx⟩)
    · rfl

theorem ssubS_of_sub_witness {n : Nat} {A B : SetF n} (hsub : subS A B)
    (x : Fin n) (hxB : B x = true) (hxA : A x = false) : ssubS A B := by
  refine ⟨hsub, fun hEq => ?_⟩
  rw [hEq, hxB] at hxA
  exact Bool.noConfusion hxA

-- Finite sums and cardinalities over `Fin n` via `List.finRange n`

def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + listSum f l

theorem listSum_congr {α : Type} {f g : α → Nat} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : listSum f l = listSum g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_add {α : Type} (f g : α → Nat) (l : List α) :
    listSum (fun x => f x + g x) l = listSum f l + listSum g l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [listSum, ih]; omega

theorem listSum_le {α : Type} {f g : α → Nat} {l : List α}
    (h : ∀ x ∈ l, f x ≤ g x) : listSum f l ≤ listSum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [listSum]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem listSum_const {α : Type} (c : Nat) (l : List α) :
    listSum (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem listSum_mul_const {α : Type} (f : α → Nat) (c : Nat) (l : List α) :
    listSum (fun x => f x * c) l = listSum f l * c := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, ih, Nat.add_mul]

theorem listSum_swap {α β : Type} (f : α → β → Nat) (la : List α) (lb : List β) :
    listSum (fun a => listSum (fun b => f a b) lb) la =
    listSum (fun b => listSum (fun a => f a b) la) lb := by
  induction la with
  | nil =>
    change 0 = listSum (fun _ => 0) lb
    rw [listSum_const, Nat.mul_zero]
  | cons a ta iha =>
    simp only [listSum]
    rw [iha, ← listSum_add]

theorem listSum_eq_imp_forall {α : Type} {f g : α → Nat} {l : List α}
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : listSum f l = listSum g l) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [listSum] at heq
    have ha : f a ≤ g a := hle a (List.mem_cons_self ..)
    have ht : listSum f t ≤ listSum g t :=
      listSum_le (fun x hx => hle x (List.mem_cons_of_mem a hx))
    have ha_eq : f a = g a := by omega
    have ht_eq : listSum f t = listSum g t := by omega
    intro x hx
    cases hx with
    | head => exact ha_eq
    | tail _ hxt => exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) ht_eq x hxt

theorem listSum_single_nodup {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {x : α} (hx : x ∈ l) (val : Nat) :
    listSum (fun y => if y = x then val else 0) l = val := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [listSum]
    cases hx with
    | head =>
      have h0 : listSum (fun y => if y = x then val else 0) t = 0 := by
        have := listSum_congr (f := fun y => if y = x then val else 0) (g := fun _ => 0) (l := t)
          (fun y hy => by
            have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
            simp [hne])
        rw [this, listSum_const, Nat.mul_zero]
      simp [h0]
    | tail _ hxt =>
      have hne : a ≠ x := fun h => hnd.1 (h ▸ hxt)
      simp [hne, ih hnd.2 hxt]

def finSum {n : Nat} (f : Fin n → Nat) : Nat := listSum f (List.finRange n)

def card {n : Nat} (A : SetF n) : Nat := finSum (fun x => cond (A x) 1 0)

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x = g x) :
    finSum f = finSum g :=
  listSum_congr (fun x _ => h x)

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun x => f x + g x) = finSum f + finSum g :=
  listSum_add f g (List.finRange n)

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) :
    finSum f ≤ finSum g :=
  listSum_le (fun x _ => h x)

theorem finSum_const {n : Nat} (c : Nat) : finSum (n := n) (fun _ => c) = n * c := by
  simp only [finSum, listSum_const, List.length_finRange]

theorem finSum_mul_const {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun x => f x * c) = finSum f * c :=
  listSum_mul_const f c (List.finRange n)

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun a => finSum (fun b => f a b)) =
    finSum (fun b => finSum (fun a => f a b)) :=
  listSum_swap f (List.finRange m) (List.finRange n)

theorem finSum_single {n : Nat} (x : Fin n) (val : Nat) :
    finSum (fun y => if y = x then val else 0) = val :=
  listSum_single_nodup (List.nodup_finRange n) (List.mem_finRange x) val

theorem card_congr {n : Nat} {A B : SetF n} (h : ∀ x, A x = B x) : card A = card B :=
  finSum_congr (fun x => by rw [h x])

theorem card_empty {n : Nat} : card (emptyS (n := n)) = 0 := by
  simp only [card, emptyS, cond]
  rw [finSum_const, Nat.mul_zero]

theorem card_full {n : Nat} : card (fullS (n := n)) = n := by
  simp only [card, fullS, cond]
  rw [finSum_const, Nat.mul_one]

theorem card_single {n : Nat} (x : Fin n) : card (singleS x) = 1 := by
  simp only [card]
  have h : ∀ y : Fin n, cond (singleS x y) 1 0 = (if y = x then 1 else 0) := by
    intro y; simp only [singleS]
    by_cases hy : y = x <;> simp [hy]
  rw [finSum_congr h]; exact finSum_single x 1

theorem card_pair {n : Nat} {x y : Fin n} (hne : x ≠ y) : card (pairS x y) = 2 := by
  have h : ∀ z : Fin n, cond (pairS x y z) 1 0 =
      (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
    intro z
    simp only [pairS]
    by_cases hzx : z = x
    · subst hzx; simp [hne]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx]
      · simp [hzx, hzy]
  simp only [card]
  rw [finSum_congr h, finSum_add, finSum_single, finSum_single]

theorem card_triple {n : Nat} {x y w : Fin n} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    card (tripleS x y w) = 3 := by
  have h : ∀ z : Fin n, cond (tripleS x y w z) 1 0 =
      (if z = x then 1 else 0) + ((if z = y then 1 else 0) + (if z = w then 1 else 0)) := by
    intro z
    simp only [tripleS]
    by_cases hzx : z = x
    · subst hzx; simp [hxy, hxw]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx, hyw]
      · by_cases hzw : z = w
        · subst hzw; simp [hzx, hzy]
        · simp [hzx, hzy, hzw]
  simp only [card]
  rw [finSum_congr h, finSum_add, finSum_add, finSum_single, finSum_single, finSum_single]

theorem card_le_of_sub {n : Nat} {A B : SetF n} (h : subS A B) : card A ≤ card B := by
  apply finSum_le
  intro x
  cases hAx : A x
  · simp
  · simp [h x hAx]

theorem card_lt_of_ssub {n : Nat} {A B : SetF n} (h : ssubS A B) : card A < card B := by
  rcases ssubS_exists h with ⟨x, hxB, hxA⟩
  have h1 : ∀ z : Fin n, cond (A z) 1 0 + (if z = x then 1 else 0) ≤ cond (B z) 1 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx; simp [hxA, hxB]
    · cases hAz : A z
      · simp [hzx]
      · simp [hzx, h.1 z hAz]
  have hsum := finSum_le h1
  rw [finSum_add, finSum_single] at hsum
  exact hsum

theorem eq_of_sub_of_card_eq {n : Nat} {A B : SetF n} (hsub : subS A B)
    (hcard : card A = card B) : A = B :=
  Classical.byContradiction fun hne => by
    have hlt := card_lt_of_ssub ⟨hsub, hne⟩
    omega

theorem card_compl_add {n : Nat} (A : SetF n) : card A + card (complS A) = n := by
  have h : ∀ x : Fin n, cond (A x) 1 0 + cond (complS A x) 1 0 = 1 := by
    intro x; simp only [complS]; cases A x <;> rfl
  simp only [card]
  rw [← finSum_add, finSum_congr h, finSum_const, Nat.mul_one]

theorem card_inter_add_union {n : Nat} (A B : SetF n) :
    card (interS A B) + card (unionS A B) = card A + card B := by
  have h : ∀ x : Fin n,
      cond (interS A B x) 1 0 + cond (unionS A B x) 1 0 =
      cond (A x) 1 0 + cond (B x) 1 0 := by
    intro x; simp only [interS, unionS]; cases A x <;> cases B x <;> rfl
  simp only [card]
  rw [← finSum_add, ← finSum_add, finSum_congr h]

theorem card_diff_add {n : Nat} {A B : SetF n} (hsub : subS B A) :
    card (diffS A B) + card B = card A := by
  have h : ∀ x : Fin n, cond (diffS A B x) 1 0 + cond (B x) 1 0 = cond (A x) 1 0 := by
    intro x; simp only [diffS]
    cases hBx : B x
    · cases A x <;> rfl
    · rw [hsub x hBx]; rfl
  simp only [card]
  rw [← finSum_add, finSum_congr h]

theorem card_pos_iff_exists {n : Nat} (A : SetF n) :
    0 < card A ↔ ∃ x, A x = true := by
  constructor
  · intro hpos
    exact Classical.byContradiction fun hno => by
      have h0 : card A = 0 := by
        rw [← card_empty (n := n)]
        apply card_congr; intro x; simp only [emptyS]
        cases hAx : A x
        · rfl
        · exact False.elim (hno ⟨x, hAx⟩)
      omega
  · rintro ⟨x, hx⟩
    have hle : card (singleS x) ≤ card A := card_le_of_sub (fun z hz => by
      simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hx)
    rw [card_single] at hle
    exact hle

theorem card_eq_zero_iff {n : Nat} (A : SetF n) : card A = 0 ↔ A = emptyS := by
  constructor
  · intro h0
    apply setF_ext; intro x; simp only [emptyS]
    constructor
    · intro hx; exfalso; have := (card_pos_iff_exists A).mpr ⟨x, hx⟩; omega
    · intro h; cases h
  · intro h; rw [h]; exact card_empty

theorem card_pos_of_ne_empty {n : Nat} {A : SetF n} (h : A ≠ emptyS) : 0 < card A := by
  have h0 : card A ≠ 0 := fun hc => h ((card_eq_zero_iff A).mp hc)
  omega

theorem card_eq_one_iff {n : Nat} (A : SetF n) : card A = 1 ↔ ∃ x, A = singleS x := by
  constructor
  · intro h1
    have ⟨x, hx⟩ := (card_pos_iff_exists A).mp (by omega)
    refine ⟨x, (eq_of_sub_of_card_eq ?_ ?_).symm⟩
    · intro z hz; simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hx
    · rw [card_single, h1]
  · rintro ⟨x, rfl⟩; exact card_single x

theorem exists_two_of_two_le_card {n : Nat} {A : SetF n} (h : 2 ≤ card A) :
    ∃ x y, x ≠ y ∧ A x = true ∧ A y = true := by
  have ⟨x, hx⟩ := (card_pos_iff_exists A).mp (by omega)
  have hsub : subS (singleS x) A := fun z hz => by
    simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hx
  have hne : singleS x ≠ A := fun hEq => by
    have hc := congrArg card hEq; rw [card_single] at hc; omega
  rcases ssubS_exists ⟨hsub, hne⟩ with ⟨y, hyA, hyx⟩
  have hxy : x ≠ y := fun hEq => by
    subst hEq; simp [singleS] at hyx
  exact ⟨x, y, hxy, hx, hyA⟩

theorem card_eq_two_iff {n : Nat} (A : SetF n) :
    card A = 2 ↔ ∃ x y, x ≠ y ∧ A = pairS x y := by
  constructor
  · intro h2
    rcases exists_two_of_two_le_card (by omega : 2 ≤ card A) with ⟨x, y, hxy, hx, hy⟩
    refine ⟨x, y, hxy, (eq_of_sub_of_card_eq ?_ ?_).symm⟩
    · intro z hz
      simp only [pairS, decide_eq_true_eq] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [card_pair hxy, h2]
  · rintro ⟨x, y, hxy, rfl⟩; exact card_pair hxy

theorem card_of_unique {n : Nat} (A : SetF n) (x : Fin n)
    (hx : A x = true) (huniq : ∀ y, A y = true → y = x) : card A = 1 := by
  rw [card_eq_one_iff]
  refine ⟨x, setF_ext (fun z => ?_)⟩
  simp only [singleS, decide_eq_true_eq]
  exact ⟨huniq z, fun h => h ▸ hx⟩

-- List Nodup counting helpers (for `HasConceptCount`)

theorem nodup_length_le_of_subset {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsplit : ∃ (l₂' : List α), l₂'.length + 1 = l₂.length ∧ ∀ x ∈ l₂, x ≠ a → x ∈ l₂' := by
      clear ih hsub hnd
      induction l₂ with
      | nil => cases ha
      | cons b tb ihb =>
        by_cases hba : b = a
        · subst hba
          refine ⟨tb, by simp, fun x hx hxa => ?_⟩
          cases hx with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
        · have hat : a ∈ tb := by
            cases ha with
            | head => exact absurd rfl hba
            | tail _ h => exact h
          rcases ihb hat with ⟨tb', hlen, hmem⟩
          refine ⟨b :: tb', by simp [hlen], fun x hx hxa => ?_⟩
          cases hx with
          | head => exact List.mem_cons_self ..
          | tail _ h => exact List.mem_cons_of_mem b (hmem x h hxa)
    rcases hsplit with ⟨l₂', hlen, hmem⟩
    have hsub' : ∀ x ∈ t, x ∈ l₂' := fun x hx =>
      hmem x (hsub x (List.mem_cons_of_mem a hx)) (fun hxa => hnd.1 (hxa ▸ hx))
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

theorem nodup_length_eq_of_iff {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx))

theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h2
  | cons a t ih =>
    simp only [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rintro (ht | hl2)
    · exact h1.1 ht
    · exact hdisj a (List.mem_cons_self ..) hl2

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rintro ⟨y, hyt, hfy⟩
    have := hinj y (List.mem_cons_of_mem a hyt) a (List.mem_cons_self ..) hfy
    exact hnd.1 (this ▸ hyt)

noncomputable def allSetF : (n : Nat) → List (SetF n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let prev := allSetF n
    prev.map (fun f i => if h : i.val < n then f ⟨i.val, h⟩ else false) ++
    prev.map (fun f i => if h : i.val < n then f ⟨i.val, h⟩ else true)

theorem allSetF_mem : ∀ (n : Nat) (A : SetF n), A ∈ allSetF n
  | 0, A => by
    simp only [allSetF, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, A => by
    simp only [allSetF, List.mem_append, List.mem_map]
    let A' : SetF n := fun i => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmem := allSetF_mem n A'
    cases hlast : A ⟨n, Nat.lt_succ_self n⟩
    · left
      refine ⟨A', hmem, ?_⟩
      funext i
      by_cases hi : i.val < n
      · simp [hi, A']
      · have hvi : i.val = n := by have := i.isLt; omega
        have hEq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hvi
        subst hEq; simp [hlast]
    · right
      refine ⟨A', hmem, ?_⟩
      funext i
      by_cases hi : i.val < n
      · simp [hi, A']
      · have hvi : i.val = n := by have := i.isLt; omega
        have hEq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hvi
        subst hEq; simp [hlast]

theorem allSetF_nodup : ∀ (n : Nat), (allSetF n).Nodup
  | 0 => by simp [allSetF]
  | n + 1 => by
    simp only [allSetF]
    have ih := allSetF_nodup n
    apply nodup_append_disjoint
    · apply nodup_map_inj ih
      intro f _ g _ hfg
      funext i
      have h := congrFun hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [i.isLt] using h
    · apply nodup_map_inj ih
      intro f _ g _ hfg
      funext i
      have h := congrFun hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [i.isLt] using h
    · intro A h1 h2
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨f, _, rfl⟩
      rcases h2 with ⟨g, _, hg⟩
      have h := congrFun hg ⟨n, Nat.lt_succ_self n⟩
      simp at h

-- Symmetric Reflexive Context & Concept Lattice

structure SymCtx (v : Nat) where
  perp : Fin v → Fin v → Bool
  refl : ∀ x, perp x x = true
  symm : ∀ x y, perp x y = perp y x

namespace SymCtx

def perpOf {v : Nat} (K : SymCtx v) (A : SetF v) : SetF v :=
  fun y => decide (∀ x, A x = true → K.perp x y = true)

def cl {v : Nat} (K : SymCtx v) (A : SetF v) : SetF v := K.perpOf (K.perpOf A)

def star {v : Nat} (K : SymCtx v) (x : Fin v) : SetF v := fun y => K.perp x y

def IsConcept {v : Nat} (K : SymCtx v) (C : SetF v) : Prop := K.cl C = C

def meet {v : Nat} (_ : SymCtx v) (C D : SetF v) : SetF v := interS C D

def join {v : Nat} (K : SymCtx v) (C D : SetF v) : SetF v := K.cl (unionS C D)

theorem perpOf_iff {v : Nat} (K : SymCtx v) (A : SetF v) (y : Fin v) :
    K.perpOf A y = true ↔ ∀ x, A x = true → K.perp x y = true := by
  simp [perpOf]

theorem perpOf_anti {v : Nat} (K : SymCtx v) {A B : SetF v} (h : subS A B) :
    subS (K.perpOf B) (K.perpOf A) := by
  intro y hy
  rw [perpOf_iff] at hy ⊢
  intro x hx; exact hy x (h x hx)

theorem sub_cl {v : Nat} (K : SymCtx v) (A : SetF v) : subS A (K.cl A) := by
  intro x hx
  rw [cl, perpOf_iff]
  intro y hy
  rw [perpOf_iff] at hy
  rw [K.symm]; exact hy x hx

theorem cl_mono {v : Nat} (K : SymCtx v) {A B : SetF v} (h : subS A B) :
    subS (K.cl A) (K.cl B) :=
  K.perpOf_anti (K.perpOf_anti h)

theorem perpOf_cl {v : Nat} (K : SymCtx v) (A : SetF v) :
    K.perpOf (K.cl A) = K.perpOf A := by
  apply subS_antisymm
  · exact K.perpOf_anti (K.sub_cl A)
  · exact K.sub_cl (K.perpOf A)

theorem cl_idem {v : Nat} (K : SymCtx v) (A : SetF v) : K.cl (K.cl A) = K.cl A := by
  change K.perpOf (K.perpOf (K.cl A)) = K.perpOf (K.perpOf A)
  rw [K.perpOf_cl]

theorem isConcept_cl {v : Nat} (K : SymCtx v) (A : SetF v) : K.IsConcept (K.cl A) :=
  K.cl_idem A

theorem isConcept_perpOf {v : Nat} (K : SymCtx v) (A : SetF v) : K.IsConcept (K.perpOf A) :=
  K.perpOf_cl A

theorem perpOf_perpOf_eq {v : Nat} (K : SymCtx v) {C : SetF v} (hC : K.IsConcept C) :
    K.perpOf (K.perpOf C) = C := hC

theorem perpOf_single {v : Nat} (K : SymCtx v) (x : Fin v) :
    K.perpOf (singleS x) = K.star x := by
  apply setF_ext; intro y
  rw [perpOf_iff, star]
  constructor
  · intro h; exact h x (by simp [singleS])
  · intro h z hz; simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact h

theorem isConcept_star {v : Nat} (K : SymCtx v) (x : Fin v) : K.IsConcept (K.star x) := by
  rw [← K.perpOf_single]; exact K.isConcept_perpOf (singleS x)

theorem isConcept_full {v : Nat} (K : SymCtx v) : K.IsConcept (fullS (n := v)) := by
  apply subS_antisymm (fun _ _ => rfl) (K.sub_cl fullS)

theorem perpOf_empty {v : Nat} (K : SymCtx v) : K.perpOf (emptyS (n := v)) = fullS := by
  apply setF_ext; intro y
  rw [perpOf_iff]; simp [emptyS, fullS]

theorem perpOf_union {v : Nat} (K : SymCtx v) (A B : SetF v) :
    K.perpOf (unionS A B) = interS (K.perpOf A) (K.perpOf B) := by
  apply setF_ext; intro y
  simp only [interS, Bool.and_eq_true, perpOf_iff, unionS, Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨hA, hB⟩ x (hx | hx)
    · exact hA x hx
    · exact hB x hx

theorem isConcept_inter {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) : K.IsConcept (interS C D) := by
  apply subS_antisymm
  · intro x hx
    simp only [interS, Bool.and_eq_true]
    constructor
    · rw [← hC]; exact K.cl_mono (fun _ hz => (Bool.and_eq_true .. |>.mp hz).1) x hx
    · rw [← hD]; exact K.cl_mono (fun _ hz => (Bool.and_eq_true .. |>.mp hz).2) x hx
  · exact K.sub_cl (interS C D)

theorem isConcept_meet {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) : K.IsConcept (K.meet C D) :=
  K.isConcept_inter hC hD

theorem isConcept_join {v : Nat} (K : SymCtx v) (C D : SetF v) :
    K.IsConcept (K.join C D) := K.isConcept_cl (unionS C D)

theorem perpOf_join {v : Nat} (K : SymCtx v) (C D : SetF v) :
    K.perpOf (K.join C D) = K.meet (K.perpOf C) (K.perpOf D) := by
  rw [join, K.perpOf_cl, K.perpOf_union, meet]

theorem perpOf_meet {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) :
    K.perpOf (K.meet C D) = K.join (K.perpOf C) (K.perpOf D) := by
  change K.perpOf (K.perpOf C) = C at hC
  change K.perpOf (K.perpOf D) = D at hD
  have h1 : K.meet C D = K.perpOf (unionS (K.perpOf C) (K.perpOf D)) := by
    rw [K.perpOf_union, hC, hD, meet]
  rw [h1, join, cl]

theorem join_comm {v : Nat} (K : SymCtx v) (C D : SetF v) : K.join C D = K.join D C := by
  have h : unionS C D = unionS D C := setF_ext (fun x => by simp [unionS, Bool.or_comm])
  simp only [join, h]

theorem meet_le_left {v : Nat} (K : SymCtx v) (C D : SetF v) : subS (K.meet C D) C :=
  fun _ h => (Bool.and_eq_true .. |>.mp h).1

theorem meet_le_right {v : Nat} (K : SymCtx v) (C D : SetF v) : subS (K.meet C D) D :=
  fun _ h => (Bool.and_eq_true .. |>.mp h).2

theorem le_meet {v : Nat} (K : SymCtx v) {X C D : SetF v}
    (hC : subS X C) (hD : subS X D) : subS X (K.meet C D) :=
  fun x hx => Bool.and_eq_true .. |>.mpr ⟨hC x hx, hD x hx⟩

theorem left_le_join {v : Nat} (K : SymCtx v) (C D : SetF v) : subS C (K.join C D) :=
  subS_trans (fun _ hx => Bool.or_eq_true .. |>.mpr (Or.inl hx)) (K.sub_cl (unionS C D))

theorem right_le_join {v : Nat} (K : SymCtx v) (C D : SetF v) : subS D (K.join C D) :=
  subS_trans (fun _ hx => Bool.or_eq_true .. |>.mpr (Or.inr hx)) (K.sub_cl (unionS C D))

theorem join_le {v : Nat} (K : SymCtx v) {C D X : SetF v}
    (hX : K.IsConcept X) (hC : subS C X) (hD : subS D X) : subS (K.join C D) X := by
  rw [← hX]
  apply K.cl_mono
  intro x hx
  rcases Bool.or_eq_true .. |>.mp hx with hx | hx
  · exact hC x hx
  · exact hD x hx

theorem meet_eq_left_of_sub {v : Nat} (K : SymCtx v) {C D : SetF v} (h : subS C D) :
    K.meet C D = C :=
  subS_antisymm (K.meet_le_left C D) (K.le_meet (subS_refl C) h)

theorem join_eq_right_of_sub {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hD : K.IsConcept D) (h : subS C D) : K.join C D = D :=
  subS_antisymm (K.join_le hD h (subS_refl D)) (K.right_le_join C D)

theorem perpOf_ssub_iff {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) :
    ssubS (K.perpOf D) (K.perpOf C) ↔ ssubS C D := by
  constructor
  · rintro ⟨hsub, hne⟩
    refine ⟨?_, fun hEq => hne (by rw [hEq])⟩
    rw [← hC, ← hD]; exact K.perpOf_anti hsub
  · rintro ⟨hsub, hne⟩
    refine ⟨K.perpOf_anti hsub, fun hEq => hne ?_⟩
    rw [← hC, ← hD, cl, cl, hEq]

-- Covering, Chains, Height, Gradedness, Modularity, Semimodularity, Concept Count, SRG

def Covers {v : Nat} (K : SymCtx v) (C D : SetF v) : Prop :=
  K.IsConcept C ∧ K.IsConcept D ∧ ssubS C D ∧
  ∀ E, K.IsConcept E → subS C E → subS E D → E = C ∨ E = D

theorem covers_perpOf_iff {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) :
    K.Covers (K.perpOf D) (K.perpOf C) ↔ K.Covers C D := by
  constructor
  · rintro ⟨_, _, hss, hcov⟩
    refine ⟨hC, hD, (K.perpOf_ssub_iff hC hD).mp hss, fun E hE hCE hED => ?_⟩
    have h1 := hcov (K.perpOf E) (K.isConcept_perpOf E) (K.perpOf_anti hED) (K.perpOf_anti hCE)
    rcases h1 with hEq | hEq
    · right; rw [← hE, ← hD, cl, cl, hEq]
    · left; rw [← hE, ← hC, cl, cl, hEq]
  · rintro ⟨_, _, hss, hcov⟩
    refine ⟨K.isConcept_perpOf D, K.isConcept_perpOf C, (K.perpOf_ssub_iff hC hD).mpr hss,
      fun E hE hDE hEC => ?_⟩
    have h1 := hcov (K.perpOf E) (K.isConcept_perpOf E)
      (by rw [← hC]; exact K.perpOf_anti hEC) (by rw [← hD]; exact K.perpOf_anti hDE)
    rcases h1 with hEq | hEq
    · right; rw [← hE, cl, hEq]
    · left; rw [← hE, cl, hEq]

def StrictChain {v : Nat} (K : SymCtx v) (k : Nat) (ch : Fin (k + 1) → SetF v) : Prop :=
  (∀ i, K.IsConcept (ch i)) ∧
  (∀ i : Fin k, ssubS (ch ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                      (ch ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def MaximalChain {v : Nat} (K : SymCtx v) (k : Nat) (ch : Fin (k + 1) → SetF v) : Prop :=
  (∀ i, K.IsConcept (ch i)) ∧
  ch ⟨0, Nat.zero_lt_succ k⟩ = K.cl emptyS ∧
  ch ⟨k, Nat.lt_succ_self k⟩ = fullS ∧
  (∀ i : Fin k, K.Covers (ch ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (ch ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def HasHeight {v : Nat} (K : SymCtx v) (H : Nat) : Prop :=
  (∃ ch, K.StrictChain H ch) ∧ (∀ k ch, K.StrictChain k ch → k ≤ H)

def IsGraded {v : Nat} (K : SymCtx v) : Prop :=
  ∀ k₁ ch₁ k₂ ch₂, K.MaximalChain k₁ ch₁ → K.MaximalChain k₂ ch₂ → k₁ = k₂

def IsModular {v : Nat} (K : SymCtx v) : Prop :=
  ∀ X Y Z, K.IsConcept X → K.IsConcept Y → K.IsConcept Z → subS X Z →
    K.join X (K.meet Y Z) = K.meet (K.join X Y) Z

def IsUpperSemimodular {v : Nat} (K : SymCtx v) : Prop :=
  ∀ X Y, K.IsConcept X → K.IsConcept Y →
    K.Covers (K.meet X Y) X → K.Covers Y (K.join X Y)

def IsLowerSemimodular {v : Nat} (K : SymCtx v) : Prop :=
  ∀ X Y, K.IsConcept X → K.IsConcept Y →
    K.Covers X (K.join X Y) → K.Covers (K.meet X Y) Y

def HasConceptCount {v : Nat} (K : SymCtx v) (N : Nat) : Prop :=
  ∃ L : List (SetF v), L.Nodup ∧ L.length = N ∧ ∀ C, C ∈ L ↔ K.IsConcept C

def IsSRG {v : Nat} (K : SymCtx v) (k lam mu : Nat) : Prop :=
  (∀ x, card (fun y => K.perp x y && decide (y ≠ x)) = k) ∧
  (∀ x y, x ≠ y → K.perp x y = true →
    card (fun z => K.perp x z && K.perp y z && decide (z ≠ x) && decide (z ≠ y)) = lam) ∧
  (∀ x y, K.perp x y = false →
    card (fun z => K.perp x z && K.perp y z) = mu)

theorem hasConceptCount_exists {v : Nat} (K : SymCtx v) : ∃ N, K.HasConceptCount N := by
  classical
  let L := (allSetF v).filter (fun C => decide (K.IsConcept C))
  refine ⟨L.length, L, ?_, rfl, fun C => ?_⟩
  · exact List.Pairwise.filter _ (allSetF_nodup v)
  · simp [L, allSetF_mem v C]

theorem isUpperSemimodular_iff_isLowerSemimodular {v : Nat} (K : SymCtx v) :
    K.IsUpperSemimodular ↔ K.IsLowerSemimodular := by
  constructor
  · intro hU X Y hX hY hcov
    have hcov' : K.Covers (K.meet (K.perpOf X) (K.perpOf Y)) (K.perpOf X) := by
      rw [← K.perpOf_join]
      exact (K.covers_perpOf_iff hX (K.isConcept_join X Y)).mpr hcov
    have hres := hU (K.perpOf X) (K.perpOf Y) (K.isConcept_perpOf X) (K.isConcept_perpOf Y) hcov'
    rw [← K.perpOf_meet hX hY] at hres
    exact (K.covers_perpOf_iff (K.isConcept_inter hX hY) hY).mp hres
  · intro hL X Y hX hY hcov
    have hcov' : K.Covers (K.perpOf X) (K.join (K.perpOf X) (K.perpOf Y)) := by
      rw [← K.perpOf_meet hX hY]
      exact (K.covers_perpOf_iff (K.isConcept_inter hX hY) hX).mpr hcov
    have hres := hL (K.perpOf X) (K.perpOf Y) (K.isConcept_perpOf X) (K.isConcept_perpOf Y) hcov'
    rw [← K.perpOf_join] at hres
    exact (K.covers_perpOf_iff hY (K.isConcept_join X Y)).mp hres

theorem isModular_imp_isUpperSemimodular {v : Nat} (K : SymCtx v) (hM : K.IsModular) :
    K.IsUpperSemimodular := by
  intro X Y hX hY hcov
  refine ⟨hY, K.isConcept_join X Y, ?_, fun Z hZ hYZ hZJ => ?_⟩
  · refine ⟨K.right_le_join X Y, fun hEq => hcov.2.2.1.2 ?_⟩
    have hXY : subS X Y := by rw [hEq]; exact K.left_le_join X Y
    exact K.meet_eq_left_of_sub hXY
  · have hmod := hM Y X Z hY hX hZ hYZ
    have hZeq : K.meet (K.join X Y) Z = Z := by
      have hcomm : K.meet (K.join X Y) Z = K.meet Z (K.join X Y) :=
        setF_ext (fun x => by simp [meet, interS, Bool.and_comm])
      rw [hcomm]; exact K.meet_eq_left_of_sub hZJ
    rw [K.join_comm Y X, hZeq] at hmod
    have hsub1 : subS (K.meet X Y) (K.meet X Z) :=
      K.le_meet (K.meet_le_left X Y) (subS_trans (K.meet_le_right X Y) hYZ)
    have hsub2 : subS (K.meet X Z) X := K.meet_le_left X Z
    rcases hcov.2.2.2 (K.meet X Z) (K.isConcept_inter hX hZ) hsub1 hsub2 with hEq | hEq
    · left
      rw [← hmod, hEq, K.join_comm]
      exact K.join_eq_right_of_sub hY (K.meet_le_right X Y)
    · right
      apply subS_antisymm hZJ
      apply K.join_le hZ _ hYZ
      rw [← hEq]; exact K.meet_le_right X Z

-- Extending any strict chain to a maximal chain

theorem exists_maximalChain_ge_of_strictChain {v : Nat} (K : SymCtx v) :
    ∀ (k : Nat) (ch : Fin (k + 1) → SetF v), K.StrictChain k ch →
      ∃ m ch', k ≤ m ∧ K.MaximalChain m ch' := by
  have refineGap : ∀ (gap : Nat) (C D : SetF v),
      K.IsConcept C → K.IsConcept D → ssubS C D → card D - card C ≤ gap →
      ∃ (m : Nat) (seg : Fin (m + 1) → SetF v), 1 ≤ m ∧
        seg ⟨0, Nat.zero_lt_succ m⟩ = C ∧
        seg ⟨m, Nat.lt_succ_self m⟩ = D ∧
        (∀ i, K.IsConcept (seg i)) ∧
        (∀ i : Fin m, K.Covers (seg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                               (seg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
    intro gap
    induction gap with
    | zero =>
      intro C D _ _ hss hle
      have hlt := card_lt_of_ssub hss
      omega
    | succ g ih =>
      intro C D hC hD hss hle
      by_cases hcov : K.Covers C D
      · refine ⟨1, fun i => if i.val = 0 then C else D, Nat.le_refl 1, rfl, rfl,
          fun i => by by_cases hi : i.val = 0 <;> simp [hi, hC, hD],
          fun i => by have hi : i.val = 0 := by omega
                      simpa [hi] using hcov⟩
      · have hex : ∃ E, K.IsConcept E ∧ ssubS C E ∧ ssubS E D :=
          Classical.byContradiction fun hno => hcov ⟨hC, hD, hss, fun E hE hCE hED => by
            by_cases hEC : E = C
            · exact Or.inl hEC
            · by_cases hED' : E = D
              · exact Or.inr hED'
              · exact False.elim (hno ⟨E, hE, ⟨hCE, fun h => hEC h.symm⟩, ⟨hED, hED'⟩⟩)⟩
        rcases hex with ⟨E, hE, hCE, hED⟩
        have hlt1 := card_lt_of_ssub hCE
        have hlt2 := card_lt_of_ssub hED
        rcases ih C E hC hE hCE (by omega) with ⟨m₁, s₁, hm₁, hs₁0, hs₁m, hs₁c, hs₁cov⟩
        rcases ih E D hE hD hED (by omega) with ⟨m₂, s₂, hm₂, hs₂0, hs₂m, hs₂c, hs₂cov⟩
        refine ⟨m₁ + m₂, fun i =>
          if h : i.val ≤ m₁ then s₁ ⟨i.val, Nat.lt_succ_of_le h⟩
          else s₂ ⟨i.val - m₁, by omega⟩, by omega, ?_, ?_, ?_, ?_⟩
        · exact hs₁0
        · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : m₁ + m₂ - m₁ = m₂ := by omega
          simpa [hsub] using hs₂m
        · intro i
          by_cases hi : i.val ≤ m₁
          · simp [hi, hs₁c]
          · simp [hi, hs₂c]
        · intro i
          by_cases hi1 : i.val < m₁
          · have hle1 : i.val ≤ m₁ := Nat.le_of_lt hi1
            have hle2 : i.val + 1 ≤ m₁ := hi1
            simp only [hle1, hle2, ↓reduceDIte]
            exact hs₁cov ⟨i.val, hi1⟩
          · by_cases hiEq : i.val = m₁
            · have hle1 : i.val ≤ m₁ := by omega
              have hnot2 : ¬ (i.val + 1 ≤ m₁) := by omega
              simp only [hle1, hnot2, ↓reduceDIte]
              have hsub1 : (⟨i.val, Nat.lt_succ_of_le hle1⟩ : Fin (m₁ + 1)) =
                  ⟨m₁, Nat.lt_succ_self m₁⟩ := Fin.ext hiEq
              have hsub2 : i.val + 1 - m₁ = 1 := by omega
              rw [hsub1, hs₁m, ← hs₂0]
              simpa [hsub2] using hs₂cov ⟨0, by omega⟩
            · have hnot1 : ¬ (i.val ≤ m₁) := by omega
              have hnot2 : ¬ (i.val + 1 ≤ m₁) := by omega
              simp only [hnot1, hnot2, ↓reduceDIte]
              have hlt : i.val - m₁ < m₂ := by omega
              have hsub : i.val + 1 - m₁ = (i.val - m₁) + 1 := by omega
              simpa [hsub] using hs₂cov ⟨i.val - m₁, hlt⟩
  have refineChain : ∀ (k : Nat) (ch : Fin (k + 1) → SetF v), K.StrictChain k ch →
      ∃ (m : Nat) (seg : Fin (m + 1) → SetF v), k ≤ m ∧
        seg ⟨0, Nat.zero_lt_succ m⟩ = ch ⟨0, Nat.zero_lt_succ k⟩ ∧
        seg ⟨m, Nat.lt_succ_self m⟩ = ch ⟨k, Nat.lt_succ_self k⟩ ∧
        (∀ i, K.IsConcept (seg i)) ∧
        (∀ i : Fin m, K.Covers (seg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                               (seg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
    intro k
    induction k with
    | zero =>
      intro ch hch
      refine ⟨0, ch, Nat.le_refl 0, rfl, rfl, hch.1, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro ch hch
      let ch' : Fin (k + 1) → SetF v := fun i => ch ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hch' : K.StrictChain k ch' :=
        ⟨fun i => hch.1 _, fun i => hch.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩
      rcases ih ch' hch' with ⟨m₁, s₁, hm₁, hs₁0, hs₁m, hs₁c, hs₁cov⟩
      have hstep := hch.2 ⟨k, Nat.lt_succ_self k⟩
      rcases refineGap v _ _ (hch.1 _) (hch.1 _) hstep (by
        have hle := card_le_of_sub (A := ch ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) (B := fullS)
          (fun _ _ => rfl)
        rw [card_full] at hle; dsimp only; omega) with ⟨m₂, s₂, hm₂, hs₂0, hs₂m, hs₂c, hs₂cov⟩
      refine ⟨m₁ + m₂, fun i =>
        if h : i.val ≤ m₁ then s₁ ⟨i.val, Nat.lt_succ_of_le h⟩
        else s₂ ⟨i.val - m₁, by omega⟩, by omega, ?_, ?_, ?_, ?_⟩
      · exact hs₁0
      · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : m₁ + m₂ - m₁ = m₂ := by omega
        simpa [hsub] using hs₂m
      · intro i
        by_cases hi : i.val ≤ m₁
        · simp [hi, hs₁c]
        · simp [hi, hs₂c]
      · intro i
        by_cases hi1 : i.val < m₁
        · have hle1 : i.val ≤ m₁ := Nat.le_of_lt hi1
          have hle2 : i.val + 1 ≤ m₁ := hi1
          simp only [hle1, hle2, ↓reduceDIte]
          exact hs₁cov ⟨i.val, hi1⟩
        · by_cases hiEq : i.val = m₁
          · have hle1 : i.val ≤ m₁ := by omega
            have hnot2 : ¬ (i.val + 1 ≤ m₁) := by omega
            simp only [hle1, hnot2, ↓reduceDIte]
            have hsub1 : (⟨i.val, Nat.lt_succ_of_le hle1⟩ : Fin (m₁ + 1)) =
                ⟨m₁, Nat.lt_succ_self m₁⟩ := Fin.ext hiEq
            have hsub2 : i.val + 1 - m₁ = 1 := by omega
            rw [hsub1, hs₁m]
            have hlink : ch' ⟨k, Nat.lt_succ_self k⟩ = s₂ ⟨0, Nat.zero_lt_succ m₂⟩ := hs₂0.symm
            rw [hlink]
            simpa [hsub2] using hs₂cov ⟨0, by omega⟩
          · have hnot1 : ¬ (i.val ≤ m₁) := by omega
            have hnot2 : ¬ (i.val + 1 ≤ m₁) := by omega
            simp only [hnot1, hnot2, ↓reduceDIte]
            have hlt : i.val - m₁ < m₂ := by omega
            have hsub : i.val + 1 - m₁ = (i.val - m₁) + 1 := by omega
            simpa [hsub] using hs₂cov ⟨i.val - m₁, hlt⟩
  intro k ch hch
  rcases refineChain k ch hch with ⟨m, seg, hkm, _, _, hsegc, hsegcov⟩
  have hbot_sub : subS (K.cl emptyS) (seg ⟨0, Nat.zero_lt_succ m⟩) := by
    rw [← hsegc ⟨0, Nat.zero_lt_succ m⟩]; exact K.cl_mono (fun _ h => by simp [emptyS] at h)
  have ⟨m1, s1, hm1, hs10, hs1m, hs1c, hs1cov⟩ :
      ∃ (m1 : Nat) (s1 : Fin (m1 + 1) → SetF v), m ≤ m1 ∧
        s1 ⟨0, Nat.zero_lt_succ m1⟩ = K.cl emptyS ∧
        s1 ⟨m1, Nat.lt_succ_self m1⟩ = seg ⟨m, Nat.lt_succ_self m⟩ ∧
        (∀ i, K.IsConcept (s1 i)) ∧
        (∀ i : Fin m1, K.Covers (s1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                (s1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
    by_cases hEq : K.cl emptyS = seg ⟨0, Nat.zero_lt_succ m⟩
    · exact ⟨m, seg, Nat.le_refl m, hEq.symm, rfl, hsegc, hsegcov⟩
    · rcases refineGap v (K.cl emptyS) (seg ⟨0, Nat.zero_lt_succ m⟩)
        (K.isConcept_cl emptyS) (hsegc _) ⟨hbot_sub, hEq⟩
        (by have hle := card_le_of_sub (A := seg ⟨0, Nat.zero_lt_succ m⟩) (B := fullS)
              (fun _ _ => rfl); rw [card_full] at hle; omega) with
        ⟨mb, sb, hmb, hsb0, hsbm, hsbc, hsbcov⟩
      refine ⟨mb + m, fun i =>
        if h : i.val ≤ mb then sb ⟨i.val, Nat.lt_succ_of_le h⟩
        else seg ⟨i.val - mb, by omega⟩, by omega, ?_, ?_, ?_, ?_⟩
      · exact hsb0
      · by_cases hm0 : m = 0
        · subst hm0; simp [hsbm]
        · have hnot : ¬ (mb + m ≤ mb) := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : mb + m - mb = m := by omega
          simp [hsub]
      · intro i; by_cases hi : i.val ≤ mb <;> simp [hi, hsbc, hsegc]
      · intro i
        by_cases hi1 : i.val < mb
        · have h1 : i.val ≤ mb := Nat.le_of_lt hi1
          have h2 : i.val + 1 ≤ mb := hi1
          simp only [h1, h2, ↓reduceDIte]; exact hsbcov ⟨i.val, hi1⟩
        · by_cases hiEq : i.val = mb
          · have h1 : i.val ≤ mb := by omega
            have h2 : ¬ (i.val + 1 ≤ mb) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hf : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (mb + 1)) =
                ⟨mb, Nat.lt_succ_self mb⟩ := Fin.ext hiEq
            have hsub : i.val + 1 - mb = 1 := by omega
            rw [hf, hsbm]
            simpa [hsub] using hsegcov ⟨0, by omega⟩
          · have h1 : ¬ (i.val ≤ mb) := by omega
            have h2 : ¬ (i.val + 1 ≤ mb) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hsub : i.val + 1 - mb = (i.val - mb) + 1 := by omega
            simpa [hsub] using hsegcov ⟨i.val - mb, by omega⟩
  by_cases hEq : s1 ⟨m1, Nat.lt_succ_self m1⟩ = fullS
  · exact ⟨m1, s1, Nat.le_trans hkm hm1, ⟨hs1c, hs10, hEq, hs1cov⟩⟩
  · have htop_sub : subS (s1 ⟨m1, Nat.lt_succ_self m1⟩) fullS := fun _ _ => rfl
    rcases refineGap v (s1 ⟨m1, Nat.lt_succ_self m1⟩) fullS
      (hs1c _) K.isConcept_full ⟨htop_sub, hEq⟩ (by rw [card_full]; omega) with
      ⟨mt, st, hmt, hst0, hstm, hstc, hstcov⟩
    refine ⟨m1 + mt, fun i =>
      if h : i.val ≤ m1 then s1 ⟨i.val, Nat.lt_succ_of_le h⟩
      else st ⟨i.val - m1, by omega⟩, by omega, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i; by_cases hi : i.val ≤ m1 <;> simp [hi, hs1c, hstc]
    · exact hs10
    · have hnot : ¬ (m1 + mt ≤ m1) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : m1 + mt - m1 = mt := by omega
      simpa [hsub] using hstm
    · intro i
      by_cases hi1 : i.val < m1
      · have h1 : i.val ≤ m1 := Nat.le_of_lt hi1
        have h2 : i.val + 1 ≤ m1 := hi1
        simp only [h1, h2, ↓reduceDIte]; exact hs1cov ⟨i.val, hi1⟩
      · by_cases hiEq : i.val = m1
        · have h1 : i.val ≤ m1 := by omega
          have h2 : ¬ (i.val + 1 ≤ m1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hf : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (m1 + 1)) =
              ⟨m1, Nat.lt_succ_self m1⟩ := Fin.ext hiEq
          have hsub : i.val + 1 - m1 = 1 := by omega
          rw [hf, ← hst0]
          simpa [hsub] using hstcov ⟨0, by omega⟩
        · have h1 : ¬ (i.val ≤ m1) := by omega
          have h2 : ¬ (i.val + 1 ≤ m1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hsub : i.val + 1 - m1 = (i.val - m1) + 1 := by omega
          simpa [hsub] using hstcov ⟨i.val - m1, by omega⟩

-- General Rank-Function Grading & Modularity Theorems

theorem strictChain_len_le_of_rank {v : Nat} (K : SymCtx v) {H : Nat} (rk : SetF v → Nat)
    (hbound : ∀ C, K.IsConcept C → rk C ≤ H)
    (hmono : ∀ C D, K.IsConcept C → K.IsConcept D → ssubS C D → rk C < rk D)
    {k : Nat} {ch : Fin (k + 1) → SetF v} (hch : K.StrictChain k ch) : k ≤ H := by
  have hstep : ∀ (j : Nat) (hj : j ≤ k), j ≤ rk (ch ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      have h1 := ih hj'
      have h2 := hmono _ _ (hch.1 _) (hch.1 _) (hch.2 ⟨j, hj⟩)
      dsimp only at h2
      omega
  have hk := hstep k (Nat.le_refl k)
  have hb := hbound _ (hch.1 ⟨k, Nat.lt_succ_self k⟩)
  omega

theorem maximalChain_len_eq_of_rank {v : Nat} (K : SymCtx v) {H : Nat} (rk : SetF v → Nat)
    (hbot : rk (K.cl emptyS) = 0)
    (htop : rk fullS = H)
    (hstep : ∀ C D, K.IsConcept C → K.IsConcept D → K.Covers C D → rk D = rk C + 1)
    {k : Nat} {ch : Fin (k + 1) → SetF v} (hch : K.MaximalChain k ch) : k = H := by
  have hind : ∀ (j : Nat) (hj : j ≤ k), rk (ch ⟨j, Nat.lt_succ_of_le hj⟩) = j := by
    intro j
    induction j with
    | zero => intro _; rw [hch.2.1, hbot]
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hstep _ _ (hch.1 _) (hch.1 _) (hch.2.2.2 ⟨j, hj⟩)
      dsimp only at h2
      omega
  have hk := hind k (Nat.le_refl k)
  rw [hch.2.2.1, htop] at hk
  exact hk.symm

theorem isModular_of_rank_modular {v : Nat} (K : SymCtx v) (rk : SetF v → Nat)
    (hmono : ∀ C D, K.IsConcept C → K.IsConcept D → ssubS C D → rk C < rk D)
    (hmod : ∀ C D, K.IsConcept C → K.IsConcept D →
      rk (K.meet C D) + rk (K.join C D) = rk C + rk D) :
    K.IsModular := by
  intro X Y Z hX hY hZ hXZ
  have hA : K.IsConcept (K.join X (K.meet Y Z)) := K.isConcept_join X (K.meet Y Z)
  have hB : K.IsConcept (K.meet (K.join X Y) Z) := K.isConcept_inter (K.isConcept_join X Y) hZ
  have hAB : subS (K.join X (K.meet Y Z)) (K.meet (K.join X Y) Z) := by
    apply K.join_le hB
    · exact K.le_meet (K.left_le_join X Y) hXZ
    · exact K.le_meet (subS_trans (K.meet_le_left Y Z) (K.right_le_join X Y))
        (K.meet_le_right Y Z)
  have h1 := hmod X (K.meet Y Z) hX (K.isConcept_inter hY hZ)
  have h2 := hmod (K.join X Y) Z (K.isConcept_join X Y) hZ
  have h3 := hmod X Y hX hY
  have h4 := hmod Y Z hY hZ
  have hm_eq : K.meet X (K.meet Y Z) = K.meet X Y := by
    apply subS_antisymm
    · exact K.le_meet (K.meet_le_left _ _) (subS_trans (K.meet_le_right _ _) (K.meet_le_left Y Z))
    · exact K.le_meet (K.meet_le_left X Y)
        (K.le_meet (K.meet_le_right X Y) (subS_trans (K.meet_le_left X Y) hXZ))
  have hj_eq : K.join (K.join X Y) Z = K.join Y Z := by
    apply subS_antisymm
    · exact K.join_le (K.isConcept_join Y Z)
        (K.join_le (K.isConcept_join Y Z) (subS_trans hXZ (K.right_le_join Y Z)) (K.left_le_join Y Z))
        (K.right_le_join Y Z)
    · exact K.join_le (K.isConcept_join _ Z)
        (subS_trans (K.right_le_join X Y) (K.left_le_join _ Z))
        (K.right_le_join _ Z)
  rw [hm_eq] at h1
  rw [hj_eq] at h2
  have hrk : rk (K.join X (K.meet Y Z)) = rk (K.meet (K.join X Y) Z) := by omega
  exact Classical.byContradiction fun hne => by
    have hlt := hmono _ _ hA hB ⟨hAB, hne⟩
    omega

end SymCtx

-- ============================================================================
-- Section 1B: Mathlib Bridges (`Concept`, `IsModularLattice`, `SimpleGraph.IsSRGWith`)
-- ============================================================================

theorem listSum_eq_sum_map {α : Type} (f : α → Nat) (l : List α) :
    listSum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [listSum, ih]

theorem card_eq_finset_card {n : Nat} (A : SetF n) :
    card A = (Finset.univ.filter (fun x : Fin n => A x = true)).card := by
  rw [card, finSum, listSum_eq_sum_map, Finset.card_filter, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro x _
  cases h : A x <;> simp

namespace SymCtx

/-- The reflexive symmetric incidence relation of `K` as a `Prop`-valued binary relation. -/
def Rel {v : Nat} (K : SymCtx v) (x y : Fin v) : Prop := K.perp x y = true

/-- The subtype of closed extents of `K` (formal concepts represented by their extent). -/
abbrev ClosedConcept {v : Nat} (K : SymCtx v) := { C : SetF v // K.IsConcept C }

instance instPartialOrderClosedConcept {v : Nat} (K : SymCtx v) :
    PartialOrder (ClosedConcept K) where
  le c d := subS c.1 d.1
  le_refl c := subS_refl c.1
  le_trans _ _ _ := subS_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (subS_antisymm h1 h2)

instance instLatticeClosedConcept {v : Nat} (K : SymCtx v) :
    Lattice (ClosedConcept K) where
  sup c d := ⟨K.join c.1 d.1, K.isConcept_join c.1 d.1⟩
  le_sup_left c d := K.left_le_join c.1 d.1
  le_sup_right c d := K.right_le_join c.1 d.1
  sup_le _ _ c h1 h2 := K.join_le c.2 h1 h2
  inf c d := ⟨K.meet c.1 d.1, K.isConcept_meet c.2 d.2⟩
  inf_le_left c d := K.meet_le_left c.1 d.1
  inf_le_right c d := K.meet_le_right c.1 d.1
  le_inf _ _ _ h1 h2 := K.le_meet h1 h2

instance instBoundedOrderClosedConcept {v : Nat} (K : SymCtx v) :
    BoundedOrder (ClosedConcept K) where
  top := ⟨fullS, K.isConcept_full⟩
  le_top _ _ _ := rfl
  bot := ⟨K.cl emptyS, K.isConcept_cl emptyS⟩
  bot_le c := by
    change subS (K.cl emptyS) c.1
    rw [← c.2]
    exact K.cl_mono (fun _ h => by simp [emptyS] at h)

/-- Explicit order isomorphism between `ClosedConcept K` and Mathlib's native
    `Concept (Fin v) (Fin v) K.Rel` (`Mathlib.Order.Concept`). -/
noncomputable def conceptOrderIso {v : Nat} (K : SymCtx v) :
    ClosedConcept K ≃o Concept (Fin v) (Fin v) K.Rel where
  toFun c :=
    { extent := { x | c.1 x = true }
      intent := { y | K.perpOf c.1 y = true }
      upperPolar_extent := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_upperPolar_iff, SymCtx.perpOf_iff, Rel]
      lowerPolar_intent := by
        ext x
        simp only [Set.mem_ofPred_eq, mem_lowerPolar_iff, Rel]
        have hc : K.perpOf (K.perpOf c.1) x = c.1 x := congrFun c.2 x
        rw [← hc, SymCtx.perpOf_iff]
        constructor
        · intro h y hy; rw [K.symm]; exact h hy
        · intro h y hy; rw [K.symm]; exact h y hy }
  invFun c :=
    ⟨fun x => @decide (x ∈ c.extent) (Classical.propDecidable _), by
      apply setF_ext; intro x
      rw [cl, perpOf_iff]
      have hdec : ∀ (p : Prop), @decide p (Classical.propDecidable p) = true ↔ p :=
        fun p => @decide_eq_true_iff p (Classical.propDecidable p)
      rw [hdec]
      have hintent : ∀ y, K.perpOf (fun z => @decide (z ∈ c.extent) (Classical.propDecidable _)) y = true ↔
          y ∈ c.intent := by
        intro y
        rw [perpOf_iff, ← c.upperPolar_extent, mem_upperPolar_iff]
        constructor
        · intro h z hz; exact h z ((hdec _).mpr hz)
        · intro h z hz; exact h ((hdec _).mp hz)
      have hlow : x ∈ c.extent ↔ ∀ ⦃y⦄, y ∈ c.intent → K.Rel x y := by
        rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
      rw [hlow]
      constructor
      · intro h y hy; change K.perp x y = true; rw [K.symm]; exact h y ((hintent y).mpr hy)
      · intro h y hy; rw [K.symm]; exact h ((hintent y).mp hy)⟩
  left_inv c := by
    apply Subtype.ext; apply setF_ext; intro x
    change (@decide (c.1 x = true) (Classical.propDecidable _)) = true ↔ c.1 x = true
    exact @decide_eq_true_iff (c.1 x = true) (Classical.propDecidable _)
  right_inv c := by
    apply Concept.ext; ext x
    change (@decide (x ∈ c.extent) (Classical.propDecidable _)) = true ↔ x ∈ c.extent
    exact @decide_eq_true_iff (x ∈ c.extent) (Classical.propDecidable _)
  map_rel_iff' := by
    intro c d
    change { x | c.1 x = true } ⊆ { x | d.1 x = true } ↔ subS c.1 d.1
    rfl

theorem covers_iff_covBy {v : Nat} (K : SymCtx v) (c d : ClosedConcept K) :
    K.Covers c.1 d.1 ↔ K.conceptOrderIso c ⋖ K.conceptOrderIso d := by
  let e := K.conceptOrderIso
  constructor
  · rintro ⟨_, _, ⟨hsub, hne⟩, hcov⟩
    have hlt : c < d := lt_of_le_of_ne hsub (fun h => hne (congrArg Subtype.val h))
    refine ⟨e.strictMono hlt, fun z hcz hzd => ?_⟩
    have h1 : c < e.symm z := by
      have : e c < e (e.symm z) := by simpa using hcz
      exact e.lt_iff_lt.mp this
    have h2 : e.symm z < d := by
      have : e (e.symm z) < e d := by simpa using hzd
      exact e.lt_iff_lt.mp this
    rcases hcov (e.symm z).1 (e.symm z).2 (le_of_lt h1) (le_of_lt h2) with hEq | hEq
    · exact ne_of_lt h1 (Subtype.ext hEq.symm)
    · exact ne_of_lt h2 (Subtype.ext hEq)
  · rintro ⟨hlt, hcov⟩
    have hlt_cd : c < d := e.lt_iff_lt.mp hlt
    refine ⟨c.2, d.2, ⟨le_of_lt hlt_cd, fun hEq => ne_of_lt hlt_cd (Subtype.ext hEq)⟩,
      fun E hE hCE hED => ?_⟩
    let eE : ClosedConcept K := ⟨E, hE⟩
    by_cases h1 : E = c.1
    · exact Or.inl h1
    · by_cases h2 : E = d.1
      · exact Or.inr h2
      · exfalso
        have hlt1 : c < eE := lt_of_le_of_ne hCE (fun h => h1 (congrArg Subtype.val h).symm)
        have hlt2 : eE < d := lt_of_le_of_ne hED (fun h => h2 (congrArg Subtype.val h))
        exact hcov (e.strictMono hlt1) (e.strictMono hlt2)

/-- Mathlib `Fintype` instance on `Concept (Fin v) (Fin v) K.Rel` transferred via `conceptOrderIso`. -/
noncomputable instance instFintypeConcept {v : Nat} (K : SymCtx v) :
    Fintype (Concept (Fin v) (Fin v) K.Rel) := by
  classical
  exact Fintype.ofEquiv (ClosedConcept K) K.conceptOrderIso.toEquiv

/-- Exact equivalence between combinatorial `HasConceptCount N` and Mathlib's `Fintype.card`. -/
theorem hasConceptCount_iff_fintype_card {v : Nat} (K : SymCtx v) (N : Nat) :
    K.HasConceptCount N ↔ Fintype.card (Concept (Fin v) (Fin v) K.Rel) = N := by
  classical
  have hcard_iso : Fintype.card (Concept (Fin v) (Fin v) K.Rel) =
      Fintype.card (ClosedConcept K) := by
    exact Fintype.card_congr K.conceptOrderIso.toEquiv.symm
  rw [hcard_iso]
  constructor
  · rintro ⟨L, hnd, hlen, hiff⟩
    have hsub : Fintype.card (ClosedConcept K) = L.length := by
      have hfinset : (Finset.univ : Finset (ClosedConcept K)).card = L.toFinset.card := by
        apply Finset.card_bij (fun c _ => c.1)
        · intro c _; exact List.mem_toFinset.mpr ((hiff c.1).mpr c.2)
        · intro c₁ _ c₂ _ hEq; exact Subtype.ext hEq
        · intro C hC
          have hC' : K.IsConcept C := (hiff C).mp (List.mem_toFinset.mp hC)
          exact ⟨⟨C, hC'⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_univ, hfinset, List.toFinset_card_of_nodup hnd]
    exact hsub.trans hlen
  · intro hcard
    rcases K.hasConceptCount_exists with ⟨M, L, hnd, hlen, hiff⟩
    have hM : Fintype.card (ClosedConcept K) = M := by
      have hfinset : (Finset.univ : Finset (ClosedConcept K)).card = L.toFinset.card := by
        apply Finset.card_bij (fun c _ => c.1)
        · intro c _; exact List.mem_toFinset.mpr ((hiff c.1).mpr c.2)
        · intro c₁ _ c₂ _ hEq; exact Subtype.ext hEq
        · intro C hC
          have hC' : K.IsConcept C := (hiff C).mp (List.mem_toFinset.mp hC)
          exact ⟨⟨C, hC'⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_univ, hfinset, List.toFinset_card_of_nodup hnd, hlen]
    exact ⟨L, hnd, hlen.trans (hM.symm.trans hcard), hiff⟩

theorem conceptOrderIso_map_inf {v : Nat} (K : SymCtx v) (c d : ClosedConcept K) :
    K.conceptOrderIso (c ⊓ d) = K.conceptOrderIso c ⊓ K.conceptOrderIso d :=
  OrderIso.map_inf K.conceptOrderIso c d

theorem conceptOrderIso_map_sup {v : Nat} (K : SymCtx v) (c d : ClosedConcept K) :
    K.conceptOrderIso (c ⊔ d) = K.conceptOrderIso c ⊔ K.conceptOrderIso d :=
  OrderIso.map_sup K.conceptOrderIso c d

/-- Bridge between `SymCtx.IsModular` and Mathlib's `IsModularLattice` on `Concept`. -/
theorem isModular_iff_isModularLattice {v : Nat} (K : SymCtx v) :
    K.IsModular ↔ IsModularLattice (Concept (Fin v) (Fin v) K.Rel) := by
  constructor
  · intro hM
    refine ⟨fun {x} y {z} hxz => ?_⟩
    let cx := K.conceptOrderIso.symm x
    let cy := K.conceptOrderIso.symm y
    let cz := K.conceptOrderIso.symm z
    have hcxz : subS cx.1 cz.1 := by
      have : K.conceptOrderIso cx ≤ K.conceptOrderIso cz := by simpa [cx, cz] using hxz
      exact K.conceptOrderIso.le_iff_le.mp this
    have heq : (cx ⊔ (cy ⊓ cz)) = ((cx ⊔ cy) ⊓ cz) :=
      Subtype.ext (hM cx.1 cy.1 cz.1 cx.2 cy.2 cz.2 hcxz)
    have hmap : K.conceptOrderIso ((cx ⊔ cy) ⊓ cz) = K.conceptOrderIso (cx ⊔ (cy ⊓ cz)) :=
      congrArg K.conceptOrderIso heq.symm
    rw [K.conceptOrderIso_map_inf, K.conceptOrderIso_map_sup,
        K.conceptOrderIso_map_sup, K.conceptOrderIso_map_inf] at hmap
    simp only [cx, cy, cz, OrderIso.apply_symm_apply] at hmap
    exact le_of_eq hmap
  · intro hML X Y Z hX hY hZ hXZ
    let cx : ClosedConcept K := ⟨X, hX⟩
    let cy : ClosedConcept K := ⟨Y, hY⟩
    let cz : ClosedConcept K := ⟨Z, hZ⟩
    have hle1 : (K.conceptOrderIso cx ⊔ K.conceptOrderIso cy) ⊓ K.conceptOrderIso cz ≤
        K.conceptOrderIso cx ⊔ (K.conceptOrderIso cy ⊓ K.conceptOrderIso cz) :=
      @sup_inf_le_assoc_of_le _ _ hML (K.conceptOrderIso cx) (K.conceptOrderIso cz)
        (K.conceptOrderIso cy) (K.conceptOrderIso.monotone hXZ)
    have hle2 : K.conceptOrderIso cx ⊔ (K.conceptOrderIso cy ⊓ K.conceptOrderIso cz) ≤
        (K.conceptOrderIso cx ⊔ K.conceptOrderIso cy) ⊓ K.conceptOrderIso cz := by
      apply sup_le
      · exact le_inf le_sup_left (K.conceptOrderIso.monotone hXZ)
      · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
    have heq : K.conceptOrderIso (cx ⊔ (cy ⊓ cz)) = K.conceptOrderIso ((cx ⊔ cy) ⊓ cz) := by
      rw [K.conceptOrderIso_map_sup, K.conceptOrderIso_map_inf,
          K.conceptOrderIso_map_inf, K.conceptOrderIso_map_sup]
      exact le_antisymm hle2 hle1
    exact congrArg Subtype.val (K.conceptOrderIso.injective heq)

/-- Bridge between `SymCtx.IsUpperSemimodular` and Mathlib's `IsUpperModularLattice`. -/
theorem isUpperSemimodular_iff_isUpperModularLattice {v : Nat} (K : SymCtx v) :
    K.IsUpperSemimodular ↔ IsUpperModularLattice (Concept (Fin v) (Fin v) K.Rel) := by
  constructor
  · intro hU
    refine ⟨fun {a b} hcov => ?_⟩
    let ca := K.conceptOrderIso.symm a
    let cb := K.conceptOrderIso.symm b
    have hcov1 : K.Covers (K.meet ca.1 cb.1) ca.1 := by
      have : K.conceptOrderIso (ca ⊓ cb) ⋖ K.conceptOrderIso ca := by
        rw [K.conceptOrderIso_map_inf]; simpa [ca, cb] using hcov
      exact (K.covers_iff_covBy (ca ⊓ cb) ca).mpr this
    have hcov2 : K.Covers cb.1 (K.join ca.1 cb.1) := hU ca.1 cb.1 ca.2 cb.2 hcov1
    have hcov3 : K.conceptOrderIso cb ⋖ K.conceptOrderIso (ca ⊔ cb) :=
      (K.covers_iff_covBy cb (ca ⊔ cb)).mp hcov2
    rw [K.conceptOrderIso_map_sup] at hcov3
    simpa [ca, cb] using hcov3
  · intro hUM X Y hX hY hcov
    let cx : ClosedConcept K := ⟨X, hX⟩
    let cy : ClosedConcept K := ⟨Y, hY⟩
    have hcov1 : K.conceptOrderIso cx ⊓ K.conceptOrderIso cy ⋖ K.conceptOrderIso cx := by
      rw [← K.conceptOrderIso_map_inf]
      exact (K.covers_iff_covBy (cx ⊓ cy) cx).mp hcov
    have hcov2 : K.conceptOrderIso cy ⋖ K.conceptOrderIso cx ⊔ K.conceptOrderIso cy :=
      @covBy_sup_of_inf_covBy_left _ _ hUM _ _ hcov1
    rw [← K.conceptOrderIso_map_sup] at hcov2
    exact (K.covers_iff_covBy cy (cx ⊔ cy)).mpr hcov2

/-- Bridge between `SymCtx.IsLowerSemimodular` and Mathlib's `IsLowerModularLattice`. -/
theorem isLowerSemimodular_iff_isLowerModularLattice {v : Nat} (K : SymCtx v) :
    K.IsLowerSemimodular ↔ IsLowerModularLattice (Concept (Fin v) (Fin v) K.Rel) := by
  constructor
  · intro hL
    refine ⟨fun {a b} hcov => ?_⟩
    let ca := K.conceptOrderIso.symm a
    let cb := K.conceptOrderIso.symm b
    have hcov1 : K.Covers ca.1 (K.join ca.1 cb.1) := by
      have : K.conceptOrderIso ca ⋖ K.conceptOrderIso (ca ⊔ cb) := by
        rw [K.conceptOrderIso_map_sup]; simpa [ca, cb] using hcov
      exact (K.covers_iff_covBy ca (ca ⊔ cb)).mpr this
    have hcov2 : K.Covers (K.meet ca.1 cb.1) cb.1 := hL ca.1 cb.1 ca.2 cb.2 hcov1
    have hcov3 : K.conceptOrderIso (ca ⊓ cb) ⋖ K.conceptOrderIso cb :=
      (K.covers_iff_covBy (ca ⊓ cb) cb).mp hcov2
    rw [K.conceptOrderIso_map_inf] at hcov3
    simpa [ca, cb] using hcov3
  · intro hLM X Y hX hY hcov
    let cx : ClosedConcept K := ⟨X, hX⟩
    let cy : ClosedConcept K := ⟨Y, hY⟩
    have hcov1 : K.conceptOrderIso cx ⋖ K.conceptOrderIso cx ⊔ K.conceptOrderIso cy := by
      rw [← K.conceptOrderIso_map_sup]
      exact (K.covers_iff_covBy cx (cx ⊔ cy)).mp hcov
    have hcov2 : K.conceptOrderIso cx ⊓ K.conceptOrderIso cy ⋖ K.conceptOrderIso cy :=
      @inf_covBy_of_covBy_sup_left _ _ hLM _ _ hcov1
    rw [← K.conceptOrderIso_map_inf] at hcov2
    exact (K.covers_iff_covBy (cx ⊓ cy) cy).mpr hcov2

/-- The collinearity simple graph of `K`, removing diagonal loops from `K.perp`. -/
def toSimpleGraph {v : Nat} (K : SymCtx v) : SimpleGraph (Fin v) where
  Adj x y := x ≠ y ∧ K.perp x y = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [K.symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelToSimpleGraph {v : Nat} (K : SymCtx v) :
    DecidableRel K.toSimpleGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ K.perp x y = true))

/-- Exact equivalence between `SymCtx.IsSRG` and Mathlib's `SimpleGraph.IsSRGWith`. -/
theorem isSRG_iff_isSRGWith {v : Nat} (K : SymCtx v) (k lam mu : Nat) :
    K.IsSRG k lam mu ↔ K.toSimpleGraph.IsSRGWith v k lam mu := by
  have hdeg : ∀ x : Fin v,
      K.toSimpleGraph.degree x = card (fun y => K.perp x y && decide (y ≠ x)) := by
    intro x
    rw [SimpleGraph.degree, card_eq_finset_card]
    apply congrArg Finset.card
    apply Finset.ext; intro y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq, toSimpleGraph]
    exact ⟨fun ⟨hne, hp⟩ => ⟨hp, hne.symm⟩, fun ⟨hp, hne⟩ => ⟨hne.symm, hp⟩⟩
  have hcomm : ∀ x y : Fin v,
      Fintype.card (K.toSimpleGraph.commonNeighbors x y) =
      card (fun z => K.perp x z && K.perp y z && decide (z ≠ x) && decide (z ≠ y)) := by
    intro x y
    rw [card_eq_finset_card, ← Set.toFinset_card]
    apply congrArg Finset.card
    apply Finset.ext; intro z
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq, toSimpleGraph]
    constructor
    · rintro ⟨⟨hxz, hpxz⟩, ⟨hyz, hpyz⟩⟩
      exact ⟨⟨⟨hpxz, hpyz⟩, hxz.symm⟩, hyz.symm⟩
    · rintro ⟨⟨⟨hpxz, hpyz⟩, hzx⟩, hzy⟩
      exact ⟨⟨hzx.symm, hpxz⟩, ⟨hzy.symm, hpyz⟩⟩
  have hcomm_nc : ∀ x y : Fin v, K.perp x y = false →
      Fintype.card (K.toSimpleGraph.commonNeighbors x y) =
      card (fun z => K.perp x z && K.perp y z) := by
    intro x y hnc
    rw [hcomm x y]
    apply card_congr; intro z
    cases hx : K.perp x z <;> cases hy : K.perp y z <;> simp only [Bool.false_and, Bool.true_and]
    have hzx : z ≠ x := by
      intro h; subst h; rw [K.symm, hnc] at hy; cases hy
    have hzy : z ≠ y := by
      intro h; subst h; rw [hnc] at hx; cases hx
    simp [hzx, hzy]
  constructor
  · rintro ⟨hk, hlam, hmu⟩
    refine ⟨Fintype.card_fin v, fun x => ?_, fun x y hadj => ?_, fun x y hne hna => ?_⟩
    · rw [hdeg x]; exact hk x
    · rw [hcomm x y]; exact hlam x y hadj.1 hadj.2
    · have hnc : K.perp x y = false := by
        cases h : K.perp x y
        · rfl
        · exact False.elim (hna ⟨hne, h⟩)
      rw [hcomm_nc x y hnc]; exact hmu x y hnc
  · intro hsrg
    refine ⟨fun x => ?_, fun x y hne hp => ?_, fun x y hnc => ?_⟩
    · rw [← hdeg x]; exact hsrg.regular x
    · rw [← hcomm x y]; exact hsrg.of_adj x y ⟨hne, hp⟩
    · have hne : x ≠ y := by
        intro h; subst h; rw [K.refl] at hnc; cases hnc
      have hna : ¬ K.toSimpleGraph.Adj x y := fun h => by
        have h2 : K.perp x y = true := h.2
        rw [hnc] at h2; cases h2
      rw [← hcomm_nc x y hnc]; exact hsrg.of_not_adj hne hna

end SymCtx

-- ============================================================================
-- Section 2: Finite Generalized Quadrangles `GQ(s, t)` (Theorems 1 & 2)
-- ============================================================================

structure FinGQ (v b s t : Nat) where
  hs : 1 ≤ s
  ht : 1 ≤ t
  hv : 0 < v
  inc : Fin v → Fin b → Bool
  line_size : ∀ L, card (fun p => inc p L) = s + 1
  point_degree : ∀ p, card (fun L => inc p L) = t + 1
  unique_line : ∀ p q L₁ L₂, p ≠ q →
    inc p L₁ = true → inc q L₁ = true → inc p L₂ = true → inc q L₂ = true → L₁ = L₂
  gq_axiom : ∀ p L, inc p L = false →
    ∃ q, inc q L = true ∧ (∃ M, inc p M = true ∧ inc q M = true) ∧
      ∀ q', inc q' L = true → (∃ M, inc p M = true ∧ inc q' M = true) → q' = q

namespace FinGQ

def lineSet {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b) : SetF v := fun p => Q.inc p L

def perp {v b s t : Nat} (Q : FinGQ v b s t) (p q : Fin v) : Bool :=
  decide (p = q ∨ ∃ L, Q.inc p L = true ∧ Q.inc q L = true)

theorem perp_iff {v b s t : Nat} (Q : FinGQ v b s t) (p q : Fin v) :
    Q.perp p q = true ↔ p = q ∨ ∃ L, Q.inc p L = true ∧ Q.inc q L = true := by
  simp [perp]

theorem perp_refl {v b s t : Nat} (Q : FinGQ v b s t) (p : Fin v) : Q.perp p p = true := by
  rw [perp_iff]; exact Or.inl rfl

theorem perp_symm {v b s t : Nat} (Q : FinGQ v b s t) (p q : Fin v) :
    Q.perp p q = Q.perp q p := by
  cases h1 : Q.perp p q
  · cases h2 : Q.perp q p
    · rfl
    · rw [perp_iff] at h2
      have h3 : Q.perp p q = true := by
        rw [perp_iff]
        rcases h2 with rfl | ⟨L, hq, hp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨L, hp, hq⟩
      rw [h1] at h3; cases h3
  · rw [perp_iff] at h1
    symm; rw [perp_iff]
    rcases h1 with rfl | ⟨L, hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨L, hq, hp⟩

def toSymCtx {v b s t : Nat} (Q : FinGQ v b s t) : SymCtx v where
  perp := Q.perp
  refl := Q.perp_refl
  symm := Q.perp_symm

theorem hb_pos {v b s t : Nat} (Q : FinGQ v b s t) : 0 < b := by
  have p0 : Fin v := ⟨0, Q.hv⟩
  have hdeg := Q.point_degree p0
  have hpos : 0 < card (fun L => Q.inc p0 L) := by rw [hdeg]; have := Q.ht; omega
  rcases (card_pos_iff_exists _).mp hpos with ⟨L, _⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le L.val) L.isLt

theorem unique_pt_on_lines {v b s t : Nat} (Q : FinGQ v b s t)
    {p q : Fin v} {L₁ L₂ : Fin b} (hne : L₁ ≠ L₂)
    (hp1 : Q.inc p L₁ = true) (hp2 : Q.inc p L₂ = true)
    (hq1 : Q.inc q L₁ = true) (hq2 : Q.inc q L₂ = true) : p = q :=
  Classical.byContradiction fun hpq =>
    hne (Q.unique_line p q L₁ L₂ hpq hp1 hq1 hp2 hq2)

-- Point-Line Duality: `Q.dual : FinGQ b v t s`

def dual {v b s t : Nat} (Q : FinGQ v b s t) : FinGQ b v t s where
  hs := Q.ht
  ht := Q.hs
  hv := Q.hb_pos
  inc := fun L p => Q.inc p L
  line_size := Q.point_degree
  point_degree := Q.line_size
  unique_line := fun _ _ _ _ hne h1 h2 h3 h4 => Q.unique_pt_on_lines hne h1 h2 h3 h4
  gq_axiom := by
    intro L p hpL
    rcases Q.gq_axiom p L hpL with ⟨q, hqL, ⟨M, hpM, hqM⟩, huniq⟩
    refine ⟨M, hpM, ⟨q, hqL, hqM⟩, ?_⟩
    intro M' hpM' ⟨q', hq'L, hq'M'⟩
    have hq' : q' = q := huniq q' hq'L ⟨M', hpM', hq'M'⟩
    rw [hq'] at hq'M'
    have hpq : p ≠ q := fun hEq => by rw [hEq, hqL] at hpL; cases hpL
    exact Q.unique_line p q M' M hpq hpM' hq'M' hpM hqM

-- Exact point & line counts

theorem point_count {v b s t : Nat} (Q : FinGQ v b s t) : v = (s + 1) * (s * t + 1) := by
  have L0 : Fin b := ⟨0, Q.hb_pos⟩
  have hL0 : card (Q.lineSet L0) = s + 1 := Q.line_size L0
  have hproj : ∀ p : Fin v, Q.inc p L0 = false →
      card (fun q => Q.inc q L0 && Q.perp p q) = 1 := by
    intro p hp
    rcases Q.gq_axiom p L0 hp with ⟨q, hqL, ⟨M, hpM, hqM⟩, huniq⟩
    apply card_of_unique _ q
    · simp only [Bool.and_eq_true, hqL, true_and, perp_iff]
      exact Or.inr ⟨M, hpM, hqM⟩
    · intro q' hq'
      simp only [Bool.and_eq_true, perp_iff] at hq'
      rcases hq'.2 with rfl | ⟨M', hpM', hq'M'⟩
      · rw [hq'.1] at hp; cases hp
      · exact huniq q' hq'.1 ⟨M', hpM', hq'M'⟩
  have hfiber : ∀ q : Fin v, Q.inc q L0 = true →
      card (fun p => !Q.inc p L0 && Q.perp p q) = s * t := by
    intro q hqL0
    have hsum1 : finSum (fun p => finSum (fun M =>
        if Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true then 1 else 0)) =
        card (fun p => !Q.inc p L0 && Q.perp p q) := by
      simp only [card]
      apply finSum_congr; intro p
      by_cases hp : Q.inc p L0 = false
      · by_cases hperp : Q.perp p q = true
        · have hpq : p ≠ q := fun hEq => by rw [hEq, hqL0] at hp; cases hp
          rw [perp_iff] at hperp
          rcases hperp with rfl | ⟨M0, hpM0, hqM0⟩
          · exact absurd rfl hpq
          · have hM0 : M0 ≠ L0 := fun hEq => by rw [hEq] at hpM0; rw [hpM0] at hp; cases hp
            have hterm : (fun M : Fin b =>
                if Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true then 1 else 0) =
                (fun M : Fin b => if M = M0 then 1 else 0) := by
              funext M
              by_cases hM : M = M0
              · subst hM; simp [hp, hM0, hpM0, hqM0]
              · have hno : ¬ (Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true) := by
                  rintro ⟨_, _, hpM, hqM⟩
                  exact hM (Q.unique_line p q M M0 hpq hpM hqM hpM0 hqM0)
                simp [hM, hno]
            rw [hterm, finSum_single]
            have hpq' : Q.perp p q = true := by rw [perp_iff]; exact Or.inr ⟨M0, hpM0, hqM0⟩
            simp [hp, hpq']
        · have hno : ∀ M, ¬ (Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true) := by
            rintro M ⟨_, _, hpM, hqM⟩
            exact hperp (by rw [perp_iff]; exact Or.inr ⟨M, hpM, hqM⟩)
          simp only [hno, ↓reduceIte]
          rw [finSum_const, Nat.mul_zero]
          have hpf : Q.perp p q = false := by
            cases h : Q.perp p q
            · rfl
            · exact absurd h hperp
          simp [hp, hpf]
      · have hpt : Q.inc p L0 = true := by
          cases h : Q.inc p L0
          · exact absurd h hp
          · rfl
        simp only [hpt, Bool.true_eq_false, false_and, ↓reduceIte]
        rw [finSum_const, Nat.mul_zero]; rfl
    have hsum2 : finSum (fun M => finSum (fun p =>
        if Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true then 1 else 0)) =
        t * s := by
      have hterm : ∀ M : Fin b,
          finSum (fun p => if Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true
            then 1 else 0) =
          if M ≠ L0 ∧ Q.inc q M = true then s else 0 := by
        intro M
        by_cases hM : M ≠ L0 ∧ Q.inc q M = true
        · rcases hM with ⟨hMne, hqM⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hMne, hqM⟩ h)]
          have heq : ∀ p : Fin v,
              (if Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true then 1 else 0) =
              cond (diffS (Q.lineSet M) (singleS q) p) 1 0 := by
            intro p
            simp only [diffS, lineSet, singleS]
            by_cases hpM : Q.inc p M = true
            · by_cases hpq : p = q
              · subst hpq; simp [hqL0, hpM, hMne]
              · have hpL0 : Q.inc p L0 = false := by
                  cases h : Q.inc p L0
                  · rfl
                  · exfalso; exact hMne (Q.unique_line p q M L0 hpq hpM hqM h hqL0)
                simp [hpM, hpq, hpL0, hMne, hqM]
            · have hpMf : Q.inc p M = false := by
                cases h : Q.inc p M
                · rfl
                · exact absurd h hpM
              simp [hpMf]
          rw [finSum_congr heq]
          have hsub : subS (singleS q) (Q.lineSet M) := fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hqM
          have hd := card_diff_add hsub
          have hMs : card (Q.lineSet M) = s + 1 := Q.line_size M
          rw [card_single, hMs] at hd
          change card (diffS (Q.lineSet M) (singleS q)) = s
          omega
        · simp only [hM, ↓reduceIte]
          have h0 : ∀ p, ¬ (Q.inc p L0 = false ∧ M ≠ L0 ∧ Q.inc p M = true ∧ Q.inc q M = true) := by
            rintro p ⟨_, h1, _, h2⟩; exact hM ⟨h1, h2⟩
          simp only [h0, ↓reduceIte, finSum_const, Nat.mul_zero]
      rw [finSum_congr hterm]
      have hcard : finSum (fun M => if M ≠ L0 ∧ Q.inc q M = true then s else 0) =
          card (diffS (fun M => Q.inc q M) (singleS L0)) * s := by
        rw [card, ← finSum_mul_const]
        apply finSum_congr; intro M
        simp only [diffS, singleS]
        by_cases h : M ≠ L0 ∧ Q.inc q M = true
        · simp [h.1, h.2]
        · by_cases hqM : Q.inc q M = true
          · have hML : M = L0 := Classical.byContradiction fun hne => h ⟨hne, hqM⟩
            subst hML; simp [hqM]
          · have hqMf : Q.inc q M = false := by
              cases h' : Q.inc q M
              · rfl
              · exact absurd h' hqM
            simp [hqMf]
      rw [hcard]
      have hsub : subS (singleS L0) (fun M => Q.inc q M) := fun z hz => by
        simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hqL0
      have hd := card_diff_add hsub
      rw [card_single, Q.point_degree q] at hd
      have ht_eq : card (diffS (fun M => Q.inc q M) (singleS L0)) = t := by omega
      rw [ht_eq]
    rw [← hsum1, finSum_swap, hsum2, Nat.mul_comm]
  have hcount1 : finSum (fun p => finSum (fun q =>
      if Q.inc p L0 = false ∧ Q.inc q L0 = true ∧ Q.perp p q = true then 1 else 0)) =
      card (complS (Q.lineSet L0)) := by
    simp only [card, complS, lineSet]
    apply finSum_congr; intro p
    cases hp : Q.inc p L0
    · simp only [Bool.not_false, Bool.cond_true, true_and]
      have h := hproj p hp
      simp only [card] at h
      refine Eq.trans (finSum_congr (fun q => ?_)) h
      cases Q.inc q L0 <;> cases Q.perp p q <;> rfl
    · simp only [Bool.not_true, Bool.cond_false, Bool.true_eq_false, false_and, ↓reduceIte]
      rw [finSum_const, Nat.mul_zero]
  have hcount2 : finSum (fun q => finSum (fun p =>
      if Q.inc p L0 = false ∧ Q.inc q L0 = true ∧ Q.perp p q = true then 1 else 0)) =
      (s + 1) * (s * t) := by
    have hterm : ∀ q : Fin v,
        finSum (fun p => if Q.inc p L0 = false ∧ Q.inc q L0 = true ∧ Q.perp p q = true then 1 else 0) =
        if Q.inc q L0 = true then s * t else 0 := by
      intro q
      cases hq : Q.inc q L0
      · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, finSum_const, Nat.mul_zero]
      · simp only [true_and, ↓reduceIte]
        have hf := hfiber q hq
        simp only [card] at hf
        rw [← hf]
        apply finSum_congr; intro p
        cases Q.inc p L0 <;> cases Q.perp p q <;> rfl
    rw [finSum_congr hterm]
    have hmul : finSum (fun q => if Q.inc q L0 = true then s * t else 0) =
        card (Q.lineSet L0) * (s * t) := by
      rw [card, ← finSum_mul_const]
      apply finSum_congr; intro q; simp only [lineSet]
      cases Q.inc q L0 <;> simp
    rw [hmul, hL0]
  have hcompl := card_compl_add (Q.lineSet L0)
  rw [hL0] at hcompl
  have hcomp_eq : card (complS (Q.lineSet L0)) = (s + 1) * (s * t) := by
    rw [← hcount1, finSum_swap, hcount2]
  rw [hcomp_eq] at hcompl
  calc v = (s + 1) + (s + 1) * (s * t) := hcompl.symm
       _ = (s + 1) * (s * t + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem line_count {v b s t : Nat} (Q : FinGQ v b s t) : b = (t + 1) * (s * t + 1) := by
  have h := Q.dual.point_count
  rw [Nat.mul_comm t s] at h
  exact h

-- Star cardinality & SRG parameters

theorem star_card {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    card (Q.toSymCtx.star x) = 1 + s * (t + 1) := by
  have h1 : finSum (fun y => finSum (fun M =>
      if y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true then 1 else 0)) =
      card (diffS (Q.toSymCtx.star x) (singleS x)) := by
    simp only [card]
    apply finSum_congr; intro y
    by_cases hyx : y = x
    · subst hyx
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, finSum_const, Nat.mul_zero]
      simp [diffS, singleS]
    · by_cases hp : Q.perp x y = true
      · rw [perp_iff] at hp
        rcases hp with hEq | ⟨M0, hxM0, hyM0⟩
        · exact absurd hEq.symm hyx
        · have hterm : (fun M : Fin b => if y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true then 1 else 0) =
              (fun M : Fin b => if M = M0 then 1 else 0) := by
            funext M
            by_cases hM : M = M0
            · subst hM; simp [hyx, hxM0, hyM0]
            · have hno : ¬ (y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true) := by
                rintro ⟨_, hxM, hyM⟩
                exact hM (Q.unique_line x y M M0 (Ne.symm hyx) hxM hyM hxM0 hyM0)
              simp [hM, hno]
          rw [hterm, finSum_single]
          have hst : Q.toSymCtx.star x y = true := by
            simp only [SymCtx.star, toSymCtx, perp_iff]; exact Or.inr ⟨M0, hxM0, hyM0⟩
          simp [diffS, singleS, hyx, hst]
      · have hno : ∀ M, ¬ (y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true) := by
          rintro M ⟨_, hxM, hyM⟩
          exact hp (by rw [perp_iff]; exact Or.inr ⟨M, hxM, hyM⟩)
        simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        have hst : Q.toSymCtx.star x y = false := by
          simp only [SymCtx.star, toSymCtx]
          cases h : Q.perp x y
          · rfl
          · exact absurd h hp
        simp [diffS, hst]
  have h2 : finSum (fun M => finSum (fun y =>
      if y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true then 1 else 0)) =
      (t + 1) * s := by
    have hterm : ∀ M : Fin b,
        finSum (fun y => if y ≠ x ∧ Q.inc x M = true ∧ Q.inc y M = true then 1 else 0) =
        if Q.inc x M = true then s else 0 := by
      intro M
      cases hxM : Q.inc x M
      · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, finSum_const, Nat.mul_zero]
      · simp only [true_and, ↓reduceIte]
        have heq : ∀ y : Fin v, (if y ≠ x ∧ Q.inc y M = true then 1 else 0) =
            cond (diffS (Q.lineSet M) (singleS x) y) 1 0 := by
          intro y
          simp only [diffS, lineSet, singleS]
          by_cases h : y ≠ x ∧ Q.inc y M = true
          · simp [h.1, h.2]
          · by_cases hyM : Q.inc y M = true
            · have hyx : y = x := Classical.byContradiction fun hne => h ⟨hne, hyM⟩
              subst hyx; simp [hyM]
            · have hyMf : Q.inc y M = false := by
                cases h' : Q.inc y M
                · rfl
                · exact absurd h' hyM
              simp [hyMf]
        rw [finSum_congr heq]
        have hsub : subS (singleS x) (Q.lineSet M) := fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hxM
        have hd := card_diff_add hsub
        have hMs : card (Q.lineSet M) = s + 1 := Q.line_size M
        rw [card_single, hMs] at hd
        change card (diffS (Q.lineSet M) (singleS x)) = s
        omega
    rw [finSum_congr hterm]
    have hmul : finSum (fun M => if Q.inc x M = true then s else 0) =
        card (fun M => Q.inc x M) * s := by
      rw [card, ← finSum_mul_const]
      apply finSum_congr; intro M; cases Q.inc x M <;> simp
    rw [hmul, Q.point_degree x]
  have hsub : subS (singleS x) (Q.toSymCtx.star x) := fun z hz => by
    simp only [singleS, decide_eq_true_eq] at hz; rw [hz]
    exact Q.perp_refl x
  have hd := card_diff_add hsub
  rw [card_single] at hd
  have hdiff : card (diffS (Q.toSymCtx.star x) (singleS x)) = (t + 1) * s := by
    rw [← h1, finSum_swap, h2]
  rw [hdiff, Nat.mul_comm] at hd
  omega

theorem noncollinear_card {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    card (complS (Q.toSymCtx.star x)) = s * s * t := by
  have h1 := card_compl_add (Q.toSymCtx.star x)
  have h2 := Q.star_card x
  have h3 := Q.point_count
  have hexp : (s + 1) * (s * t + 1) = (1 + s * (t + 1)) + s * s * t := by
    have ha : (s + 1) * (s * t + 1) = s * (s * t) + s + s * t + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hb : s * (t + 1) = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
    have hc : s * (s * t) = s * s * t := (Nat.mul_assoc s s t).symm
    omega
  omega

theorem exists_noncollinear {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    ∃ y, Q.perp x y = false := by
  have hnc := Q.noncollinear_card x
  have hpos : 0 < card (complS (Q.toSymCtx.star x)) := by
    rw [hnc]
    have hs := Q.hs; have ht := Q.ht
    exact Nat.mul_pos (Nat.mul_pos hs hs) ht
  rcases (card_pos_iff_exists _).mp hpos with ⟨y, hy⟩
  simp only [complS, SymCtx.star, toSymCtx, Bool.not_eq_true'] at hy
  exact ⟨y, hy⟩

theorem trace_card {v b s t : Nat} (Q : FinGQ v b s t) {x y : Fin v}
    (hnc : Q.perp x y = false) :
    card (Q.toSymCtx.perpOf (pairS x y)) = t + 1 := by
  have h1 : finSum (fun z => finSum (fun L =>
      if Q.toSymCtx.perpOf (pairS x y) z = true ∧ Q.inc x L = true ∧ Q.inc z L = true then 1 else 0)) =
      card (Q.toSymCtx.perpOf (pairS x y)) := by
    simp only [card]
    apply finSum_congr; intro z
    cases hz : Q.toSymCtx.perpOf (pairS x y) z
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero, Bool.cond_false]
    · simp only [true_and, Bool.cond_true]
      rw [SymCtx.perpOf_iff] at hz
      have hzx : Q.perp x z = true := hz x (by simp [pairS])
      have hzy : Q.perp y z = true := hz y (by simp [pairS])
      have hne : z ≠ x := fun hEq => by
        subst hEq; rw [Q.perp_symm, hnc] at hzy; cases hzy
      rw [perp_iff] at hzx
      rcases hzx with hEq | ⟨L0, hxL0, hzL0⟩
      · exact absurd hEq.symm hne
      · have hterm : (fun L : Fin b => if Q.inc x L = true ∧ Q.inc z L = true then 1 else 0) =
            (fun L : Fin b => if L = L0 then 1 else 0) := by
          funext L
          by_cases hL : L = L0
          · subst hL; simp [hxL0, hzL0]
          · have hno : ¬ (Q.inc x L = true ∧ Q.inc z L = true) := by
              rintro ⟨hxL, hzL⟩
              exact hL (Q.unique_line x z L L0 (Ne.symm hne) hxL hzL hxL0 hzL0)
            simp [hL, hno]
        rw [hterm, finSum_single]
  have h2 : finSum (fun L => finSum (fun z =>
      if Q.toSymCtx.perpOf (pairS x y) z = true ∧ Q.inc x L = true ∧ Q.inc z L = true then 1 else 0)) =
      t + 1 := by
    have hterm : ∀ L : Fin b,
        finSum (fun z => if Q.toSymCtx.perpOf (pairS x y) z = true ∧ Q.inc x L = true ∧ Q.inc z L = true
          then 1 else 0) =
        cond (Q.inc x L) 1 0 := by
      intro L
      cases hxL : Q.inc x L
      · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, finSum_const, Nat.mul_zero, Bool.cond_false]
      · simp only [true_and, Bool.cond_true]
        have hyL : Q.inc y L = false := by
          cases h : Q.inc y L
          · rfl
          · exfalso
            have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, h⟩
            rw [hnc] at this; cases this
        rcases Q.gq_axiom y L hyL with ⟨q, hqL, ⟨M, hyM, hqM⟩, huniq⟩
        have hqtr : Q.toSymCtx.perpOf (pairS x y) q = true := by
          rw [SymCtx.perpOf_iff]; intro a ha
          simp only [pairS, decide_eq_true_eq] at ha
          rcases ha with rfl | rfl
          · simp only [toSymCtx, perp_iff]; exact Or.inr ⟨L, hxL, hqL⟩
          · simp only [toSymCtx, perp_iff]; exact Or.inr ⟨M, hyM, hqM⟩
        have hsing : (fun z : Fin v =>
            if Q.toSymCtx.perpOf (pairS x y) z = true ∧ Q.inc z L = true then 1 else 0) =
            (fun z : Fin v => if z = q then 1 else 0) := by
          funext z
          by_cases hz : z = q
          · subst hz; simp [hqtr, hqL]
          · have hno : ¬ (Q.toSymCtx.perpOf (pairS x y) z = true ∧ Q.inc z L = true) := by
              rintro ⟨hztr, hzL⟩
              rw [SymCtx.perpOf_iff] at hztr
              have hyz : Q.perp y z = true := hztr y (by simp [pairS])
              rw [perp_iff] at hyz
              rcases hyz with rfl | ⟨M', hyM', hzM'⟩
              · rw [hzL] at hyL; cases hyL
              · exact hz (huniq z hzL ⟨M', hyM', hzM'⟩)
            simp [hz, hno]
        rw [hsing, finSum_single]
    rw [finSum_congr hterm]
    exact Q.point_degree x
  rw [← h1, finSum_swap, h2]

theorem trace_coclique {v b s t : Nat} (Q : FinGQ v b s t) {x y u w : Fin v}
    (hnc : Q.perp x y = false)
    (hu : Q.toSymCtx.perpOf (pairS x y) u = true)
    (hw : Q.toSymCtx.perpOf (pairS x y) w = true)
    (hne : u ≠ w) : Q.perp u w = false := by
  rw [SymCtx.perpOf_iff] at hu hw
  have hxu : Q.perp x u = true := hu x (by simp [pairS])
  have hxw : Q.perp x w = true := hw x (by simp [pairS])
  have hyu : Q.perp y u = true := hu y (by simp [pairS])
  cases huw : Q.perp u w
  · rfl
  · exfalso
    rw [perp_iff] at huw
    rcases huw with rfl | ⟨L, huL, hwL⟩
    · exact hne rfl
    · by_cases hxL : Q.inc x L = true
      · have hyL : Q.inc y L = false := by
          cases h : Q.inc y L
          · rfl
          · exfalso
            have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, h⟩
            rw [hnc] at this; cases this
        rcases Q.gq_axiom y L hyL with ⟨q, _, _, huniq⟩
        have hyw : Q.perp y w = true := hw y (by simp [pairS])
        rw [perp_iff] at hyu hyw
        have huq : u = q := by
          rcases hyu with rfl | ⟨M, h1, h2⟩
          · rw [huL] at hyL; cases hyL
          · exact huniq u huL ⟨M, h1, h2⟩
        have hwq : w = q := by
          rcases hyw with rfl | ⟨M, h1, h2⟩
          · rw [hwL] at hyL; cases hyL
          · exact huniq w hwL ⟨M, h1, h2⟩
        exact hne (huq.trans hwq.symm)
      · have hxLf : Q.inc x L = false := by
          cases h : Q.inc x L
          · rfl
          · exact absurd h hxL
        rcases Q.gq_axiom x L hxLf with ⟨q, _, _, huniq⟩
        rw [perp_iff] at hxu hxw
        have huq : u = q := by
          rcases hxu with rfl | ⟨M, h1, h2⟩
          · rw [huL] at hxLf; cases hxLf
          · exact huniq u huL ⟨M, h1, h2⟩
        have hwq : w = q := by
          rcases hxw with rfl | ⟨M, h1, h2⟩
          · rw [hwL] at hxLf; cases hxLf
          · exact huniq w hwL ⟨M, h1, h2⟩
        exact hne (huq.trans hwq.symm)

theorem perpOf_collinear_pair {v b s t : Nat} (Q : FinGQ v b s t)
    {x y : Fin v} {L : Fin b} (hne : x ≠ y)
    (hxL : Q.inc x L = true) (hyL : Q.inc y L = true) :
    Q.toSymCtx.perpOf (pairS x y) = Q.lineSet L := by
  apply setF_ext; intro z
  rw [SymCtx.perpOf_iff, lineSet]
  constructor
  · intro hz
    have hxz : Q.perp x z = true := hz x (by simp [pairS])
    have hyz : Q.perp y z = true := hz y (by simp [pairS])
    cases hzL : Q.inc z L
    · exfalso
      rcases Q.gq_axiom z L hzL with ⟨q, _, _, huniq⟩
      rw [Q.perp_symm] at hxz hyz
      rw [perp_iff] at hxz hyz
      have hxq : x = q := by
        rcases hxz with rfl | ⟨M, h1, h2⟩
        · rw [hxL] at hzL; cases hzL
        · exact huniq x hxL ⟨M, h1, h2⟩
      have hyq : y = q := by
        rcases hyz with rfl | ⟨M, h1, h2⟩
        · rw [hyL] at hzL; cases hzL
        · exact huniq y hyL ⟨M, h1, h2⟩
      exact hne (hxq.trans hyq.symm)
    · rfl
  · intro hzL a ha
    simp only [pairS, decide_eq_true_eq] at ha
    rcases ha with rfl | rfl
    · simp only [toSymCtx, perp_iff]; exact Or.inr ⟨L, hxL, hzL⟩
    · simp only [toSymCtx, perp_iff]; exact Or.inr ⟨L, hyL, hzL⟩

theorem line_self_dual {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b) :
    Q.toSymCtx.perpOf (Q.lineSet L) = Q.lineSet L := by
  have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
  have hcard : 2 ≤ card (Q.lineSet L) := by rw [hLs]; have := Q.hs; omega
  rcases exists_two_of_two_le_card hcard with ⟨x, y, hxy, hxL, hyL⟩
  apply subS_antisymm
  · have hsub : subS (pairS x y) (Q.lineSet L) := fun z hz => by
      simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption
    have h1 := Q.toSymCtx.perpOf_anti hsub
    rw [Q.perpOf_collinear_pair hxy hxL hyL] at h1
    exact h1
  · intro z hzL
    rw [SymCtx.perpOf_iff]
    intro a haL
    simp only [toSymCtx, perp_iff]
    exact Or.inr ⟨L, haL, hzL⟩

theorem isConcept_line {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b) :
    Q.toSymCtx.IsConcept (Q.lineSet L) := by
  simp only [SymCtx.IsConcept, SymCtx.cl, Q.line_self_dual]

theorem is_srg {v b s t : Nat} (Q : FinGQ v b s t) :
    Q.toSymCtx.IsSRG (s * (t + 1)) (s - 1) (t + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hst := Q.star_card x
    have hsub : subS (singleS x) (Q.toSymCtx.star x) := fun z hz => by
      simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact Q.perp_refl x
    have hd := card_diff_add hsub
    rw [card_single, hst] at hd
    have hcongr : card (fun y => Q.toSymCtx.perp x y && decide (y ≠ x)) =
        card (diffS (Q.toSymCtx.star x) (singleS x)) := by
      apply card_congr; intro y
      simp only [diffS, SymCtx.star, singleS, toSymCtx]
      by_cases hyx : y = x <;> simp [hyx]
    rw [hcongr]; omega
  · intro x y hxy hperp
    change Q.perp x y = true at hperp
    rw [perp_iff] at hperp
    rcases hperp with rfl | ⟨L, hxL, hyL⟩
    · exact absurd rfl hxy
    · have hEq : (fun z => Q.toSymCtx.perp x z && Q.toSymCtx.perp y z &&
          decide (z ≠ x) && decide (z ≠ y)) = diffS (Q.lineSet L) (pairS x y) := by
        apply setF_ext; intro z
        simp only [Bool.and_eq_true, decide_eq_true_eq, diffS, Bool.not_eq_true',
          pairS, decide_eq_false_iff_not, not_or]
        have htr : Q.toSymCtx.perp x z = true ∧ Q.toSymCtx.perp y z = true ↔
            Q.lineSet L z = true := by
          rw [← Q.perpOf_collinear_pair hxy hxL hyL, SymCtx.perpOf_iff]
          constructor
          · rintro ⟨h1, h2⟩ a ha
            simp only [pairS, decide_eq_true_eq] at ha
            rcases ha with rfl | rfl <;> assumption
          · intro h; exact ⟨h x (by simp [pairS]), h y (by simp [pairS])⟩
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨htr.mp ⟨h1, h2⟩, h3, h4⟩
        · rintro ⟨hL, h3, h4⟩; rcases htr.mpr hL with ⟨h1, h2⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [hEq]
      have hsub : subS (pairS x y) (Q.lineSet L) := fun z hz => by
        simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption
      have hd := card_diff_add hsub
      have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
      rw [card_pair hxy, hLs] at hd
      omega
  · intro x y hnc
    have hEq : (fun z => Q.toSymCtx.perp x z && Q.toSymCtx.perp y z) =
        Q.toSymCtx.perpOf (pairS x y) := by
      apply setF_ext; intro z
      rw [Bool.and_eq_true, SymCtx.perpOf_iff]
      constructor
      · rintro ⟨h1, h2⟩ a ha
        simp only [pairS, decide_eq_true_eq] at ha
        rcases ha with rfl | rfl <;> assumption
      · intro h; exact ⟨h x (by simp [pairS]), h y (by simp [pairS])⟩
    rw [hEq]
    exact Q.trace_card hnc

-- Atoms, coatoms, empty closure, and maximal flag chains

theorem cl_empty_eq_empty {v b s t : Nat} (Q : FinGQ v b s t) :
    Q.toSymCtx.cl emptyS = emptyS := by
  rw [SymCtx.cl, Q.toSymCtx.perpOf_empty]
  apply setF_ext; intro x
  rw [SymCtx.perpOf_iff]; simp only [emptyS, fullS]
  constructor
  · intro h
    rcases Q.exists_noncollinear x with ⟨y, hny⟩
    have hy := h y trivial
    simp only [toSymCtx] at hy
    rw [Q.perp_symm, hny] at hy; cases hy
  · intro h; cases h

theorem isConcept_empty {v b s t : Nat} (Q : FinGQ v b s t) :
    Q.toSymCtx.IsConcept emptyS := Q.cl_empty_eq_empty

theorem isConcept_single {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    Q.toSymCtx.IsConcept (singleS x) := by
  apply subS_antisymm _ (Q.toSymCtx.sub_cl (singleS x))
  intro y hy
  rw [SymCtx.cl, Q.toSymCtx.perpOf_single, SymCtx.perpOf_iff] at hy
  simp only [singleS, decide_eq_true_eq]
  exact Classical.byContradiction fun hyx => by
    have hxy : Q.perp x y = true := by
      have := hy x (Q.perp_refl x); simp only [toSymCtx] at this; exact this
    rw [perp_iff] at hxy
    rcases hxy with hEq | ⟨L, hxL, hyL⟩
    · exact hyx hEq.symm
    · have hdeg : 2 ≤ card (fun M => Q.inc x M) := by rw [Q.point_degree x]; have := Q.ht; omega
      have hsubL : subS (singleS L) (fun M => Q.inc x M) := fun M hM => by
        simp only [singleS, decide_eq_true_eq] at hM; subst hM; exact hxL
      have hneL : singleS L ≠ (fun M => Q.inc x M) := fun hEq => by
        have hc := congrArg card hEq; rw [card_single] at hc; omega
      rcases ssubS_exists ⟨hsubL, hneL⟩ with ⟨M, hxM, hML⟩
      have hMLne : M ≠ L := fun hEq => by subst hEq; simp [singleS] at hML
      have hMs : card (Q.lineSet M) = s + 1 := Q.line_size M
      have hMsz : 2 ≤ card (Q.lineSet M) := by rw [hMs]; have := Q.hs; omega
      have hsubx : subS (singleS x) (Q.lineSet M) := fun z hz => by
        simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hxM
      have hnex : singleS x ≠ Q.lineSet M := fun hEq => by
        have hc := congrArg card hEq; rw [card_single] at hc; omega
      rcases ssubS_exists ⟨hsubx, hnex⟩ with ⟨z, hzM, hzx⟩
      have hzxne : z ≠ x := fun hEq => by subst hEq; simp [singleS] at hzx
      have hxz : Q.perp x z = true := by rw [perp_iff]; exact Or.inr ⟨M, hxM, hzM⟩
      have hzy : Q.perp z y = true := hy z hxz
      have hzL : Q.inc z L = false := by
        cases h : Q.inc z L
        · rfl
        · exfalso; exact hMLne (Q.unique_line x z M L (Ne.symm hzxne) hxM hzM hxL h)
      rcases Q.gq_axiom z L hzL with ⟨q, _, _, huniq⟩
      have hxq : x = q := huniq x hxL ⟨M, hzM, hxM⟩
      rw [perp_iff] at hzy
      have hyq : y = q := by
        rcases hzy with rfl | ⟨N, h1, h2⟩
        · rw [hyL] at hzL; cases hzL
        · exact huniq y hyL ⟨N, h1, h2⟩
      exact hyx (hyq.trans hxq.symm)

theorem covers_empty_single {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    Q.toSymCtx.Covers emptyS (singleS x) := by
  refine ⟨Q.isConcept_empty, Q.isConcept_single x,
    ssubS_of_sub_witness (fun _ h => by simp [emptyS] at h) x (by simp [singleS]) rfl,
    fun E _ _ hEs => ?_⟩
  by_cases hx : E x = true
  · right; apply subS_antisymm hEs
    intro z hz; simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hx
  · left; apply setF_ext; intro z; simp only [emptyS]
    constructor
    · intro hz
      have hzx := hEs z hz; simp only [singleS, decide_eq_true_eq] at hzx
      subst hzx; exact absurd hz hx
    · intro h; cases h

theorem covers_star_full {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    Q.toSymCtx.Covers (Q.toSymCtx.star x) fullS := by
  have h := (Q.toSymCtx.covers_perpOf_iff Q.isConcept_empty (Q.isConcept_single x)).mpr
    (Q.covers_empty_single x)
  rwa [Q.toSymCtx.perpOf_single, Q.toSymCtx.perpOf_empty] at h

theorem covers_single_line {v b s t : Nat} (Q : FinGQ v b s t)
    {x : Fin v} {L : Fin b} (hxL : Q.inc x L = true) :
    Q.toSymCtx.Covers (singleS x) (Q.lineSet L) := by
  have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
  have hcard : 2 ≤ card (Q.lineSet L) := by rw [hLs]; have := Q.hs; omega
  have hsub : subS (singleS x) (Q.lineSet L) := fun z hz => by
    simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hxL
  have hne : singleS x ≠ Q.lineSet L := fun hEq => by
    have hc := congrArg card hEq; rw [card_single] at hc; omega
  refine ⟨Q.isConcept_single x, Q.isConcept_line L, ⟨hsub, hne⟩, fun E hE hsE hEL => ?_⟩
  by_cases hEq : singleS x = E
  · exact Or.inl hEq.symm
  · right
    rcases ssubS_exists ⟨hsE, hEq⟩ with ⟨y, hyE, hyx⟩
    have hxy : x ≠ y := fun h => by subst h; simp [singleS] at hyx
    have hyL : Q.inc y L = true := hEL y hyE
    have hpair : subS (pairS x y) E := fun z hz => by
      simp only [pairS, decide_eq_true_eq] at hz
      rcases hz with hz | hz
      · rw [hz]; exact hsE x (by simp [singleS])
      · rw [hz]; exact hyE
    have hcl := Q.toSymCtx.cl_mono hpair
    rw [hE, SymCtx.cl, Q.perpOf_collinear_pair hxy hxL hyL, Q.line_self_dual] at hcl
    exact subS_antisymm hEL hcl

theorem covers_line_star {v b s t : Nat} (Q : FinGQ v b s t)
    {x : Fin v} {L : Fin b} (hxL : Q.inc x L = true) :
    Q.toSymCtx.Covers (Q.lineSet L) (Q.toSymCtx.star x) := by
  have h := (Q.toSymCtx.covers_perpOf_iff (Q.isConcept_single x) (Q.isConcept_line L)).mpr
    (Q.covers_single_line hxL)
  rwa [Q.line_self_dual, Q.toSymCtx.perpOf_single] at h

def flagChain {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) (L : Fin b) : Fin 5 → SetF v
  | ⟨0, _⟩ => emptyS
  | ⟨1, _⟩ => singleS x
  | ⟨2, _⟩ => Q.lineSet L
  | ⟨3, _⟩ => Q.toSymCtx.star x
  | ⟨4, _⟩ => fullS

theorem flagChain_maximal {v b s t : Nat} (Q : FinGQ v b s t)
    {x : Fin v} {L : Fin b} (hxL : Q.inc x L = true) :
    Q.toSymCtx.MaximalChain 4 (Q.flagChain x L) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact Q.isConcept_empty
    | ⟨1, _⟩ => exact Q.isConcept_single x
    | ⟨2, _⟩ => exact Q.isConcept_line L
    | ⟨3, _⟩ => exact Q.toSymCtx.isConcept_star x
    | ⟨4, _⟩ => exact Q.toSymCtx.isConcept_full
  · exact Q.cl_empty_eq_empty.symm
  · intro i
    match i with
    | ⟨0, _⟩ => exact Q.covers_empty_single x
    | ⟨1, _⟩ => exact Q.covers_single_line hxL
    | ⟨2, _⟩ => exact Q.covers_line_star hxL
    | ⟨3, _⟩ => exact Q.covers_star_full x

theorem exists_flag {v b s t : Nat} (Q : FinGQ v b s t) : ∃ x L, Q.inc x L = true := by
  have p0 : Fin v := ⟨0, Q.hv⟩
  have hpos : 0 < card (fun L => Q.inc p0 L) := by rw [Q.point_degree p0]; have := Q.ht; omega
  rcases (card_pos_iff_exists _).mp hpos with ⟨L, hL⟩
  exact ⟨p0, L, hL⟩

-- ============================================================================
-- Theorem 1: Exact Counting, Duality, SRG Parameters, and Maximal Flag Chains
-- ============================================================================

theorem gq_basic_counting_srg_and_line_chains {v b s t : Nat} (Q : FinGQ v b s t) :
    v = (s + 1) * (s * t + 1) ∧
    b = (t + 1) * (s * t + 1) ∧
    Q.toSymCtx.IsSRG (s * (t + 1)) (s - 1) (t + 1) ∧
    (∀ x, Q.toSymCtx.Covers emptyS (singleS x) ∧ Q.toSymCtx.Covers (Q.toSymCtx.star x) fullS) ∧
    (∀ L, Q.toSymCtx.perpOf (Q.lineSet L) = Q.lineSet L) ∧
    (∀ x L, Q.inc x L = true → Q.toSymCtx.MaximalChain 4 (Q.flagChain x L)) :=
  ⟨Q.point_count, Q.line_count, Q.is_srg,
   fun x => ⟨Q.covers_empty_single x, Q.covers_star_full x⟩,
   Q.line_self_dual,
   fun _ _ h => Q.flagChain_maximal h⟩

/-- Mathlib-integrated companion to `gq_basic_counting_srg_and_line_chains`:
    the collinearity graph satisfies `SimpleGraph.IsSRGWith` and `ClosedConcept` is
    order-isomorphic to Mathlib's `Concept (Fin v) (Fin v) Q.toSymCtx.Rel`. -/
theorem gq_mathlib_srg_and_concept_iso {v b s t : Nat} (Q : FinGQ v b s t) :
    Q.toSymCtx.toSimpleGraph.IsSRGWith v (s * (t + 1)) (s - 1) (t + 1) ∧
    Nonempty (SymCtx.ClosedConcept Q.toSymCtx ≃o Concept (Fin v) (Fin v) Q.toSymCtx.Rel) :=
  ⟨(Q.toSymCtx.isSRG_iff_isSRGWith _ _ _).mp Q.is_srg, ⟨Q.toSymCtx.conceptOrderIso⟩⟩

-- ============================================================================
-- Trace, Span, Regularity, and Non-Regular Length-5 Chain (Theorem 2)
-- ============================================================================

def IsRegularPair {v b s t : Nat} (Q : FinGQ v b s t) (x y : Fin v) : Prop :=
  Q.perp x y = false ∧ card (Q.toSymCtx.cl (pairS x y)) = t + 1

def AllRegular {v b s t : Nat} (Q : FinGQ v b s t) : Prop :=
  ∀ x y, Q.perp x y = false → card (Q.toSymCtx.cl (pairS x y)) = t + 1

theorem span_bounds {v b s t : Nat} (Q : FinGQ v b s t) {x y : Fin v}
    (hnc : Q.perp x y = false) :
    2 ≤ card (Q.toSymCtx.cl (pairS x y)) ∧ card (Q.toSymCtx.cl (pairS x y)) ≤ t + 1 := by
  have hxy : x ≠ y := fun hEq => by subst hEq; rw [Q.perp_refl] at hnc; cases hnc
  have hlo : 2 ≤ card (Q.toSymCtx.cl (pairS x y)) := by
    rw [← card_pair hxy]
    exact card_le_of_sub (Q.toSymCtx.sub_cl (pairS x y))
  have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
    rw [Q.trace_card hnc]; have := Q.ht; omega
  rcases exists_two_of_two_le_card htr with ⟨u, w, huw, hu, hw⟩
  have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
  have hsub : subS (pairS u w) (Q.toSymCtx.perpOf (pairS x y)) := fun z hz => by
    simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption
  have hsp : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w)) :=
    Q.toSymCtx.perpOf_anti hsub
  have hhi : card (Q.toSymCtx.cl (pairS x y)) ≤ t + 1 := by
    rw [← Q.trace_card huw_nc]
    exact card_le_of_sub hsp
  exact ⟨hlo, hhi⟩

theorem span_coclique {v b s t : Nat} (Q : FinGQ v b s t) {x y a c : Fin v}
    (hnc : Q.perp x y = false)
    (ha : Q.toSymCtx.cl (pairS x y) a = true)
    (hc : Q.toSymCtx.cl (pairS x y) c = true)
    (hne : a ≠ c) : Q.perp a c = false := by
  have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
    rw [Q.trace_card hnc]; have := Q.ht; omega
  rcases exists_two_of_two_le_card htr with ⟨u, w, huw, hu, hw⟩
  have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
  have hsub : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w)) :=
    Q.toSymCtx.perpOf_anti (fun z hz => by
      simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
  exact Q.trace_coclique huw_nc (hsub a ha) (hsub c hc) hne

theorem span_eq_trace_of_regular {v b s t : Nat} (Q : FinGQ v b s t) {x y u w : Fin v}
    (hnc : Q.perp x y = false)
    (hreg : card (Q.toSymCtx.cl (pairS x y)) = t + 1)
    (hu : Q.toSymCtx.perpOf (pairS x y) u = true)
    (hw : Q.toSymCtx.perpOf (pairS x y) w = true)
    (huw : u ≠ w) :
    Q.toSymCtx.cl (pairS x y) = Q.toSymCtx.perpOf (pairS u w) := by
  have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
  have hsub : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w)) :=
    Q.toSymCtx.perpOf_anti (fun z hz => by
      simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
  exact eq_of_sub_of_card_eq hsub (by rw [hreg, Q.trace_card huw_nc])

def nonregChain5 {v b s t : Nat} (Q : FinGQ v b s t) (x y u w : Fin v) : Fin 6 → SetF v
  | ⟨0, _⟩ => emptyS
  | ⟨1, _⟩ => singleS x
  | ⟨2, _⟩ => Q.toSymCtx.cl (pairS x y)
  | ⟨3, _⟩ => Q.toSymCtx.perpOf (pairS u w)
  | ⟨4, _⟩ => Q.toSymCtx.star u
  | ⟨5, _⟩ => fullS

theorem nonregular_strictChain5 {v b s t : Nat} (Q : FinGQ v b s t) {x y : Fin v}
    (hnc : Q.perp x y = false)
    (hnonreg : card (Q.toSymCtx.cl (pairS x y)) < t + 1) :
    ∃ ch, Q.toSymCtx.StrictChain 5 ch := by
  have hxy : x ≠ y := fun hEq => by subst hEq; rw [Q.perp_refl] at hnc; cases hnc
  have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
    rw [Q.trace_card hnc]; have := Q.ht; omega
  rcases exists_two_of_two_le_card htr with ⟨u, w, huw, hu, hw⟩
  have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
  refine ⟨Q.nonregChain5 x y u w, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact Q.isConcept_empty
    | ⟨1, _⟩ => exact Q.isConcept_single x
    | ⟨2, _⟩ => exact Q.toSymCtx.isConcept_cl (pairS x y)
    | ⟨3, _⟩ => exact Q.toSymCtx.isConcept_perpOf (pairS u w)
    | ⟨4, _⟩ => exact Q.toSymCtx.isConcept_star u
    | ⟨5, _⟩ => exact Q.toSymCtx.isConcept_full
  · intro i
    match i with
    | ⟨0, _⟩ => exact (Q.covers_empty_single x).2.2.1
    | ⟨1, _⟩ =>
      show ssubS (singleS x) (Q.toSymCtx.cl (pairS x y))
      have hsub : subS (singleS x) (Q.toSymCtx.cl (pairS x y)) :=
        subS_trans (fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS])
          (Q.toSymCtx.sub_cl (pairS x y))
      exact ssubS_of_sub_witness hsub y
        (Q.toSymCtx.sub_cl (pairS x y) y (by simp [pairS]))
        (by simp [singleS, Ne.symm hxy])
    | ⟨2, _⟩ =>
      show ssubS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w))
      have hsub : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w)) :=
        Q.toSymCtx.perpOf_anti (fun z hz => by
          simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
      refine ⟨hsub, fun hEq => ?_⟩
      have hc := congrArg card hEq
      rw [Q.trace_card huw_nc] at hc
      omega
    | ⟨3, _⟩ =>
      show ssubS (Q.toSymCtx.perpOf (pairS u w)) (Q.toSymCtx.star u)
      have hsub : subS (Q.toSymCtx.perpOf (pairS u w)) (Q.toSymCtx.star u) := by
        rw [← Q.toSymCtx.perpOf_single u]
        exact Q.toSymCtx.perpOf_anti (fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS])
      refine ssubS_of_sub_witness hsub u (Q.perp_refl u) ?_
      cases h : Q.toSymCtx.perpOf (pairS u w) u
      · rfl
      · exfalso
        rw [SymCtx.perpOf_iff] at h
        have hwu := h w (by simp [pairS])
        simp only [toSymCtx] at hwu
        rw [Q.perp_symm, huw_nc] at hwu; cases hwu
    | ⟨4, _⟩ => exact (Q.covers_star_full u).2.2.1

-- ============================================================================
-- Theorem 2: Trace Size, Span Bounds, and Non-Regularity Length-5 Chain
-- ============================================================================

theorem gq_trace_span_and_nonregular_chain {v b s t : Nat} (Q : FinGQ v b s t) :
    (∀ x y, Q.perp x y = false →
      card (Q.toSymCtx.perpOf (pairS x y)) = t + 1 ∧
      2 ≤ card (Q.toSymCtx.cl (pairS x y)) ∧
      card (Q.toSymCtx.cl (pairS x y)) ≤ t + 1) ∧
    (∀ x y, Q.perp x y = false → card (Q.toSymCtx.cl (pairS x y)) < t + 1 →
      ∃ ch, Q.toSymCtx.StrictChain 5 ch) :=
  ⟨fun _ _ hnc => ⟨Q.trace_card hnc, (Q.span_bounds hnc).1, (Q.span_bounds hnc).2⟩,
   fun _ _ hnc hnr => Q.nonregular_strictChain5 hnc hnr⟩

-- ============================================================================
-- Section 3: Tier-1 Equivalence & Universal Concept-Count Bound (Theorems 3 & 4)
-- ============================================================================

-- Helper: if a concept `C ≠ P` properly contains a line `L`, then `C` is a star `w⊥`
theorem concept_gt_line_is_star {v b s t : Nat} (Q : FinGQ v b s t)
    {C : SetF v} (hC : Q.toSymCtx.IsConcept C) (hCne : C ≠ fullS)
    {L : Fin b} (hLC : ssubS (Q.lineSet L) C) :
    ∃ w, C = Q.toSymCtx.star w := by
  rcases ssubS_exists hLC with ⟨z, hzC, hzL⟩
  rcases Q.gq_axiom z L hzL with ⟨w, hwL, _, huniq⟩
  have hperp_sub : subS (Q.toSymCtx.perpOf C) (singleS w) := by
    intro u hu
    have huL : Q.inc u L = true := by
      have h1 := Q.toSymCtx.perpOf_anti hLC.1 u hu
      rw [Q.line_self_dual] at h1; exact h1
    rw [SymCtx.perpOf_iff] at hu
    have hzu : Q.perp z u = true := hu z hzC
    simp only [singleS, decide_eq_true_eq]
    rw [perp_iff] at hzu
    rcases hzu with rfl | ⟨M, h1, h2⟩
    · change Q.inc z L = false at hzL; rw [huL] at hzL; cases hzL
    · exact huniq u huL ⟨M, h1, h2⟩
  have hperp_ne : Q.toSymCtx.perpOf C ≠ emptyS := by
    intro hEq
    apply hCne
    rw [← hC, SymCtx.cl, hEq, Q.toSymCtx.perpOf_empty]
  have hpos : 0 < card (Q.toSymCtx.perpOf C) := card_pos_of_ne_empty hperp_ne
  have hle : card (Q.toSymCtx.perpOf C) ≤ 1 := by
    rw [← card_single w]; exact card_le_of_sub hperp_sub
  have heq : Q.toSymCtx.perpOf C = singleS w :=
    eq_of_sub_of_card_eq hperp_sub (by rw [card_single]; omega)
  refine ⟨w, ?_⟩
  rw [← hC, SymCtx.cl, heq, Q.toSymCtx.perpOf_single]

-- Helper: if a concept `C ≠ P` properly contains a regular span `S`, then `C` is a star `w⊥`
theorem concept_gt_reg_span_is_star {v b s t : Nat} (Q : FinGQ v b s t)
    {C : SetF v} (hC : Q.toSymCtx.IsConcept C) (hCne : C ≠ fullS)
    {x y : Fin v} (hnc : Q.perp x y = false)
    (hreg : card (Q.toSymCtx.cl (pairS x y)) = t + 1)
    (hSC : ssubS (Q.toSymCtx.cl (pairS x y)) C) :
    ∃ w, C = Q.toSymCtx.star w := by
  have hperp_le : card (Q.toSymCtx.perpOf C) ≤ 1 := by
    exact Classical.byContradiction fun hgt => by
      have h2 : 2 ≤ card (Q.toSymCtx.perpOf C) := by omega
      rcases exists_two_of_two_le_card h2 with ⟨u, w, huw, hu, hw⟩
      have huT : Q.toSymCtx.perpOf (pairS x y) u = true := by
        have h1 := Q.toSymCtx.perpOf_anti hSC.1 u hu
        rwa [Q.toSymCtx.perpOf_cl] at h1
      have hwT : Q.toSymCtx.perpOf (pairS x y) w = true := by
        have h1 := Q.toSymCtx.perpOf_anti hSC.1 w hw
        rwa [Q.toSymCtx.perpOf_cl] at h1
      have hsub : subS C (Q.toSymCtx.perpOf (pairS u w)) := by
        rw [← hC, SymCtx.cl]
        exact Q.toSymCtx.perpOf_anti (fun z hz => by
          simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
      rw [← Q.span_eq_trace_of_regular hnc hreg huT hwT huw] at hsub
      exact hSC.2 (subS_antisymm hSC.1 hsub)
  have hperp_ne : Q.toSymCtx.perpOf C ≠ emptyS := fun hEq =>
    hCne (by rw [← hC, SymCtx.cl, hEq, Q.toSymCtx.perpOf_empty])
  have hpos : 0 < card (Q.toSymCtx.perpOf C) := card_pos_of_ne_empty hperp_ne
  have h1 : card (Q.toSymCtx.perpOf C) = 1 := by omega
  rcases (card_eq_one_iff _).mp h1 with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [← hC, SymCtx.cl, hw, Q.toSymCtx.perpOf_single]

-- Complete classification of all concepts in an `AllRegular` finite `GQ(s, t)`
theorem regular_concept_classification {v b s t : Nat} (Q : FinGQ v b s t)
    (hreg : Q.AllRegular) {C : SetF v} (hC : Q.toSymCtx.IsConcept C) :
    C = emptyS ∨
    (∃ x, C = singleS x) ∨
    (∃ L, C = Q.lineSet L) ∨
    (∃ x y, Q.perp x y = false ∧ C = Q.toSymCtx.cl (pairS x y)) ∨
    (∃ w, C = Q.toSymCtx.star w) ∨
    C = fullS := by
  by_cases h0 : card C = 0
  · exact Or.inl ((card_eq_zero_iff C).mp h0)
  · by_cases h1 : card C = 1
    · exact Or.inr (Or.inl ((card_eq_one_iff C).mp h1))
    · by_cases hfull : C = fullS
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfull))))
      · have h2 : 2 ≤ card C := by omega
        rcases exists_two_of_two_le_card h2 with ⟨x, y, hxy, hxC, hyC⟩
        cases hp : Q.perp x y
        · -- Non-collinear pair `x ≁ y`
          have hSsub : subS (Q.toSymCtx.cl (pairS x y)) C := by
            rw [← hC]
            exact Q.toSymCtx.cl_mono (fun z hz => by
              simp only [pairS, decide_eq_true_eq] at hz
              rcases hz with rfl | rfl <;> assumption)
          by_cases hSC : Q.toSymCtx.cl (pairS x y) = C
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, hp, hSC.symm⟩)))
          · rcases Q.concept_gt_reg_span_is_star hC hfull hp (hreg x y hp) ⟨hSsub, hSC⟩ with ⟨w, hw⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩))))
        · -- Collinear pair `x ~ y`
          rw [perp_iff] at hp
          rcases hp with rfl | ⟨L, hxL, hyL⟩
          · exact absurd rfl hxy
          · have hLsub : subS (Q.lineSet L) C := by
              rw [← hC]
              have hcl := Q.toSymCtx.cl_mono (A := pairS x y) (B := C) (fun z hz => by
                simp only [pairS, decide_eq_true_eq] at hz
                rcases hz with rfl | rfl <;> assumption)
              rwa [SymCtx.cl, Q.perpOf_collinear_pair hxy hxL hyL, Q.line_self_dual] at hcl
            by_cases hLC : Q.lineSet L = C
            · exact Or.inr (Or.inr (Or.inl ⟨L, hLC.symm⟩))
            · rcases Q.concept_gt_line_is_star hC hfull ⟨hLsub, hLC⟩ with ⟨w, hw⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩))))

-- Disjointness lemmas among concept families

theorem star_card_gt_line_card {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) (L : Fin b) :
    card (Q.lineSet L) < card (Q.toSymCtx.star x) := by
  have h1 := Q.line_size L
  have h2 := Q.star_card x
  have hs := Q.hs; have ht := Q.ht
  have hst : 1 ≤ s * t := Nat.mul_pos hs ht
  have hexp : s * (t + 1) = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
  change card (Q.lineSet L) = s + 1 at h1
  omega

theorem star_card_gt_span_card {v b s t : Nat} (Q : FinGQ v b s t)
    (w : Fin v) {x y : Fin v} (hnc : Q.perp x y = false) :
    card (Q.toSymCtx.cl (pairS x y)) < card (Q.toSymCtx.star w) := by
  have h1 := (Q.span_bounds hnc).2
  have h2 := Q.star_card w
  have hs := Q.hs
  have hmul : t + 1 ≤ s * (t + 1) := by
    calc t + 1 = 1 * (t + 1) := (Nat.one_mul _).symm
         _ ≤ s * (t + 1) := Nat.mul_le_mul_right (t + 1) hs
  omega

theorem star_card_lt_v {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    card (Q.toSymCtx.star x) < v := by
  have h1 := card_compl_add (Q.toSymCtx.star x)
  have h2 := Q.noncollinear_card x
  have hpos : 0 < s * s * t := Nat.mul_pos (Nat.mul_pos Q.hs Q.hs) Q.ht
  omega

theorem line_ne_span {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b)
    {x y : Fin v} (hnc : Q.perp x y = false) :
    Q.lineSet L ≠ Q.toSymCtx.cl (pairS x y) := by
  intro hEq
  have hxL : Q.inc x L = true := by
    have hx := Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])
    rw [← hEq] at hx; exact hx
  have hyL : Q.inc y L = true := by
    have hy := Q.toSymCtx.sub_cl (pairS x y) y (by simp [pairS])
    rw [← hEq] at hy; exact hy
  have hperp : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, hyL⟩
  rw [hnc] at hperp; cases hperp

theorem line_not_sub_span {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b)
    {x y : Fin v} (hnc : Q.perp x y = false) :
    ¬ subS (Q.lineSet L) (Q.toSymCtx.cl (pairS x y)) := by
  intro hsub
  have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
  have h2 : 2 ≤ card (Q.lineSet L) := by rw [hLs]; have := Q.hs; omega
  rcases exists_two_of_two_le_card h2 with ⟨a, c, hac, haL, hcL⟩
  have hnc_ac := Q.span_coclique hnc (hsub a haL) (hsub c hcL) hac
  have hperp : Q.perp a c = true := by rw [perp_iff]; exact Or.inr ⟨L, haL, hcL⟩
  rw [hnc_ac] at hperp; cases hperp

theorem span_not_sub_line {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b)
    {x y : Fin v} (hnc : Q.perp x y = false) :
    ¬ subS (Q.toSymCtx.cl (pairS x y)) (Q.lineSet L) := by
  intro hsub
  have hxL : Q.inc x L = true := hsub x (Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS]))
  have hyL : Q.inc y L = true := hsub y (Q.toSymCtx.sub_cl (pairS x y) y (by simp [pairS]))
  have hperp : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, hyL⟩
  rw [hnc] at hperp; cases hperp

-- Canonical rank function for an `AllRegular` GQ: 0, 1, 2, 3, 4
noncomputable def regRank {v b s t : Nat} (Q : FinGQ v b s t) (C : SetF v) : Nat :=
  letI := Classical.propDecidable
  if C = emptyS then 0
  else if card C = 1 then 1
  else if (∃ L, C = Q.lineSet L) ∨ (∃ x y, Q.perp x y = false ∧ C = Q.toSymCtx.cl (pairS x y)) then 2
  else if ∃ w, C = Q.toSymCtx.star w then 3
  else 4

theorem regRank_empty {v b s t : Nat} (Q : FinGQ v b s t) : Q.regRank emptyS = 0 := by
  simp [regRank]

theorem regRank_single {v b s t : Nat} (Q : FinGQ v b s t) (x : Fin v) :
    Q.regRank (singleS x) = 1 := by
  have hne : singleS x ≠ emptyS := fun h => by
    have hc := congrArg card h; rw [card_single, card_empty] at hc; omega
  simp [regRank, hne, card_single]

theorem regRank_line {v b s t : Nat} (Q : FinGQ v b s t) (L : Fin b) :
    Q.regRank (Q.lineSet L) = 2 := by
  have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
  have hs := Q.hs
  have hne0 : Q.lineSet L ≠ emptyS := fun h => by
    have hc := congrArg card h; rw [hLs, card_empty] at hc; omega
  have hne1 : card (Q.lineSet L) ≠ 1 := by rw [hLs]; omega
  simp [regRank, hne0, hne1]

theorem regRank_span {v b s t : Nat} (Q : FinGQ v b s t) {x y : Fin v}
    (hnc : Q.perp x y = false) :
    Q.regRank (Q.toSymCtx.cl (pairS x y)) = 2 := by
  have hlo := (Q.span_bounds hnc).1
  have hne0 : Q.toSymCtx.cl (pairS x y) ≠ emptyS := fun h => by
    have hc := congrArg card h; rw [card_empty] at hc; omega
  have hne1 : card (Q.toSymCtx.cl (pairS x y)) ≠ 1 := by omega
  have hex : (∃ L, Q.toSymCtx.cl (pairS x y) = Q.lineSet L) ∨
      (∃ a c, Q.perp a c = false ∧ Q.toSymCtx.cl (pairS x y) = Q.toSymCtx.cl (pairS a c)) :=
    Or.inr ⟨x, y, hnc, rfl⟩
  simp [regRank, hne0, hne1, hex]

theorem regRank_star {v b s t : Nat} (Q : FinGQ v b s t) (w : Fin v) :
    Q.regRank (Q.toSymCtx.star w) = 3 := by
  have hst := Q.star_card w
  have hs := Q.hs; have ht := Q.ht
  have hge3 : 3 ≤ card (Q.toSymCtx.star w) := by
    have hmul : 2 ≤ s * (t + 1) := by
      calc 2 = 1 * 2 := by omega
           _ ≤ s * (t + 1) := Nat.mul_le_mul hs (by omega)
    omega
  have hne0 : Q.toSymCtx.star w ≠ emptyS := fun h => by
    have hc := congrArg card h; rw [card_empty] at hc; omega
  have hne1 : card (Q.toSymCtx.star w) ≠ 1 := by omega
  have hne2 : ¬ ((∃ L, Q.toSymCtx.star w = Q.lineSet L) ∨
      (∃ x y, Q.perp x y = false ∧ Q.toSymCtx.star w = Q.toSymCtx.cl (pairS x y))) := by
    rintro (⟨L, hEq⟩ | ⟨x, y, hnc, hEq⟩)
    · have hlt := Q.star_card_gt_line_card w L; rw [hEq] at hlt; omega
    · have hlt := Q.star_card_gt_span_card w hnc; rw [hEq] at hlt; omega
  have hex : ∃ u, Q.toSymCtx.star w = Q.toSymCtx.star u := ⟨w, rfl⟩
  simp [regRank, hne0, hne1, hne2, hex]

theorem regRank_full {v b s t : Nat} (Q : FinGQ v b s t) : Q.regRank fullS = 4 := by
  have hv := Q.point_count
  have hs := Q.hs; have ht := Q.ht
  have hv4 : 4 ≤ v := by
    have h1 : 2 ≤ s + 1 := by omega
    have h2 : 2 ≤ s * t + 1 := by have := Nat.mul_pos hs ht; omega
    calc 4 = 2 * 2 := rfl
         _ ≤ (s + 1) * (s * t + 1) := Nat.mul_le_mul h1 h2
         _ = v := hv.symm
  have hne0 : fullS (n := v) ≠ emptyS := fun h => by
    have hc := congrArg card h; rw [card_full, card_empty] at hc; omega
  have hne1 : card (fullS (n := v)) ≠ 1 := by rw [card_full]; omega
  have hne2 : ¬ ((∃ L, fullS = Q.lineSet L) ∨
      (∃ x y, Q.perp x y = false ∧ fullS = Q.toSymCtx.cl (pairS x y))) := by
    rintro (⟨L, hEq⟩ | ⟨x, y, hnc, hEq⟩)
    · have hlt := Q.star_card_gt_line_card ⟨0, Q.hv⟩ L
      have hlt2 := Q.star_card_lt_v ⟨0, Q.hv⟩
      rw [← hEq, card_full] at hlt; omega
    · have hlt := Q.star_card_gt_span_card ⟨0, Q.hv⟩ hnc
      have hlt2 := Q.star_card_lt_v ⟨0, Q.hv⟩
      rw [← hEq, card_full] at hlt; omega
  have hne3 : ¬ ∃ w, fullS = Q.toSymCtx.star w := by
    rintro ⟨w, hEq⟩
    have hlt := Q.star_card_lt_v w
    rw [← hEq, card_full] at hlt; omega
  simp [regRank, hne0, hne1, hne2, hne3]

theorem regRank_le_four {v b s t : Nat} (Q : FinGQ v b s t) (C : SetF v) :
    Q.regRank C ≤ 4 := by
  simp only [regRank]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem regRank_strict_mono {v b s t : Nat} (Q : FinGQ v b s t) (hreg : Q.AllRegular)
    {C D : SetF v} (hC : Q.toSymCtx.IsConcept C) (hD : Q.toSymCtx.IsConcept D)
    (hss : ssubS C D) : Q.regRank C < Q.regRank D := by
  have hlt := card_lt_of_ssub hss
  rcases Q.regular_concept_classification hreg hC with
    rfl | ⟨x, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
  · rw [Q.regRank_empty]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · exact absurd rfl hss.2
    · rw [Q.regRank_single]; omega
    · rw [Q.regRank_line]; omega
    · rw [Q.regRank_span hnc']; omega
    · rw [Q.regRank_star]; omega
    · rw [Q.regRank_full]; omega
  · rw [Q.regRank_single]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · rw [card_single, card_empty] at hlt; omega
    · rw [card_single, card_single] at hlt; omega
    · rw [Q.regRank_line]; omega
    · rw [Q.regRank_span hnc']; omega
    · rw [Q.regRank_star]; omega
    · rw [Q.regRank_full]; omega
  · rw [Q.regRank_line]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
      rw [hLs, card_empty] at hlt; omega
    · have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
      rw [hLs, card_single] at hlt; have := Q.hs; omega
    · have hL1 : card (Q.lineSet L) = s + 1 := Q.line_size L
      have hL2 : card (Q.lineSet M) = s + 1 := Q.line_size M
      rw [hL1, hL2] at hlt; omega
    · exact absurd hss.1 (Q.line_not_sub_span L hnc')
    · rw [Q.regRank_star]; omega
    · rw [Q.regRank_full]; omega
  · rw [Q.regRank_span hnc]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · have hlo := (Q.span_bounds hnc).1; rw [card_empty] at hlt; omega
    · have hlo := (Q.span_bounds hnc).1; rw [card_single] at hlt; omega
    · exact absurd hss.1 (Q.span_not_sub_line M hnc)
    · rw [hreg x y hnc, hreg a c hnc'] at hlt; omega
    · rw [Q.regRank_star]; omega
    · rw [Q.regRank_full]; omega
  · rw [Q.regRank_star]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · have hst := Q.star_card w; rw [hst, card_empty] at hlt; omega
    · have hst := Q.star_card w; have h2 := Q.star_card_gt_line_card w ⟨0, Q.hb_pos⟩
      have hL : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
      rw [card_single] at hlt; have := Q.hs; omega
    · have h2 := Q.star_card_gt_line_card w M; omega
    · have h2 := Q.star_card_gt_span_card w hnc'; omega
    · rw [Q.star_card w, Q.star_card u] at hlt; omega
    · rw [Q.regRank_full]; omega
  · rw [card_full] at hlt
    have hle := card_le_of_sub (A := D) (B := fullS) (fun _ _ => rfl)
    rw [card_full] at hle; omega

theorem regRank_covers_step {v b s t : Nat} (Q : FinGQ v b s t) (hreg : Q.AllRegular)
    {C D : SetF v} (hC : Q.toSymCtx.IsConcept C) (hD : Q.toSymCtx.IsConcept D)
    (hcov : Q.toSymCtx.Covers C D) : Q.regRank D = Q.regRank C + 1 := by
  have hlt := Q.regRank_strict_mono hreg hC hD hcov.2.2.1
  -- Show no cover can jump by ≥ 2
  rcases Q.regular_concept_classification hreg hC with
    rfl | ⟨x, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
  · -- `C = ∅`: every `D ≠ ∅` contains some `{a}`, so `D` must be `{a}` (rank 1)
    rw [Q.regRank_empty]
    have hpos : 0 < card D := by
      have := card_lt_of_ssub hcov.2.2.1; rw [card_empty] at this; exact this
    rcases (card_pos_iff_exists D).mp hpos with ⟨a, haD⟩
    have h1 := hcov.2.2.2 (singleS a) (Q.isConcept_single a)
      (fun _ h => by simp [emptyS] at h)
      (fun z hz => by simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact haD)
    rcases h1 with hEq | hEq
    · exfalso; have hc := congrArg card hEq; rw [card_single, card_empty] at hc; omega
    · rw [← hEq, Q.regRank_single]
  · -- `C = {x}`: `D` cannot be a star `u⊥` (since line through `x, u` sits strictly between) or `P`
    rw [Q.regRank_single]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · rw [Q.regRank_empty, Q.regRank_single] at hlt; omega
    · rw [Q.regRank_single, Q.regRank_single] at hlt; omega
    · rw [Q.regRank_line]
    · rw [Q.regRank_span hnc']
    · exfalso
      have hxu : Q.perp u x = true := hcov.2.2.1.1 x (by simp [singleS])
      rw [perp_iff] at hxu
      have ⟨M, hxM, huM⟩ : ∃ M, Q.inc x M = true ∧ Q.inc u M = true := by
        rcases hxu with rfl | ⟨M, huM, hxM⟩
        · have hpos : 0 < card (fun M => Q.inc u M) := by
            rw [Q.point_degree u]; have := Q.ht; omega
          rcases (card_pos_iff_exists _).mp hpos with ⟨M, hM⟩
          exact ⟨M, hM, hM⟩
        · exact ⟨M, hxM, huM⟩
      have hsub1 : subS (singleS x) (Q.lineSet M) := fun z hz => by
        simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hxM
      have hsub2 : subS (Q.lineSet M) (Q.toSymCtx.star u) := fun z hz => by
        simp only [SymCtx.star, toSymCtx, perp_iff]; exact Or.inr ⟨M, huM, hz⟩
      rcases hcov.2.2.2 (Q.lineSet M) (Q.isConcept_line M) hsub1 hsub2 with hEq | hEq
      · have hc := congrArg card hEq; have hMs : card (Q.lineSet M) = s + 1 := Q.line_size M
        rw [hMs, card_single] at hc; have := Q.hs; omega
      · have hgt := Q.star_card_gt_line_card u M; rw [hEq] at hgt; omega
    · exfalso
      have hsub1 : subS (singleS x) (Q.toSymCtx.star x) := fun z hz => by
        simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact Q.perp_refl x
      rcases hcov.2.2.2 (Q.toSymCtx.star x) (Q.toSymCtx.isConcept_star x) hsub1 (fun _ _ => rfl) with hEq | hEq
      · have hc := congrArg card hEq; have hgt := Q.star_card_gt_line_card x ⟨0, Q.hb_pos⟩
        have hL : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
        rw [card_single] at hc; have := Q.hs; omega
      · have hltv := Q.star_card_lt_v x; rw [hEq, card_full] at hltv; omega
  · -- `C = lineSet L`: `D` cannot be `fullS` (since `L ⊂ x⊥ ⊂ P` for `x ∈ L`)
    rw [Q.regRank_line]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · rw [Q.regRank_empty, Q.regRank_line] at hlt; omega
    · rw [Q.regRank_single, Q.regRank_line] at hlt; omega
    · rw [Q.regRank_line, Q.regRank_line] at hlt; omega
    · rw [Q.regRank_span hnc', Q.regRank_line] at hlt; omega
    · rw [Q.regRank_star]
    · exfalso
      have hpos : 0 < card (Q.lineSet L) := by
        have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L; omega
      rcases (card_pos_iff_exists _).mp hpos with ⟨x, hxL⟩
      have hsub1 : subS (Q.lineSet L) (Q.toSymCtx.star x) := fun z hz => by
        simp only [SymCtx.star, toSymCtx, perp_iff]; exact Or.inr ⟨L, hxL, hz⟩
      rcases hcov.2.2.2 (Q.toSymCtx.star x) (Q.toSymCtx.isConcept_star x) hsub1 (fun _ _ => rfl) with hEq | hEq
      · have hgt := Q.star_card_gt_line_card x L; rw [hEq] at hgt; omega
      · have hltv := Q.star_card_lt_v x; rw [hEq, card_full] at hltv; omega
  · -- `C = cl {x, y}`: `D` cannot be `fullS` (since `cl {x, y} ⊂ u⊥ ⊂ P` for `u ∈ {x, y}⊥`)
    rw [Q.regRank_span hnc]
    rcases Q.regular_concept_classification hreg hD with
      rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
    · rw [Q.regRank_empty, Q.regRank_span hnc] at hlt; omega
    · rw [Q.regRank_single, Q.regRank_span hnc] at hlt; omega
    · rw [Q.regRank_line, Q.regRank_span hnc] at hlt; omega
    · rw [Q.regRank_span hnc', Q.regRank_span hnc] at hlt; omega
    · rw [Q.regRank_star]
    · exfalso
      have hpos : 0 < card (Q.toSymCtx.perpOf (pairS x y)) := by
        rw [Q.trace_card hnc]; omega
      rcases (card_pos_iff_exists _).mp hpos with ⟨u, hu⟩
      have hsub1 : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.star u) := by
        rw [← Q.toSymCtx.perpOf_single u]
        exact Q.toSymCtx.perpOf_anti (fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hu)
      rcases hcov.2.2.2 (Q.toSymCtx.star u) (Q.toSymCtx.isConcept_star u) hsub1 (fun _ _ => rfl) with hEq | hEq
      · have hgt := Q.star_card_gt_span_card u hnc; rw [hEq] at hgt; omega
      · have hltv := Q.star_card_lt_v u; rw [hEq, card_full] at hltv; omega
  · -- `C = star w`: `D` must be `fullS`
    rw [Q.regRank_star] at hlt ⊢
    have hle := Q.regRank_le_four D
    omega
  · -- `C = fullS`: impossible
    rw [Q.regRank_full] at hlt
    have hle := Q.regRank_le_four D
    omega

-- ============================================================================
-- Theorem 3 (Tier-1 Equivalence): `AllRegular ↔ HasHeight 4 ↔ IsGraded`
-- ============================================================================

theorem gq_regular_iff_height_four_iff_graded {v b s t : Nat} (Q : FinGQ v b s t) :
    (Q.AllRegular ↔ Q.toSymCtx.HasHeight 4) ∧
    (Q.toSymCtx.HasHeight 4 ↔ Q.toSymCtx.IsGraded) := by
  have h1 : Q.AllRegular → Q.toSymCtx.HasHeight 4 := by
    intro hreg
    refine ⟨?_, fun k ch hch =>
      Q.toSymCtx.strictChain_len_le_of_rank Q.regRank (fun C _ => Q.regRank_le_four C)
        (fun C D hC hD hss => Q.regRank_strict_mono hreg hC hD hss) hch⟩
    rcases Q.exists_flag with ⟨x, L, hxL⟩
    have hm := Q.flagChain_maximal hxL
    exact ⟨Q.flagChain x L, hm.1, fun i => (hm.2.2.2 i).2.2.1⟩
  have h2 : Q.AllRegular → Q.toSymCtx.IsGraded := by
    intro hreg k₁ ch₁ k₂ ch₂ hm1 hm2
    have hbot : Q.regRank (Q.toSymCtx.cl emptyS) = 0 := by
      rw [Q.cl_empty_eq_empty, Q.regRank_empty]
    have heq1 := Q.toSymCtx.maximalChain_len_eq_of_rank Q.regRank hbot Q.regRank_full
      (fun C D hC hD hcov => Q.regRank_covers_step hreg hC hD hcov) hm1
    have heq2 := Q.toSymCtx.maximalChain_len_eq_of_rank Q.regRank hbot Q.regRank_full
      (fun C D hC hD hcov => Q.regRank_covers_step hreg hC hD hcov) hm2
    omega
  have h3 : Q.toSymCtx.HasHeight 4 → Q.AllRegular := by
    intro hh x y hnc
    have hhi := (Q.span_bounds hnc).2
    exact Classical.byContradiction fun hne => by
      have hlt : card (Q.toSymCtx.cl (pairS x y)) < t + 1 := by omega
      rcases Q.nonregular_strictChain5 hnc hlt with ⟨ch, hch⟩
      have hle := hh.2 5 ch hch
      omega
  have h4 : Q.toSymCtx.IsGraded → Q.AllRegular := by
    intro hgr x y hnc
    have hhi := (Q.span_bounds hnc).2
    exact Classical.byContradiction fun hne => by
      have hlt : card (Q.toSymCtx.cl (pairS x y)) < t + 1 := by omega
      rcases Q.nonregular_strictChain5 hnc hlt with ⟨ch5, hch5⟩
      rcases Q.toSymCtx.exists_maximalChain_ge_of_strictChain 5 ch5 hch5 with ⟨m, chm, hm5, hmaxm⟩
      rcases Q.exists_flag with ⟨x0, L0, hxL0⟩
      have heq := hgr 4 (Q.flagChain x0 L0) m chm (Q.flagChain_maximal hxL0) hmaxm
      omega
  exact ⟨⟨h1, h3⟩, ⟨fun hh => h2 (h3 hh), fun hgr => h1 (h4 hgr)⟩⟩

-- ============================================================================
-- Theorem 4: Universal Double-Counting Concept-Count Lower Bound & Equality
-- ============================================================================

theorem gq_concept_count_lower_bound_and_equality {v b s t : Nat} (Q : FinGQ v b s t)
    {N : Nat} (hN : Q.toSymCtx.HasConceptCount N) :
    (t + 1) * (2 + 2 * v + b) + s * s * v ≤ (t + 1) * N ∧
    ((t + 1) * N = (t + 1) * (2 + 2 * v + b) + s * s * v ↔ Q.AllRegular) := by
  classical
  rcases hN with ⟨Lall, hndAll, hlenAll, hiffAll⟩
  -- Build the 5 core disjoint lists: `[emptyS, fullS]`, singletons, stars, lines
  let lSingles : List (SetF v) := (List.finRange v).map singleS
  let lStars : List (SetF v) := (List.finRange v).map Q.toSymCtx.star
  let lLines : List (SetF v) := (List.finRange b).map Q.lineSet
  let lBase : List (SetF v) := [emptyS, fullS] ++ lSingles ++ lStars ++ lLines
  -- Nodup proofs
  have hnd01 : ([emptyS, fullS] : List (SetF v)).Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro hEq
    have hc := congrArg card hEq; rw [card_empty, card_full] at hc
    have := Q.hv; omega
  have hndSingles : lSingles.Nodup := by
    apply nodup_map_inj (List.nodup_finRange v)
    intro x _ y _ hEq
    have h := congrFun hEq x; simp [singleS] at h; exact h
  have hndStars : lStars.Nodup := by
    apply nodup_map_inj (List.nodup_finRange v)
    intro x _ y _ hEq
    have h1 : Q.toSymCtx.cl (singleS x) = Q.toSymCtx.cl (singleS y) := by
      simp only [SymCtx.cl, Q.toSymCtx.perpOf_single, hEq]
    rw [Q.isConcept_single x, Q.isConcept_single y] at h1
    have h := congrFun h1 x; simp [singleS] at h; exact h
  have hndLines : lLines.Nodup := by
    apply nodup_map_inj (List.nodup_finRange b)
    intro L₁ _ L₂ _ hEq
    have hLs : card (Q.lineSet L₁) = s + 1 := Q.line_size L₁
    have h2 : 2 ≤ card (Q.lineSet L₁) := by rw [hLs]; have := Q.hs; omega
    rcases exists_two_of_two_le_card h2 with ⟨x, y, hxy, hx1, hy1⟩
    have hx2 : Q.inc x L₂ = true := by
      have := congrFun hEq x; simp only [lineSet] at this; rw [← this]; exact hx1
    have hy2 : Q.inc y L₂ = true := by
      have := congrFun hEq y; simp only [lineSet] at this; rw [← this]; exact hy1
    exact Q.unique_line x y L₁ L₂ hxy hx1 hy1 hx2 hy2
  -- Pairwise disjointness among `[emptyS, fullS]`, `lSingles`, `lStars`, `lLines`
  have hv4 : 4 ≤ v := by
    have hv := Q.point_count; have hs := Q.hs; have ht := Q.ht
    have h1 : 2 ≤ s + 1 := by omega
    have h2 : 2 ≤ s * t + 1 := by have := Nat.mul_pos hs ht; omega
    calc 4 = 2 * 2 := rfl
         _ ≤ (s + 1) * (s * t + 1) := Nat.mul_le_mul h1 h2
         _ = v := hv.symm
  have hndBase : lBase.Nodup := by
    simp only [lBase]
    apply nodup_append_disjoint
    · apply nodup_append_disjoint
      · apply nodup_append_disjoint hnd01 hndSingles
        intro C h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        simp only [lSingles, List.mem_map] at h2
        rcases h2 with ⟨x, _, rfl⟩
        rcases h1 with hEq | hEq
        · have hc := congrArg card hEq; rw [card_single, card_empty] at hc; omega
        · have hc := congrArg card hEq; rw [card_single, card_full] at hc; omega
      · exact hndStars
      · intro C h1 h2
        simp only [lStars, List.mem_map] at h2
        rcases h2 with ⟨w, _, rfl⟩
        have hlt := Q.star_card_lt_v w
        have hgt := Q.star_card_gt_line_card w ⟨0, Q.hb_pos⟩
        have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
        have hs := Q.hs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lSingles, List.mem_map] at h1
        rcases h1 with (hEq | hEq) | ⟨x, _, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty] at hc; omega
        · have hc := congrArg card hEq; rw [card_full] at hc; omega
        · have hc := congrArg card hEq; rw [card_single] at hc; omega
    · exact hndLines
    · intro C h1 h2
      simp only [lLines, List.mem_map] at h2
      rcases h2 with ⟨L, _, rfl⟩
      have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
      have hs := Q.hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        lSingles, lStars, List.mem_map] at h1
      rcases h1 with ((hEq | hEq) | ⟨x, _, hEq⟩) | ⟨w, _, hEq⟩
      · have hc := congrArg card hEq; rw [card_empty] at hc; omega
      · have hgt := Q.star_card_gt_line_card ⟨0, Q.hv⟩ L
        have hlt := Q.star_card_lt_v ⟨0, Q.hv⟩
        have hc := congrArg card hEq; rw [card_full] at hc; omega
      · have hc := congrArg card hEq; rw [card_single] at hc; omega
      · have hgt := Q.star_card_gt_line_card w L; rw [hEq] at hgt; omega
  have hlenBase : lBase.length = 2 + 2 * v + b := by
    simp only [lBase, lSingles, lStars, lLines, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_finRange]
    omega
  -- Partition `Lall` into `lBase` (all concepts), `lSpans` (spans `cl {x, y}` with `x ≁ y`), `lOther`
  let isSpanPred : SetF v → Prop := fun C => ∃ x y, Q.perp x y = false ∧ C = Q.toSymCtx.cl (pairS x y)
  let lSpans : List (SetF v) := Lall.filter (fun C => decide (isSpanPred C))
  let lOther : List (SetF v) := Lall.filter (fun C => !decide (C ∈ lBase) && !decide (isSpanPred C))
  have hndSpans : lSpans.Nodup := List.Pairwise.filter _ hndAll
  have hndOther : lOther.Nodup := List.Pairwise.filter _ hndAll
  -- Every base element is a concept, hence in `Lall`
  have hbase_in_all : ∀ C, C ∈ lBase → C ∈ Lall := by
    intro C hC
    rw [hiffAll]
    simp only [lBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      lSingles, lStars, lLines, List.mem_map] at hC
    rcases hC with (((rfl | rfl) | ⟨x, _, rfl⟩) | ⟨w, _, rfl⟩) | ⟨L, _, rfl⟩
    · exact Q.isConcept_empty
    · exact Q.toSymCtx.isConcept_full
    · exact Q.isConcept_single x
    · exact Q.toSymCtx.isConcept_star w
    · exact Q.isConcept_line L
  -- No span is in `lBase`
  have hspan_not_base : ∀ C, isSpanPred C → C ∉ lBase := by
    rintro C ⟨x, y, hnc, rfl⟩ hmem
    have hlo := (Q.span_bounds hnc).1
    simp only [lBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      lSingles, lStars, lLines, List.mem_map] at hmem
    rcases hmem with (((hEq | hEq) | ⟨a, _, hEq⟩) | ⟨w, _, hEq⟩) | ⟨L, _, hEq⟩
    · have hc := congrArg card hEq; rw [card_empty] at hc; omega
    · have hgt := Q.star_card_gt_span_card ⟨0, Q.hv⟩ hnc
      have hlt := Q.star_card_lt_v ⟨0, Q.hv⟩
      rw [hEq, card_full] at hgt; omega
    · have hc := congrArg card hEq; rw [card_single] at hc; omega
    · have hgt := Q.star_card_gt_span_card w hnc; rw [hEq] at hgt; omega
    · exact Q.line_ne_span L hnc hEq
  -- Exact partition `Lall` = `lBase ++ lSpans ++ lOther`
  have hpart_nd : (lBase ++ lSpans ++ lOther).Nodup := by
    apply nodup_append_disjoint
    · apply nodup_append_disjoint hndBase hndSpans
      intro C hCb hCs
      simp only [lSpans, List.mem_filter, decide_eq_true_eq] at hCs
      exact hspan_not_base C hCs.2 hCb
    · exact hndOther
    · intro C h1 h2
      simp only [lOther, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at h2
      simp only [List.mem_append, lSpans, List.mem_filter, decide_eq_true_eq] at h1
      rcases h1 with hCb | ⟨_, hCs⟩
      · exact h2.2.1 hCb
      · exact h2.2.2 hCs
  have hpart_iff : ∀ C, C ∈ lBase ++ lSpans ++ lOther ↔ C ∈ Lall := by
    intro C
    simp only [List.mem_append, lSpans, lOther, List.mem_filter, decide_eq_true_eq,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ((h | ⟨h, _⟩) | ⟨h, _, _⟩)
      · exact hbase_in_all C h
      · exact h
      · exact h
    · intro h
      by_cases hb : C ∈ lBase
      · exact Or.inl (Or.inl hb)
      · by_cases hs : isSpanPred C
        · exact Or.inl (Or.inr ⟨h, hs⟩)
        · exact Or.inr ⟨h, hb, hs⟩
  have hN_eq : N = (2 + 2 * v + b) + lSpans.length + lOther.length := by
    have hlen := nodup_length_eq_of_iff hpart_nd hndAll hpart_iff
    simp only [List.length_append, hlenBase, hlenAll] at hlen
    omega
  -- Double count ordered non-collinear pairs `(x, y)` partitioned by `cl (pairS x y) ∈ lSpans`
  let fiberCount (S : SetF v) : Nat :=
    finSum (fun x => finSum (fun y =>
      if Q.perp x y = false ∧ Q.toSymCtx.cl (pairS x y) = S then 1 else 0))
  have htotal_nc : finSum (fun x => finSum (fun y => if Q.perp x y = false then 1 else 0)) =
      v * (s * s * t) := by
    have hrow : ∀ x : Fin v, finSum (fun y => if Q.perp x y = false then 1 else 0) = s * s * t := by
      intro x
      have hnc := Q.noncollinear_card x
      rw [← hnc]; simp only [card, complS, SymCtx.star, toSymCtx]
      apply finSum_congr; intro y; cases Q.perp x y <;> rfl
    rw [finSum_congr hrow, finSum_const]
  have hsum_fibers : listSum fiberCount lSpans = v * (s * s * t) := by
    have hswap : listSum fiberCount lSpans =
        finSum (fun x => finSum (fun y =>
          listSum (fun S => if Q.perp x y = false ∧ Q.toSymCtx.cl (pairS x y) = S then 1 else 0)
            lSpans)) := by
      simp only [fiberCount, finSum]
      rw [listSum_swap]
      apply listSum_congr; intro x _
      rw [listSum_swap]
    rw [hswap, ← htotal_nc]
    apply finSum_congr; intro x
    apply finSum_congr; intro y
    cases hxy : Q.perp x y
    · simp only [true_and, ↓reduceIte]
      have hmem : Q.toSymCtx.cl (pairS x y) ∈ lSpans := by
        simp only [lSpans, List.mem_filter, decide_eq_true_eq]
        exact ⟨(hiffAll _).mpr (Q.toSymCtx.isConcept_cl (pairS x y)), x, y, hxy, rfl⟩
      have hcongr := listSum_congr (l := lSpans)
        (f := fun S => if Q.toSymCtx.cl (pairS x y) = S then 1 else 0)
        (g := fun S => if S = Q.toSymCtx.cl (pairS x y) then 1 else 0)
        (fun S _ => by by_cases h : S = Q.toSymCtx.cl (pairS x y) <;> simp [h, eq_comm])
      rw [hcongr, listSum_single_nodup hndSpans hmem 1]
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, listSum_const, Nat.mul_zero]
  -- Bound each `fiberCount S` by `card S * (card S - 1) ≤ (t + 1) * t`
  have hfiber_le_card : ∀ S ∈ lSpans, fiberCount S ≤ card S * (card S - 1) := by
    intro S hS
    have hle1 : fiberCount S ≤ finSum (fun x => finSum (fun y =>
        if S x = true ∧ S y = true ∧ x ≠ y then 1 else 0)) := by
      apply finSum_le; intro x; apply finSum_le; intro y
      by_cases h : Q.perp x y = false ∧ Q.toSymCtx.cl (pairS x y) = S
      · rcases h with ⟨hnc, hEq⟩
        have hxy : x ≠ y := fun h' => by subst h'; rw [Q.perp_refl] at hnc; cases hnc
        have hxS : S x = true := by rw [← hEq]; exact Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])
        have hyS : S y = true := by rw [← hEq]; exact Q.toSymCtx.sub_cl (pairS x y) y (by simp [pairS])
        simp [hnc, hEq, hxS, hyS, hxy]
      · simp [h]
    have hcalc : finSum (fun x => finSum (fun y =>
        if S x = true ∧ S y = true ∧ x ≠ y then 1 else 0)) = card S * (card S - 1) := by
      have hrow : ∀ x : Fin v, finSum (fun y => if S x = true ∧ S y = true ∧ x ≠ y then 1 else 0) =
          cond (S x) 1 0 * (card S - 1) := by
        intro x
        cases hxS : S x
        · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero,
            Bool.cond_false, Nat.zero_mul]
        · simp only [true_and, Bool.cond_true, Nat.one_mul]
          have hsub : subS (singleS x) S := fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hxS
          have hd := card_diff_add hsub
          rw [card_single] at hd
          have hcongr : ∀ y : Fin v, (if S y = true ∧ x ≠ y then 1 else 0) =
              cond (diffS S (singleS x) y) 1 0 := by
            intro y; simp only [diffS, singleS]
            by_cases hxy : x = y
            · subst hxy; simp
            · cases S y <;> simp [hxy, Ne.symm hxy]
          rw [finSum_congr hcongr]
          change card (diffS S (singleS x)) = card S - 1
          omega
      rw [finSum_congr hrow, finSum_mul_const]; rfl
    omega
  have hcard_le_t1 : ∀ S ∈ lSpans, card S ≤ t + 1 := by
    intro S hS
    simp only [lSpans, List.mem_filter, decide_eq_true_eq] at hS
    rcases hS.2 with ⟨x, y, hnc, rfl⟩
    exact (Q.span_bounds hnc).2
  have hfiber_le_top : ∀ S ∈ lSpans, fiberCount S ≤ (t + 1) * t := by
    intro S hS
    have h1 := hfiber_le_card S hS
    have h2 := hcard_le_t1 S hS
    have h3 : card S * (card S - 1) ≤ (t + 1) * t :=
      Nat.mul_le_mul h2 (by omega)
    omega
  have hineq_t : v * (s * s * t) ≤ lSpans.length * ((t + 1) * t) := by
    rw [← hsum_fibers]
    have hle := listSum_le hfiber_le_top
    rwa [listSum_const] at hle
  have ht_pos : 0 < t := Q.ht
  have hineq_spans : s * s * v ≤ (t + 1) * lSpans.length := by
    have h1 : (s * s * v) * t = v * (s * s * t) := by
      calc (s * s * v) * t = (v * (s * s)) * t := by rw [Nat.mul_comm (s * s) v]
           _ = v * (s * s * t) := Nat.mul_assoc v (s * s) t
    have h2 : ((t + 1) * lSpans.length) * t = lSpans.length * ((t + 1) * t) := by
      rw [Nat.mul_comm (t + 1) lSpans.length, Nat.mul_assoc]
    rw [← h1, ← h2] at hineq_t
    exact Nat.le_of_mul_le_mul_right hineq_t ht_pos
  have hmain_le : (t + 1) * (2 + 2 * v + b) + s * s * v ≤ (t + 1) * N := by
    have hmul : (t + 1) * N = (t + 1) * (2 + 2 * v + b) + (t + 1) * lSpans.length + (t + 1) * lOther.length := by
      rw [hN_eq, Nat.mul_add, Nat.mul_add]
    omega
  refine ⟨hmain_le, ⟨?_, ?_⟩⟩
  · -- Equality → `AllRegular`
    intro hEq x y hnc
    have hmul : (t + 1) * N = (t + 1) * (2 + 2 * v + b) + (t + 1) * lSpans.length + (t + 1) * lOther.length := by
      rw [hN_eq, Nat.mul_add, Nat.mul_add]
    have hsp_eq : (t + 1) * lSpans.length = s * s * v := by omega
    have hsum_eq : listSum fiberCount lSpans = listSum (fun _ => (t + 1) * t) lSpans := by
      rw [hsum_fibers, listSum_const]
      calc v * (s * s * t) = v * (s * s) * t := (Nat.mul_assoc v (s * s) t).symm
           _ = (s * s * v) * t := by rw [Nat.mul_comm v (s * s)]
           _ = ((t + 1) * lSpans.length) * t := by rw [hsp_eq]
           _ = lSpans.length * ((t + 1) * t) := by
             rw [Nat.mul_comm (t + 1) lSpans.length, Nat.mul_assoc]
    have hall := listSum_eq_imp_forall hfiber_le_top hsum_eq
    have hmem : Q.toSymCtx.cl (pairS x y) ∈ lSpans := by
      simp only [lSpans, List.mem_filter, decide_eq_true_eq]
      exact ⟨(hiffAll _).mpr (Q.toSymCtx.isConcept_cl (pairS x y)), x, y, hnc, rfl⟩
    have hf_eq := hall _ hmem
    have hle_c := hfiber_le_card _ hmem
    have hle_t := (Q.span_bounds hnc).2
    have hge_t : card (Q.toSymCtx.cl (pairS x y)) ≥ t + 1 := by
      exact Classical.byContradiction fun hlt => by
        have hlt1 : card (Q.toSymCtx.cl (pairS x y)) ≤ t := by omega
        have hmul : card (Q.toSymCtx.cl (pairS x y)) * (card (Q.toSymCtx.cl (pairS x y)) - 1) ≤
            t * (t - 1) := Nat.mul_le_mul hlt1 (by omega)
        have hlt2 : t * (t - 1) < (t + 1) * t := by
          have : (t + 1) * t = t * t + t := by rw [Nat.add_mul, Nat.one_mul]
          have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (by omega)
          omega
        omega
    omega
  · -- `AllRegular` → Equality
    intro hreg
    have hOther0 : lOther.length = 0 := by
      cases hL : lOther with
      | nil => rfl
      | cons C _ =>
        exfalso
        have hmem : C ∈ lOther := by rw [hL]; exact List.mem_cons_self ..
        simp only [lOther, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hmem
        have hC : Q.toSymCtx.IsConcept C := (hiffAll C).mp hmem.1
        rcases Q.regular_concept_classification hreg hC with
          rfl | ⟨x, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
        · exact hmem.2.1 (by simp [lBase])
        · exact hmem.2.1 (by simp [lBase, lSingles])
        · exact hmem.2.1 (by simp [lBase, lLines])
        · exact hmem.2.2 ⟨x, y, hnc, rfl⟩
        · exact hmem.2.1 (by simp [lBase, lStars])
        · exact hmem.2.1 (by simp [lBase])
    -- Every `S ∈ lSpans` has `fiberCount S = (t + 1) * t`
    have hfiber_exact : ∀ S ∈ lSpans, fiberCount S = (t + 1) * t := by
      intro S hS
      simp only [lSpans, List.mem_filter, decide_eq_true_eq] at hS
      rcases hS.2 with ⟨a, c, hnc_ac, rfl⟩
      have hcardS : card (Q.toSymCtx.cl (pairS a c)) = t + 1 := hreg a c hnc_ac
      have hEq1 : fiberCount (Q.toSymCtx.cl (pairS a c)) =
          finSum (fun x => finSum (fun y =>
            if Q.toSymCtx.cl (pairS a c) x = true ∧ Q.toSymCtx.cl (pairS a c) y = true ∧ x ≠ y
            then 1 else 0)) := by
        apply finSum_congr; intro x; apply finSum_congr; intro y
        by_cases h : Q.toSymCtx.cl (pairS a c) x = true ∧ Q.toSymCtx.cl (pairS a c) y = true ∧ x ≠ y
        · rcases h with ⟨hxS, hyS, hxy⟩
          have hnc_xy : Q.perp x y = false := Q.span_coclique hnc_ac hxS hyS hxy
          have hsub : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.cl (pairS a c)) := by
            rw [← Q.toSymCtx.cl_idem (pairS a c)]
            exact Q.toSymCtx.cl_mono (fun z hz => by
              simp only [pairS, decide_eq_true_eq] at hz
              rcases hz with rfl | rfl <;> assumption)
          have hcl_eq : Q.toSymCtx.cl (pairS x y) = Q.toSymCtx.cl (pairS a c) :=
            eq_of_sub_of_card_eq hsub (by rw [hreg x y hnc_xy, hcardS])
          simp [hxS, hyS, hxy, hnc_xy, hcl_eq]
        · have hno : ¬ (Q.perp x y = false ∧ Q.toSymCtx.cl (pairS x y) = Q.toSymCtx.cl (pairS a c)) := by
            rintro ⟨hnc_xy, hEq⟩
            apply h
            have hxy : x ≠ y := fun h' => by subst h'; rw [Q.perp_refl] at hnc_xy; cases hnc_xy
            exact ⟨by rw [← hEq]; exact Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS]),
                   by rw [← hEq]; exact Q.toSymCtx.sub_cl (pairS x y) y (by simp [pairS]),
                   hxy⟩
          simp [h, hno]
      rw [hEq1]
      have hrow : ∀ x : Fin v, finSum (fun y =>
          if Q.toSymCtx.cl (pairS a c) x = true ∧ Q.toSymCtx.cl (pairS a c) y = true ∧ x ≠ y
          then 1 else 0) = cond (Q.toSymCtx.cl (pairS a c) x) 1 0 * t := by
        intro x
        cases hxS : Q.toSymCtx.cl (pairS a c) x
        · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero,
            Bool.cond_false, Nat.zero_mul]
        · simp only [true_and, Bool.cond_true, Nat.one_mul]
          have hsub : subS (singleS x) (Q.toSymCtx.cl (pairS a c)) := fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hxS
          have hd := card_diff_add hsub
          rw [card_single, hcardS] at hd
          have hcongr : ∀ y : Fin v,
              (if Q.toSymCtx.cl (pairS a c) y = true ∧ x ≠ y then 1 else 0) =
              cond (diffS (Q.toSymCtx.cl (pairS a c)) (singleS x) y) 1 0 := by
            intro y; simp only [diffS, singleS]
            by_cases hxy : x = y
            · subst hxy; simp
            · cases Q.toSymCtx.cl (pairS a c) y <;> simp [hxy, Ne.symm hxy]
          rw [finSum_congr hcongr]
          change card (diffS (Q.toSymCtx.cl (pairS a c)) (singleS x)) = t
          omega
      rw [finSum_congr hrow, finSum_mul_const]
      change card (Q.toSymCtx.cl (pairS a c)) * t = (t + 1) * t
      rw [hcardS]
    have hsp_t : v * (s * s * t) = lSpans.length * ((t + 1) * t) := by
      rw [← hsum_fibers, listSum_congr hfiber_exact, listSum_const]
    have hsp_eq : (t + 1) * lSpans.length = s * s * v := by
      have h1 : (s * s * v) * t = ((t + 1) * lSpans.length) * t := by
        calc (s * s * v) * t = v * (s * s) * t := by rw [Nat.mul_comm (s * s) v]
             _ = v * (s * s * t) := Nat.mul_assoc v (s * s) t
             _ = lSpans.length * ((t + 1) * t) := hsp_t
             _ = ((t + 1) * lSpans.length) * t := by
               rw [Nat.mul_comm (t + 1) lSpans.length, Nat.mul_assoc]
      exact (Nat.eq_of_mul_eq_mul_right ht_pos h1).symm
    have hN2 : N = (2 + 2 * v + b) + lSpans.length := by omega
    rw [hN2, Nat.mul_add, hsp_eq]

/-- Mathlib `Fintype.card` version of the universal concept-count lower bound (`M4`). -/
theorem gq_mathlib_concept_card_lower_bound_and_equality {v b s t : Nat} (Q : FinGQ v b s t) :
    (t + 1) * (2 + 2 * v + b) + s * s * v ≤
      (t + 1) * Fintype.card (Concept (Fin v) (Fin v) Q.toSymCtx.Rel) ∧
    ((t + 1) * Fintype.card (Concept (Fin v) (Fin v) Q.toSymCtx.Rel) =
      (t + 1) * (2 + 2 * v + b) + s * s * v ↔ Q.AllRegular) :=
  Q.gq_concept_count_lower_bound_and_equality
    ((Q.toSymCtx.hasConceptCount_iff_fintype_card _).mpr rfl)

-- ============================================================================
-- Section 4: Exterior Span-Covering Defect & Tier-2 Modularity (Theorems 5 & 6)
-- ============================================================================

def traceStarUnion {v b s t : Nat} (Q : FinGQ v b s t) (T : SetF v) : SetF v :=
  fun z => decide (∃ u, T u = true ∧ Q.perp u z = true)

def exteriorOf {v b s t : Nat} (Q : FinGQ v b s t) (T : SetF v) : SetF v :=
  complS (Q.traceStarUnion T)

theorem traceStarUnion_iff {v b s t : Nat} (Q : FinGQ v b s t) (T : SetF v) (z : Fin v) :
    Q.traceStarUnion T z = true ↔ ∃ u, T u = true ∧ Q.perp u z = true := by
  simp [traceStarUnion]

theorem exteriorOf_iff {v b s t : Nat} (Q : FinGQ v b s t) (T : SetF v) (z : Fin v) :
    Q.exteriorOf T z = true ↔ ∀ u, T u = true → Q.perp u z = false := by
  simp only [exteriorOf, complS, traceStarUnion, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
  constructor
  · intro h u hu
    cases hp : Q.perp u z
    · rfl
    · exact absurd hp (h u hu)
  · intro h u hu hp; rw [h u hu] at hp; cases hp

-- No point outside a regular span `S` is collinear with 2 distinct points of its trace `T`
theorem regular_exterior_unique_trace_nbr {v b s t : Nat} (Q : FinGQ v b s t)
    {x y : Fin v} (hreg : Q.IsRegularPair x y) {z u₁ u₂ : Fin v}
    (hz : Q.toSymCtx.cl (pairS x y) z = false)
    (hu1 : Q.toSymCtx.perpOf (pairS x y) u₁ = true)
    (hu2 : Q.toSymCtx.perpOf (pairS x y) u₂ = true)
    (hp1 : Q.perp u₁ z = true) (hp2 : Q.perp u₂ z = true) : u₁ = u₂ := by
  exact Classical.byContradiction fun hne => by
    have hEq := Q.span_eq_trace_of_regular hreg.1 hreg.2 hu1 hu2 hne
    have hzS : Q.toSymCtx.cl (pairS x y) z = true := by
      rw [hEq, SymCtx.perpOf_iff]
      intro a ha; simp only [pairS, decide_eq_true_eq] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [hz] at hzS; cases hzS

-- ============================================================================
-- Theorem 5: Exterior Span-Covering Defect Identity & Payne–Thas Inequality
-- ============================================================================

theorem gq_exterior_defect_identity_and_payne_thas_bound {v b s t : Nat} (Q : FinGQ v b s t) :
    (∀ x y, Q.IsRegularPair x y →
      ((card (Q.exteriorOf (Q.toSymCtx.perpOf (pairS x y))) : Int) =
        (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1)) ∧
      (Q.exteriorOf (Q.toSymCtx.perpOf (pairS x y)) = emptyS ↔ s = 1 ∨ s = t)) ∧
    ((∃ x y, Q.IsRegularPair x y) → s = 1 ∨ t ≤ s) := by
  have hmain : ∀ x y, Q.IsRegularPair x y →
      (card (Q.exteriorOf (Q.toSymCtx.perpOf (pairS x y))) : Int) =
      (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) := by
    intro x y hreg
    let S := Q.toSymCtx.cl (pairS x y)
    let T := Q.toSymCtx.perpOf (pairS x y)
    let U := Q.traceStarUnion T
    have hS_sub_U : subS S U := by
      intro z hzS
      rw [traceStarUnion_iff]
      have hpos : 0 < card T := by rw [Q.trace_card hreg.1]; omega
      rcases (card_pos_iff_exists T).mp hpos with ⟨u, huT⟩
      refine ⟨u, huT, ?_⟩
      change Q.toSymCtx.perpOf T z = true at hzS
      rw [SymCtx.perpOf_iff] at hzS
      exact hzS u huT
    -- Double-count pairs `(z, u)` with `z ∈ U \ S`, `u ∈ T`, `u ~ z`
    have h1 : finSum (fun z => finSum (fun u =>
        if diffS U S z = true ∧ T u = true ∧ Q.perp u z = true then 1 else 0)) =
        card (diffS U S) := by
      simp only [card]
      apply finSum_congr; intro z
      cases hz : diffS U S z
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero, Bool.cond_false]
      · simp only [true_and, Bool.cond_true]
        simp only [diffS, Bool.and_eq_true, Bool.not_eq_true'] at hz
        rcases (Q.traceStarUnion_iff T z).mp hz.1 with ⟨u0, hu0T, hu0z⟩
        have hsing : ∀ u : Fin v, (if T u = true ∧ Q.perp u z = true then 1 else 0) =
            (if u = u0 then 1 else 0) := by
          intro u
          by_cases hu : u = u0
          · subst hu; simp [hu0T, hu0z]
          · have hno : ¬ (T u = true ∧ Q.perp u z = true) := by
              rintro ⟨huT, huz⟩
              exact hu (Q.regular_exterior_unique_trace_nbr hreg hz.2 huT hu0T huz hu0z)
            simp [hu, hno]
        rw [finSum_congr hsing, finSum_single]
    have h2 : finSum (fun u => finSum (fun z =>
        if diffS U S z = true ∧ T u = true ∧ Q.perp u z = true then 1 else 0)) =
        (t + 1) * (1 + s * (t + 1) - (t + 1)) := by
      have hterm : ∀ u : Fin v, finSum (fun z =>
          if diffS U S z = true ∧ T u = true ∧ Q.perp u z = true then 1 else 0) =
          cond (T u) 1 0 * (1 + s * (t + 1) - (t + 1)) := by
        intro u
        cases huT : T u
        · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, finSum_const, Nat.mul_zero,
            Bool.cond_false, Nat.zero_mul]
        · simp only [true_and, Bool.cond_true, Nat.one_mul]
          have hsub : subS S (Q.toSymCtx.star u) := by
            intro z hzS
            change Q.toSymCtx.perpOf T z = true at hzS
            rw [SymCtx.perpOf_iff] at hzS
            exact hzS u huT
          have hd := card_diff_add hsub
          rw [Q.star_card u, hreg.2] at hd
          have hcongr : ∀ z : Fin v,
              (if diffS U S z = true ∧ Q.perp u z = true then 1 else 0) =
              cond (diffS (Q.toSymCtx.star u) S z) 1 0 := by
            intro z
            simp only [diffS, SymCtx.star, toSymCtx]
            cases huz : Q.perp u z
            · simp
            · have hzU : U z = true := (Q.traceStarUnion_iff T z).mpr ⟨u, huT, huz⟩
              by_cases hzS : S z = true <;> simp [hzU, hzS]
          rw [finSum_congr hcongr]
          change card (diffS (Q.toSymCtx.star u) S) = 1 + s * (t + 1) - (t + 1)
          omega
      rw [finSum_congr hterm, finSum_mul_const]
      change card T * _ = _
      rw [Q.trace_card hreg.1]
    have hU_card : card U = (t + 1) + (t + 1) * (1 + s * (t + 1) - (t + 1)) := by
      have hd := card_diff_add hS_sub_U
      have hdiff : card (diffS U S) = (t + 1) * (1 + s * (t + 1) - (t + 1)) := by
        rw [← h1, finSum_swap, h2]
      rw [hdiff, hreg.2] at hd
      omega
    have hcompl := card_compl_add U
    have hv := Q.point_count
    have hs := Q.hs
    have hsub_ge : t + 1 ≤ 1 + s * (t + 1) := by
      have : t + 1 ≤ s * (t + 1) := by
        calc t + 1 = 1 * (t + 1) := (Nat.one_mul _).symm
             _ ≤ s * (t + 1) := Nat.mul_le_mul_right (t + 1) hs
      omega
    -- Lift to `Int` cleanly
    have hU_int : (card U : Int) = ((t : Int) + 1) * (1 + (s : Int) * ((t : Int) + 1) - (t : Int)) := by
      have hnat : card U = (t + 1) + (t + 1) * (1 + s * (t + 1) - (t + 1)) := hU_card
      have hcast : ((1 + s * (t + 1) - (t + 1) : Nat) : Int) =
          1 + (s : Int) * ((t : Int) + 1) - ((t : Int) + 1) := by
        have hm : ((s * (t + 1) : Nat) : Int) = (s : Int) * ((t : Int) + 1) := by
          rw [Int.natCast_mul, Int.natCast_add]; rfl
        omega
      have hmul : (((t + 1) * (1 + s * (t + 1) - (t + 1)) : Nat) : Int) =
          ((t : Int) + 1) * (1 + (s : Int) * ((t : Int) + 1) - ((t : Int) + 1)) := by
        rw [Int.natCast_mul, hcast]; simp
      have hadd : (card U : Int) = ((t : Int) + 1) +
          ((t : Int) + 1) * (1 + (s : Int) * ((t : Int) + 1) - ((t : Int) + 1)) := by
        rw [hnat, Int.natCast_add, hmul]; simp
      rw [hadd]
      have h1 : ((t : Int) + 1) * (1 + (s : Int) * ((t : Int) + 1) - ((t : Int) + 1)) =
          ((t : Int) + 1) * (1 + (s : Int) * ((t : Int) + 1) - (t : Int) - 1) := by
        congr 1; omega
      rw [h1, Int.mul_sub, Int.mul_one]
      omega
    have hv_int : (v : Int) = ((s : Int) + 1) * ((s : Int) * (t : Int) + 1) := by
      rw [hv]; simp
    have hext_int : (card (Q.exteriorOf T) : Int) = (v : Int) - (card U : Int) := by
      change (card (complS U) : Int) = (v : Int) - (card U : Int)
      omega
    rw [hext_int, hv_int, hU_int]
    -- Pure polynomial identity in `Int`
    have hpoly : ∀ (a c : Int),
        (a + 1) * (a * c + 1) - (c + 1) * (1 + a * (c + 1) - c) = c * (a - c) * (a - 1) := by
      intro a c
      have lhs1 : (a + 1) * (a * c + 1) = a * a * c + a + a * c + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]; omega
      have mid : 1 + a * (c + 1) - c = a * c + a - c + 1 := by
        rw [Int.mul_add, Int.mul_one]; omega
      have lhs2 : (c + 1) * (1 + a * (c + 1) - c) =
          a * c * c + 2 * (a * c) - c * c + a + 1 := by
        rw [mid, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_one]
        have hc1 : c * (a * c) = a * c * c := by
          rw [Int.mul_comm c (a * c)]
        have hc2 : c * a = a * c := Int.mul_comm c a
        omega
      have rhs : c * (a - c) * (a - 1) = a * a * c - a * c * c - a * c + c * c := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_sub c a c, Int.sub_mul]
        have hr1 : c * a * a = a * a * c := by
          rw [Int.mul_comm c a, Int.mul_assoc, Int.mul_comm c a, ← Int.mul_assoc]
        have hr2 : c * c * a = a * c * c := by
          rw [Int.mul_comm (c * c) a, Int.mul_assoc]
        have hr3 : c * a = a * c := Int.mul_comm c a
        omega
      rw [lhs1, lhs2, rhs]; omega
    exact hpoly (s : Int) (t : Int)
  refine ⟨fun x y hreg => ⟨hmain x y hreg, ?_⟩, ?_⟩
  · have hid := hmain x y hreg
    constructor
    · intro hEq
      rw [hEq, card_empty] at hid
      have hzero : (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) = 0 := hid.symm
      rcases Int.mul_eq_zero.mp hzero with h1 | h2
      · rcases Int.mul_eq_zero.mp h1 with ht0 | hst
        · have := Q.ht; omega
        · right; omega
      · left; omega
    · intro hor
      have h0 : (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) = 0 := by
        rcases hor with rfl | rfl <;> simp
      rw [h0] at hid
      have hc0 : card (Q.exteriorOf (Q.toSymCtx.perpOf (pairS x y))) = 0 := by omega
      exact (card_eq_zero_iff _).mp hc0
  · rintro ⟨x, y, hreg⟩
    have hid := hmain x y hreg
    have hnn : (0 : Int) ≤ (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) := by omega
    by_cases hs1 : s = 1
    · exact Or.inl hs1
    · right
      have hs2 : 2 ≤ s := by have := Q.hs; omega
      have ht1 : 1 ≤ t := Q.ht
      have hpos1 : (0 : Int) < (s : Int) - 1 := by omega
      have hpos2 : (0 : Int) < (t : Int) := by omega
      exact Classical.byContradiction fun hlt => by
        have hneg : (s : Int) - (t : Int) < 0 := by omega
        have hm1 : (t : Int) * ((s : Int) - (t : Int)) < 0 :=
          Int.mul_neg_of_pos_of_neg hpos2 hneg
        have hm2 : (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) < 0 :=
          Int.mul_neg_of_neg_of_pos hm1 hpos1
        omega

-- ============================================================================
-- Theorem 6 (Tier-2 Equivalence): Modularity ↔ Semimodularity ↔ Regular & Zero Defect
-- ============================================================================

-- Helper: in an `AllRegular` GQ, any two distinct points of a rank-2 concept have the same polar
theorem rank2_pair_perp_eq {v b s t : Nat} (Q : FinGQ v b s t) (hreg : Q.AllRegular)
    {C : SetF v} (hC2 : (∃ L, C = Q.lineSet L) ∨ (∃ x y, Q.perp x y = false ∧ C = Q.toSymCtx.cl (pairS x y)))
    {p q : Fin v} (hpq : p ≠ q) (hpC : C p = true) (hqC : C q = true) :
    Q.toSymCtx.perpOf (pairS p q) = Q.toSymCtx.perpOf C := by
  rcases hC2 with ⟨L, rfl⟩ | ⟨x, y, hnc, rfl⟩
  · rw [Q.perpOf_collinear_pair hpq hpC hqC, Q.line_self_dual]
  · have hnc_pq : Q.perp p q = false := Q.span_coclique hnc hpC hqC hpq
    have hsub : subS (Q.toSymCtx.cl (pairS p q)) (Q.toSymCtx.cl (pairS x y)) := by
      rw [← Q.toSymCtx.cl_idem (pairS x y)]
      exact Q.toSymCtx.cl_mono (fun z hz => by
        simp only [pairS, decide_eq_true_eq] at hz
        rcases hz with rfl | rfl <;> assumption)
    have hcl_eq : Q.toSymCtx.cl (pairS p q) = Q.toSymCtx.cl (pairS x y) :=
      eq_of_sub_of_card_eq hsub (by rw [hreg p q hnc_pq, hreg x y hnc])
    rw [← Q.toSymCtx.perpOf_cl (pairS p q), hcl_eq]

-- Helper: `regRank (perpOf C) = 4 - regRank C` for every concept `C` in an `AllRegular` GQ
theorem regRank_perpOf {v b s t : Nat} (Q : FinGQ v b s t) (hreg : Q.AllRegular)
    {C : SetF v} (hC : Q.toSymCtx.IsConcept C) :
    Q.regRank (Q.toSymCtx.perpOf C) + Q.regRank C = 4 := by
  rcases Q.regular_concept_classification hreg hC with
    rfl | ⟨x, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
  · rw [Q.toSymCtx.perpOf_empty, Q.regRank_full, Q.regRank_empty]
  · rw [Q.toSymCtx.perpOf_single, Q.regRank_star, Q.regRank_single]
  · rw [Q.line_self_dual, Q.regRank_line]
  · rw [Q.toSymCtx.perpOf_cl]
    have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
      rw [Q.trace_card hnc]; have := Q.ht; omega
    rcases exists_two_of_two_le_card htr with ⟨u, w, huw, hu, hw⟩
    have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
    have hT_eq : Q.toSymCtx.perpOf (pairS x y) = Q.toSymCtx.cl (pairS u w) := by
      have h1 := Q.span_eq_trace_of_regular hnc (hreg x y hnc) hu hw huw
      have h2 := congrArg Q.toSymCtx.perpOf h1
      rw [Q.toSymCtx.perpOf_cl] at h2
      exact h2
    rw [hT_eq, Q.regRank_span huw_nc, Q.regRank_span hnc]
  · have h1 : Q.toSymCtx.perpOf (Q.toSymCtx.star w) = singleS w := by
      rw [← Q.toSymCtx.perpOf_single w]; exact Q.isConcept_single w
    rw [h1, Q.regRank_single, Q.regRank_star]
  · have h1 : Q.toSymCtx.perpOf (fullS (n := v)) = emptyS := by
      rw [← Q.toSymCtx.perpOf_empty]; exact Q.isConcept_empty
    rw [h1, Q.regRank_empty, Q.regRank_full]

theorem gq_modular_iff_semimodular_iff_regular_zero_defect {v b s t : Nat} (Q : FinGQ v b s t) :
    (Q.toSymCtx.IsModular ↔ Q.toSymCtx.IsUpperSemimodular) ∧
    (Q.toSymCtx.IsUpperSemimodular ↔ Q.toSymCtx.IsLowerSemimodular) ∧
    (Q.toSymCtx.IsUpperSemimodular ↔ (Q.AllRegular ∧ (s = 1 ∨ s = t))) ∧
    ((Q.AllRegular ∧ (s = 1 ∨ s = t)) ↔
      (Q.AllRegular ∧ (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) = 0)) := by
  -- 1. `IsUpperSemimodular → AllRegular` (direct 6-line geometric counterexample)
  have hUSM_reg : Q.toSymCtx.IsUpperSemimodular → Q.AllRegular := by
    intro hU x y hnc
    have hhi := (Q.span_bounds hnc).2
    exact Classical.byContradiction fun hne => by
      have hlt : card (Q.toSymCtx.cl (pairS x y)) < t + 1 := by omega
      have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
        rw [Q.trace_card hnc]; have := Q.ht; omega
      rcases exists_two_of_two_le_card htr with ⟨u, w, huw, hu, hw⟩
      have huw_nc : Q.perp u w = false := Q.trace_coclique hnc hu hw huw
      have hxu : Q.perp x u = true := (Q.toSymCtx.perpOf_iff _ _).mp hu x (by simp [pairS])
      have hxw : Q.perp x w = true := (Q.toSymCtx.perpOf_iff _ _).mp hw x (by simp [pairS])
      have hyu : Q.perp y u = true := (Q.toSymCtx.perpOf_iff _ _).mp hu y (by simp [pairS])
      have hne_xu : x ≠ u := fun h => by subst h; rw [Q.perp_symm, hnc] at hyu; cases hyu
      rw [perp_iff] at hxu
      rcases hxu with hEq | ⟨L, hxL, huL⟩
      · exact hne_xu hEq
      · -- `X = lineSet L`, `Y = cl {x, y}`: `meet X Y = {x}` and `join X Y = star u`
        have hmeet : Q.toSymCtx.meet (Q.lineSet L) (Q.toSymCtx.cl (pairS x y)) = singleS x := by
          apply setF_ext; intro z
          simp only [SymCtx.meet, interS, Bool.and_eq_true, singleS, decide_eq_true_eq]
          constructor
          · rintro ⟨hzL, hzS⟩
            exact Classical.byContradiction fun hzx => by
              have hnc_zx := Q.span_coclique hnc hzS
                (Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])) hzx
              have hp : Q.perp z x = true := by rw [perp_iff]; exact Or.inr ⟨L, hzL, hxL⟩
              rw [hnc_zx] at hp; cases hp
          · intro hz; rw [hz]; exact ⟨hxL, Q.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])⟩
        have hjoin : Q.toSymCtx.join (Q.lineSet L) (Q.toSymCtx.cl (pairS x y)) = Q.toSymCtx.star u := by
          have hperp : Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet L) (Q.toSymCtx.cl (pairS x y))) =
              singleS u := by
            rw [Q.toSymCtx.perpOf_join, Q.line_self_dual, Q.toSymCtx.perpOf_cl]
            apply setF_ext; intro z
            simp only [SymCtx.meet, interS, Bool.and_eq_true, singleS, decide_eq_true_eq]
            constructor
            · rintro ⟨hzL, hzT⟩
              have hyL : Q.inc y L = false := by
                cases h : Q.inc y L
                · rfl
                · exfalso
                  have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, h⟩
                  rw [hnc] at this; cases this
              rcases Q.gq_axiom y L hyL with ⟨q, _, _, huniq⟩
              have hyz : Q.perp y z = true := (Q.toSymCtx.perpOf_iff _ _).mp hzT y (by simp [pairS])
              rw [perp_iff] at hyu hyz
              have huq : u = q := by
                rcases hyu with rfl | ⟨M, h1, h2⟩
                · rw [huL] at hyL; cases hyL
                · exact huniq u huL ⟨M, h1, h2⟩
              have hzq : z = q := by
                rcases hyz with rfl | ⟨M, h1, h2⟩
                · change Q.inc y L = true at hzL; rw [hzL] at hyL; cases hyL
                · exact huniq z hzL ⟨M, h1, h2⟩
              exact hzq.trans huq.symm
            · rintro rfl; exact ⟨huL, hu⟩
          rw [← Q.toSymCtx.isConcept_join (Q.lineSet L) (Q.toSymCtx.cl (pairS x y)),
              SymCtx.cl, hperp, Q.toSymCtx.perpOf_single]
        have hcov := hU (Q.lineSet L) (Q.toSymCtx.cl (pairS x y))
          (Q.isConcept_line L) (Q.toSymCtx.isConcept_cl (pairS x y))
          (by rw [hmeet]; exact Q.covers_single_line hxL)
        rw [hjoin] at hcov
        -- Yet `cl {x, y} ⊂ {u, w}⊥ ⊂ u⊥` strictly!
        have hsub1 : subS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.perpOf (pairS u w)) :=
          Q.toSymCtx.perpOf_anti (fun z hz => by
            simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
        have hsub2 : subS (Q.toSymCtx.perpOf (pairS u w)) (Q.toSymCtx.star u) := by
          rw [← Q.toSymCtx.perpOf_single u]
          exact Q.toSymCtx.perpOf_anti (fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS])
        rcases hcov.2.2.2 (Q.toSymCtx.perpOf (pairS u w)) (Q.toSymCtx.isConcept_perpOf (pairS u w))
          hsub1 hsub2 with hEq | hEq
        · have hc := congrArg card hEq; rw [Q.trace_card huw_nc] at hc; omega
        · have huin : Q.toSymCtx.perpOf (pairS u w) u = true := by rw [hEq]; exact Q.perp_refl u
          have hwu := (Q.toSymCtx.perpOf_iff _ _).mp huin w (by simp [pairS])
          simp only [toSymCtx] at hwu; rw [Q.perp_symm, huw_nc] at hwu; cases hwu
  -- 2. `IsUpperSemimodular → (s = 1 ∨ s = t)` (exterior point counterexample)
  have hUSM_zero : Q.toSymCtx.IsUpperSemimodular → s = 1 ∨ s = t := by
    intro hU
    have hreg := hUSM_reg hU
    have x0 : Fin v := ⟨0, Q.hv⟩
    rcases Q.exists_noncollinear x0 with ⟨y0, hnc⟩
    have hreg0 : Q.IsRegularPair x0 y0 := ⟨hnc, hreg x0 y0 hnc⟩
    have hiff := ((Q.gq_exterior_defect_identity_and_payne_thas_bound).1 x0 y0 hreg0).2
    rw [← hiff]
    exact Classical.byContradiction fun hne => by
      have hpos : 0 < card (Q.exteriorOf (Q.toSymCtx.perpOf (pairS x0 y0))) :=
        card_pos_of_ne_empty hne
      rcases (card_pos_iff_exists _).mp hpos with ⟨z, hzExt⟩
      have hzAll := (Q.exteriorOf_iff _ z).mp hzExt
      -- `X = {z}`, `Y = S`: `meet = ∅`, `join = fullS`, yet `S ⊂ u⊥ ⊂ fullS`!
      have htr_pos : 0 < card (Q.toSymCtx.perpOf (pairS x0 y0)) := by
        rw [Q.trace_card hnc]; omega
      rcases (card_pos_iff_exists _).mp htr_pos with ⟨u, huT⟩
      have hzS : Q.toSymCtx.cl (pairS x0 y0) z = false := by
        cases h : Q.toSymCtx.cl (pairS x0 y0) z
        · rfl
        · exfalso
          rw [SymCtx.cl, SymCtx.perpOf_iff] at h
          have huz := h u huT
          simp only [toSymCtx] at huz
          rw [hzAll u huT] at huz; cases huz
      have hmeet : Q.toSymCtx.meet (singleS z) (Q.toSymCtx.cl (pairS x0 y0)) = emptyS := by
        apply setF_ext; intro a
        simp only [SymCtx.meet, interS, singleS, emptyS, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl, haS⟩; rw [hzS] at haS; cases haS
        · intro h; cases h
      have hjoin : Q.toSymCtx.join (singleS z) (Q.toSymCtx.cl (pairS x0 y0)) = fullS := by
        have hperp : Q.toSymCtx.perpOf (Q.toSymCtx.join (singleS z) (Q.toSymCtx.cl (pairS x0 y0))) =
            emptyS := by
          rw [Q.toSymCtx.perpOf_join, Q.toSymCtx.perpOf_single, Q.toSymCtx.perpOf_cl]
          apply setF_ext; intro a
          simp only [SymCtx.meet, interS, SymCtx.star, toSymCtx, emptyS, Bool.and_eq_true]
          constructor
          · rintro ⟨hza, haT⟩
            rw [Q.perp_symm, hzAll a haT] at hza; cases hza
          · intro h; cases h
        rw [← Q.toSymCtx.isConcept_join (singleS z) (Q.toSymCtx.cl (pairS x0 y0)),
            SymCtx.cl, hperp, Q.toSymCtx.perpOf_empty]
      have hcov := hU (singleS z) (Q.toSymCtx.cl (pairS x0 y0))
        (Q.isConcept_single z) (Q.toSymCtx.isConcept_cl (pairS x0 y0))
        (by rw [hmeet]; exact Q.covers_empty_single z)
      rw [hjoin] at hcov
      have hsub1 : subS (Q.toSymCtx.cl (pairS x0 y0)) (Q.toSymCtx.star u) := by
        rw [← Q.toSymCtx.perpOf_single u]
        exact Q.toSymCtx.perpOf_anti (fun a ha => by
          simp only [singleS, decide_eq_true_eq] at ha; rw [ha]; exact huT)
      rcases hcov.2.2.2 (Q.toSymCtx.star u) (Q.toSymCtx.isConcept_star u) hsub1 (fun _ _ => rfl) with hEq | hEq
      · have hgt := Q.star_card_gt_span_card u hnc; rw [hEq] at hgt; omega
      · have hlt := Q.star_card_lt_v u; rw [hEq, card_full] at hlt; omega
  -- 3. `AllRegular ∧ (s = 1 ∨ s = t) → IsModular` via rank modularity `rk(X∧Y) + rk(X∨Y) = rk(X) + rk(Y)`
  have hRegZero_mod : (Q.AllRegular ∧ (s = 1 ∨ s = t)) → Q.toSymCtx.IsModular := by
    rintro ⟨hreg, hzero⟩
    -- Zero exterior defect for every regular pair `(x, y)`
    have hcov_all : ∀ x y, Q.perp x y = false → ∀ z,
        ∃ u, Q.toSymCtx.perpOf (pairS x y) u = true ∧ Q.perp u z = true := by
      intro x y hnc z
      have hregxy : Q.IsRegularPair x y := ⟨hnc, hreg x y hnc⟩
      have hext := (((Q.gq_exterior_defect_identity_and_payne_thas_bound).1 x y hregxy).2).mpr hzero
      have hzU : Q.traceStarUnion (Q.toSymCtx.perpOf (pairS x y)) z = true := by
        have hzf : Q.exteriorOf (Q.toSymCtx.perpOf (pairS x y)) z = false := by rw [hext]; rfl
        simp only [exteriorOf, complS, Bool.not_eq_false'] at hzf; exact hzf
      exact (Q.traceStarUnion_iff _ z).mp hzU
    -- Helper: for distinct rank-2 concepts `X, Y`, `X ∩ Y ≠ ∅ → X⊥ ∩ Y⊥ ≠ ∅`
    have hrank2_meet : ∀ X Y,
        ((∃ L, X = Q.lineSet L) ∨ (∃ x y, Q.perp x y = false ∧ X = Q.toSymCtx.cl (pairS x y))) →
        ((∃ L, Y = Q.lineSet L) ∨ (∃ x y, Q.perp x y = false ∧ Y = Q.toSymCtx.cl (pairS x y))) →
        X ≠ Y → (∃ p, X p = true ∧ Y p = true) →
        ∃ u, Q.toSymCtx.perpOf X u = true ∧ Q.toSymCtx.perpOf Y u = true := by
      intro X Y hX2 hY2 hXY ⟨p, hpX, hpY⟩
      rcases hY2 with ⟨LY, rfl⟩ | ⟨a, c, hncY, rfl⟩
      · -- `Y = lineSet LY`: `Y⊥ = lineSet LY`
        rcases hX2 with ⟨LX, rfl⟩ | ⟨a, c, hncX, rfl⟩
        · exact ⟨p, by rw [Q.line_self_dual]; exact hpX, by rw [Q.line_self_dual]; exact hpY⟩
        · -- `X = cl {a, c}`, `Y = lineSet LY`: pick `q ∈ LY \ {p}`, project to `X⊥`
          have hLs : card (Q.lineSet LY) = s + 1 := Q.line_size LY
          have hsubp : subS (singleS p) (Q.lineSet LY) := fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hpY
          have hnep : singleS p ≠ Q.lineSet LY := fun h => by
            have hc := congrArg card h; rw [card_single, hLs] at hc; have := Q.hs; omega
          rcases ssubS_exists ⟨hsubp, hnep⟩ with ⟨q, hqY, hqp⟩
          have hpq : p ≠ q := fun h => by subst h; simp [singleS] at hqp
          rcases hcov_all a c hncX q with ⟨u, huT, huq⟩
          have hup : Q.perp u p = true := by
            rw [SymCtx.cl, SymCtx.perpOf_iff] at hpX; exact hpX u huT
          have huL : Q.lineSet LY u = true := by
            rw [← Q.perpOf_collinear_pair hpq hpY hqY, SymCtx.perpOf_iff]
            intro z hz; simp only [pairS, decide_eq_true_eq] at hz
            rcases hz with rfl | rfl
            · simp only [toSymCtx]; rw [Q.perp_symm]; exact hup
            · simp only [toSymCtx]; rw [Q.perp_symm]; exact huq
          exact ⟨u, by rw [Q.toSymCtx.perpOf_cl]; exact huT,
                 by rw [Q.line_self_dual]; exact huL⟩
      · -- `Y = cl {a, c}` (regular span): pick `q ∈ X \ {p}`, project to `Y⊥`!
        have hXge2 : 2 ≤ card X := by
          rcases hX2 with ⟨LX, rfl⟩ | ⟨x, y, hncX, rfl⟩
          · have hLs : card (Q.lineSet LX) = s + 1 := Q.line_size LX; have := Q.hs; omega
          · exact (Q.span_bounds hncX).1
        have hsubp : subS (singleS p) X := fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hpX
        have hnep : singleS p ≠ X := fun h => by
          have hc := congrArg card h; rw [card_single] at hc; omega
        rcases ssubS_exists ⟨hsubp, hnep⟩ with ⟨q, hqX, hqp⟩
        have hpq : p ≠ q := fun h => by subst h; simp [singleS] at hqp
        rcases hcov_all a c hncY q with ⟨u, huT, huq⟩
        have hup : Q.perp u p = true := by
          rw [SymCtx.cl, SymCtx.perpOf_iff] at hpY; exact hpY u huT
        have huX : Q.toSymCtx.perpOf X u = true := by
          rw [← Q.rank2_pair_perp_eq hreg hX2 hpq hpX hqX, SymCtx.perpOf_iff]
          intro z hz; simp only [pairS, decide_eq_true_eq] at hz
          rcases hz with rfl | rfl
          · simp only [toSymCtx]; rw [Q.perp_symm]; exact hup
          · simp only [toSymCtx]; rw [Q.perp_symm]; exact huq
        exact ⟨u, huX, by rw [Q.toSymCtx.perpOf_cl]; exact huT⟩
    -- Helper: rank modularity for pairs with `rk X ≤ rk Y` and `rk X + rk Y ≤ 4`
    have hmod_le : ∀ X Y, Q.toSymCtx.IsConcept X → Q.toSymCtx.IsConcept Y →
        Q.regRank X ≤ Q.regRank Y → Q.regRank X + Q.regRank Y ≤ 4 →
        Q.regRank (Q.toSymCtx.meet X Y) + Q.regRank (Q.toSymCtx.join X Y) =
        Q.regRank X + Q.regRank Y := by
      intro X Y hX hY hle hsum
      by_cases hsub : subS X Y
      · rw [Q.toSymCtx.meet_eq_left_of_sub hsub, Q.toSymCtx.join_eq_right_of_sub hY hsub]
      · rcases Q.regular_concept_classification hreg hX with
          rfl | ⟨x, rfl⟩ | ⟨LX, rfl⟩ | ⟨x, y, hncX, rfl⟩ | ⟨w, rfl⟩ | rfl
        · exact absurd (fun _ h => by simp [emptyS] at h) hsub
        · -- `X = {x}` (rank 1), `x ∉ Y` (so `meet = emptyS`)
          have hxY : Y x = false := by
            cases h : Y x
            · rfl
            · exfalso; exact hsub (fun z hz => by
                simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact h)
          have hmeet0 : Q.toSymCtx.meet (singleS x) Y = emptyS := by
            apply setF_ext; intro z
            simp only [SymCtx.meet, interS, singleS, emptyS, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨rfl, hzY⟩; rw [hxY] at hzY; cases hzY
            · intro h; cases h
          rw [hmeet0, Q.regRank_empty, Q.regRank_single, Nat.zero_add]
          rcases Q.regular_concept_classification hreg hY with
            rfl | ⟨y, rfl⟩ | ⟨LY, rfl⟩ | ⟨a, c, hncY, rfl⟩ | ⟨w, rfl⟩ | rfl
          · rw [Q.regRank_single, Q.regRank_empty] at hle; omega
          · -- `Y = {y}`, `x ≠ y`: `join = cl {x, y}` has rank 2
            have hxy : x ≠ y := fun h => by subst h; simp [singleS] at hxY
            have hJ : Q.toSymCtx.join (singleS x) (singleS y) = Q.toSymCtx.cl (pairS x y) := by
              have hu : unionS (singleS x) (singleS y) = pairS x y :=
                setF_ext (fun z => by simp [unionS, singleS, pairS])
              simp only [SymCtx.join, hu]
            rw [hJ, Q.regRank_single]
            cases hp : Q.perp x y
            · rw [Q.regRank_span hp]
            · rw [perp_iff] at hp
              rcases hp with rfl | ⟨L, hxL, hyL⟩
              · exact absurd rfl hxy
              · rw [SymCtx.cl, Q.perpOf_collinear_pair hxy hxL hyL, Q.line_self_dual, Q.regRank_line]
          · -- `Y = lineSet LY`, `x ∉ LY`: `join = star u` (rank 3)
            rw [Q.regRank_line]
            rcases Q.gq_axiom x LY hxY with ⟨u, huL, ⟨M, hxM, huM⟩, huniq⟩
            have hJ : Q.toSymCtx.join (singleS x) (Q.lineSet LY) = Q.toSymCtx.star u := by
              have hp : Q.toSymCtx.perpOf (Q.toSymCtx.join (singleS x) (Q.lineSet LY)) = singleS u := by
                rw [Q.toSymCtx.perpOf_join, Q.toSymCtx.perpOf_single, Q.line_self_dual]
                apply setF_ext; intro z
                simp only [SymCtx.meet, interS, SymCtx.star, toSymCtx, singleS,
                  Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · rintro ⟨hxz, hzL⟩
                  rw [perp_iff] at hxz
                  rcases hxz with rfl | ⟨N, h1, h2⟩
                  · rw [hzL] at hxY; cases hxY
                  · exact huniq z hzL ⟨N, h1, h2⟩
                · rintro rfl; exact ⟨by rw [perp_iff]; exact Or.inr ⟨M, hxM, huM⟩, huL⟩
              rw [← Q.toSymCtx.isConcept_join (singleS x) (Q.lineSet LY),
                  SymCtx.cl, hp, Q.toSymCtx.perpOf_single]
            rw [hJ, Q.regRank_star]
          · -- `Y = cl {a, c}`, `x ∉ Y`: zero exterior defect gives unique `u ∈ T` with `u ~ x`, so `join = star u`
            rw [Q.regRank_span hncY]
            rcases hcov_all a c hncY x with ⟨u, huT, hux⟩
            have hJ : Q.toSymCtx.join (singleS x) (Q.toSymCtx.cl (pairS a c)) = Q.toSymCtx.star u := by
              have hp : Q.toSymCtx.perpOf (Q.toSymCtx.join (singleS x) (Q.toSymCtx.cl (pairS a c))) =
                  singleS u := by
                rw [Q.toSymCtx.perpOf_join, Q.toSymCtx.perpOf_single, Q.toSymCtx.perpOf_cl]
                apply setF_ext; intro z
                simp only [SymCtx.meet, interS, SymCtx.star, toSymCtx, singleS,
                  Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · rintro ⟨hxz, hzT⟩
                  rw [Q.perp_symm] at hxz
                  exact Q.regular_exterior_unique_trace_nbr ⟨hncY, hreg a c hncY⟩ hxY hzT huT hxz hux
                · rintro rfl; rw [Q.perp_symm]; exact ⟨hux, huT⟩
              rw [← Q.toSymCtx.isConcept_join (singleS x) (Q.toSymCtx.cl (pairS a c)),
                  SymCtx.cl, hp, Q.toSymCtx.perpOf_single]
            rw [hJ, Q.regRank_star]
          · -- `Y = star w`, `x ∉ star w`: `join = fullS` (rank 4)
            rw [Q.regRank_star]
            have hJ : Q.toSymCtx.join (singleS x) (Q.toSymCtx.star w) = fullS := by
              have hp : Q.toSymCtx.perpOf (Q.toSymCtx.join (singleS x) (Q.toSymCtx.star w)) = emptyS := by
                rw [Q.toSymCtx.perpOf_join, Q.toSymCtx.perpOf_single]
                have hsw : Q.toSymCtx.perpOf (Q.toSymCtx.star w) = singleS w := by
                  rw [← Q.toSymCtx.perpOf_single w]; exact Q.isConcept_single w
                rw [hsw]
                apply setF_ext; intro z
                simp only [SymCtx.meet, interS, SymCtx.star, toSymCtx, singleS, emptyS,
                  Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · rintro ⟨hxz, rfl⟩
                  simp only [SymCtx.star, toSymCtx] at hxY
                  rw [Q.perp_symm, hxY] at hxz; cases hxz
                · intro h; cases h
              rw [← Q.toSymCtx.isConcept_join (singleS x) (Q.toSymCtx.star w),
                  SymCtx.cl, hp, Q.toSymCtx.perpOf_empty]
            rw [hJ, Q.regRank_full]
          · rw [Q.regRank_single, Q.regRank_full] at hsum; omega
        · -- `X = lineSet LX` (rank 2): `Y` must also have rank 2!
          have hYrk2 : Q.regRank Y = 2 := by rw [Q.regRank_line] at hle hsum; omega
          have hY2 : (∃ L, Y = Q.lineSet L) ∨ (∃ a c, Q.perp a c = false ∧ Y = Q.toSymCtx.cl (pairS a c)) := by
            rcases Q.regular_concept_classification hreg hY with
              rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
            · rw [Q.regRank_empty] at hYrk2; omega
            · rw [Q.regRank_single] at hYrk2; omega
            · exact Or.inl ⟨M, rfl⟩
            · exact Or.inr ⟨a, c, hnc', rfl⟩
            · rw [Q.regRank_star] at hYrk2; omega
            · rw [Q.regRank_full] at hYrk2; omega
          have hXY_ne : Q.lineSet LX ≠ Y := fun h => hsub (h ▸ subS_refl _)
          have hM_lt : Q.regRank (Q.toSymCtx.meet (Q.lineSet LX) Y) < 2 := by
            have hss : ssubS (Q.toSymCtx.meet (Q.lineSet LX) Y) (Q.lineSet LX) :=
              ⟨Q.toSymCtx.meet_le_left _ _, fun hEq => hsub (hEq ▸ Q.toSymCtx.meet_le_right _ _)⟩
            have hlt := Q.regRank_strict_mono hreg
              (Q.toSymCtx.isConcept_meet (Q.isConcept_line LX) hY) (Q.isConcept_line LX) hss
            rwa [Q.regRank_line] at hlt
          have hJ_gt : 2 < Q.regRank (Q.toSymCtx.join (Q.lineSet LX) Y) := by
            have hss : ssubS (Q.lineSet LX) (Q.toSymCtx.join (Q.lineSet LX) Y) :=
              ⟨Q.toSymCtx.left_le_join _ _, fun hEq => by
                have hYsub : subS Y (Q.lineSet LX) := by rw [hEq]; exact Q.toSymCtx.right_le_join _ _
                have hEq' : Q.lineSet LX = Y := Classical.byContradiction fun hne => by
                  have hlt := Q.regRank_strict_mono hreg hY (Q.isConcept_line LX) ⟨hYsub, fun h => hne h.symm⟩
                  rw [Q.regRank_line, hYrk2] at hlt; omega
                exact hXY_ne hEq'⟩
            have hlt := Q.regRank_strict_mono hreg
              (Q.isConcept_line LX) (Q.toSymCtx.isConcept_join _ _) hss
            rwa [Q.regRank_line] at hlt
          have hJ_le : Q.regRank (Q.toSymCtx.join (Q.lineSet LX) Y) ≤ 4 := Q.regRank_le_four _
          rw [Q.regRank_line, hYrk2]
          by_cases hM0 : Q.toSymCtx.meet (Q.lineSet LX) Y = emptyS
          · rw [hM0, Q.regRank_empty]
            have hJ4 : Q.regRank (Q.toSymCtx.join (Q.lineSet LX) Y) = 4 := by
              exact Classical.byContradiction fun hne4 => by
                have hJ3 : Q.regRank (Q.toSymCtx.join (Q.lineSet LX) Y) = 3 := by omega
                have hJp1 := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_join (Q.lineSet LX) Y)
                have hJp_ne : Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet LX) Y) ≠ emptyS := by
                  intro h; rw [h, Q.regRank_empty] at hJp1; omega
                have hpos : 0 < card (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet LX) Y)) :=
                  card_pos_of_ne_empty hJp_ne
                rcases (card_pos_iff_exists _).mp hpos with ⟨u, hu⟩
                rw [Q.toSymCtx.perpOf_join] at hu
                have hu' := Bool.and_eq_true .. |>.mp hu
                have hYperp2 : (∃ L, Q.toSymCtx.perpOf Y = Q.lineSet L) ∨
                    (∃ a c, Q.perp a c = false ∧ Q.toSymCtx.perpOf Y = Q.toSymCtx.cl (pairS a c)) := by
                  rcases hY2 with ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩
                  · exact Or.inl ⟨M, Q.line_self_dual M⟩
                  · rw [Q.toSymCtx.perpOf_cl]
                    have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS a c)) := by
                      rw [Q.trace_card hnc']; have := Q.ht; omega
                    rcases exists_two_of_two_le_card htr with ⟨u1, u2, hne12, hu1, hu2⟩
                    have hnc12 := Q.trace_coclique hnc' hu1 hu2 hne12
                    have hT_eq : Q.toSymCtx.perpOf (pairS a c) = Q.toSymCtx.cl (pairS u1 u2) := by
                      have h1 := Q.span_eq_trace_of_regular hnc' (hreg a c hnc') hu1 hu2 hne12
                      have h2 := congrArg Q.toSymCtx.perpOf h1
                      rwa [Q.toSymCtx.perpOf_cl] at h2
                    exact Or.inr ⟨u1, u2, hnc12, hT_eq⟩
                have hXp_ne : Q.toSymCtx.perpOf (Q.lineSet LX) ≠ Q.toSymCtx.perpOf Y := fun h => by
                  apply hXY_ne
                  have h2 := congrArg Q.toSymCtx.perpOf h
                  rwa [Q.toSymCtx.perpOf_perpOf_eq (Q.isConcept_line LX),
                       Q.toSymCtx.perpOf_perpOf_eq hY] at h2
                rcases hrank2_meet (Q.toSymCtx.perpOf (Q.lineSet LX)) (Q.toSymCtx.perpOf Y)
                  (Or.inl ⟨LX, Q.line_self_dual LX⟩) hYperp2 hXp_ne ⟨u, hu'.1, hu'.2⟩ with ⟨p, hp1, hp2⟩
                rw [Q.toSymCtx.perpOf_perpOf_eq (Q.isConcept_line LX)] at hp1
                rw [Q.toSymCtx.perpOf_perpOf_eq hY] at hp2
                have hm : Q.toSymCtx.meet (Q.lineSet LX) Y p = true :=
                  Bool.and_eq_true .. |>.mpr ⟨hp1, hp2⟩
                rw [hM0] at hm; cases hm
            rw [hJ4]
          · have hM1 : Q.regRank (Q.toSymCtx.meet (Q.lineSet LX) Y) = 1 := by
              have hne0 : Q.regRank (Q.toSymCtx.meet (Q.lineSet LX) Y) ≠ 0 := by
                intro h
                have hpos : 0 < card (Q.toSymCtx.meet (Q.lineSet LX) Y) :=
                  card_pos_of_ne_empty hM0
                rcases (card_pos_iff_exists _).mp hpos with ⟨p, hp⟩
                have hss : ssubS emptyS (Q.toSymCtx.meet (Q.lineSet LX) Y) :=
                  ssubS_of_sub_witness (fun _ h' => by simp [emptyS] at h') p hp rfl
                have hlt := Q.regRank_strict_mono hreg Q.isConcept_empty
                  (Q.toSymCtx.isConcept_meet (Q.isConcept_line LX) hY) hss
                rw [Q.regRank_empty] at hlt; omega
              omega
            have hpos : 0 < card (Q.toSymCtx.meet (Q.lineSet LX) Y) :=
              card_pos_of_ne_empty hM0
            rcases (card_pos_iff_exists _).mp hpos with ⟨p, hp⟩
            have hp' := Bool.and_eq_true .. |>.mp hp
            rcases hrank2_meet (Q.lineSet LX) Y (Or.inl ⟨LX, rfl⟩) hY2 hXY_ne ⟨p, hp'.1, hp'.2⟩ with
              ⟨u, hu1, hu2⟩
            have hJ_ne4 : Q.regRank (Q.toSymCtx.join (Q.lineSet LX) Y) ≠ 4 := by
              intro h4
              have hJp := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_join (Q.lineSet LX) Y)
              have hJp0 : Q.regRank (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet LX) Y)) = 0 := by omega
              have huJ : Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet LX) Y) u = true := by
                rw [Q.toSymCtx.perpOf_join]; exact Bool.and_eq_true .. |>.mpr ⟨hu1, hu2⟩
              have hss : ssubS emptyS (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.lineSet LX) Y)) :=
                ssubS_of_sub_witness (fun _ h => by simp [emptyS] at h) u huJ rfl
              have hlt := Q.regRank_strict_mono hreg Q.isConcept_empty (Q.toSymCtx.isConcept_perpOf _) hss
              rw [Q.regRank_empty] at hlt; omega
            omega
        · -- `X = cl {x, y}` (rank 2): identical to `lineSet LX`!
          have hYrk2 : Q.regRank Y = 2 := by rw [Q.regRank_span hncX] at hle hsum; omega
          have hY2 : (∃ L, Y = Q.lineSet L) ∨ (∃ a c, Q.perp a c = false ∧ Y = Q.toSymCtx.cl (pairS a c)) := by
            rcases Q.regular_concept_classification hreg hY with
              rfl | ⟨a, rfl⟩ | ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩ | ⟨u, rfl⟩ | rfl
            · rw [Q.regRank_empty] at hYrk2; omega
            · rw [Q.regRank_single] at hYrk2; omega
            · exact Or.inl ⟨M, rfl⟩
            · exact Or.inr ⟨a, c, hnc', rfl⟩
            · rw [Q.regRank_star] at hYrk2; omega
            · rw [Q.regRank_full] at hYrk2; omega
          have hXY_ne : Q.toSymCtx.cl (pairS x y) ≠ Y := fun h => hsub (h ▸ subS_refl _)
          have hXis : Q.toSymCtx.IsConcept (Q.toSymCtx.cl (pairS x y)) := Q.toSymCtx.isConcept_cl _
          have hM_lt : Q.regRank (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) < 2 := by
            have hss : ssubS (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) (Q.toSymCtx.cl (pairS x y)) :=
              ⟨Q.toSymCtx.meet_le_left _ _, fun hEq => hsub (hEq ▸ Q.toSymCtx.meet_le_right _ _)⟩
            have hlt := Q.regRank_strict_mono hreg
              (Q.toSymCtx.isConcept_meet hXis hY) hXis hss
            rwa [Q.regRank_span hncX] at hlt
          have hJ_gt : 2 < Q.regRank (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) := by
            have hss : ssubS (Q.toSymCtx.cl (pairS x y)) (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) :=
              ⟨Q.toSymCtx.left_le_join _ _, fun hEq => by
                have hYsub : subS Y (Q.toSymCtx.cl (pairS x y)) := by
                  rw [hEq]; exact Q.toSymCtx.right_le_join _ _
                have hEq' : Q.toSymCtx.cl (pairS x y) = Y := Classical.byContradiction fun hne => by
                  have hlt := Q.regRank_strict_mono hreg hY hXis ⟨hYsub, fun h => hne h.symm⟩
                  rw [Q.regRank_span hncX, hYrk2] at hlt; omega
                exact hXY_ne hEq'⟩
            have hlt := Q.regRank_strict_mono hreg hXis (Q.toSymCtx.isConcept_join _ _) hss
            rwa [Q.regRank_span hncX] at hlt
          have hJ_le : Q.regRank (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) ≤ 4 := Q.regRank_le_four _
          rw [Q.regRank_span hncX, hYrk2]
          by_cases hM0 : Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y = emptyS
          · rw [hM0, Q.regRank_empty]
            have hJ4 : Q.regRank (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) = 4 := by
              exact Classical.byContradiction fun hne4 => by
                have hJ3 : Q.regRank (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) = 3 := by omega
                have hJp1 := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_join (Q.toSymCtx.cl (pairS x y)) Y)
                have hJp_ne : Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) ≠ emptyS := by
                  intro h; rw [h, Q.regRank_empty] at hJp1; omega
                have hpos : 0 < card (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y)) :=
                  card_pos_of_ne_empty hJp_ne
                rcases (card_pos_iff_exists _).mp hpos with ⟨u, hu⟩
                rw [Q.toSymCtx.perpOf_join] at hu
                have hu' := Bool.and_eq_true .. |>.mp hu
                have hXperp2 : (∃ L, Q.toSymCtx.perpOf (Q.toSymCtx.cl (pairS x y)) = Q.lineSet L) ∨
                    (∃ a c, Q.perp a c = false ∧
                      Q.toSymCtx.perpOf (Q.toSymCtx.cl (pairS x y)) = Q.toSymCtx.cl (pairS a c)) := by
                  rw [Q.toSymCtx.perpOf_cl]
                  have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS x y)) := by
                    rw [Q.trace_card hncX]; have := Q.ht; omega
                  rcases exists_two_of_two_le_card htr with ⟨u1, u2, hne12, hu1, hu2⟩
                  have hnc12 := Q.trace_coclique hncX hu1 hu2 hne12
                  have hT_eq : Q.toSymCtx.perpOf (pairS x y) = Q.toSymCtx.cl (pairS u1 u2) := by
                    have h1 := Q.span_eq_trace_of_regular hncX (hreg x y hncX) hu1 hu2 hne12
                    have h2 := congrArg Q.toSymCtx.perpOf h1
                    rwa [Q.toSymCtx.perpOf_cl] at h2
                  exact Or.inr ⟨u1, u2, hnc12, hT_eq⟩
                have hYperp2 : (∃ L, Q.toSymCtx.perpOf Y = Q.lineSet L) ∨
                    (∃ a c, Q.perp a c = false ∧ Q.toSymCtx.perpOf Y = Q.toSymCtx.cl (pairS a c)) := by
                  rcases hY2 with ⟨M, rfl⟩ | ⟨a, c, hnc', rfl⟩
                  · exact Or.inl ⟨M, Q.line_self_dual M⟩
                  · rw [Q.toSymCtx.perpOf_cl]
                    have htr : 2 ≤ card (Q.toSymCtx.perpOf (pairS a c)) := by
                      rw [Q.trace_card hnc']; have := Q.ht; omega
                    rcases exists_two_of_two_le_card htr with ⟨u1, u2, hne12, hu1, hu2⟩
                    have hnc12 := Q.trace_coclique hnc' hu1 hu2 hne12
                    have hT_eq : Q.toSymCtx.perpOf (pairS a c) = Q.toSymCtx.cl (pairS u1 u2) := by
                      have h1 := Q.span_eq_trace_of_regular hnc' (hreg a c hnc') hu1 hu2 hne12
                      have h2 := congrArg Q.toSymCtx.perpOf h1
                      rwa [Q.toSymCtx.perpOf_cl] at h2
                    exact Or.inr ⟨u1, u2, hnc12, hT_eq⟩
                have hXp_ne : Q.toSymCtx.perpOf (Q.toSymCtx.cl (pairS x y)) ≠ Q.toSymCtx.perpOf Y := fun h => by
                  apply hXY_ne
                  have h2 := congrArg Q.toSymCtx.perpOf h
                  rwa [Q.toSymCtx.perpOf_perpOf_eq hXis, Q.toSymCtx.perpOf_perpOf_eq hY] at h2
                rcases hrank2_meet (Q.toSymCtx.perpOf (Q.toSymCtx.cl (pairS x y))) (Q.toSymCtx.perpOf Y)
                  hXperp2 hYperp2 hXp_ne ⟨u, hu'.1, hu'.2⟩ with ⟨p, hp1, hp2⟩
                rw [Q.toSymCtx.perpOf_perpOf_eq hXis] at hp1
                rw [Q.toSymCtx.perpOf_perpOf_eq hY] at hp2
                have hm : Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y p = true :=
                  Bool.and_eq_true .. |>.mpr ⟨hp1, hp2⟩
                rw [hM0] at hm; cases hm
            rw [hJ4]
          · have hM1 : Q.regRank (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) = 1 := by
              have hne0 : Q.regRank (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) ≠ 0 := by
                intro h
                have hpos : 0 < card (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) :=
                  card_pos_of_ne_empty hM0
                rcases (card_pos_iff_exists _).mp hpos with ⟨p, hp⟩
                have hss : ssubS emptyS (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) :=
                  ssubS_of_sub_witness (fun _ h' => by simp [emptyS] at h') p hp rfl
                have hlt := Q.regRank_strict_mono hreg Q.isConcept_empty
                  (Q.toSymCtx.isConcept_meet hXis hY) hss
                rw [Q.regRank_empty] at hlt; omega
              omega
            have hpos : 0 < card (Q.toSymCtx.meet (Q.toSymCtx.cl (pairS x y)) Y) :=
              card_pos_of_ne_empty hM0
            rcases (card_pos_iff_exists _).mp hpos with ⟨p, hp⟩
            have hp' := Bool.and_eq_true .. |>.mp hp
            rcases hrank2_meet (Q.toSymCtx.cl (pairS x y)) Y (Or.inr ⟨x, y, hncX, rfl⟩) hY2 hXY_ne
              ⟨p, hp'.1, hp'.2⟩ with ⟨u, hu1, hu2⟩
            have hJ_ne4 : Q.regRank (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) ≠ 4 := by
              intro h4
              have hJp := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_join (Q.toSymCtx.cl (pairS x y)) Y)
              have hJp0 : Q.regRank (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y)) = 0 := by omega
              have huJ : Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y) u = true := by
                rw [Q.toSymCtx.perpOf_join]; exact Bool.and_eq_true .. |>.mpr ⟨hu1, hu2⟩
              have hss : ssubS emptyS (Q.toSymCtx.perpOf (Q.toSymCtx.join (Q.toSymCtx.cl (pairS x y)) Y)) :=
                ssubS_of_sub_witness (fun _ h => by simp [emptyS] at h) u huJ rfl
              have hlt := Q.regRank_strict_mono hreg Q.isConcept_empty (Q.toSymCtx.isConcept_perpOf _) hss
              rw [Q.regRank_empty] at hlt; omega
            omega
        · rw [Q.regRank_star] at hle hsum; omega
        · rw [Q.regRank_full] at hle hsum; omega
    -- Full rank modularity for all concepts `X, Y` via symmetry & Galois duality
    apply Q.toSymCtx.isModular_of_rank_modular Q.regRank
      (fun _ _ hC hD hss => Q.regRank_strict_mono hreg hC hD hss)
    intro X Y hX hY
    have hmod_sum : ∀ A B, Q.toSymCtx.IsConcept A → Q.toSymCtx.IsConcept B →
        Q.regRank A + Q.regRank B ≤ 4 →
        Q.regRank (Q.toSymCtx.meet A B) + Q.regRank (Q.toSymCtx.join A B) =
        Q.regRank A + Q.regRank B := by
      intro A B hA hB hsAB
      by_cases hle : Q.regRank A ≤ Q.regRank B
      · exact hmod_le A B hA hB hle hsAB
      · have hcomm_m : Q.toSymCtx.meet A B = Q.toSymCtx.meet B A :=
          setF_ext (fun z => by simp [SymCtx.meet, interS, Bool.and_comm])
        rw [hcomm_m, Q.toSymCtx.join_comm A B, Nat.add_comm (Q.regRank A) (Q.regRank B)]
        exact hmod_le B A hB hA (by omega) (by omega)
    by_cases hsum : Q.regRank X + Q.regRank Y ≤ 4
    · exact hmod_sum X Y hX hY hsum
    · have hXp := Q.regRank_perpOf hreg hX
      have hYp := Q.regRank_perpOf hreg hY
      have hd := hmod_sum (Q.toSymCtx.perpOf X) (Q.toSymCtx.perpOf Y)
        (Q.toSymCtx.isConcept_perpOf X) (Q.toSymCtx.isConcept_perpOf Y) (by omega)
      rw [← Q.toSymCtx.perpOf_join X Y, ← Q.toSymCtx.perpOf_meet hX hY] at hd
      have hJp := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_join X Y)
      have hMp := Q.regRank_perpOf hreg (Q.toSymCtx.isConcept_meet hX hY)
      omega
  -- Combine all equivalences
  refine ⟨⟨Q.toSymCtx.isModular_imp_isUpperSemimodular,
           fun hU => hRegZero_mod ⟨hUSM_reg hU, hUSM_zero hU⟩⟩,
          Q.toSymCtx.isUpperSemimodular_iff_isLowerSemimodular,
          ⟨fun hU => ⟨hUSM_reg hU, hUSM_zero hU⟩,
           fun h => Q.toSymCtx.isModular_imp_isUpperSemimodular (hRegZero_mod h)⟩,
          ⟨?_, ?_⟩⟩
  · rintro ⟨hreg, hzero⟩
    refine ⟨hreg, ?_⟩
    rcases hzero with rfl | rfl <;> simp
  · rintro ⟨hreg, hzero⟩
    refine ⟨hreg, ?_⟩
    rcases Int.mul_eq_zero.mp hzero with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with ht0 | hst
      · have := Q.ht; omega
      · right; omega
    · left; omega

/-- Mathlib-native Tier-2 five-way modularity equivalence directly on
    `Concept (Fin v) (Fin v) Q.toSymCtx.Rel` (`Mathlib.Order.ModularLattice`). -/
theorem gq_mathlib_modular_lattice_iff {v b s t : Nat} (Q : FinGQ v b s t) :
    (IsModularLattice (Concept (Fin v) (Fin v) Q.toSymCtx.Rel) ↔
      IsUpperModularLattice (Concept (Fin v) (Fin v) Q.toSymCtx.Rel)) ∧
    (IsUpperModularLattice (Concept (Fin v) (Fin v) Q.toSymCtx.Rel) ↔
      IsLowerModularLattice (Concept (Fin v) (Fin v) Q.toSymCtx.Rel)) ∧
    (IsUpperModularLattice (Concept (Fin v) (Fin v) Q.toSymCtx.Rel) ↔
      (Q.AllRegular ∧ (s = 1 ∨ s = t))) ∧
    ((Q.AllRegular ∧ (s = 1 ∨ s = t)) ↔
      (Q.AllRegular ∧ (t : Int) * ((s : Int) - (t : Int)) * ((s : Int) - 1) = 0)) := by
  have h := Q.gq_modular_iff_semimodular_iff_regular_zero_defect
  have hM := Q.toSymCtx.isModular_iff_isModularLattice
  have hU := Q.toSymCtx.isUpperSemimodular_iff_isUpperModularLattice
  have hL := Q.toSymCtx.isLowerSemimodular_iff_isLowerModularLattice
  exact ⟨hM.symm.trans (h.1.trans hU),
         hU.symm.trans (h.2.1.trans hL),
         hU.symm.trans h.2.2.1,
         h.2.2.2⟩

-- ============================================================================
-- Section 5: Antiregular `GQ(s, s)` — Height 5 & Exact Count (Theorem 7)
-- ============================================================================

def IsTriad {v b s t : Nat} (Q : FinGQ v b s t) (x y z : Fin v) : Prop :=
  Q.perp x y = false ∧ Q.perp x z = false ∧ Q.perp y z = false

theorem isTriad_ne {v b s t : Nat} (Q : FinGQ v b s t) {x y z : Fin v}
    (h : Q.IsTriad x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨(fun hEq => by subst hEq; have h1 := h.1; rw [Q.perp_refl] at h1; cases h1),
   (fun hEq => by subst hEq; have h1 := h.2.1; rw [Q.perp_refl] at h1; cases h1),
   (fun hEq => by subst hEq; have h1 := h.2.2; rw [Q.perp_refl] at h1; cases h1)⟩

def IsAntiregular {v b s : Nat} (Q : FinGQ v b s s) : Prop :=
  2 ≤ s ∧ ∀ x y z, Q.IsTriad x y z →
    card (Q.toSymCtx.perpOf (tripleS x y z)) = 0 ∨
    card (Q.toSymCtx.perpOf (tripleS x y z)) = 2

theorem antiregular_cl_pair {v b s : Nat} (Q : FinGQ v b s s)
    (hanti : Q.IsAntiregular) {x y : Fin v} (hnc : Q.perp x y = false) :
    Q.toSymCtx.cl (pairS x y) = pairS x y := by
  have hsub := Q.toSymCtx.sub_cl (pairS x y)
  apply subS_antisymm _ hsub
  intro z hz
  cases hzP : pairS x y z
  · exfalso
    have hzx : z ≠ x := fun h => by subst h; simp [pairS] at hzP
    have hzy : z ≠ y := fun h => by subst h; simp [pairS] at hzP
    have hnc_zx : Q.perp x z = false := by
      rw [Q.perp_symm]
      exact Q.span_coclique hnc hz (hsub x (by simp [pairS])) hzx
    have hnc_zy : Q.perp y z = false := by
      rw [Q.perp_symm]
      exact Q.span_coclique hnc hz (hsub y (by simp [pairS])) hzy
    have htr_eq : Q.toSymCtx.perpOf (tripleS x y z) = Q.toSymCtx.perpOf (pairS x y) := by
      apply setF_ext; intro u
      rw [SymCtx.perpOf_iff, SymCtx.perpOf_iff]
      constructor
      · intro h a ha
        apply h a
        simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · intro h a ha
        simp only [tripleS, decide_eq_true_eq] at ha
        rcases ha with ha | ha | ha
        · rw [ha]; exact h x (by simp [pairS])
        · rw [ha]; exact h y (by simp [pairS])
        · rw [ha]
          rw [SymCtx.cl, SymCtx.perpOf_iff] at hz
          have hu : Q.toSymCtx.perpOf (pairS x y) u = true := (Q.toSymCtx.perpOf_iff _ _).mpr h
          have huz := hz u hu
          simp only [toSymCtx] at huz ⊢
          rw [Q.perp_symm]; exact huz
    have hc := hanti.2 x y z ⟨hnc, hnc_zx, hnc_zy⟩
    rw [htr_eq, Q.trace_card hnc] at hc
    have := hanti.1; omega
  · rfl

theorem antiregular_concept_classification {v b s : Nat} (Q : FinGQ v b s s)
    (hanti : Q.IsAntiregular) {C : SetF v} (hC : Q.toSymCtx.IsConcept C) :
    C = emptyS ∨
    (∃ x, C = singleS x) ∨
    (∃ x y, Q.perp x y = false ∧ C = pairS x y) ∨
    (∃ L, C = Q.lineSet L) ∨
    (∃ u w, Q.perp u w = false ∧ C = Q.toSymCtx.perpOf (pairS u w)) ∨
    (∃ w, C = Q.toSymCtx.star w) ∨
    C = fullS := by
  by_cases h0 : card C = 0
  · exact Or.inl ((card_eq_zero_iff C).mp h0)
  · by_cases h1 : card C = 1
    · exact Or.inr (Or.inl ((card_eq_one_iff C).mp h1))
    · by_cases hfull : C = fullS
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfull)))))
      · have h2 : 2 ≤ card C := by omega
        rcases exists_two_of_two_le_card h2 with ⟨x, y, hxy, hxC, hyC⟩
        cases hp : Q.perp x y
        · -- Non-collinear pair `x ≁ y`
          have hpsub : subS (pairS x y) C := fun z hz => by
            simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption
          by_cases hEqP : pairS x y = C
          · exact Or.inr (Or.inr (Or.inl ⟨x, y, hp, hEqP.symm⟩))
          · rcases ssubS_exists ⟨hpsub, hEqP⟩ with ⟨z, hzC, hzP⟩
            have hzx : z ≠ x := fun h => by subst h; simp [pairS] at hzP
            have hzy : z ≠ y := fun h => by subst h; simp [pairS] at hzP
            cases hxz : Q.perp x z
            · cases hyz : Q.perp y z
              · -- Triad `(x, y, z)` inside `C`!
                have htsub : subS (tripleS x y z) C := fun a ha => by
                  simp only [tripleS, decide_eq_true_eq] at ha
                  rcases ha with rfl | rfl | rfl <;> assumption
                have hCperp_sub : subS (Q.toSymCtx.perpOf C) (Q.toSymCtx.perpOf (tripleS x y z)) :=
                  Q.toSymCtx.perpOf_anti htsub
                have hCperp_ne : Q.toSymCtx.perpOf C ≠ emptyS := fun h =>
                  hfull (by rw [← hC, SymCtx.cl, h, Q.toSymCtx.perpOf_empty])
                have hpos : 0 < card (Q.toSymCtx.perpOf C) := card_pos_of_ne_empty hCperp_ne
                have hle := card_le_of_sub hCperp_sub
                rcases hanti.2 x y z ⟨hp, hxz, hyz⟩ with htr0 | htr2
                · omega
                · have hle2 : card (Q.toSymCtx.perpOf C) ≤ 2 := by omega
                  by_cases hc1 : card (Q.toSymCtx.perpOf C) = 1
                  · rcases (card_eq_one_iff _).mp hc1 with ⟨w, hw⟩
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, ?_⟩)))))
                    rw [← hC, SymCtx.cl, hw, Q.toSymCtx.perpOf_single]
                  · have hc2 : card (Q.toSymCtx.perpOf C) = 2 := by omega
                    rcases (card_eq_two_iff _).mp hc2 with ⟨u, w, huw, huwEq⟩
                    have huT : Q.toSymCtx.perpOf (pairS x y) u = true := by
                      have h1 := Q.toSymCtx.perpOf_anti hpsub u (by rw [huwEq]; simp [pairS])
                      exact h1
                    have hwT : Q.toSymCtx.perpOf (pairS x y) w = true := by
                      have h1 := Q.toSymCtx.perpOf_anti hpsub w (by rw [huwEq]; simp [pairS])
                      exact h1
                    have huw_nc : Q.perp u w = false := Q.trace_coclique hp huT hwT huw
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, w, huw_nc, ?_⟩))))
                    rw [← hC, SymCtx.cl, huwEq]
              · -- `y ~ z` on a line `L`, and `x ∉ L` → `C` properly contains `L`, so `C = star w`!
                rw [perp_iff] at hyz
                rcases hyz with rfl | ⟨L, hyL, hzL⟩
                · exact absurd rfl hzy.symm
                · have hLsub : subS (Q.lineSet L) C := by
                    rw [← hC]
                    have hcl := Q.toSymCtx.cl_mono (A := pairS y z) (B := C) (fun a ha => by
                      simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
                    rwa [SymCtx.cl, Q.perpOf_collinear_pair hzy.symm hyL hzL, Q.line_self_dual] at hcl
                  have hxL : Q.lineSet L x = false := by
                    cases h : Q.inc x L
                    · exact h
                    · exfalso
                      have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, h, hyL⟩
                      rw [hp] at this; cases this
                  rcases Q.concept_gt_line_is_star hC hfull
                    (ssubS_of_sub_witness hLsub x hxC hxL) with ⟨w, hw⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩)))))
            · -- `x ~ z` on a line `L`, and `y ∉ L` → `C` properly contains `L`, so `C = star w`!
              rw [perp_iff] at hxz
              rcases hxz with rfl | ⟨L, hxL, hzL⟩
              · exact absurd rfl hzx.symm
              · have hLsub : subS (Q.lineSet L) C := by
                  rw [← hC]
                  have hcl := Q.toSymCtx.cl_mono (A := pairS x z) (B := C) (fun a ha => by
                    simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
                  rwa [SymCtx.cl, Q.perpOf_collinear_pair hzx.symm hxL hzL, Q.line_self_dual] at hcl
                have hyL : Q.lineSet L y = false := by
                  cases h : Q.inc y L
                  · exact h
                  · exfalso
                    have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, h⟩
                    rw [hp] at this; cases this
                rcases Q.concept_gt_line_is_star hC hfull
                  (ssubS_of_sub_witness hLsub y hyC hyL) with ⟨w, hw⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩)))))
        · -- Collinear pair `x ~ y`
          rw [perp_iff] at hp
          rcases hp with rfl | ⟨L, hxL, hyL⟩
          · exact absurd rfl hxy
          · have hLsub : subS (Q.lineSet L) C := by
              rw [← hC]
              have hcl := Q.toSymCtx.cl_mono (A := pairS x y) (B := C) (fun a ha => by
                simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
              rwa [SymCtx.cl, Q.perpOf_collinear_pair hxy hxL hyL, Q.line_self_dual] at hcl
            by_cases hLC : Q.lineSet L = C
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, hLC.symm⟩)))
            · rcases Q.concept_gt_line_is_star hC hfull ⟨hLsub, hLC⟩ with ⟨w, hw⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩)))))

-- Level function 0..5 for antiregular `GQ(s, s)` (`s ≥ 2`)
def antiLevel {v b s : Nat} (_Q : FinGQ v b s s) (C : SetF v) : Nat :=
  let c := card C
  if c = 0 then 0
  else if c = 1 then 1
  else if c = 2 then 2
  else if c = s + 1 then 3
  else if c = 1 + s * (s + 1) then 4
  else 5

theorem antiLevel_strict_mono {v b s : Nat} (Q : FinGQ v b s s) (hanti : Q.IsAntiregular)
    {C D : SetF v} (hC : Q.toSymCtx.IsConcept C) (hD : Q.toSymCtx.IsConcept D)
    (hss : ssubS C D) : Q.antiLevel C < Q.antiLevel D := by
  have hlt := card_lt_of_ssub hss
  have hs2 := hanti.1
  have hv_eq := Q.point_count
  have hcard_vals : ∀ A, Q.toSymCtx.IsConcept A →
      card A = 0 ∨ card A = 1 ∨ card A = 2 ∨ card A = s + 1 ∨ card A = 1 + s * (s + 1) ∨ card A = v := by
    intro A hA
    rcases Q.antiregular_concept_classification hanti hA with
      rfl | ⟨x, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨L, rfl⟩ | ⟨u, w, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
    · exact Or.inl card_empty
    · exact Or.inr (Or.inl (card_single x))
    · have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc; cases hnc
      exact Or.inr (Or.inr (Or.inl (card_pair hxy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Q.line_size L))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Q.trace_card hnc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Q.star_card w)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr card_full))))
  have hlt1 : s + 1 < 1 + s * (s + 1) := by
    have h1 := Q.star_card_gt_line_card ⟨0, Q.hv⟩ ⟨0, Q.hb_pos⟩
    have h2 := Q.star_card ⟨0, Q.hv⟩
    have h3 := Q.line_size ⟨0, Q.hb_pos⟩
    change card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 at h3
    omega
  have hlt2 : 1 + s * (s + 1) < v := by
    have h1 := Q.star_card_lt_v ⟨0, Q.hv⟩
    have h2 := Q.star_card ⟨0, Q.hv⟩
    omega
  simp only [antiLevel]
  rcases hcard_vals C hC with hc | hc | hc | hc | hc | hc <;>
  rcases hcard_vals D hD with hd | hd | hd | hd | hd | hd <;>
  rw [hc, hd] at hlt ⊢ <;>
  (try omega) <;>
  (repeat (split <;> try omega))

-- ============================================================================
-- Theorem 7: Antiregular `GQ(s, s)` — Height 5, Lengths `{4, 5}`, Exact Count
-- ============================================================================

theorem gq_antiregular_height_five_and_exact_count {v b s : Nat} (Q : FinGQ v b s s)
    (hanti : Q.IsAntiregular) :
    Q.toSymCtx.HasHeight 5 ∧
    (∀ k ch, Q.toSymCtx.MaximalChain k ch → k = 4 ∨ k = 5) ∧
    (∃ ch4, Q.toSymCtx.MaximalChain 4 ch4) ∧
    (∃ ch5, Q.toSymCtx.MaximalChain 5 ch5) ∧
    ¬ Q.toSymCtx.IsGraded ∧
    ¬ Q.toSymCtx.IsModular ∧
    Q.toSymCtx.HasConceptCount (2 + (s * s * s + 3) * v) := by
  classical
  have hs2 := hanti.1
  have x0 : Fin v := ⟨0, Q.hv⟩
  rcases Q.exists_noncollinear x0 with ⟨y0, hnc0⟩
  have hxy0 : x0 ≠ y0 := fun h => by subst h; rw [Q.perp_refl] at hnc0; cases hnc0
  have hsp0 : Q.toSymCtx.cl (pairS x0 y0) = pairS x0 y0 := Q.antiregular_cl_pair hanti hnc0
  have hsp0_lt : card (Q.toSymCtx.cl (pairS x0 y0)) < s + 1 := by
    rw [hsp0, card_pair hxy0]; omega
  -- 1. `HasHeight 5`
  have hH5 : Q.toSymCtx.HasHeight 5 := by
    refine ⟨Q.nonregular_strictChain5 hnc0 hsp0_lt, fun k ch hch => ?_⟩
    apply Q.toSymCtx.strictChain_len_le_of_rank Q.antiLevel
    · intro C _; simp only [antiLevel]; repeat (split <;> try omega)
    · intro C D hC hD hss; exact Q.antiLevel_strict_mono hanti hC hD hss
    · exact hch
  -- 2. Every maximal chain has length 4 or 5
  have hmax45 : ∀ k ch, Q.toSymCtx.MaximalChain k ch → k = 4 ∨ k = 5 := by
    intro k ch hm
    have hstrict : Q.toSymCtx.StrictChain k ch := ⟨hm.1, fun i => (hm.2.2.2 i).2.2.1⟩
    have hkle5 : k ≤ 5 := hH5.2 k ch hstrict
    -- Check `ch 0 = emptyS`, `ch 1 = singleS x` (cover of `emptyS`), and analyze `ch 2`
    have hbot : ch ⟨0, Nat.zero_lt_succ k⟩ = emptyS := by
      rw [hm.2.1, Q.cl_empty_eq_empty]
    have hne01 : emptyS (n := v) ≠ fullS := fun h => by
      have hc := congrArg card h; rw [card_empty, card_full] at hc; have := Q.hv; omega
    have hk_ge1 : 1 ≤ k := by
      cases k with
      | zero => exfalso; exact hne01 (hbot.symm.trans hm.2.2.1)
      | succ _ => omega
    have hcov0 := hm.2.2.2 ⟨0, by omega⟩
    dsimp only at hcov0
    rw [hbot] at hcov0
    have hch1 : ∃ x, ch ⟨1, by omega⟩ = singleS x := by
      have hpos : 0 < card (ch ⟨1, by omega⟩) := by
        have := card_lt_of_ssub hcov0.2.2.1; rw [card_empty] at this; exact this
      rcases (card_pos_iff_exists _).mp hpos with ⟨x, hx⟩
      rcases hcov0.2.2.2 (singleS x) (Q.isConcept_single x)
        (fun _ h => by simp [emptyS] at h)
        (fun z hz => by simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hx) with hEq | hEq
      · exfalso; have hc := congrArg card hEq; rw [card_single, card_empty] at hc; omega
      · exact ⟨x, hEq.symm⟩
    rcases hch1 with ⟨x, hx1⟩
    have hk_ge2 : 2 ≤ k := by
      by_cases h1 : k = 1
      · exfalso
        have htop := hm.2.2.1
        have hEq : (⟨1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h1.symm
        rw [hEq, htop] at hx1
        have hc := congrArg card hx1; rw [card_full, card_single] at hc
        have hv := Q.point_count; omega
      · omega
    have hcov1 := hm.2.2.2 ⟨1, by omega⟩
    dsimp only at hcov1
    rw [hx1] at hcov1
    -- Any cover of `singleS x` in an antiregular GQ must be a line `L` or a non-collinear pair `{x, y}`!
    have hch2_cases : (∃ L, ch ⟨2, by omega⟩ = Q.lineSet L) ∨
        (∃ a c, Q.perp a c = false ∧ ch ⟨2, by omega⟩ = pairS a c) := by
      rcases Q.antiregular_concept_classification hanti (hm.1 ⟨2, by omega⟩) with
        hEq | ⟨a, hEq⟩ | ⟨a, c, hnc, hEq⟩ | ⟨L, hEq⟩ | ⟨u, w, hnc, hEq⟩ | ⟨w, hEq⟩ | hEq
      · exfalso; have hlt := card_lt_of_ssub hcov1.2.2.1; rw [hEq, card_empty, card_single] at hlt; omega
      · exfalso; have hlt := card_lt_of_ssub hcov1.2.2.1; rw [hEq, card_single, card_single] at hlt; omega
      · exact Or.inr ⟨a, c, hnc, hEq⟩
      · exact Or.inl ⟨L, hEq⟩
      · -- `ch 2 = {u, w}⊥` (size `s + 1 ≥ 3`): pick `y ∈ {u, w}⊥ \ {x}`, then `{x} ⊂ {x, y} ⊂ {u, w}⊥`!
        exfalso
        have hsub : subS (singleS x) (Q.toSymCtx.perpOf (pairS u w)) := hEq ▸ hcov1.2.2.1.1
        have hne : singleS x ≠ Q.toSymCtx.perpOf (pairS u w) := hEq ▸ hcov1.2.2.1.2
        rcases ssubS_exists ⟨hsub, hne⟩ with ⟨y, hyT, hyx⟩
        have hxy : x ≠ y := fun h => by subst h; simp [singleS] at hyx
        have hxT : Q.toSymCtx.perpOf (pairS u w) x = true := hsub x (by simp [singleS])
        have hnc_xy : Q.perp x y = false := Q.trace_coclique hnc hxT hyT hxy
        have hcp : Q.toSymCtx.IsConcept (pairS x y) := by
          rw [← Q.antiregular_cl_pair hanti hnc_xy]; exact Q.toSymCtx.isConcept_cl (pairS x y)
        have h1 : subS (singleS x) (pairS x y) := fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS]
        have h2 : subS (pairS x y) (ch ⟨2, by omega⟩) := by
          rw [hEq]; intro z hz; simp only [pairS, decide_eq_true_eq] at hz
          rcases hz with rfl | rfl <;> assumption
        rcases hcov1.2.2.2 (pairS x y) hcp h1 h2 with hE | hE
        · have hc := congrArg card hE; rw [card_pair hxy, card_single] at hc; omega
        · have hc := congrArg card hE; rw [card_pair hxy, hEq, Q.trace_card hnc] at hc; omega
      · -- `ch 2 = star w`: a line through `x` and `w` sits strictly between `{x}` and `w⊥`!
        exfalso
        have hxw : Q.perp w x = true := (hEq ▸ hcov1.2.2.1.1) x (by simp [singleS])
        rw [perp_iff] at hxw
        have ⟨M, hxM, hwM⟩ : ∃ M, Q.inc x M = true ∧ Q.inc w M = true := by
          rcases hxw with rfl | ⟨M, hwM, hxM⟩
          · have hpos : 0 < card (fun M => Q.inc w M) := by rw [Q.point_degree w]; omega
            rcases (card_pos_iff_exists _).mp hpos with ⟨M, hM⟩; exact ⟨M, hM, hM⟩
          · exact ⟨M, hxM, hwM⟩
        have h1 : subS (singleS x) (Q.lineSet M) := fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hxM
        have h2 : subS (Q.lineSet M) (ch ⟨2, by omega⟩) := by
          rw [hEq]; intro z hz; simp only [SymCtx.star, toSymCtx, perp_iff]; exact Or.inr ⟨M, hwM, hz⟩
        rcases hcov1.2.2.2 (Q.lineSet M) (Q.isConcept_line M) h1 h2 with hE | hE
        · have hc := congrArg card hE; have hMs : card (Q.lineSet M) = s + 1 := Q.line_size M
          rw [hMs, card_single] at hc; omega
        · have hgt := Q.star_card_gt_line_card w M; rw [hEq] at hE; rw [hE] at hgt; omega
      · -- `ch 2 = fullS`: `{x} ⊂ x⊥ ⊂ P`!
        exfalso
        have h1 : subS (singleS x) (Q.toSymCtx.star x) := fun z hz => by
          simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact Q.perp_refl x
        rcases hcov1.2.2.2 (Q.toSymCtx.star x) (Q.toSymCtx.isConcept_star x) h1
          (by rw [hEq]; exact fun _ _ => rfl) with hE | hE
        · have hc := congrArg card hE; rw [Q.star_card x, card_single] at hc
          have : 1 ≤ s * (s + 1) := Nat.mul_pos (by omega) (by omega); omega
        · have hlt := Q.star_card_lt_v x; rw [hEq] at hE; rw [hE, card_full] at hlt; omega
    rcases hch2_cases with ⟨L, hL2⟩ | ⟨a, c, hnc, hP2⟩
    · -- Through a line `L`: `ch 3` must be a star `w⊥`, `ch 4` must be `fullS`, so `k = 4`!
      have hk_ge3 : 3 ≤ k := by
        by_cases h2 : k = 2
        · exfalso
          have hEq : (⟨2, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h2.symm
          rw [hEq, hm.2.2.1] at hL2
          have hgt := Q.star_card_gt_line_card x0 L
          have hlt := Q.star_card_lt_v x0
          rw [← hL2, card_full] at hgt; omega
        · omega
      have hcov2 := hm.2.2.2 ⟨2, by omega⟩
      dsimp only at hcov2
      rw [hL2] at hcov2
      have hch3_ne : ch ⟨3, by omega⟩ ≠ fullS := by
        intro hEq
        have hpos : 0 < card (Q.lineSet L) := by
          have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L; omega
        rcases (card_pos_iff_exists _).mp hpos with ⟨p, hpL⟩
        have h1 : subS (Q.lineSet L) (Q.toSymCtx.star p) := fun z hz => by
          simp only [SymCtx.star, toSymCtx, perp_iff]; exact Or.inr ⟨L, hpL, hz⟩
        rcases hcov2.2.2.2 (Q.toSymCtx.star p) (Q.toSymCtx.isConcept_star p) h1
          (by rw [hEq]; exact fun _ _ => rfl) with hE | hE
        · have hgt := Q.star_card_gt_line_card p L; rw [hE] at hgt; omega
        · have hlt := Q.star_card_lt_v p; rw [hEq] at hE; rw [hE, card_full] at hlt; omega
      rcases Q.concept_gt_line_is_star (hm.1 ⟨3, by omega⟩) hch3_ne hcov2.2.2.1 with ⟨w, hw3⟩
      have hk_ge4 : 4 ≤ k := by
        by_cases h3 : k = 3
        · exfalso
          have hEq : (⟨3, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h3.symm
          exact hch3_ne (by rw [hEq, hm.2.2.1])
        · omega
      have hcov3 := hm.2.2.2 ⟨3, by omega⟩
      dsimp only at hcov3
      rw [hw3] at hcov3
      have hch4_full : ch ⟨4, by omega⟩ = fullS := by
        rcases (Q.covers_star_full w).2.2.2 (ch ⟨4, by omega⟩) (hm.1 ⟨4, by omega⟩)
          hcov3.2.2.1.1 (fun _ _ => rfl) with hEq | hEq
        · exfalso; exact hcov3.2.2.1.2 hEq.symm
        · exact hEq
      left
      by_cases h4 : k = 4
      · exact h4
      · exfalso
        have hk5 : k = 5 := by omega
        have hcov4 := hm.2.2.2 ⟨4, by omega⟩
        dsimp only at hcov4
        rw [hch4_full] at hcov4
        have hlt := card_lt_of_ssub hcov4.2.2.1
        have hle := card_le_of_sub (A := ch ⟨4 + 1, by omega⟩) (B := fullS) (fun _ _ => rfl)
        rw [card_full] at hlt hle; omega
    · -- Through a non-collinear pair `{a, c}`: `ch 3` must be a trace `{u, w}⊥`, `ch 4` a star, `ch 5 = P` → `k = 5`!
      have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc; cases hnc
      have hk_ge3 : 3 ≤ k := by
        by_cases h2 : k = 2
        · exfalso
          have hEq : (⟨2, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h2.symm
          rw [hEq, hm.2.2.1] at hP2
          have hc := congrArg card hP2; rw [card_full, card_pair hac] at hc
          have hlt := Q.star_card_lt_v x0
          have hgt := Q.star_card_gt_line_card x0 ⟨0, Q.hb_pos⟩
          have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
          omega
        · omega
      have hcov2 := hm.2.2.2 ⟨2, by omega⟩
      dsimp only at hcov2
      rw [hP2] at hcov2
      -- `ch 3` cannot be a star `w⊥` or `fullS` because `{a, c} ⊂ {w, u}⊥ ⊂ w⊥` for any `u ∈ {a, c}⊥ \ {w}`!
      have hch3_trace : ∃ u w, Q.perp u w = false ∧ ch ⟨3, by omega⟩ = Q.toSymCtx.perpOf (pairS u w) := by
        rcases Q.antiregular_concept_classification hanti (hm.1 ⟨3, by omega⟩) with
          hEq | ⟨p, hEq⟩ | ⟨p, q, hnc', hEq⟩ | ⟨L, hEq⟩ | ⟨u, w, hnc', hEq⟩ | ⟨w, hEq⟩ | hEq
        · exfalso; have hlt := card_lt_of_ssub hcov2.2.2.1; rw [hEq, card_empty, card_pair hac] at hlt; omega
        · exfalso; have hlt := card_lt_of_ssub hcov2.2.2.1; rw [hEq, card_single, card_pair hac] at hlt; omega
        · exfalso; have hlt := card_lt_of_ssub hcov2.2.2.1
          have hpq : p ≠ q := fun h => by subst h; rw [Q.perp_refl] at hnc'; cases hnc'
          rw [hEq, card_pair hpq, card_pair hac] at hlt; omega
        · exfalso
          have haL : Q.inc a L = true := (hEq ▸ hcov2.2.2.1.1) a (by simp [pairS])
          have hcL : Q.inc c L = true := (hEq ▸ hcov2.2.2.1.1) c (by simp [pairS])
          have hp : Q.perp a c = true := by rw [perp_iff]; exact Or.inr ⟨L, haL, hcL⟩
          rw [hnc] at hp; cases hp
        · exact ⟨u, w, hnc', hEq⟩
        · -- `ch 3 = star w`: `w ∈ {a, c}⊥`, pick `u ∈ {a, c}⊥ \ {w}` (`|{a, c}⊥| = s + 1 ≥ 3`)
          exfalso
          have hwa : Q.perp w a = true := (hEq ▸ hcov2.2.2.1.1) a (by simp [pairS])
          have hwc : Q.perp w c = true := (hEq ▸ hcov2.2.2.1.1) c (by simp [pairS])
          have hwT : Q.toSymCtx.perpOf (pairS a c) w = true := by
            rw [SymCtx.perpOf_iff]; intro z hz; simp only [pairS, decide_eq_true_eq] at hz
            rcases hz with rfl | rfl
            · simp only [toSymCtx]; rw [Q.perp_symm]; exact hwa
            · simp only [toSymCtx]; rw [Q.perp_symm]; exact hwc
          have hsubw : subS (singleS w) (Q.toSymCtx.perpOf (pairS a c)) := fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hwT
          have hnew : singleS w ≠ Q.toSymCtx.perpOf (pairS a c) := fun h => by
            have hc := congrArg card h; rw [card_single, Q.trace_card hnc] at hc; omega
          rcases ssubS_exists ⟨hsubw, hnew⟩ with ⟨u, huT, huw⟩
          have hwu : w ≠ u := fun h => by subst h; simp [singleS] at huw
          have hwu_nc : Q.perp w u = false := Q.trace_coclique hnc hwT huT hwu
          have h1 : subS (pairS a c) (Q.toSymCtx.perpOf (pairS w u)) := by
            rw [← Q.antiregular_cl_pair hanti hnc]
            exact Q.toSymCtx.perpOf_anti (fun z hz => by
              simp only [pairS, decide_eq_true_eq] at hz; rcases hz with rfl | rfl <;> assumption)
          have h2 : subS (Q.toSymCtx.perpOf (pairS w u)) (ch ⟨3, by omega⟩) := by
            rw [hEq, ← Q.toSymCtx.perpOf_single w]
            exact Q.toSymCtx.perpOf_anti (fun z hz => by
              simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS])
          rcases hcov2.2.2.2 (Q.toSymCtx.perpOf (pairS w u)) (Q.toSymCtx.isConcept_perpOf _) h1 h2 with hE | hE
          · have hc := congrArg card hE; rw [Q.trace_card hwu_nc, card_pair hac] at hc; omega
          · rw [hEq] at hE
            have hwin : Q.toSymCtx.perpOf (pairS w u) w = true := by rw [hE]; exact Q.perp_refl w
            have huw' := (Q.toSymCtx.perpOf_iff _ _).mp hwin u (by simp [pairS])
            simp only [toSymCtx] at huw'; rw [Q.perp_symm, hwu_nc] at huw'; cases huw'
        · -- `ch 3 = fullS`: `{a, c} ⊂ w⊥ ⊂ P` for `w ∈ {a, c}⊥`!
          exfalso
          have hpos : 0 < card (Q.toSymCtx.perpOf (pairS a c)) := by rw [Q.trace_card hnc]; omega
          rcases (card_pos_iff_exists _).mp hpos with ⟨w, hwT⟩
          have h1 : subS (pairS a c) (Q.toSymCtx.star w) := by
            rw [← Q.antiregular_cl_pair hanti hnc, ← Q.toSymCtx.perpOf_single w]
            exact Q.toSymCtx.perpOf_anti (fun z hz => by
              simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; exact hwT)
          rcases hcov2.2.2.2 (Q.toSymCtx.star w) (Q.toSymCtx.isConcept_star w) h1
            (by rw [hEq]; exact fun _ _ => rfl) with hE | hE
          · have hgt := Q.star_card_gt_span_card w hnc
            rw [Q.antiregular_cl_pair hanti hnc] at hgt; rw [hE] at hgt; omega
          · have hlt := Q.star_card_lt_v w; rw [hEq] at hE; rw [hE, card_full] at hlt; omega
      rcases hch3_trace with ⟨u, w, huw_nc, hT3⟩
      have hk_ge4 : 4 ≤ k := by
        by_cases h3 : k = 3
        · exfalso
          have hEq : (⟨3, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h3.symm
          rw [hEq, hm.2.2.1] at hT3
          have hc := congrArg card hT3; rw [card_full, Q.trace_card huw_nc] at hc
          have hlt1 := Q.star_card_gt_line_card x0 ⟨0, Q.hb_pos⟩
          have hlt2 := Q.star_card_lt_v x0
          have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
          omega
        · omega
      have hcov3 := hm.2.2.2 ⟨3, by omega⟩
      dsimp only at hcov3
      rw [hT3] at hcov3
      -- `ch 4` cannot be `fullS` because `{u, w}⊥ ⊂ u⊥ ⊂ P`!
      have hch4_ne : ch ⟨4, by omega⟩ ≠ fullS := by
        intro hEq
        have h1 : subS (Q.toSymCtx.perpOf (pairS u w)) (Q.toSymCtx.star u) := by
          rw [← Q.toSymCtx.perpOf_single u]
          exact Q.toSymCtx.perpOf_anti (fun z hz => by
            simp only [singleS, decide_eq_true_eq] at hz; rw [hz]; simp [pairS])
        rcases hcov3.2.2.2 (Q.toSymCtx.star u) (Q.toSymCtx.isConcept_star u) h1
          (by rw [hEq]; exact fun _ _ => rfl) with hE | hE
        · have huin : Q.toSymCtx.perpOf (pairS u w) u = true := by rw [← hE]; exact Q.perp_refl u
          have hwu := (Q.toSymCtx.perpOf_iff _ _).mp huin w (by simp [pairS])
          simp only [toSymCtx] at hwu; rw [Q.perp_symm, huw_nc] at hwu; cases hwu
        · have hlt := Q.star_card_lt_v u; rw [hEq] at hE; rw [hE, card_full] at hlt; omega
      right
      by_cases h4 : k = 4
      · exfalso
        have hEq : (⟨4, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h4.symm
        exact hch4_ne (by rw [hEq, hm.2.2.1])
      · omega
  -- 3. Existence of maximal chains of lengths 4 and 5
  have hex4 : ∃ ch4, Q.toSymCtx.MaximalChain 4 ch4 := by
    rcases Q.exists_flag with ⟨x, L, hxL⟩
    exact ⟨Q.flagChain x L, Q.flagChain_maximal hxL⟩
  have hex5 : ∃ ch5, Q.toSymCtx.MaximalChain 5 ch5 := by
    rcases Q.nonregular_strictChain5 hnc0 hsp0_lt with ⟨ch5, hch5⟩
    rcases Q.toSymCtx.exists_maximalChain_ge_of_strictChain 5 ch5 hch5 with ⟨m, chm, hm5, hmaxm⟩
    have hm_eq : m = 5 := by
      rcases hmax45 m chm hmaxm with h4 | h5
      · omega
      · exact h5
    subst hm_eq
    exact ⟨chm, hmaxm⟩
  -- 4. `¬ IsGraded` and `¬ IsModular`
  have hnotGraded : ¬ Q.toSymCtx.IsGraded := by
    intro hgr
    rcases hex4 with ⟨ch4, h4⟩
    rcases hex5 with ⟨ch5, h5⟩
    have := hgr 4 ch4 5 ch5 h4 h5; omega
  have hnotModular : ¬ Q.toSymCtx.IsModular := by
    intro hmod
    have hU := Q.toSymCtx.isModular_imp_isUpperSemimodular hmod
    have hreg := ((Q.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mp hU).1
    have := hreg x0 y0 hnc0
    omega
  -- 5. Exact concept count `2 + (s³ + 3) * v`
  have hcount : Q.toSymCtx.HasConceptCount (2 + (s * s * s + 3) * v) := by
    rcases Q.toSymCtx.hasConceptCount_exists with ⟨N, Lall, hndAll, hlenAll, hiffAll⟩
    have hb_eq_v : b = v := by rw [Q.point_count, Q.line_count]
    let lSingles : List (SetF v) := (List.finRange v).map singleS
    let lStars : List (SetF v) := (List.finRange v).map Q.toSymCtx.star
    let lLines : List (SetF v) := (List.finRange b).map Q.lineSet
    let lBase : List (SetF v) := [emptyS, fullS] ++ lSingles ++ lStars ++ lLines
    let isPairPred : SetF v → Prop := fun C => ∃ x y, Q.perp x y = false ∧ C = pairS x y
    let lPairs : List (SetF v) := Lall.filter (fun C => decide (isPairPred C))
    let lTraces : List (SetF v) := lPairs.map Q.toSymCtx.perpOf
    -- Every `pairS x y` (`x ≁ y`) is closed, hence in `lPairs`
    have hpair_concept : ∀ x y, Q.perp x y = false → Q.toSymCtx.IsConcept (pairS x y) := by
      intro x y hnc; rw [← Q.antiregular_cl_pair hanti hnc]; exact Q.toSymCtx.isConcept_cl (pairS x y)
    -- Double count ordered non-collinear pairs: `2 * lPairs.length = v * (s * s * s)`
    have hndPairs : lPairs.Nodup := List.Pairwise.filter _ hndAll
    have hpair_count : 2 * lPairs.length = v * (s * s * s) := by
      let fP (P : SetF v) : Nat :=
        finSum (fun x => finSum (fun y => if Q.perp x y = false ∧ pairS x y = P then 1 else 0))
      have htot : finSum (fun x => finSum (fun y => if Q.perp x y = false then 1 else 0)) =
          v * (s * s * s) := by
        have hrow : ∀ x : Fin v, finSum (fun y => if Q.perp x y = false then 1 else 0) = s * s * s := by
          intro x
          rw [← Q.noncollinear_card x]; simp only [card, complS, SymCtx.star, toSymCtx]
          apply finSum_congr; intro y; cases Q.perp x y <;> rfl
        rw [finSum_congr hrow, finSum_const]
      have hswap : listSum fP lPairs = v * (s * s * s) := by
        have hsw : listSum fP lPairs = finSum (fun x => finSum (fun y =>
            listSum (fun P => if Q.perp x y = false ∧ pairS x y = P then 1 else 0) lPairs)) := by
          simp only [fP, finSum]; rw [listSum_swap]
          apply listSum_congr; intro x _; rw [listSum_swap]
        rw [hsw, ← htot]
        apply finSum_congr; intro x; apply finSum_congr; intro y
        cases hxy : Q.perp x y
        · simp only [true_and, ↓reduceIte]
          have hmem : pairS x y ∈ lPairs := by
            simp only [lPairs, List.mem_filter, decide_eq_true_eq]
            exact ⟨(hiffAll _).mpr (hpair_concept x y hxy), x, y, hxy, rfl⟩
          have hcg := listSum_congr (l := lPairs)
            (f := fun P => if pairS x y = P then 1 else 0)
            (g := fun P => if P = pairS x y then 1 else 0)
            (fun P _ => by by_cases h : P = pairS x y <;> simp [h, eq_comm])
          rw [hcg, listSum_single_nodup hndPairs hmem 1]
        · simp only [Bool.true_eq_false, false_and, ↓reduceIte, listSum_const, Nat.mul_zero]
      have hfiber2 : ∀ P ∈ lPairs, fP P = 2 := by
        intro P hP
        simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP
        rcases hP.2 with ⟨a, c, hnc_ac, rfl⟩
        have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc_ac; cases hnc_ac
        have hEq_ac : ∀ x y : Fin v,
            (if Q.perp x y = false ∧ pairS x y = pairS a c then 1 else 0) =
            (if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0) := by
          intro x y
          by_cases h1 : (x = a ∧ y = c) ∨ (x = c ∧ y = a)
          · rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy]; simp [hnc_ac]
            · rw [hx, hy]
              have hp : pairS c a = pairS a c := setF_ext (fun z => by simp [pairS, or_comm])
              have hnc_ca : Q.perp c a = false := by rw [Q.perp_symm]; exact hnc_ac
              simp [hnc_ca, hp]
          · have hno : ¬ (Q.perp x y = false ∧ pairS x y = pairS a c) := by
              rintro ⟨hnc_xy, hEq⟩
              have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc_xy; cases hnc_xy
              have hx := congrFun hEq x; simp only [pairS, true_or, decide_true] at hx
              have hy := congrFun hEq y; simp only [pairS, or_true, decide_true] at hy
              have hx' : x = a ∨ x = c := of_decide_eq_true hx.symm
              have hy' : y = a ∨ y = c := of_decide_eq_true hy.symm
              rcases hx' with hx | hx <;> rcases hy' with hy | hy
              · exact hxy (hx.trans hy.symm)
              · exact h1 (Or.inl ⟨hx, hy⟩)
              · exact h1 (Or.inr ⟨hx, hy⟩)
              · exact hxy (hx.trans hy.symm)
            simp [h1, hno]
        simp only [fP]
        have hrow : ∀ x : Fin v,
            finSum (fun y => if Q.perp x y = false ∧ pairS x y = pairS a c then 1 else 0) =
            (if x = a then 1 else 0) + (if x = c then 1 else 0) := by
          intro x
          rw [finSum_congr (fun y => hEq_ac x y)]
          by_cases hxa : x = a
          · rw [hxa]
            have hcg : ∀ y : Fin v,
                (if (a = a ∧ y = c) ∨ (a = c ∧ y = a) then 1 else 0) = (if y = c then 1 else 0) := by
              intro y; by_cases hyc : y = c <;> simp [hyc, hac]
            rw [finSum_congr hcg, finSum_single]; simp [hac]
          · by_cases hxc : x = c
            · rw [hxc]
              have hcg : ∀ y : Fin v,
                  (if (c = a ∧ y = c) ∨ (c = c ∧ y = a) then 1 else 0) = (if y = a then 1 else 0) := by
                intro y; by_cases hya : y = a <;> simp [hya, Ne.symm hac]
              rw [finSum_congr hcg, finSum_single]; simp [Ne.symm hac]
            · have hcg : ∀ y : Fin v,
                  (if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0) = 0 := by
                intro y; simp [hxa, hxc]
              rw [finSum_congr hcg, finSum_const, Nat.mul_zero]; simp [hxa, hxc]
        rw [finSum_congr hrow, finSum_add, finSum_single, finSum_single]
      rw [← hswap, listSum_congr hfiber2, listSum_const, Nat.mul_comm]
    -- `lTraces` has the same length as `lPairs` and is `Nodup`
    have hndTraces : lTraces.Nodup := by
      apply nodup_map_inj hndPairs
      intro P₁ hP₁ P₂ hP₂ hEq
      simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP₁ hP₂
      have h1 : Q.toSymCtx.IsConcept P₁ := (hiffAll P₁).mp hP₁.1
      have h2 : Q.toSymCtx.IsConcept P₂ := (hiffAll P₂).mp hP₂.1
      have h3 := congrArg Q.toSymCtx.perpOf hEq
      rwa [Q.toSymCtx.perpOf_perpOf_eq h1, Q.toSymCtx.perpOf_perpOf_eq h2] at h3
    -- `lBase` is `Nodup` of length `2 + 3 * v`
    have hnd01 : ([emptyS, fullS] : List (SetF v)).Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h; have hc := congrArg card h; rw [card_empty, card_full] at hc; have := Q.hv; omega
    have hndSingles : lSingles.Nodup := nodup_map_inj (List.nodup_finRange v) (fun x _ y _ h => by
      have := congrFun h x; simp [singleS] at this; exact this)
    have hndStars : lStars.Nodup := nodup_map_inj (List.nodup_finRange v) (fun x _ y _ h => by
      have h1 : Q.toSymCtx.cl (singleS x) = Q.toSymCtx.cl (singleS y) := by
        simp only [SymCtx.cl, Q.toSymCtx.perpOf_single, h]
      rw [Q.isConcept_single x, Q.isConcept_single y] at h1
      have := congrFun h1 x; simp [singleS] at this; exact this)
    have hndLines : lLines.Nodup := nodup_map_inj (List.nodup_finRange b) (fun L₁ _ L₂ _ h => by
      have hLs : card (Q.lineSet L₁) = s + 1 := Q.line_size L₁
      rcases exists_two_of_two_le_card (by rw [hLs]; omega) with ⟨x, y, hxy, hx1, hy1⟩
      have hx2 : Q.inc x L₂ = true := by
        have := congrFun h x; simp only [lineSet] at this; rw [← this]; exact hx1
      have hy2 : Q.inc y L₂ = true := by
        have := congrFun h y; simp only [lineSet] at this; rw [← this]; exact hy1
      exact Q.unique_line x y L₁ L₂ hxy hx1 hy1 hx2 hy2)
    have hv4 : 4 ≤ v := by have hv := Q.point_count; have : 2 ≤ s + 1 := by omega
                           have : 2 ≤ s * s + 1 := by have := Nat.mul_pos (by omega : 0 < s) (by omega : 0 < s); omega
                           calc 4 = 2 * 2 := rfl
                                _ ≤ (s + 1) * (s * s + 1) := Nat.mul_le_mul (by omega) (by omega)
                                _ = v := hv.symm
    have hndBase : lBase.Nodup := by
      simp only [lBase]
      apply nodup_append_disjoint
      · apply nodup_append_disjoint
        · apply nodup_append_disjoint hnd01 hndSingles
          intro C h1 h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          simp only [lSingles, List.mem_map] at h2
          rcases h2 with ⟨x, _, rfl⟩
          rcases h1 with hEq | hEq
          · have hc := congrArg card hEq; rw [card_single, card_empty] at hc; omega
          · have hc := congrArg card hEq; rw [card_single, card_full] at hc; omega
        · exact hndStars
        · intro C h1 h2
          simp only [lStars, List.mem_map] at h2; rcases h2 with ⟨w, _, rfl⟩
          have hlt := Q.star_card_lt_v w
          have hgt := Q.star_card_gt_line_card w ⟨0, Q.hb_pos⟩
          have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lSingles, List.mem_map] at h1
          rcases h1 with (hEq | hEq) | ⟨x, _, hEq⟩
          · have hc := congrArg card hEq; rw [card_empty] at hc; omega
          · have hc := congrArg card hEq; rw [card_full] at hc; omega
          · have hc := congrArg card hEq; rw [card_single] at hc; omega
      · exact hndLines
      · intro C h1 h2
        simp only [lLines, List.mem_map] at h2; rcases h2 with ⟨L, _, rfl⟩
        have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, List.mem_map] at h1
        rcases h1 with ((hEq | hEq) | ⟨x, _, hEq⟩) | ⟨w, _, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty] at hc; omega
        · have hgt := Q.star_card_gt_line_card x0 L; have hlt := Q.star_card_lt_v x0
          have hc := congrArg card hEq; rw [card_full] at hc; omega
        · have hc := congrArg card hEq; rw [card_single] at hc; omega
        · have hgt := Q.star_card_gt_line_card w L; rw [hEq] at hgt; omega
    -- Full list `lBase ++ lPairs ++ lTraces` is `Nodup` and has exact length `2 + (s³ + 3) * v`
    have hndFull : (lBase ++ lPairs ++ lTraces).Nodup := by
      apply nodup_append_disjoint
      · apply nodup_append_disjoint hndBase hndPairs
        intro C hCb hCp
        simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hCp
        rcases hCp.2 with ⟨a, c, hnc_ac, rfl⟩
        have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc_ac; cases hnc_ac
        simp only [lBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, List.mem_map] at hCb
        rcases hCb with (((hEq | hEq) | ⟨p, _, hEq⟩) | ⟨w, _, hEq⟩) | ⟨L, _, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty, card_pair hac] at hc; omega
        · have hc := congrArg card hEq; rw [card_full, card_pair hac] at hc; omega
        · have hc := congrArg card hEq; rw [card_single, card_pair hac] at hc; omega
        · have hgt := Q.star_card_gt_span_card w hnc_ac
          rw [Q.antiregular_cl_pair hanti hnc_ac] at hgt; rw [hEq] at hgt; omega
        · have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
          have hc := congrArg card hEq; rw [hLs, card_pair hac] at hc; omega
      · exact hndTraces
      · intro C h1 h2
        simp only [lTraces, List.mem_map] at h2
        rcases h2 with ⟨P, hP, rfl⟩
        simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP
        rcases hP.2 with ⟨u, w, huw_nc, rfl⟩
        have htr_sz := Q.trace_card huw_nc
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
        rcases h1 with ((((hEq | hEq) | ⟨p, _, hEq⟩) | ⟨z, _, hEq⟩) | ⟨L, _, hEq⟩) | ⟨_, a, c, hnc_ac, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty, htr_sz] at hc; omega
        · have hgt := Q.star_card_gt_line_card x0 ⟨0, Q.hb_pos⟩
          have hlt := Q.star_card_lt_v x0
          have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
          have hc := congrArg card hEq; rw [card_full, htr_sz] at hc; omega
        · have hc := congrArg card hEq; rw [card_single, htr_sz] at hc; omega
        · have hgt := Q.star_card_gt_line_card z ⟨0, Q.hb_pos⟩
          have hL0 : card (Q.lineSet ⟨0, Q.hb_pos⟩) = s + 1 := Q.line_size _
          have hc := congrArg card hEq; rw [htr_sz] at hc; omega
        · -- Line `L` cannot equal trace `{u, w}⊥` (clique vs coclique, size `s + 1 ≥ 3`)
          have hLs : card (Q.lineSet L) = s + 1 := Q.line_size L
          rcases exists_two_of_two_le_card (by rw [hLs]; omega) with ⟨p, q, hpq, hpL, hqL⟩
          have hpT : Q.toSymCtx.perpOf (pairS u w) p = true := hEq ▸ hpL
          have hqT : Q.toSymCtx.perpOf (pairS u w) q = true := hEq ▸ hqL
          have hnc_pq := Q.trace_coclique huw_nc hpT hqT hpq
          have hp : Q.perp p q = true := by rw [perp_iff]; exact Or.inr ⟨L, hpL, hqL⟩
          rw [hnc_pq] at hp; cases hp
        · have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc_ac; cases hnc_ac
          have hc := congrArg card hEq; rw [card_pair hac, htr_sz] at hc; omega
    refine ⟨lBase ++ lPairs ++ lTraces, hndFull, ?_, fun C => ?_⟩
    · simp only [List.length_append, lBase, lSingles, lStars, lLines, lTraces,
        List.length_cons, List.length_nil, List.length_map, List.length_finRange]
      rw [hb_eq_v]
      have hmul : (s * s * s + 3) * v = v * (s * s * s) + 3 * v := by
        rw [Nat.add_mul, Nat.mul_comm (s * s * s) v]
      omega
    · constructor
      · intro hmem
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, lTraces, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
        rcases hmem with (((((rfl | rfl) | ⟨x, _, rfl⟩) | ⟨w, _, rfl⟩) | ⟨L, _, rfl⟩) | ⟨hC, _⟩) | ⟨P, _, rfl⟩
        · exact Q.isConcept_empty
        · exact Q.toSymCtx.isConcept_full
        · exact Q.isConcept_single x
        · exact Q.toSymCtx.isConcept_star w
        · exact Q.isConcept_line L
        · exact (hiffAll C).mp hC
        · exact Q.toSymCtx.isConcept_perpOf P
      · intro hC
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, lTraces, List.mem_map, List.mem_filter, decide_eq_true_eq]
        rcases Q.antiregular_concept_classification hanti hC with
          rfl | ⟨x, rfl⟩ | ⟨a, c, hnc, rfl⟩ | ⟨L, rfl⟩ | ⟨u, w, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, List.mem_finRange x, rfl⟩))))
        · exact Or.inl (Or.inr ⟨(hiffAll _).mpr (hpair_concept a c hnc), a, c, hnc, rfl⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨L, List.mem_finRange L, rfl⟩))
        · exact Or.inr ⟨pairS u w, ⟨(hiffAll _).mpr (hpair_concept u w hnc), u, w, hnc, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨w, List.mem_finRange w, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  exact ⟨hH5, hmax45, hex4, hex5, hnotGraded, hnotModular, hcount⟩

-- ============================================================================
-- Section 6: Extremal `GQ(s, s²)` Bose–Shrikhande Variance & `GQ(2, 4)` Theory
-- ============================================================================

def listSumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: l => f a + listSumInt f l

def finSumInt {n : Nat} (f : Fin n → Int) : Int := listSumInt f (List.finRange n)

theorem listSumInt_congr {α : Type} {f g : α → Int} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : listSumInt f l = listSumInt g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSumInt_add {α : Type} (f g : α → Int) (l : List α) :
    listSumInt (fun x => f x + g x) l = listSumInt f l + listSumInt g l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [listSumInt, ih]; omega

theorem listSumInt_const_mul {α : Type} (c : Int) (f : α → Int) (l : List α) :
    listSumInt (fun x => c * f x) l = c * listSumInt f l := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih => simp only [listSumInt, ih, Int.mul_add]

theorem listSumInt_natCast {α : Type} (f : α → Nat) (l : List α) :
    listSumInt (fun x => (f x : Int)) l = (listSum f l : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [listSumInt, listSum, ih, Int.natCast_add]

theorem listSumInt_nonneg_eq_zero {α : Type} {f : α → Int} {l : List α}
    (hnn : ∀ x ∈ l, 0 ≤ f x) (h0 : listSumInt f l = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [listSumInt] at h0
    have ha : 0 ≤ f a := hnn a (List.mem_cons_self ..)
    have ht : 0 ≤ listSumInt f t := by
      clear h0 ha ih
      induction t with
      | nil => exact Int.le_refl 0
      | cons b tb ihb =>
        simp only [listSumInt]
        have hb := hnn b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        have htb := ihb (fun y hy => hnn y (by
          cases hy with
          | head => exact List.mem_cons_self ..
          | tail _ h => exact List.mem_cons_of_mem a (List.mem_cons_of_mem b h)))
        omega
    have ha0 : f a = 0 := by omega
    have ht0 : listSumInt f t = 0 := by omega
    intro x hx
    cases hx with
    | head => exact ha0
    | tail _ hxt => exact ih (fun y hy => hnn y (List.mem_cons_of_mem a hy)) ht0 x hxt

theorem finSumInt_nonneg_eq_zero {n : Nat} {f : Fin n → Int}
    (hnn : ∀ x, 0 ≤ f x) (h0 : finSumInt f = 0) : ∀ x, f x = 0 :=
  fun x => listSumInt_nonneg_eq_zero (fun y _ => hnn y) h0 x (List.mem_finRange x)

-- From-scratch Bose–Shrikhande Triad Center Theorem for every `GQ(s, s²)` (`s ≥ 2`)
theorem bose_shrikhande_triad_centers {v b s : Nat} (Q : FinGQ v b s (s * s))
    (hs2 : 2 ≤ s) {x y z : Fin v} (htriad : Q.IsTriad x y z) :
    card (Q.toSymCtx.perpOf (tripleS x y z)) = s + 1 := by
  have hnc : Q.perp x y = false := htriad.1
  let T : SetF v := Q.toSymCtx.perpOf (pairS x y)
  let U : SetF v := fun u => !Q.perp x u && !Q.perp y u
  let c : Fin v → Nat := fun u => card (Q.toSymCtx.perpOf (tripleS x y u))
  have hT_card : card T = s * s + 1 := Q.trace_card hnc
  -- 1. Count `card U = s * (s - 1) * (s * s + 1)`
  have hU_card : card U = s * (s - 1) * (s * s + 1) := by
    have hcompl_eq : complS U = unionS (Q.toSymCtx.star x) (Q.toSymCtx.star y) := by
      apply setF_ext; intro u
      simp only [complS, U, unionS, SymCtx.star, toSymCtx]
      cases Q.perp x u <;> cases Q.perp y u <;> rfl
    have hinter_eq : interS (Q.toSymCtx.star x) (Q.toSymCtx.star y) = T := by
      apply setF_ext; intro u
      simp only [interS, SymCtx.star, toSymCtx, Bool.and_eq_true, T, SymCtx.perpOf_iff]
      constructor
      · rintro ⟨h1, h2⟩ a ha
        simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption
      · intro h; exact ⟨h x (by simp [pairS]), h y (by simp [pairS])⟩
    have hcu := card_compl_add U
    have hiu := card_inter_add_union (Q.toSymCtx.star x) (Q.toSymCtx.star y)
    rw [hcompl_eq] at hcu
    rw [hinter_eq, hT_card, Q.star_card x, Q.star_card y] at hiu
    have hv := Q.point_count
    -- Verify in `Int` to avoid `Nat` subtraction friction
    have hpoly : ((s + 1) * (s * (s * s) + 1) : Int) -
        (2 * (1 + s * (s * s + 1)) - (s * s + 1)) =
        (s : Int) * ((s : Int) - 1) * ((s : Int) * (s : Int) + 1) := by
      generalize (s : Int) = a
      have ha : (a + 1) * (a * (a * a) + 1) = a * (a * (a * a)) + a * (a * a) + a + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      have hb : 2 * (1 + a * (a * a + 1)) = 2 * (a * (a * a)) + 2 * a + 2 := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]; omega
      have hc : a * (a - 1) * (a * a + 1) = a * (a * (a * a)) - a * (a * a) + a * a - a := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one,
            Int.mul_assoc a a (a * a)]; omega
      rw [ha, hb, hc]; omega
    have hcast_u : ((s * (s - 1) * (s * s + 1) : Nat) : Int) =
        (s : Int) * ((s : Int) - 1) * ((s : Int) * (s : Int) + 1) := by
      have h1 : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, h1]
    have hcast_v : (v : Int) = ((s : Int) + 1) * ((s : Int) * ((s : Int) * (s : Int)) + 1) := by
      rw [hv]; simp
    have hcast_st : ((1 + s * (s * s + 1) : Nat) : Int) =
        1 + (s : Int) * ((s : Int) * (s : Int) + 1) := by
      simp
    have hcast_t : ((s * s + 1 : Nat) : Int) = (s : Int) * (s : Int) + 1 := by
      simp
    have hcast_hcu : (card U : Int) + (card (unionS (Q.toSymCtx.star x) (Q.toSymCtx.star y)) : Int) = (v : Int) := by
      omega
    have hcast_hiu : ((s * s + 1 : Nat) : Int) + (card (unionS (Q.toSymCtx.star x) (Q.toSymCtx.star y)) : Int) =
        ((1 + s * (s * s + 1) : Nat) : Int) + ((1 + s * (s * s + 1) : Nat) : Int) := by omega
    rw [hcast_v] at hcast_hcu
    rw [hcast_t, hcast_st] at hcast_hiu
    have hcard_int : (card U : Int) = ((s * (s - 1) * (s * s + 1) : Nat) : Int) := by
      rw [hcast_u]; omega
    exact Int.ofNat.inj hcard_int
  -- Helper: `perpOf (tripleS x y u) w = true ↔ T w = true ∧ Q.perp w u = true`
  have htr_iff : ∀ u w : Fin v,
      Q.toSymCtx.perpOf (tripleS x y u) w = true ↔ T w = true ∧ Q.perp w u = true := by
    intro u w
    rw [SymCtx.perpOf_iff]
    constructor
    · intro h
      refine ⟨(Q.toSymCtx.perpOf_iff (pairS x y) w).mpr (fun a ha => ?_), ?_⟩
      · apply h a; simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl ha)
      · rw [Q.perp_symm]; exact h u (by simp [tripleS])
    · rintro ⟨hwT, hwu⟩ a ha
      simp only [tripleS, decide_eq_true_eq] at ha
      rcases ha with ha | ha | ha
      · rw [ha]; exact (Q.toSymCtx.perpOf_iff _ _).mp hwT x (by simp [pairS])
      · rw [ha]; exact (Q.toSymCtx.perpOf_iff _ _).mp hwT y (by simp [pairS])
      · rw [ha]; simp only [toSymCtx]; rw [Q.perp_symm]; exact hwu
  -- 2. First moment: `∑_{u ∈ U} c(u) = (s² + 1) * (s * (s² - 1))`
  have hM1 : finSum (fun u => if U u = true then c u else 0) = (s * s + 1) * (s * (s * s - 1)) := by
    have h1 : finSum (fun u => finSum (fun w =>
        if U u = true ∧ T w = true ∧ Q.perp w u = true then 1 else 0)) =
        finSum (fun u => if U u = true then c u else 0) := by
      apply finSum_congr; intro u
      cases hUu : U u
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero]
      · simp only [true_and, ↓reduceIte, c, card]
        apply finSum_congr; intro w
        by_cases h : T w = true ∧ Q.perp w u = true
        · have hw : Q.toSymCtx.perpOf (tripleS x y u) w = true := (htr_iff u w).mpr h
          simp [h, hw]
        · have hw : Q.toSymCtx.perpOf (tripleS x y u) w = false := by
            cases h' : Q.toSymCtx.perpOf (tripleS x y u) w
            · rfl
            · exact absurd ((htr_iff u w).mp h') h
          simp [h, hw]
    have h2 : finSum (fun w => finSum (fun u =>
        if U u = true ∧ T w = true ∧ Q.perp w u = true then 1 else 0)) =
        (s * s + 1) * (s * (s * s - 1)) := by
      have hterm : ∀ w : Fin v, finSum (fun u =>
          if U u = true ∧ T w = true ∧ Q.perp w u = true then 1 else 0) =
          cond (T w) 1 0 * (s * (s * s - 1)) := by
        intro w
        cases hwT : T w
        · simp only [Bool.false_eq_true, false_and, and_false, ↓reduceIte, finSum_const, Nat.mul_zero,
            Bool.cond_false, Nat.zero_mul]
        · simp only [true_and, Bool.cond_true, Nat.one_mul]
          -- Unique lines `Lx` (through `w, x`) and `Ly` (through `w, y`): `star w \ (Lx ∪ Ly) = star w ∩ U`!
          have hwx : Q.perp x w = true := (Q.toSymCtx.perpOf_iff _ _).mp hwT x (by simp [pairS])
          have hwy : Q.perp y w = true := (Q.toSymCtx.perpOf_iff _ _).mp hwT y (by simp [pairS])
          have hne_xw : x ≠ w := fun h => by subst h; rw [Q.perp_symm, hnc] at hwy; cases hwy
          have hne_yw : y ≠ w := fun h => by subst h; rw [hnc] at hwx; cases hwx
          rw [perp_iff] at hwx hwy
          rcases hwx with rfl | ⟨Lx, hxLx, hwLx⟩
          · exact absurd rfl hne_xw
          rcases hwy with rfl | ⟨Ly, hyLy, hwLy⟩
          · exact absurd rfl hne_yw
          have hLxLy : Lx ≠ Ly := fun h => by
            subst h
            have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨Lx, hxLx, hyLy⟩
            rw [hnc] at this; cases this
          have hsub_u : subS (unionS (Q.lineSet Lx) (Q.lineSet Ly)) (Q.toSymCtx.star w) := by
            intro u hu
            simp only [unionS, lineSet, Bool.or_eq_true] at hu
            simp only [SymCtx.star, toSymCtx, perp_iff]
            rcases hu with hu | hu
            · exact Or.inr ⟨Lx, hwLx, hu⟩
            · exact Or.inr ⟨Ly, hwLy, hu⟩
          have hinter_L : interS (Q.lineSet Lx) (Q.lineSet Ly) = singleS w := by
            apply setF_ext; intro u
            simp only [interS, lineSet, singleS, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2⟩ => Q.unique_pt_on_lines hLxLy h1 h2 hwLx hwLy,
                   fun h => h ▸ ⟨hwLx, hwLy⟩⟩
          have hunion_card : card (unionS (Q.lineSet Lx) (Q.lineSet Ly)) = 2 * s + 1 := by
            have hiu := card_inter_add_union (Q.lineSet Lx) (Q.lineSet Ly)
            have h1 : card (Q.lineSet Lx) = s + 1 := Q.line_size Lx
            have h2 : card (Q.lineSet Ly) = s + 1 := Q.line_size Ly
            rw [hinter_L, card_single, h1, h2] at hiu; omega
          have hdiff_eq : ∀ u : Fin v, (if U u = true ∧ Q.perp w u = true then 1 else 0) =
              cond (diffS (Q.toSymCtx.star w) (unionS (Q.lineSet Lx) (Q.lineSet Ly)) u) 1 0 := by
            intro u
            simp only [diffS, SymCtx.star, toSymCtx, unionS, lineSet, U]
            cases hwu : Q.perp w u
            · simp
            · have hux_iff : Q.perp x u = true ↔ Q.inc u Lx = true := by
                change Q.perp x u = true ↔ Q.lineSet Lx u = true
                rw [← Q.perpOf_collinear_pair hne_xw hxLx hwLx, SymCtx.perpOf_iff]
                constructor
                · intro hxu a ha; simp only [pairS, decide_eq_true_eq] at ha
                  rcases ha with ha | ha
                  · rw [ha]; exact hxu
                  · rw [ha]; exact hwu
                · intro h; exact h x (by simp [pairS])
              have huy_iff : Q.perp y u = true ↔ Q.inc u Ly = true := by
                change Q.perp y u = true ↔ Q.lineSet Ly u = true
                rw [← Q.perpOf_collinear_pair hne_yw hyLy hwLy, SymCtx.perpOf_iff]
                constructor
                · intro hyu a ha; simp only [pairS, decide_eq_true_eq] at ha
                  rcases ha with ha | ha
                  · rw [ha]; exact hyu
                  · rw [ha]; exact hwu
                · intro h; exact h y (by simp [pairS])
              cases h1 : Q.inc u Lx <;> cases h2 : Q.inc u Ly
              · have h1f : Q.perp x u = false := by
                  cases h : Q.perp x u
                  · rfl
                  · rw [hux_iff.mp h] at h1; cases h1
                have h2f : Q.perp y u = false := by
                  cases h : Q.perp y u
                  · rfl
                  · rw [huy_iff.mp h] at h2; cases h2
                simp [h1f, h2f]
              · have h2t : Q.perp y u = true := huy_iff.mpr h2
                simp [h2t]
              · have h1t : Q.perp x u = true := hux_iff.mpr h1
                simp [h1t]
              · have h1t : Q.perp x u = true := hux_iff.mpr h1
                simp [h1t]
          rw [finSum_congr hdiff_eq]
          have hd := card_diff_add hsub_u
          rw [hunion_card, Q.star_card w] at hd
          change card (diffS (Q.toSymCtx.star w) (unionS (Q.lineSet Lx) (Q.lineSet Ly))) = s * (s * s - 1)
          have hmul : s * (s * s + 1) = s * (s * s - 1) + 2 * s := by
            have hss : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega)
            have h1 : s * s + 1 = (s * s - 1) + 2 := by omega
            rw [h1, Nat.mul_add, Nat.mul_comm s 2]
          omega
      rw [finSum_congr hterm, finSum_mul_const]
      change card T * (s * (s * s - 1)) = _
      rw [hT_card]
    rw [← h1, finSum_swap, h2]
  -- 3. Second factorial moment: `∑_{u ∈ U} c(u)*(c(u)-1) = (s² + 1) * s² * (s² - 1)`
  have hM2 : finSum (fun u => if U u = true then c u * (c u - 1) else 0) =
      (s * s + 1) * (s * s) * (s * s - 1) := by
    have h1 : finSum (fun u => finSum (fun w₁ => finSum (fun w₂ =>
        if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
           Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0))) =
        finSum (fun u => if U u = true then c u * (c u - 1) else 0) := by
      apply finSum_congr; intro u
      cases hUu : U u
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero]
      · simp only [true_and, ↓reduceIte]
        let A := Q.toSymCtx.perpOf (tripleS x y u)
        have hrow : ∀ w₁ : Fin v, finSum (fun w₂ =>
            if T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧ Q.perp w₁ u = true ∧ Q.perp w₂ u = true
            then 1 else 0) = cond (A w₁) 1 0 * (c u - 1) := by
          intro w₁
          cases hw1 : A w₁
          · have hno : ∀ w₂, ¬ (T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧ Q.perp w₁ u = true ∧ Q.perp w₂ u = true) := by
              rintro w₂ ⟨h1, _, _, h4, _⟩
              have h1' : A w₁ = true := (htr_iff u w₁).mpr ⟨h1, h4⟩; rw [hw1] at h1'; cases h1'
            simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero, Bool.cond_false, Nat.zero_mul]
          · simp only [Bool.cond_true, Nat.one_mul]
            rcases (htr_iff u w₁).mp hw1 with ⟨hw1T, hw1u⟩
            have hcg : ∀ w₂ : Fin v,
                (if T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧ Q.perp w₁ u = true ∧ Q.perp w₂ u = true
                 then 1 else 0) = cond (diffS A (singleS w₁) w₂) 1 0 := by
              intro w₂
              simp only [diffS, singleS]
              by_cases hne : w₁ = w₂
              · subst hne; simp
              · cases hw2 : A w₂
                · have hno : ¬ (T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧ Q.perp w₁ u = true ∧ Q.perp w₂ u = true) := by
                    rintro ⟨_, h2, _, _, h5⟩
                    have h2' : A w₂ = true := (htr_iff u w₂).mpr ⟨h2, h5⟩; rw [hw2] at h2'; cases h2'
                  simp [hno]
                · rcases (htr_iff u w₂).mp hw2 with ⟨hw2T, hw2u⟩
                  simp [hw1T, hw2T, hne, Ne.symm hne, hw1u, hw2u]
            rw [finSum_congr hcg]
            have hsub : subS (singleS w₁) A := fun a ha => by
              simp only [singleS, decide_eq_true_eq] at ha; rw [ha]; exact hw1
            have hd := card_diff_add hsub
            rw [card_single] at hd
            change card (diffS A (singleS w₁)) = card A - 1
            omega
        rw [finSum_congr hrow, finSum_mul_const]; rfl
    have h2 : finSum (fun w₁ => finSum (fun w₂ => finSum (fun u =>
        if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
           Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0))) =
        (s * s + 1) * (s * s) * (s * s - 1) := by
      have hinner : ∀ w₁ w₂ : Fin v, finSum (fun u =>
          if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
             Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0) =
          (if T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ then 1 else 0) * (s * s - 1) := by
        intro w₁ w₂
        by_cases h12 : T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂
        · rcases h12 with ⟨hw1T, hw2T, hne12⟩
          simp only [hw1T, hw2T, hne12, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Nat.one_mul]
          have hnc12 : Q.perp w₁ w₂ = false := Q.trace_coclique hnc hw1T hw2T hne12
          have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc; cases hnc
          have hpsub : subS (pairS x y) (Q.toSymCtx.perpOf (pairS w₁ w₂)) := by
            intro a ha; rw [SymCtx.perpOf_iff]; intro b hb
            simp only [pairS, decide_eq_true_eq] at ha hb
            rcases hb with hb | hb
            · rw [hb, Q.toSymCtx.symm]; exact (Q.toSymCtx.perpOf_iff _ _).mp hw1T a (by simp [pairS, ha])
            · rw [hb, Q.toSymCtx.symm]; exact (Q.toSymCtx.perpOf_iff _ _).mp hw2T a (by simp [pairS, ha])
          have hcg : ∀ u : Fin v,
              (if U u = true ∧ True ∧ True ∧ True ∧ Q.perp w₁ u = true ∧ Q.perp w₂ u = true
               then 1 else 0) =
              cond (diffS (Q.toSymCtx.perpOf (pairS w₁ w₂)) (pairS x y) u) 1 0 := by
            intro u
            simp only [diffS, pairS, U]
            have htr12 : Q.toSymCtx.perpOf (pairS w₁ w₂) u = true ↔
                Q.perp w₁ u = true ∧ Q.perp w₂ u = true := by
              rw [SymCtx.perpOf_iff]
              constructor
              · intro h; exact ⟨h w₁ (by simp [pairS]), h w₂ (by simp [pairS])⟩
              · rintro ⟨h1, h2⟩ a ha; simp only [pairS, decide_eq_true_eq] at ha
                rcases ha with ha | ha
                · rw [ha]; exact h1
                · rw [ha]; exact h2
            cases hu12 : Q.toSymCtx.perpOf (pairS w₁ w₂) u
            · have hno : ¬ ((!Q.perp x u && !Q.perp y u) = true ∧ True ∧ True ∧ True ∧
                  Q.perp w₁ u = true ∧ Q.perp w₂ u = true) := fun h => by
                have := htr12.mpr ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩; rw [hu12] at this; cases this
              rw [ite_eq_right_iff.mpr (fun h => absurd h hno)]; rfl
            · rcases htr12.mp hu12 with ⟨hu1, hu2⟩
              by_cases hux : u = x
              · subst hux; simp [Q.perp_refl]
              · by_cases huy : u = y
                · subst huy; simp [Q.perp_refl]
                · have hnc_ux : Q.perp x u = false :=
                    Q.trace_coclique hnc12 (hpsub x (by simp [pairS])) hu12 (Ne.symm hux)
                  have hnc_uy : Q.perp y u = false :=
                    Q.trace_coclique hnc12 (hpsub y (by simp [pairS])) hu12 (Ne.symm huy)
                  simp [hux, huy, hnc_ux, hnc_uy, hu1, hu2]
          rw [finSum_congr hcg]
          have hd := card_diff_add hpsub
          rw [card_pair hxy, Q.trace_card hnc12] at hd
          change card (diffS (Q.toSymCtx.perpOf (pairS w₁ w₂)) (pairS x y)) = s * s - 1
          omega
        · simp only [h12, ↓reduceIte, Nat.zero_mul]
          have hno : ∀ u, ¬ (U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
              Q.perp w₁ u = true ∧ Q.perp w₂ u = true) := fun u h => h12 ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
          simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
      have hstep : ∀ w₁ : Fin v, finSum (fun w₂ => finSum (fun u =>
          if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
             Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0)) =
          cond (T w₁) 1 0 * (s * s) * (s * s - 1) := by
        intro w₁
        rw [finSum_congr (fun w₂ => hinner w₁ w₂), finSum_mul_const]
        congr 1
        cases hw1T : T w₁
        · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero,
            Bool.cond_false, Nat.zero_mul]
        · simp only [true_and, Bool.cond_true, Nat.one_mul]
          have hcg : ∀ w₂ : Fin v, (if T w₂ = true ∧ w₁ ≠ w₂ then 1 else 0) =
              cond (diffS T (singleS w₁) w₂) 1 0 := by
            intro w₂; simp only [diffS, singleS]
            by_cases h : w₁ = w₂
            · subst h; simp
            · cases T w₂ <;> simp [h, Ne.symm h]
          rw [finSum_congr hcg]
          have hsub : subS (singleS w₁) T := fun a ha => by
            simp only [singleS, decide_eq_true_eq] at ha; rw [ha]; exact hw1T
          have hd := card_diff_add hsub
          rw [card_single, hT_card] at hd
          change card (diffS T (singleS w₁)) = s * s
          omega
      rw [finSum_congr hstep, finSum_mul_const, finSum_mul_const]
      change card T * (s * s) * (s * s - 1) = _
      rw [hT_card]
    have hsw : finSum (fun u => finSum (fun w₁ => finSum (fun w₂ =>
        if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
           Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0))) =
        finSum (fun w₁ => finSum (fun w₂ => finSum (fun u =>
        if U u = true ∧ T w₁ = true ∧ T w₂ = true ∧ w₁ ≠ w₂ ∧
           Q.perp w₁ u = true ∧ Q.perp w₂ u = true then 1 else 0))) := by
      rw [finSum_swap]
      apply finSum_congr; intro w₁
      rw [finSum_swap]
    rw [← h1, hsw, h2]
  -- 4. Variance `∑_{u ∈ U} (c(u) - (s + 1))² = 0` in `Int`!
  let varTerm : Fin v → Int := fun u =>
    if U u = true then ((c u : Int) - ((s : Int) + 1)) * ((c u : Int) - ((s : Int) + 1)) else 0
  have hvar_nn : ∀ u, 0 ≤ varTerm u := by
    intro u; simp only [varTerm]
    split
    · generalize ((c u : Int) - ((s : Int) + 1)) = k
      by_cases hk : 0 ≤ k
      · exact Int.mul_nonneg hk hk
      · have hnk : 0 ≤ -k := by omega
        have h := Int.mul_nonneg hnk hnk
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h; exact h
    · exact Int.le_refl 0
  have hvar_zero : finSumInt varTerm = 0 := by
    -- Rewrite `varTerm u` as `(c(u)*(c(u)-1) : Int) + (c(u) : Int) - 2*(s+1)*(c(u) : Int) + (s+1)² * 1_{U}(u)`
    have hterm_eq : ∀ u : Fin v, varTerm u =
        (if U u = true then ((c u * (c u - 1) : Nat) : Int) else 0) +
        (1 - 2 * ((s : Int) + 1)) * (if U u = true then (c u : Int) else 0) +
        ((s : Int) + 1) * ((s : Int) + 1) * (if U u = true then (1 : Int) else 0) := by
      intro u; simp only [varTerm]
      by_cases hUu : U u = true
      · simp only [hUu, ↓reduceIte, Int.mul_one]
        have hfac : ((c u * (c u - 1) : Nat) : Int) = (c u : Int) * (c u : Int) - (c u : Int) := by
          cases hcu : c u with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
            rw [Int.mul_add, Int.mul_one]; omega
        rw [hfac]
        generalize (c u : Int) = a
        generalize ((s : Int) + 1) = k
        have hL : (a - k) * (a - k) = a * a - 2 * (k * a) + k * k := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a k]; omega
        have hR : (1 - 2 * k) * a = a - 2 * (k * a) := by
          rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
        rw [hL, hR]; omega
      · simp [hUu]
    have hsum1 : finSumInt (fun u => if U u = true then ((c u * (c u - 1) : Nat) : Int) else 0) =
        (((s * s + 1) * (s * s) * (s * s - 1) : Nat) : Int) := by
      rw [← hM2]; simp only [finSumInt, finSum, ← listSumInt_natCast]
      apply listSumInt_congr; intro u _; by_cases h : U u = true <;> simp [h]
    have hsum2 : finSumInt (fun u => if U u = true then (c u : Int) else 0) =
        (((s * s + 1) * (s * (s * s - 1)) : Nat) : Int) := by
      rw [← hM1]; simp only [finSumInt, finSum, ← listSumInt_natCast]
      apply listSumInt_congr; intro u _; by_cases h : U u = true <;> simp [h]
    have hsum3 : finSumInt (fun u => if U u = true then (1 : Int) else 0) =
        ((s * (s - 1) * (s * s + 1) : Nat) : Int) := by
      rw [← hU_card]; simp only [finSumInt, card, finSum, ← listSumInt_natCast]
      apply listSumInt_congr; intro u _; cases U u <;> rfl
    have hexp : finSumInt varTerm =
        finSumInt (fun u => if U u = true then ((c u * (c u - 1) : Nat) : Int) else 0) +
        (1 - 2 * ((s : Int) + 1)) * finSumInt (fun u => if U u = true then (c u : Int) else 0) +
        ((s : Int) + 1) * ((s : Int) + 1) * finSumInt (fun u => if U u = true then (1 : Int) else 0) := by
      simp only [finSumInt]
      rw [listSumInt_congr (fun u _ => hterm_eq u), listSumInt_add, listSumInt_add,
          listSumInt_const_mul, listSumInt_const_mul]
    rw [hexp, hsum1, hsum2, hsum3]
    have hs1 : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega)
    have hcast1 : (((s * s + 1) * (s * s) * (s * s - 1) : Nat) : Int) =
        ((s : Int) * (s : Int) + 1) * ((s : Int) * (s : Int)) * ((s : Int) * (s : Int) - 1) := by
      have hss : ((s * s - 1 : Nat) : Int) = (s : Int) * (s : Int) - 1 := by
        have : ((s * s : Nat) : Int) = (s : Int) * (s : Int) := Int.natCast_mul s s
        omega
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, hss]
    have hcast2 : (((s * s + 1) * (s * (s * s - 1)) : Nat) : Int) =
        ((s : Int) * (s : Int) + 1) * ((s : Int) * ((s : Int) * (s : Int) - 1)) := by
      have hss : ((s * s - 1 : Nat) : Int) = (s : Int) * (s : Int) - 1 := by
        have : ((s * s : Nat) : Int) = (s : Int) * (s : Int) := Int.natCast_mul s s
        omega
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, hss]
    have hcast3 : ((s * (s - 1) * (s * s + 1) : Nat) : Int) =
        (s : Int) * ((s : Int) - 1) * ((s : Int) * (s : Int) + 1) := by
      have hs' : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one, hs']
    rw [hcast1, hcast2, hcast3]
    -- Algebraic cancellation: factor out `(s² + 1) * s * (s - 1) * (s + 1)`!
    generalize (s : Int) = a
    have hf1 : (a * a + 1) * (a * a) * (a * a - 1) = (a * a + 1) * (a * (a * a - 1)) * a := by
      calc (a * a + 1) * (a * a) * (a * a - 1)
          = (a * a + 1) * ((a * a) * (a * a - 1)) := Int.mul_assoc _ _ _
        _ = (a * a + 1) * (a * ((a * a - 1) * a)) := by
              congr 1; rw [Int.mul_assoc, Int.mul_comm a (a * a - 1)]
        _ = (a * a + 1) * ((a * (a * a - 1)) * a) := by congr 1; rw [Int.mul_assoc]
        _ = (a * a + 1) * (a * (a * a - 1)) * a := (Int.mul_assoc _ _ _).symm
    have hf2 : (1 - 2 * (a + 1)) * ((a * a + 1) * (a * (a * a - 1))) =
        (a * a + 1) * (a * (a * a - 1)) * (-2 * a - 1) := by
      rw [Int.mul_comm]; congr 1; omega
    have hf3 : (a + 1) * (a + 1) * (a * (a - 1) * (a * a + 1)) =
        (a * a + 1) * (a * (a * a - 1)) * (a + 1) := by
      have hdiff : (a + 1) * (a - 1) = a * a - 1 := by
        rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
      calc (a + 1) * (a + 1) * (a * (a - 1) * (a * a + 1))
          = (a * a + 1) * ((a + 1) * (a + 1) * (a * (a - 1))) := by
              rw [Int.mul_comm (a * (a - 1)) (a * a + 1), ← Int.mul_assoc, Int.mul_comm _ (a * a + 1),
                  Int.mul_assoc]
        _ = (a * a + 1) * (a * ((a + 1) * (a - 1)) * (a + 1)) := by
              congr 1
              calc (a + 1) * (a + 1) * (a * (a - 1))
                  = (a + 1) * ((a + 1) * (a * (a - 1))) := Int.mul_assoc _ _ _
                _ = (a + 1) * (a * ((a + 1) * (a - 1))) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm (a + 1) a, Int.mul_assoc]
                _ = a * ((a + 1) * (a - 1)) * (a + 1) := Int.mul_comm _ _
        _ = (a * a + 1) * (a * (a * a - 1)) * (a + 1) := by
              rw [hdiff, ← Int.mul_assoc]
    rw [hf1, hf2, hf3]
    generalize ((a * a + 1) * (a * (a * a - 1))) = M
    rw [← Int.mul_add, ← Int.mul_add]
    have hz : a + (-2 * a - 1) + (a + 1) = 0 := by omega
    rw [hz, Int.mul_zero]
  -- Extract `c z = s + 1`!
  have hzU : U z = true := by simp [U, htriad.2.1, htriad.2.2]
  have h0 := finSumInt_nonneg_eq_zero hvar_nn hvar_zero z
  simp only [varTerm, hzU, ↓reduceIte] at h0
  have hcz : c z = s + 1 := by
    rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
  exact hcz

theorem extremal_cl_pair {v b s : Nat} (Q : FinGQ v b s (s * s))
    (hs2 : 2 ≤ s) {x y : Fin v} (hnc : Q.perp x y = false) :
    Q.toSymCtx.cl (pairS x y) = pairS x y := by
  have hsub := Q.toSymCtx.sub_cl (pairS x y)
  apply subS_antisymm _ hsub
  intro z hz
  cases hzP : pairS x y z
  · exfalso
    have hzx : z ≠ x := fun h => by subst h; simp [pairS] at hzP
    have hzy : z ≠ y := fun h => by subst h; simp [pairS] at hzP
    have hnc_zx : Q.perp x z = false := by
      rw [Q.perp_symm]; exact Q.span_coclique hnc hz (hsub x (by simp [pairS])) hzx
    have hnc_zy : Q.perp y z = false := by
      rw [Q.perp_symm]; exact Q.span_coclique hnc hz (hsub y (by simp [pairS])) hzy
    have htr_eq : Q.toSymCtx.perpOf (tripleS x y z) = Q.toSymCtx.perpOf (pairS x y) := by
      apply setF_ext; intro u
      rw [SymCtx.perpOf_iff, SymCtx.perpOf_iff]
      constructor
      · intro h a ha; apply h a; simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · intro h a ha; simp only [tripleS, decide_eq_true_eq] at ha
        rcases ha with ha | ha | ha
        · rw [ha]; exact h x (by simp [pairS])
        · rw [ha]; exact h y (by simp [pairS])
        · rw [ha]
          rw [SymCtx.cl, SymCtx.perpOf_iff] at hz
          have hu : Q.toSymCtx.perpOf (pairS x y) u = true := (Q.toSymCtx.perpOf_iff _ _).mpr h
          have huz := hz u hu; simp only [toSymCtx] at huz ⊢; rw [Q.perp_symm]; exact huz
    have hc := Q.bose_shrikhande_triad_centers hs2 ⟨hnc, hnc_zx, hnc_zy⟩
    rw [htr_eq, Q.trace_card hnc] at hc
    have hgt : s + 1 < s * s + 1 := by
      have : s < s * s := by
        calc s = s * 1 := (Nat.mul_one s).symm
             _ < s * s := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    omega
  · rfl

theorem extremal_exists_triad {v b s : Nat} (Q : FinGQ v b s (s * s))
    (hs2 : 2 ≤ s) {x y : Fin v} (hnc : Q.perp x y = false) :
    ∃ z, Q.IsTriad x y z := by
  let U : SetF v := fun u => !Q.perp x u && !Q.perp y u
  have hcompl_eq : complS U = unionS (Q.toSymCtx.star x) (Q.toSymCtx.star y) := by
    apply setF_ext; intro u; simp only [complS, U, unionS, SymCtx.star, toSymCtx]
    cases Q.perp x u <;> cases Q.perp y u <;> rfl
  have hinter_eq : interS (Q.toSymCtx.star x) (Q.toSymCtx.star y) = Q.toSymCtx.perpOf (pairS x y) := by
    apply setF_ext; intro u; simp only [interS, SymCtx.star, toSymCtx, Bool.and_eq_true, SymCtx.perpOf_iff]
    constructor
    · rintro ⟨h1, h2⟩ a ha; simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption
    · intro h; exact ⟨h x (by simp [pairS]), h y (by simp [pairS])⟩
  have hcu := card_compl_add U
  have hiu := card_inter_add_union (Q.toSymCtx.star x) (Q.toSymCtx.star y)
  rw [hcompl_eq] at hcu
  rw [hinter_eq, Q.trace_card hnc, Q.star_card x, Q.star_card y] at hiu
  have hv := Q.point_count
  have hpos : 0 < card U := by
    have h1 : (s + 1) * (s * (s * s) + 1) = s * (s * (s * s)) + s * (s * s) + s + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h2 : 2 * (1 + s * (s * s + 1)) = 2 * (s * (s * s)) + 2 * s + 2 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; omega
    have h3 : 2 * (s * (s * s)) ≤ s * (s * (s * s)) := Nat.mul_le_mul_right _ hs2
    have h4 : s < s * s := by
      calc s = s * 1 := (Nat.mul_one s).symm
           _ < s * s := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  rcases (card_pos_iff_exists U).mp hpos with ⟨z, hz⟩
  simp only [U, Bool.and_eq_true, Bool.not_eq_true'] at hz
  exact ⟨z, hnc, hz.1, hz.2⟩

def extremalChain6 {v b s t : Nat} (Q : FinGQ v b s t) (x y z w₁ w₂ : Fin v) : Fin 7 → SetF v
  | ⟨0, _⟩ => emptyS
  | ⟨1, _⟩ => singleS x
  | ⟨2, _⟩ => pairS x y
  | ⟨3, _⟩ => Q.toSymCtx.cl (tripleS x y z)
  | ⟨4, _⟩ => Q.toSymCtx.perpOf (pairS w₁ w₂)
  | ⟨5, _⟩ => Q.toSymCtx.star w₁
  | ⟨6, _⟩ => fullS

theorem extremal_strictChain6 {v b s : Nat} (Q : FinGQ v b s (s * s)) (hs2 : 2 ≤ s) :
    ∃ ch, Q.toSymCtx.StrictChain 6 ch := by
  have x0 : Fin v := ⟨0, Q.hv⟩
  rcases Q.exists_noncollinear x0 with ⟨y0, hnc⟩
  rcases Q.extremal_exists_triad hs2 hnc with ⟨z0, htriad⟩
  have hc := Q.bose_shrikhande_triad_centers hs2 htriad
  rcases exists_two_of_two_le_card (by rw [hc]; omega) with ⟨w₁, w₂, hw12, hw1, hw2⟩
  have hw1T : Q.toSymCtx.perpOf (pairS x0 y0) w₁ = true :=
    Q.toSymCtx.perpOf_anti (fun a ha => by
      simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) w₁ hw1
  have hw2T : Q.toSymCtx.perpOf (pairS x0 y0) w₂ = true :=
    Q.toSymCtx.perpOf_anti (fun a ha => by
      simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) w₂ hw2
  have hw12_nc : Q.perp w₁ w₂ = false := Q.trace_coclique hnc hw1T hw2T hw12
  rcases Q.isTriad_ne htriad with ⟨hxy, hxz, hyz⟩
  have hp_concept : Q.toSymCtx.IsConcept (pairS x0 y0) := by
    rw [← Q.extremal_cl_pair hs2 hnc]; exact Q.toSymCtx.isConcept_cl (pairS x0 y0)
  refine ⟨Q.extremalChain6 x0 y0 z0 w₁ w₂, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact Q.isConcept_empty
    | ⟨1, _⟩ => exact Q.isConcept_single x0
    | ⟨2, _⟩ => exact hp_concept
    | ⟨3, _⟩ => exact Q.toSymCtx.isConcept_cl (tripleS x0 y0 z0)
    | ⟨4, _⟩ => exact Q.toSymCtx.isConcept_perpOf (pairS w₁ w₂)
    | ⟨5, _⟩ => exact Q.toSymCtx.isConcept_star w₁
    | ⟨6, _⟩ => exact Q.toSymCtx.isConcept_full
  · intro i
    match i with
    | ⟨0, _⟩ => exact (Q.covers_empty_single x0).2.2.1
    | ⟨1, _⟩ =>
      show ssubS (singleS x0) (pairS x0 y0)
      exact ssubS_of_sub_witness (fun a ha => by
        simp only [singleS, decide_eq_true_eq] at ha; rw [ha]; simp [pairS])
        y0 (by simp [pairS]) (by simp [singleS, Ne.symm hxy])
    | ⟨2, _⟩ =>
      show ssubS (pairS x0 y0) (Q.toSymCtx.cl (tripleS x0 y0 z0))
      have hsub : subS (pairS x0 y0) (Q.toSymCtx.cl (tripleS x0 y0 z0)) :=
        subS_trans (fun a ha => by
          simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
          rcases ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)) (Q.toSymCtx.sub_cl (tripleS x0 y0 z0))
      exact ssubS_of_sub_witness hsub z0
        (Q.toSymCtx.sub_cl (tripleS x0 y0 z0) z0 (by simp [tripleS]))
        (by simp [pairS, Ne.symm hxz, Ne.symm hyz])
    | ⟨3, _⟩ =>
      show ssubS (Q.toSymCtx.cl (tripleS x0 y0 z0)) (Q.toSymCtx.perpOf (pairS w₁ w₂))
      have hsub : subS (Q.toSymCtx.cl (tripleS x0 y0 z0)) (Q.toSymCtx.perpOf (pairS w₁ w₂)) :=
        Q.toSymCtx.perpOf_anti (fun a ha => by
          simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
      refine ⟨hsub, fun hEq => ?_⟩
      -- If `cl T = {w₁, w₂}⊥`, then `T⊥ = cl {w₁, w₂} = {w₁, w₂}` has size 2, contradicting `s + 1 ≥ 3`!
      have hperp := congrArg Q.toSymCtx.perpOf hEq
      rw [Q.toSymCtx.perpOf_cl] at hperp
      change Q.toSymCtx.perpOf (tripleS x0 y0 z0) = Q.toSymCtx.cl (pairS w₁ w₂) at hperp
      rw [Q.extremal_cl_pair hs2 hw12_nc] at hperp
      have hcard := congrArg card hperp
      rw [hc, card_pair hw12] at hcard; omega
    | ⟨4, _⟩ =>
      show ssubS (Q.toSymCtx.perpOf (pairS w₁ w₂)) (Q.toSymCtx.star w₁)
      have hsub : subS (Q.toSymCtx.perpOf (pairS w₁ w₂)) (Q.toSymCtx.star w₁) := by
        rw [← Q.toSymCtx.perpOf_single w₁]
        exact Q.toSymCtx.perpOf_anti (fun a ha => by
          simp only [singleS, decide_eq_true_eq] at ha; rw [ha]; simp [pairS])
      refine ssubS_of_sub_witness hsub w₁ (Q.perp_refl w₁) ?_
      cases h : Q.toSymCtx.perpOf (pairS w₁ w₂) w₁
      · rfl
      · exfalso
        have h2 := (Q.toSymCtx.perpOf_iff _ _).mp h w₂ (by simp [pairS])
        simp only [toSymCtx] at h2; rw [Q.perp_symm, hw12_nc] at h2; cases h2
    | ⟨5, _⟩ => exact (Q.covers_star_full w₁).2.2.1

-- Exact classification, height 6, chain lengths `{4, 6}`, and count `1253` for ANY `GQ(2, 4)`
theorem gq24_cl_triad {v b : Nat} (Q : FinGQ v b 2 4) {x y z : Fin v}
    (htriad : Q.IsTriad x y z) :
    Q.toSymCtx.cl (tripleS x y z) = tripleS x y z := by
  have hc := Q.bose_shrikhande_triad_centers (s := 2) (by omega) htriad
  rcases Q.isTriad_ne htriad with ⟨hxy, hxz, hyz⟩
  -- Extract the 3 points `w₁, w₂, w₃` of `T⊥` (which is itself a triad!)
  rcases exists_two_of_two_le_card (by rw [hc]; omega) with ⟨w₁, w₂, hw12, hw1, hw2⟩
  have hsub12 : subS (pairS w₁ w₂) (Q.toSymCtx.perpOf (tripleS x y z)) := fun a ha => by
    simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption
  have hne12 : pairS w₁ w₂ ≠ Q.toSymCtx.perpOf (tripleS x y z) := fun h => by
    have hcard := congrArg card h; rw [card_pair hw12, hc] at hcard; omega
  rcases ssubS_exists ⟨hsub12, hne12⟩ with ⟨w₃, hw3, hw3_12⟩
  have hw13 : w₁ ≠ w₃ := fun h => by subst h; simp [pairS] at hw3_12
  have hw23 : w₂ ≠ w₃ := fun h => by subst h; simp [pairS] at hw3_12
  have hTeq : Q.toSymCtx.perpOf (tripleS x y z) = tripleS w₁ w₂ w₃ := by
    apply (eq_of_sub_of_card_eq _ _).symm
    · intro a ha; simp only [tripleS, decide_eq_true_eq] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · rw [card_triple hw12 hw13 hw23, hc]
  have hsub_tr : subS (Q.toSymCtx.perpOf (tripleS x y z)) (Q.toSymCtx.perpOf (pairS x y)) :=
    Q.toSymCtx.perpOf_anti (fun a ha => by
      simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  have hwtriad : Q.IsTriad w₁ w₂ w₃ :=
    ⟨Q.trace_coclique htriad.1 (hsub_tr w₁ hw1) (hsub_tr w₂ hw2) hw12,
     Q.trace_coclique htriad.1 (hsub_tr w₁ hw1) (hsub_tr w₃ hw3) hw13,
     Q.trace_coclique htriad.1 (hsub_tr w₂ hw2) (hsub_tr w₃ hw3) hw23⟩
  have hcl_card : card (Q.toSymCtx.cl (tripleS x y z)) = 3 := by
    rw [SymCtx.cl, hTeq]; exact Q.bose_shrikhande_triad_centers (s := 2) (by omega) hwtriad
  exact (eq_of_sub_of_card_eq (Q.toSymCtx.sub_cl (tripleS x y z))
    (by rw [card_triple hxy hxz hyz, hcl_card])).symm

theorem gq24_concept_classification {v b : Nat} (Q : FinGQ v b 2 4)
    {C : SetF v} (hC : Q.toSymCtx.IsConcept C) :
    C = emptyS ∨
    (∃ x, C = singleS x) ∨
    (∃ x y, Q.perp x y = false ∧ C = pairS x y) ∨
    (∃ L, C = Q.lineSet L) ∨
    (∃ x y z, Q.IsTriad x y z ∧ C = tripleS x y z) ∨
    (∃ u w, Q.perp u w = false ∧ C = Q.toSymCtx.perpOf (pairS u w)) ∨
    (∃ w, C = Q.toSymCtx.star w) ∨
    C = fullS := by
  by_cases h0 : card C = 0
  · exact Or.inl ((card_eq_zero_iff C).mp h0)
  · by_cases h1 : card C = 1
    · exact Or.inr (Or.inl ((card_eq_one_iff C).mp h1))
    · by_cases hfull : C = fullS
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfull))))))
      · rcases exists_two_of_two_le_card (by omega : 2 ≤ card C) with ⟨x, y, hxy, hxC, hyC⟩
        cases hp : Q.perp x y
        · have hpsub : subS (pairS x y) C := fun a ha => by
            simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption
          by_cases hEqP : pairS x y = C
          · exact Or.inr (Or.inr (Or.inl ⟨x, y, hp, hEqP.symm⟩))
          · rcases ssubS_exists ⟨hpsub, hEqP⟩ with ⟨z, hzC, hzP⟩
            have hzx : z ≠ x := fun h => by subst h; simp [pairS] at hzP
            have hzy : z ≠ y := fun h => by subst h; simp [pairS] at hzP
            cases hxz : Q.perp x z
            · cases hyz : Q.perp y z
              · -- Triad `(x, y, z) ⊆ C`!
                have htsub : subS (tripleS x y z) C := fun a ha => by
                  simp only [tripleS, decide_eq_true_eq] at ha
                  rcases ha with rfl | rfl | rfl <;> assumption
                by_cases hEqT : tripleS x y z = C
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, z, ⟨hp, hxz, hyz⟩, hEqT.symm⟩))))
                · -- `tripleS x y z ⊂ C`: `C⊥ ⊂ (tripleS x y z)⊥` (size 3), so `|C⊥| ∈ {1, 2}`!
                  have hCp_sub : subS (Q.toSymCtx.perpOf C) (Q.toSymCtx.perpOf (tripleS x y z)) :=
                    Q.toSymCtx.perpOf_anti htsub
                  have hCp_ne : Q.toSymCtx.perpOf C ≠ Q.toSymCtx.perpOf (tripleS x y z) := fun h => by
                    apply hEqT
                    have h2 := congrArg Q.toSymCtx.perpOf h
                    rw [Q.toSymCtx.perpOf_perpOf_eq hC] at h2
                    change C = Q.toSymCtx.cl (tripleS x y z) at h2
                    rw [Q.gq24_cl_triad ⟨hp, hxz, hyz⟩] at h2
                    exact h2.symm
                  have hCp_lt : card (Q.toSymCtx.perpOf C) < 3 := by
                    have hlt := card_lt_of_ssub ⟨hCp_sub, hCp_ne⟩
                    rw [Q.bose_shrikhande_triad_centers (s := 2) (by omega) ⟨hp, hxz, hyz⟩] at hlt
                    exact hlt
                  have hCp_pos : 0 < card (Q.toSymCtx.perpOf C) :=
                    card_pos_of_ne_empty (fun h => hfull (by rw [← hC, SymCtx.cl, h, Q.toSymCtx.perpOf_empty]))
                  by_cases hc1 : card (Q.toSymCtx.perpOf C) = 1
                  · rcases (card_eq_one_iff _).mp hc1 with ⟨w, hw⟩
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, ?_⟩))))))
                    rw [← hC, SymCtx.cl, hw, Q.toSymCtx.perpOf_single]
                  · have hc2 : card (Q.toSymCtx.perpOf C) = 2 := by omega
                    rcases (card_eq_two_iff _).mp hc2 with ⟨u, w, huw, huwEq⟩
                    have huT : Q.toSymCtx.perpOf (pairS x y) u = true :=
                      Q.toSymCtx.perpOf_anti hpsub u (by rw [huwEq]; simp [pairS])
                    have hwT : Q.toSymCtx.perpOf (pairS x y) w = true :=
                      Q.toSymCtx.perpOf_anti hpsub w (by rw [huwEq]; simp [pairS])
                    have huw_nc : Q.perp u w = false := Q.trace_coclique hp huT hwT huw
                    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, w, huw_nc, ?_⟩)))))
                    rw [← hC, SymCtx.cl, huwEq]
              · rw [perp_iff] at hyz
                rcases hyz with rfl | ⟨L, hyL, hzL⟩
                · exact absurd rfl hzy.symm
                · have hLsub : subS (Q.lineSet L) C := by
                    rw [← hC]
                    have hcl := Q.toSymCtx.cl_mono (A := pairS y z) (B := C) (fun a ha => by
                      simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
                    rwa [SymCtx.cl, Q.perpOf_collinear_pair hzy.symm hyL hzL, Q.line_self_dual] at hcl
                  have hxL : Q.lineSet L x = false := by
                    cases h : Q.inc x L
                    · exact h
                    · exfalso; have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, h, hyL⟩
                      rw [hp] at this; cases this
                  rcases Q.concept_gt_line_is_star hC hfull (ssubS_of_sub_witness hLsub x hxC hxL) with ⟨w, hw⟩
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩))))))
            · rw [perp_iff] at hxz
              rcases hxz with rfl | ⟨L, hxL, hzL⟩
              · exact absurd rfl hzx.symm
              · have hLsub : subS (Q.lineSet L) C := by
                  rw [← hC]
                  have hcl := Q.toSymCtx.cl_mono (A := pairS x z) (B := C) (fun a ha => by
                    simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
                  rwa [SymCtx.cl, Q.perpOf_collinear_pair hzx.symm hxL hzL, Q.line_self_dual] at hcl
                have hyL : Q.lineSet L y = false := by
                  cases h : Q.inc y L
                  · exact h
                  · exfalso; have : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, h⟩
                    rw [hp] at this; cases this
                rcases Q.concept_gt_line_is_star hC hfull (ssubS_of_sub_witness hLsub y hyC hyL) with ⟨w, hw⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩))))))
        · rw [perp_iff] at hp
          rcases hp with rfl | ⟨L, hxL, hyL⟩
          · exact absurd rfl hxy
          · have hLsub : subS (Q.lineSet L) C := by
              rw [← hC]
              have hcl := Q.toSymCtx.cl_mono (A := pairS x y) (B := C) (fun a ha => by
                simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption)
              rwa [SymCtx.cl, Q.perpOf_collinear_pair hxy hxL hyL, Q.line_self_dual] at hcl
            by_cases hLC : Q.lineSet L = C
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, hLC.symm⟩)))
            · rcases Q.concept_gt_line_is_star hC hfull ⟨hLsub, hLC⟩ with ⟨w, hw⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, hw⟩))))))

def gq24RankNat (c : Nat) : Nat :=
  if c = 0 then 0
  else if c = 1 then 1
  else if c = 2 then 2
  else if c = 3 then 3
  else if c = 5 then 4
  else if c = 11 then 5
  else 6

def gq24Level {v b : Nat} (_Q : FinGQ v b 2 4) (C : SetF v) : Nat :=
  gq24RankNat (card C)

theorem gq24RankNat_mono {a c : Nat}
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 11 ∨ a = 27)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 27)
    (hlt : a < c) : gq24RankNat a < gq24RankNat c := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd hlt (by decide) | decide

theorem gq24_exact_height_six_and_count {v b : Nat} (Q : FinGQ v b 2 4) :
    v = 27 ∧ b = 45 ∧
    Q.toSymCtx.HasHeight 6 ∧
    ¬ Q.toSymCtx.IsGraded ∧
    ¬ Q.toSymCtx.IsModular ∧
    Q.toSymCtx.HasConceptCount 1253 := by
  classical
  have hv : v = 27 := Q.point_count
  have hb : b = 45 := Q.line_count
  have hcard_vals : ∀ A, Q.toSymCtx.IsConcept A →
      card A = 0 ∨ card A = 1 ∨ card A = 2 ∨ card A = 3 ∨ card A = 5 ∨ card A = 11 ∨ card A = 27 := by
    intro A hA
    rcases Q.gq24_concept_classification hA with
      rfl | ⟨x, rfl⟩ | ⟨x, y, hnc, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, z, ht, rfl⟩ |
      ⟨u, w, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
    · exact Or.inl card_empty
    · exact Or.inr (Or.inl (card_single x))
    · have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc; cases hnc
      exact Or.inr (Or.inr (Or.inl (card_pair hxy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Q.line_size L))))
    · rcases Q.isTriad_ne ht with ⟨hxy, hxz, hyz⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl (card_triple hxy hxz hyz))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Q.trace_card hnc)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Q.star_card w))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [card_full, hv]))))))
  have hH6 : Q.toSymCtx.HasHeight 6 := by
    refine ⟨Q.extremal_strictChain6 (s := 2) (by omega), fun k ch hch => ?_⟩
    apply Q.toSymCtx.strictChain_len_le_of_rank Q.gq24Level
    · intro C _; simp only [gq24Level, gq24RankNat]; repeat (split <;> try omega)
    · intro C D hC hD hss
      exact gq24RankNat_mono (hcard_vals C hC) (hcard_vals D hD) (card_lt_of_ssub hss)
    · exact hch
  have hnotGr : ¬ Q.toSymCtx.IsGraded := by
    intro hgr
    have h4 := (Q.gq_regular_iff_height_four_iff_graded).2.mpr hgr
    rcases hH6.1 with ⟨ch6, hch6⟩
    have hle := h4.2 6 ch6 hch6; omega
  have hnotMod : ¬ Q.toSymCtx.IsModular := by
    intro hmod
    have hreg := ((Q.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mp
      (Q.toSymCtx.isModular_imp_isUpperSemimodular hmod)).1
    exact hnotGr ((Q.gq_regular_iff_height_four_iff_graded).2.mp
      ((Q.gq_regular_iff_height_four_iff_graded).1.mp hreg))
  -- Exact concept count `1253 = 2 + 27 + 27 + 45 + 216 + 216 + 720`
  have hcount : Q.toSymCtx.HasConceptCount 1253 := by
    rcases Q.toSymCtx.hasConceptCount_exists with ⟨N, Lall, hndAll, _, hiffAll⟩
    let lSingles : List (SetF v) := (List.finRange v).map singleS
    let lStars : List (SetF v) := (List.finRange v).map Q.toSymCtx.star
    let lLines : List (SetF v) := (List.finRange b).map Q.lineSet
    let lBase : List (SetF v) := [emptyS, fullS] ++ lSingles ++ lStars ++ lLines
    let isPairPred : SetF v → Prop := fun C => ∃ x y, Q.perp x y = false ∧ C = pairS x y
    let isTriadPred : SetF v → Prop := fun C => ∃ x y z, Q.IsTriad x y z ∧ C = tripleS x y z
    let lPairs : List (SetF v) := Lall.filter (fun C => decide (isPairPred C))
    let lTraces : List (SetF v) := lPairs.map Q.toSymCtx.perpOf
    let lTriads : List (SetF v) := Lall.filter (fun C => decide (isTriadPred C))
    have hpair_c : ∀ x y, Q.perp x y = false → Q.toSymCtx.IsConcept (pairS x y) := by
      intro x y hnc; rw [← Q.extremal_cl_pair (s := 2) (by omega) hnc]; exact Q.toSymCtx.isConcept_cl _
    have htriad_c : ∀ x y z, Q.IsTriad x y z → Q.toSymCtx.IsConcept (tripleS x y z) := by
      intro x y z ht; rw [← Q.gq24_cl_triad ht]; exact Q.toSymCtx.isConcept_cl _
    have hndPairs : lPairs.Nodup := List.Pairwise.filter _ hndAll
    have hndTriads : lTriads.Nodup := List.Pairwise.filter _ hndAll
    have hndTraces : lTraces.Nodup := nodup_map_inj hndPairs (fun P₁ hP₁ P₂ hP₂ hEq => by
      simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP₁ hP₂
      have h3 := congrArg Q.toSymCtx.perpOf hEq
      rwa [Q.toSymCtx.perpOf_perpOf_eq ((hiffAll P₁).mp hP₁.1),
           Q.toSymCtx.perpOf_perpOf_eq ((hiffAll P₂).mp hP₂.1)] at h3)
    -- `lPairs.length = 216` (`2 * lPairs.length = 27 * 16 = 432`)
    have hPairs_len : lPairs.length = 216 := by
      let fP (P : SetF v) : Nat :=
        finSum (fun x => finSum (fun y => if Q.perp x y = false ∧ pairS x y = P then 1 else 0))
      have htot : finSum (fun x => finSum (fun y => if Q.perp x y = false then 1 else 0)) = 432 := by
        have hrow : ∀ x : Fin v, finSum (fun y => if Q.perp x y = false then 1 else 0) = 16 := by
          intro x
          have hnc : card (complS (Q.toSymCtx.star x)) = 16 := Q.noncollinear_card x
          rw [← hnc]; simp only [card, complS, SymCtx.star, toSymCtx]
          apply finSum_congr; intro y; cases Q.perp x y <;> rfl
        rw [finSum_congr hrow, finSum_const, hv]
      have hswap : listSum fP lPairs = 432 := by
        have hsw : listSum fP lPairs = finSum (fun x => finSum (fun y =>
            listSum (fun P => if Q.perp x y = false ∧ pairS x y = P then 1 else 0) lPairs)) := by
          simp only [fP, finSum]; rw [listSum_swap]
          apply listSum_congr; intro x _; rw [listSum_swap]
        rw [hsw, ← htot]
        apply finSum_congr; intro x; apply finSum_congr; intro y
        cases hxy : Q.perp x y
        · simp only [true_and, ↓reduceIte]
          have hmem : pairS x y ∈ lPairs := by
            simp only [lPairs, List.mem_filter, decide_eq_true_eq]
            exact ⟨(hiffAll _).mpr (hpair_c x y hxy), x, y, hxy, rfl⟩
          have hcg := listSum_congr (l := lPairs)
            (f := fun P => if pairS x y = P then 1 else 0)
            (g := fun P => if P = pairS x y then 1 else 0)
            (fun P _ => by by_cases h : P = pairS x y <;> simp [h, eq_comm])
          rw [hcg, listSum_single_nodup hndPairs hmem 1]
        · simp only [Bool.true_eq_false, false_and, ↓reduceIte, listSum_const, Nat.mul_zero]
      have hf2 : ∀ P ∈ lPairs, fP P = 2 := by
        intro P hP; simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP
        rcases hP.2 with ⟨a, c, hnc_ac, rfl⟩
        have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc_ac; cases hnc_ac
        have hEq_ac : ∀ x y : Fin v,
            (if Q.perp x y = false ∧ pairS x y = pairS a c then 1 else 0) =
            (if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0) := by
          intro x y
          by_cases h1 : (x = a ∧ y = c) ∨ (x = c ∧ y = a)
          · rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · rw [hx, hy]; simp [hnc_ac]
            · rw [hx, hy]
              have hp : pairS c a = pairS a c := setF_ext (fun z => by simp [pairS, or_comm])
              have hnc_ca : Q.perp c a = false := by rw [Q.perp_symm]; exact hnc_ac
              simp [hnc_ca, hp]
          · have hno : ¬ (Q.perp x y = false ∧ pairS x y = pairS a c) := by
              rintro ⟨hnc_xy, hEq⟩
              have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc_xy; cases hnc_xy
              have hx := congrFun hEq x; simp only [pairS, true_or, decide_true] at hx
              have hy := congrFun hEq y; simp only [pairS, or_true, decide_true] at hy
              rcases of_decide_eq_true hx.symm with hx | hx <;>
              rcases of_decide_eq_true hy.symm with hy | hy
              · exact hxy (hx.trans hy.symm)
              · exact h1 (Or.inl ⟨hx, hy⟩)
              · exact h1 (Or.inr ⟨hx, hy⟩)
              · exact hxy (hx.trans hy.symm)
            simp [h1, hno]
        simp only [fP]
        have hrow : ∀ x : Fin v,
            finSum (fun y => if Q.perp x y = false ∧ pairS x y = pairS a c then 1 else 0) =
            (if x = a then 1 else 0) + (if x = c then 1 else 0) := by
          intro x; rw [finSum_congr (fun y => hEq_ac x y)]
          by_cases hxa : x = a
          · rw [hxa]
            have hcg : ∀ y : Fin v,
                (if (a = a ∧ y = c) ∨ (a = c ∧ y = a) then 1 else 0) = (if y = c then 1 else 0) := by
              intro y; by_cases hyc : y = c <;> simp [hyc, hac]
            rw [finSum_congr hcg, finSum_single]; simp [hac]
          · by_cases hxc : x = c
            · rw [hxc]
              have hcg : ∀ y : Fin v,
                  (if (c = a ∧ y = c) ∨ (c = c ∧ y = a) then 1 else 0) = (if y = a then 1 else 0) := by
                intro y; by_cases hya : y = a <;> simp [hya, Ne.symm hac]
              rw [finSum_congr hcg, finSum_single]; simp [Ne.symm hac]
            · have hcg : ∀ y : Fin v,
                  (if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then 1 else 0) = 0 := by
                intro y; simp [hxa, hxc]
              rw [finSum_congr hcg, finSum_const, Nat.mul_zero]; simp [hxa, hxc]
        rw [finSum_congr hrow, finSum_add, finSum_single, finSum_single]
      rw [listSum_congr hf2, listSum_const] at hswap
      omega
    -- `lTriads.length = 720` (`6 * lTriads.length = 27 * 16 * 10 = 4320`)
    have hTriads_len : lTriads.length = 720 := by
      let fT (T : SetF v) : Nat :=
        finSum (fun x => finSum (fun y => finSum (fun z =>
          if Q.IsTriad x y z ∧ tripleS x y z = T then 1 else 0)))
      have htot : finSum (fun x => finSum (fun y => finSum (fun z =>
          if Q.IsTriad x y z then 1 else 0))) = 4320 := by
        have hxy_z : ∀ x y : Fin v,
            finSum (fun z => if Q.IsTriad x y z then 1 else 0) =
            if Q.perp x y = false then 10 else 0 := by
          intro x y
          cases hnc : Q.perp x y
          · simp only [↓reduceIte]
            let U : SetF v := fun u => !Q.perp x u && !Q.perp y u
            have hcompl_eq : complS U = unionS (Q.toSymCtx.star x) (Q.toSymCtx.star y) := by
              apply setF_ext; intro u; simp only [complS, U, unionS, SymCtx.star, toSymCtx]
              cases Q.perp x u <;> cases Q.perp y u <;> rfl
            have hinter_eq : interS (Q.toSymCtx.star x) (Q.toSymCtx.star y) = Q.toSymCtx.perpOf (pairS x y) := by
              apply setF_ext; intro u
              simp only [interS, SymCtx.star, toSymCtx, Bool.and_eq_true, SymCtx.perpOf_iff]
              constructor
              · rintro ⟨h1, h2⟩ a ha; simp only [pairS, decide_eq_true_eq] at ha
                rcases ha with rfl | rfl <;> assumption
              · intro h; exact ⟨h x (by simp [pairS]), h y (by simp [pairS])⟩
            have hcu := card_compl_add U
            have hiu := card_inter_add_union (Q.toSymCtx.star x) (Q.toSymCtx.star y)
            rw [hcompl_eq] at hcu
            rw [hinter_eq, Q.trace_card hnc, Q.star_card x, Q.star_card y] at hiu
            have hU10 : card U = 10 := by omega
            rw [← hU10]; simp only [card, U]
            apply finSum_congr; intro z; simp only [IsTriad, hnc, true_and]
            cases Q.perp x z <;> cases Q.perp y z <;> rfl
          · simp only [Bool.true_eq_false, ↓reduceIte]
            have hno : ∀ z, ¬ Q.IsTriad x y z := fun z ht => by rw [ht.1] at hnc; cases hnc
            simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        have hx_y : ∀ x : Fin v, finSum (fun y => if Q.perp x y = false then 10 else 0) = 160 := by
          intro x
          have h1 : finSum (fun y => if Q.perp x y = false then 10 else 0) =
              card (complS (Q.toSymCtx.star x)) * 10 := by
            rw [card, ← finSum_mul_const]
            apply finSum_congr; intro y; simp only [complS, SymCtx.star, toSymCtx]
            cases Q.perp x y <;> rfl
          rw [h1, Q.noncollinear_card x]
        have hstep1 : finSum (fun x => finSum (fun y => finSum (fun z =>
            if Q.IsTriad x y z then 1 else 0))) =
            finSum (fun x => finSum (fun y => if Q.perp x y = false then 10 else 0)) := by
          apply finSum_congr; intro x; apply finSum_congr; intro y; exact hxy_z x y
        rw [hstep1, finSum_congr hx_y, finSum_const, hv]
      have hswap : listSum fT lTriads = 4320 := by
        have hsw : listSum fT lTriads = finSum (fun x => finSum (fun y => finSum (fun z =>
            listSum (fun T => if Q.IsTriad x y z ∧ tripleS x y z = T then 1 else 0) lTriads))) := by
          simp only [fT, finSum]
          rw [listSum_swap]
          apply listSum_congr; intro x _
          rw [listSum_swap]
          apply listSum_congr; intro y _
          rw [listSum_swap]
        rw [hsw, ← htot]
        apply finSum_congr; intro x; apply finSum_congr; intro y; apply finSum_congr; intro z
        by_cases ht : Q.IsTriad x y z
        · simp only [ht, true_and, ↓reduceIte]
          have hmem : tripleS x y z ∈ lTriads := by
            simp only [lTriads, List.mem_filter, decide_eq_true_eq]
            exact ⟨(hiffAll _).mpr (htriad_c x y z ht), x, y, z, ht, rfl⟩
          have hcg := listSum_congr (l := lTriads)
            (f := fun T => if tripleS x y z = T then 1 else 0)
            (g := fun T => if T = tripleS x y z then 1 else 0)
            (fun T _ => by by_cases h : T = tripleS x y z <;> simp [h, eq_comm])
          rw [hcg, listSum_single_nodup hndTriads hmem 1]
        · simp only [ht, false_and, ↓reduceIte, listSum_const, Nat.mul_zero]
      have hf6 : ∀ T ∈ lTriads, fT T = 6 := by
        intro T hT; simp only [lTriads, List.mem_filter, decide_eq_true_eq] at hT
        rcases hT.2 with ⟨a, c, d, ht_acd, rfl⟩
        rcases Q.isTriad_ne ht_acd with ⟨hac, had, hcd⟩
        -- Count ordered triples `(x, y, z)` of distinct elements from `{a, c, d}`: `3 * 2 * 1 = 6`
        have hEq_tr : ∀ x y z : Fin v,
            (if Q.IsTriad x y z ∧ tripleS x y z = tripleS a c d then 1 else 0) =
            (if tripleS a c d x = true ∧ tripleS a c d y = true ∧ tripleS a c d z = true ∧
                x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0) := by
          intro x y z
          by_cases h1 : tripleS a c d x = true ∧ tripleS a c d y = true ∧ tripleS a c d z = true ∧
              x ≠ y ∧ x ≠ z ∧ y ≠ z
          · rcases h1 with ⟨hx, hy, hz, hxy, hxz, hyz⟩
            have htr : Q.IsTriad x y z := by
              have hpair_nc : ∀ p q, tripleS a c d p = true → tripleS a c d q = true → p ≠ q →
                  Q.perp p q = false := by
                intro p q hp hq hpq
                simp only [tripleS, decide_eq_true_eq] at hp hq
                rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                · exact absurd rfl hpq
                · exact ht_acd.1
                · exact ht_acd.2.1
                · rw [Q.perp_symm]; exact ht_acd.1
                · exact absurd rfl hpq
                · exact ht_acd.2.2
                · rw [Q.perp_symm]; exact ht_acd.2.1
                · rw [Q.perp_symm]; exact ht_acd.2.2
                · exact absurd rfl hpq
              exact ⟨hpair_nc x y hx hy hxy, hpair_nc x z hx hz hxz, hpair_nc y z hy hz hyz⟩
            have hset : tripleS x y z = tripleS a c d :=
              eq_of_sub_of_card_eq (fun u hu => by
                simp only [tripleS, decide_eq_true_eq] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
                (by rw [card_triple hxy hxz hyz, card_triple hac had hcd])
            simp [hx, hy, hz, hxy, hxz, hyz, htr, hset]
          · have hno : ¬ (Q.IsTriad x y z ∧ tripleS x y z = tripleS a c d) := by
              rintro ⟨ht, hEq⟩
              apply h1
              rcases Q.isTriad_ne ht with ⟨hxy, hxz, hyz⟩
              refine ⟨?_, ?_, ?_, hxy, hxz, hyz⟩
              · rw [← hEq]; simp [tripleS]
              · rw [← hEq]; simp [tripleS]
              · rw [← hEq]; simp [tripleS]
            simp [h1, hno]
        simp only [fT]
        have h1 : finSum (fun x => finSum (fun y => finSum (fun z =>
            if Q.IsTriad x y z ∧ tripleS x y z = tripleS a c d then 1 else 0))) =
            finSum (fun x => finSum (fun y => finSum (fun z =>
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ tripleS a c d z = true ∧
               x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0))) := by
          apply finSum_congr; intro x; apply finSum_congr; intro y; apply finSum_congr; intro z
          exact hEq_tr x y z
        rw [h1]
        have hstep_z : ∀ x y : Fin v, finSum (fun z =>
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ tripleS a c d z = true ∧
               x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0) =
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ x ≠ y then 1 else 0 := by
          intro x y
          by_cases hxy : tripleS a c d x = true ∧ tripleS a c d y = true ∧ x ≠ y
          · rcases hxy with ⟨hx, hy, hne⟩
            simp only [hx, hy, hne, ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte]
            have hcg : ∀ z : Fin v,
                (if tripleS a c d z = true ∧ x ≠ z ∧ y ≠ z then 1 else 0) =
                cond (diffS (tripleS a c d) (pairS x y) z) 1 0 := by
              intro z; simp only [diffS, pairS]
              by_cases hzx : z = x
              · subst hzx; simp
              · by_cases hzy : z = y
                · subst hzy; simp
                · cases tripleS a c d z <;> simp [hzx, hzy, Ne.symm hzx, Ne.symm hzy]
            rw [finSum_congr hcg]
            have hsub : subS (pairS x y) (tripleS a c d) := fun u hu => by
              simp only [pairS, decide_eq_true_eq] at hu; rcases hu with rfl | rfl <;> assumption
            have hd := card_diff_add hsub
            rw [card_pair hne, card_triple hac had hcd] at hd
            change card (diffS (tripleS a c d) (pairS x y)) = 1
            omega
          · simp only [hxy, ↓reduceIte]
            have hno : ∀ z, ¬ (tripleS a c d x = true ∧ tripleS a c d y = true ∧
                tripleS a c d z = true ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) := fun z h => hxy ⟨h.1, h.2.1, h.2.2.2.1⟩
            simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        have hstep_y : ∀ x : Fin v, finSum (fun y =>
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ x ≠ y then 1 else 0) =
            cond (tripleS a c d x) 1 0 * 2 := by
          intro x
          cases hx : tripleS a c d x
          · simp only [Bool.false_eq_true, false_and, ↓reduceIte, finSum_const, Nat.mul_zero,
              Bool.cond_false, Nat.zero_mul]
          · simp only [true_and, Bool.cond_true, Nat.one_mul]
            have hcg : ∀ y : Fin v, (if tripleS a c d y = true ∧ x ≠ y then 1 else 0) =
                cond (diffS (tripleS a c d) (singleS x) y) 1 0 := by
              intro y; simp only [diffS, singleS]
              by_cases hyx : y = x
              · subst hyx; simp
              · cases tripleS a c d y <;> simp [hyx, Ne.symm hyx]
            rw [finSum_congr hcg]
            have hsub : subS (singleS x) (tripleS a c d) := fun u hu => by
              simp only [singleS, decide_eq_true_eq] at hu; rw [hu]; exact hx
            have hd := card_diff_add hsub
            rw [card_single, card_triple hac had hcd] at hd
            change card (diffS (tripleS a c d) (singleS x)) = 2
            omega
        have h2 : finSum (fun x => finSum (fun y => finSum (fun z =>
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ tripleS a c d z = true ∧
               x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0))) =
            finSum (fun x => finSum (fun y =>
            if tripleS a c d x = true ∧ tripleS a c d y = true ∧ x ≠ y then 1 else 0)) := by
          apply finSum_congr; intro x; apply finSum_congr; intro y; exact hstep_z x y
        rw [h2, finSum_congr hstep_y, finSum_mul_const]
        change card (tripleS a c d) * 2 = 6
        rw [card_triple hac had hcd]
      rw [listSum_congr hf6, listSum_const] at hswap
      omega
    -- Combine all 8 disjoint families into `lBase ++ lPairs ++ lTraces ++ lTriads`
    have hnd01 : ([emptyS, fullS] : List (SetF v)).Nodup := by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h; have hc := congrArg card h; rw [card_empty, card_full, hv] at hc; omega
    have hndSingles : lSingles.Nodup := nodup_map_inj (List.nodup_finRange v) (fun x _ y _ h => by
      have := congrFun h x; simp [singleS] at this; exact this)
    have hndStars : lStars.Nodup := nodup_map_inj (List.nodup_finRange v) (fun x _ y _ h => by
      have h1 : Q.toSymCtx.cl (singleS x) = Q.toSymCtx.cl (singleS y) := by
        simp only [SymCtx.cl, Q.toSymCtx.perpOf_single, h]
      rw [Q.isConcept_single x, Q.isConcept_single y] at h1
      have := congrFun h1 x; simp [singleS] at this; exact this)
    have hndLines : lLines.Nodup := nodup_map_inj (List.nodup_finRange b) (fun L₁ _ L₂ _ h => by
      have hLs : card (Q.lineSet L₁) = 3 := Q.line_size L₁
      rcases exists_two_of_two_le_card (by rw [hLs]; omega) with ⟨x, y, hxy, hx1, hy1⟩
      have hx2 : Q.inc x L₂ = true := by
        have := congrFun h x; simp only [lineSet] at this; rw [← this]; exact hx1
      have hy2 : Q.inc y L₂ = true := by
        have := congrFun h y; simp only [lineSet] at this; rw [← this]; exact hy1
      exact Q.unique_line x y L₁ L₂ hxy hx1 hy1 hx2 hy2)
    have hndBase : lBase.Nodup := by
      simp only [lBase]
      apply nodup_append_disjoint
      · apply nodup_append_disjoint
        · apply nodup_append_disjoint hnd01 hndSingles
          intro C h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          simp only [lSingles, List.mem_map] at h2; rcases h2 with ⟨x, _, rfl⟩
          rcases h1 with hEq | hEq
          · have hc := congrArg card hEq; rw [card_single, card_empty] at hc; omega
          · have hc := congrArg card hEq; rw [card_single, card_full] at hc; omega
        · exact hndStars
        · intro C h1 h2; simp only [lStars, List.mem_map] at h2; rcases h2 with ⟨w, _, rfl⟩
          have hst := Q.star_card w
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lSingles, List.mem_map] at h1
          rcases h1 with (hEq | hEq) | ⟨x, _, hEq⟩
          · have hc := congrArg card hEq; rw [card_empty, hst] at hc; omega
          · have hc := congrArg card hEq; rw [card_full, hst] at hc; omega
          · have hc := congrArg card hEq; rw [card_single, hst] at hc; omega
      · exact hndLines
      · intro C h1 h2; simp only [lLines, List.mem_map] at h2; rcases h2 with ⟨L, _, rfl⟩
        have hLs : card (Q.lineSet L) = 3 := Q.line_size L
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, List.mem_map] at h1
        rcases h1 with ((hEq | hEq) | ⟨x, _, hEq⟩) | ⟨w, _, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty, hLs] at hc; omega
        · have hc := congrArg card hEq; rw [card_full, hLs] at hc; omega
        · have hc := congrArg card hEq; rw [card_single, hLs] at hc; omega
        · have hc := congrArg card hEq; rw [Q.star_card w, hLs] at hc; omega
    have hndAll4 : (lBase ++ lPairs ++ lTraces ++ lTriads).Nodup := by
      apply nodup_append_disjoint
      · apply nodup_append_disjoint
        · apply nodup_append_disjoint hndBase hndPairs
          intro C h1 h2; simp only [lPairs, List.mem_filter, decide_eq_true_eq] at h2
          rcases h2.2 with ⟨x, y, hnc, rfl⟩
          have hxy : x ≠ y := fun h => by subst h; rw [Q.perp_refl] at hnc; cases hnc
          simp only [lBase, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            lSingles, lStars, lLines, List.mem_map] at h1
          rcases h1 with (((hEq | hEq) | ⟨a, _, hEq⟩) | ⟨w, _, hEq⟩) | ⟨L, _, hEq⟩
          · have hc := congrArg card hEq; rw [card_empty, card_pair hxy] at hc; omega
          · have hc := congrArg card hEq; rw [card_full, card_pair hxy] at hc; omega
          · have hc := congrArg card hEq; rw [card_single, card_pair hxy] at hc; omega
          · have hc := congrArg card hEq; rw [Q.star_card w, card_pair hxy] at hc; omega
          · have hLs : card (Q.lineSet L) = 3 := Q.line_size L
            have hc := congrArg card hEq; rw [hLs, card_pair hxy] at hc; omega
        · exact hndTraces
        · intro C h1 h2; simp only [lTraces, List.mem_map] at h2
          rcases h2 with ⟨P, hP, rfl⟩
          simp only [lPairs, List.mem_filter, decide_eq_true_eq] at hP
          rcases hP.2 with ⟨u, w, hnc, rfl⟩
          have htr := Q.trace_card hnc
          simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
            lSingles, lStars, lLines, lPairs, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
          rcases h1 with ((((hEq | hEq) | ⟨a, _, hEq⟩) | ⟨z, _, hEq⟩) | ⟨L, _, hEq⟩) | ⟨_, a, c, hnc', hEq⟩
          · have hc := congrArg card hEq; rw [card_empty, htr] at hc; omega
          · have hc := congrArg card hEq; rw [card_full, htr] at hc; omega
          · have hc := congrArg card hEq; rw [card_single, htr] at hc; omega
          · have hc := congrArg card hEq; rw [Q.star_card z, htr] at hc; omega
          · have hLs : card (Q.lineSet L) = 3 := Q.line_size L
            have hc := congrArg card hEq; rw [hLs, htr] at hc; omega
          · have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc'; cases hnc'
            have hc := congrArg card hEq; rw [card_pair hac, htr] at hc; omega
      · exact hndTriads
      · intro C h1 h2; simp only [lTriads, List.mem_filter, decide_eq_true_eq] at h2
        rcases h2.2 with ⟨x, y, z, ht, rfl⟩
        rcases Q.isTriad_ne ht with ⟨hxy, hxz, hyz⟩
        have htc := card_triple hxy hxz hyz
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, lTraces, List.mem_map, List.mem_filter, decide_eq_true_eq] at h1
        rcases h1 with (((((hEq | hEq) | ⟨a, _, hEq⟩) | ⟨w, _, hEq⟩) | ⟨L, _, hEq⟩) | ⟨_, a, c, hnc', hEq⟩) | ⟨P, hP, hEq⟩
        · have hc := congrArg card hEq; rw [card_empty, htc] at hc; omega
        · have hc := congrArg card hEq; rw [card_full, htc] at hc; omega
        · have hc := congrArg card hEq; rw [card_single, htc] at hc; omega
        · have hc := congrArg card hEq; rw [Q.star_card w, htc] at hc; omega
        · have hxL : Q.inc x L = true := by
            have hxT : tripleS x y z x = true := by simp [tripleS]
            rw [← hEq] at hxT; exact hxT
          have hyL : Q.inc y L = true := by
            have hyT : tripleS x y z y = true := by simp [tripleS]
            rw [← hEq] at hyT; exact hyT
          have hp : Q.perp x y = true := by rw [perp_iff]; exact Or.inr ⟨L, hxL, hyL⟩
          rw [ht.1] at hp; cases hp
        · have hac : a ≠ c := fun h => by subst h; rw [Q.perp_refl] at hnc'; cases hnc'
          have hc := congrArg card hEq; rw [card_pair hac, htc] at hc; omega
        · rcases hP.2 with ⟨u, w, hnc', rfl⟩
          have hc := congrArg card hEq; rw [Q.trace_card hnc', htc] at hc; omega
    refine ⟨lBase ++ lPairs ++ lTraces ++ lTriads, hndAll4, ?_, fun C => ?_⟩
    · simp only [List.length_append, lBase, lSingles, lStars, lLines, lTraces,
        List.length_cons, List.length_nil, List.length_map, List.length_finRange]
      omega
    · constructor
      · intro hmem
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, lTraces, lTriads, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hmem
        rcases hmem with ((((((rfl | rfl) | ⟨x, _, rfl⟩) | ⟨w, _, rfl⟩) | ⟨L, _, rfl⟩) | ⟨hC, _⟩) | ⟨P, _, rfl⟩) | ⟨hC, _⟩
        · exact Q.isConcept_empty
        · exact Q.toSymCtx.isConcept_full
        · exact Q.isConcept_single x
        · exact Q.toSymCtx.isConcept_star w
        · exact Q.isConcept_line L
        · exact (hiffAll C).mp hC
        · exact Q.toSymCtx.isConcept_perpOf P
        · exact (hiffAll C).mp hC
      · intro hC
        simp only [List.mem_append, lBase, List.mem_cons, List.not_mem_nil, or_false,
          lSingles, lStars, lLines, lPairs, lTraces, lTriads, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        rcases Q.gq24_concept_classification hC with
          rfl | ⟨x, rfl⟩ | ⟨a, c, hnc, rfl⟩ | ⟨L, rfl⟩ | ⟨x, y, z, ht, rfl⟩ |
          ⟨u, w, hnc, rfl⟩ | ⟨w, rfl⟩ | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, List.mem_finRange x, rfl⟩)))))
        · exact Or.inl (Or.inl (Or.inr ⟨(hiffAll _).mpr (hpair_c a c hnc), a, c, hnc, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨L, List.mem_finRange L, rfl⟩)))
        · exact Or.inr ⟨(hiffAll _).mpr (htriad_c x y z ht), x, y, z, ht, rfl⟩
        · exact Or.inl (Or.inr ⟨pairS u w, ⟨(hiffAll _).mpr (hpair_c u w hnc), u, w, hnc, rfl⟩, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨w, List.mem_finRange w, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
  exact ⟨hv, hb, hH6, hnotGr, hnotMod, hcount⟩

end FinGQ

-- ============================================================================
-- Section 7: Classical Models & Cospectral `W(3)` vs `Q(4, 3)` (Theorem 8)
-- ============================================================================

-- Fast table-based constructor for finite `FinGQ` instances
def mkFinGQOfTables {v b s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hv : 0 < v)
    (linePts : Fin b → Fin (s + 1) → Fin v)
    (ptLines : Fin v → Fin (t + 1) → Fin b)
    (col : Fin v → Fin v → Bool)
    (hLineInj : ∀ L (i j : Fin (s + 1)), linePts L i = linePts L j → i = j)
    (hPtInj : ∀ p (i j : Fin (t + 1)), ptLines p i = ptLines p j → i = j)
    (hDual : ∀ p L, (∃ i : Fin (s + 1), linePts L i = p) ↔ (∃ j : Fin (t + 1), ptLines p j = L))
    (hUnique : ∀ p (j₁ j₂ : Fin (t + 1)), j₁ ≠ j₂ →
      ∀ i₁ : Fin (s + 1), linePts (ptLines p j₁) i₁ ≠ p →
      ∀ i₂ : Fin (s + 1), linePts (ptLines p j₂) i₂ ≠ linePts (ptLines p j₁) i₁)
    (hCol : ∀ p q, col p q = true ↔
      (p = q ∨ ∃ j : Fin (t + 1), ∃ i : Fin (s + 1), linePts (ptLines p j) i = q))
    (hGQ : ∀ p L, (∀ i : Fin (s + 1), linePts L i ≠ p) →
      ∃ i : Fin (s + 1), col p (linePts L i) = true ∧
        ∀ i' : Fin (s + 1), col p (linePts L i') = true → i' = i) :
    FinGQ v b s t where
  hs := hs
  ht := ht
  hv := hv
  inc := fun p L => decide (∃ i : Fin (s + 1), linePts L i = p)
  line_size := by
    intro L
    -- Bijection `Fin (s + 1)` ↔ `{p : Fin v | ∃ i, linePts L i = p}`
    have h1 : finSum (fun p : Fin v => finSum (fun i : Fin (s + 1) =>
        if linePts L i = p then 1 else 0)) =
        card (fun p => decide (∃ i : Fin (s + 1), linePts L i = p)) := by
      simp only [card]
      apply finSum_congr; intro p
      by_cases hex : ∃ i : Fin (s + 1), linePts L i = p
      · rcases hex with ⟨i0, hi0⟩
        have hcg : ∀ i : Fin (s + 1), (if linePts L i = p then 1 else 0) =
            (if i = i0 then 1 else 0) := by
          intro i
          by_cases h : i = i0
          · subst h; simp [hi0]
          · have hne : linePts L i ≠ p := fun hEq => h (hLineInj L i i0 (hEq.trans hi0.symm))
            simp [h, hne]
        rw [finSum_congr hcg, finSum_single]
        have hex' : ∃ i, linePts L i = p := ⟨i0, hi0⟩
        simp [hex']
      · have hno : ∀ i : Fin (s + 1), linePts L i ≠ p := fun i hi => hex ⟨i, hi⟩
        simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        simp
    have h2 : finSum (fun i : Fin (s + 1) => finSum (fun p : Fin v =>
        if linePts L i = p then 1 else 0)) = s + 1 := by
      have hterm : ∀ i : Fin (s + 1),
          finSum (fun p : Fin v => if linePts L i = p then 1 else 0) = 1 := by
        intro i
        have hcg : ∀ p : Fin v, (if linePts L i = p then 1 else 0) =
            (if p = linePts L i then 1 else 0) := fun p => by by_cases h : p = linePts L i <;> simp [h, eq_comm]
        rw [finSum_congr hcg, finSum_single]
      rw [finSum_congr hterm, finSum_const, Nat.mul_one]
    rw [← h1, finSum_swap, h2]
  point_degree := by
    intro p
    have h1 : finSum (fun L : Fin b => finSum (fun j : Fin (t + 1) =>
        if ptLines p j = L then 1 else 0)) =
        card (fun L => decide (∃ i : Fin (s + 1), linePts L i = p)) := by
      simp only [card]
      apply finSum_congr; intro L
      by_cases hex : ∃ j : Fin (t + 1), ptLines p j = L
      · rcases hex with ⟨j0, hj0⟩
        have hcg : ∀ j : Fin (t + 1), (if ptLines p j = L then 1 else 0) =
            (if j = j0 then 1 else 0) := by
          intro j
          by_cases h : j = j0
          · subst h; simp [hj0]
          · have hne : ptLines p j ≠ L := fun hEq => h (hPtInj p j j0 (hEq.trans hj0.symm))
            simp [h, hne]
        rw [finSum_congr hcg, finSum_single]
        have hex2 : ∃ i, linePts L i = p := (hDual p L).mpr ⟨j0, hj0⟩
        simp [hex2]
      · have hno : ∀ j : Fin (t + 1), ptLines p j ≠ L := fun j hj => hex ⟨j, hj⟩
        simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        have hno2 : ¬ ∃ i, linePts L i = p := fun h => hex ((hDual p L).mp h)
        simp [hno2]
    have h2 : finSum (fun j : Fin (t + 1) => finSum (fun L : Fin b =>
        if ptLines p j = L then 1 else 0)) = t + 1 := by
      have hterm : ∀ j : Fin (t + 1),
          finSum (fun L : Fin b => if ptLines p j = L then 1 else 0) = 1 := by
        intro j
        have hcg : ∀ L : Fin b, (if ptLines p j = L then 1 else 0) =
            (if L = ptLines p j then 1 else 0) := fun L => by by_cases h : L = ptLines p j <;> simp [h, eq_comm]
        rw [finSum_congr hcg, finSum_single]
      rw [finSum_congr hterm, finSum_const, Nat.mul_one]
    rw [← h1, finSum_swap, h2]
  unique_line := by
    intro p q L₁ L₂ hpq hp1 hq1 hp2 hq2
    simp only [decide_eq_true_eq] at hp1 hq1 hp2 hq2
    rcases (hDual p L₁).mp hp1 with ⟨j₁, rfl⟩
    rcases (hDual p L₂).mp hp2 with ⟨j₂, rfl⟩
    rcases hq1 with ⟨i₁, hi₁⟩
    rcases hq2 with ⟨i₂, hi₂⟩
    by_cases hj : j₁ = j₂
    · rw [hj]
    · exfalso
      have hne : linePts (ptLines p j₁) i₁ ≠ p := by rw [hi₁]; exact Ne.symm hpq
      exact hUnique p j₁ j₂ hj i₁ hne i₂ (hi₂.trans hi₁.symm)
  gq_axiom := by
    intro p L hpL
    simp only [decide_eq_false_iff_not, not_exists] at hpL
    rcases hGQ p L hpL with ⟨i0, hcol0, huniq0⟩
    have hne0 : p ≠ linePts L i0 := fun h => hpL i0 h.symm
    rcases (hCol p (linePts L i0)).mp hcol0 with hEq | ⟨j0, i1, hi1⟩
    · exact absurd hEq hne0
    · refine ⟨linePts L i0, by simp only [decide_eq_true_eq]; exact ⟨i0, rfl⟩,
        ⟨ptLines p j0, by simp only [decide_eq_true_eq]; exact (hDual p _).mpr ⟨j0, rfl⟩,
                       by simp only [decide_eq_true_eq]; exact ⟨i1, hi1⟩⟩, ?_⟩
      intro q' hq'L ⟨M, hpM, hq'M⟩
      simp only [decide_eq_true_eq] at hq'L hpM hq'M
      rcases hq'L with ⟨i', rfl⟩
      rcases (hDual p M).mp hpM with ⟨j', rfl⟩
      have hcol' : col p (linePts L i') = true := (hCol p _).mpr (Or.inr ⟨j', hq'M⟩)
      rw [huniq0 i' hcol']

theorem mkFinGQOfTables_perp {v b s t : Nat} (hs : 1 ≤ s) (ht : 1 ≤ t) (hv : 0 < v)
    (linePts : Fin b → Fin (s + 1) → Fin v)
    (ptLines : Fin v → Fin (t + 1) → Fin b)
    (col : Fin v → Fin v → Bool)
    (hLineInj hPtInj hDual hUnique hCol hGQ) (p q : Fin v) :
    (mkFinGQOfTables hs ht hv linePts ptLines col hLineInj hPtInj hDual hUnique hCol hGQ).perp p q = col p q := by
  cases hc : col p q
  · cases hp : (mkFinGQOfTables hs ht hv linePts ptLines col hLineInj hPtInj hDual hUnique hCol hGQ).perp p q
    · rfl
    · exfalso
      rw [FinGQ.perp_iff] at hp
      have hct : col p q = true := by
        rw [hCol]
        rcases hp with rfl | ⟨L, hpL, hqL⟩
        · exact Or.inl rfl
        · simp only [mkFinGQOfTables, decide_eq_true_eq] at hpL hqL
          rcases (hDual p L).mp hpL with ⟨j, rfl⟩
          exact Or.inr ⟨j, hqL⟩
      rw [hc] at hct; cases hct
  · rw [FinGQ.perp_iff]
    rcases (hCol p q).mp hc with rfl | ⟨j, i, hi⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ptLines p j, ?_, ?_⟩
      · simp only [mkFinGQOfTables, decide_eq_true_eq]; exact (hDual p _).mpr ⟨j, rfl⟩
      · simp only [mkFinGQOfTables, decide_eq_true_eq]; exact ⟨i, hi⟩

-- General Grid `GQ(s, 1)` for all `s ≥ 1` (yields `GQ(1, 2)`, `GQ(2, 1)`, `GQ(3, 1)`!)

def gridRow (s : Nat) (p : Fin ((s + 1) * (s + 1))) : Fin (s + 1) :=
  ⟨p.val / (s + 1), by
    have hp := p.isLt
    exact Nat.div_lt_of_lt_mul hp⟩

def gridCol (s : Nat) (p : Fin ((s + 1) * (s + 1))) : Fin (s + 1) :=
  ⟨p.val % (s + 1), Nat.mod_lt p.val (Nat.succ_pos s)⟩

def gridMkPt (s : Nat) (r c : Fin (s + 1)) : Fin ((s + 1) * (s + 1)) :=
  ⟨r.val * (s + 1) + c.val, by
    have hr := r.isLt; have hc := c.isLt
    have h1 : (r.val + 1) * (s + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) hr
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def gridLinePts (s : Nat) (L : Fin (2 * (s + 1))) (i : Fin (s + 1)) : Fin ((s + 1) * (s + 1)) :=
  if h : L.val < s + 1 then gridMkPt s ⟨L.val, h⟩ i
  else gridMkPt s i ⟨L.val - (s + 1), by have := L.isLt; omega⟩

def gridPtLines (s : Nat) (p : Fin ((s + 1) * (s + 1))) : Fin 2 → Fin (2 * (s + 1))
  | ⟨0, _⟩ => ⟨(gridRow s p).val, by have := (gridRow s p).isLt; omega⟩
  | ⟨1, _⟩ => ⟨s + 1 + (gridCol s p).val, by have := (gridCol s p).isLt; omega⟩

def gridCollinear (s : Nat) (p q : Fin ((s + 1) * (s + 1))) : Bool :=
  decide (gridRow s p = gridRow s q ∨ gridCol s p = gridCol s q)

theorem gridRow_mkPt (s : Nat) (r c : Fin (s + 1)) :
    gridRow s (gridMkPt s r c) = r := by
  apply Fin.ext; simp only [gridRow, gridMkPt]
  rw [Nat.mul_comm r.val (s + 1), Nat.mul_add_div (Nat.succ_pos s), Nat.div_eq_of_lt c.isLt, Nat.add_zero]

theorem gridCol_mkPt (s : Nat) (r c : Fin (s + 1)) :
    gridCol s (gridMkPt s r c) = c := by
  apply Fin.ext; simp only [gridCol, gridMkPt]
  rw [Nat.mul_comm r.val (s + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

theorem gridMkPt_eta (s : Nat) (p : Fin ((s + 1) * (s + 1))) :
    gridMkPt s (gridRow s p) (gridCol s p) = p := by
  apply Fin.ext; simp only [gridMkPt, gridRow, gridCol]
  rw [Nat.mul_comm (p.val / (s + 1)) (s + 1)]
  exact Nat.div_add_mod p.val (s + 1)

def gridGQ (s : Nat) (hs : 1 ≤ s) : FinGQ ((s + 1) * (s + 1)) (2 * (s + 1)) s 1 :=
  mkFinGQOfTables hs (Nat.le_refl 1) (Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos s))
    (gridLinePts s) (gridPtLines s) (gridCollinear s)
    (by
      intro L i j hEq
      simp only [gridLinePts] at hEq
      split at hEq
      · have := congrArg (gridCol s) hEq; rwa [gridCol_mkPt, gridCol_mkPt] at this
      · have := congrArg (gridRow s) hEq; rwa [gridRow_mkPt, gridRow_mkPt] at this)
    (by
      intro p i j hEq
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ =>
        exfalso; have hv := congrArg Fin.val hEq
        simp only [gridPtLines] at hv; have := (gridRow s p).isLt; omega
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exfalso; have hv := congrArg Fin.val hEq
        simp only [gridPtLines] at hv; have := (gridRow s p).isLt; omega)
    (by
      intro p L
      constructor
      · rintro ⟨i, hi⟩
        simp only [gridLinePts] at hi
        split at hi
        · next hL =>
          refine ⟨⟨0, by decide⟩, Fin.ext ?_⟩
          simp only [gridPtLines]
          have hr := congrArg (gridRow s) hi; rw [gridRow_mkPt] at hr
          exact congrArg Fin.val hr.symm
        · next hL =>
          refine ⟨⟨1, by decide⟩, Fin.ext ?_⟩
          simp only [gridPtLines]
          have hc := congrArg (gridCol s) hi; rw [gridCol_mkPt] at hc
          have hcv := congrArg Fin.val hc; dsimp only at hcv; omega
      · rintro ⟨j, rfl⟩
        match j with
        | ⟨0, _⟩ =>
          refine ⟨gridCol s p, ?_⟩
          have hlt : (gridRow s p).val < s + 1 := (gridRow s p).isLt
          simp only [gridLinePts, gridPtLines, hlt, ↓reduceDIte]
          exact gridMkPt_eta s p
        | ⟨1, _⟩ =>
          refine ⟨gridRow s p, ?_⟩
          have hnot : ¬ (s + 1 + (gridCol s p).val < s + 1) := by omega
          simp only [gridLinePts, gridPtLines, hnot, ↓reduceDIte]
          have hsub : s + 1 + (gridCol s p).val - (s + 1) = (gridCol s p).val := by omega
          have hfin : (⟨s + 1 + (gridCol s p).val - (s + 1), by have := (gridCol s p).isLt; omega⟩ : Fin (s + 1)) =
              gridCol s p := Fin.ext hsub
          rw [hfin]; exact gridMkPt_eta s p)
    (by
      intro p j₁ j₂ hne i₁ hi₁ i₂ hEq
      have hcases : (j₁ = ⟨0, by decide⟩ ∧ j₂ = ⟨1, by decide⟩) ∨
                    (j₁ = ⟨1, by decide⟩ ∧ j₂ = ⟨0, by decide⟩) := by
        match j₁, j₂ with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
        | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl ⟨rfl, rfl⟩
        | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr ⟨rfl, rfl⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hlt : (gridRow s p).val < s + 1 := (gridRow s p).isLt
        have hnot : ¬ (s + 1 + (gridCol s p).val < s + 1) := by omega
        simp only [gridLinePts, gridPtLines, hlt, hnot, ↓reduceDIte] at hi₁ hEq
        have hc := congrArg (gridCol s) hEq; rw [gridCol_mkPt, gridCol_mkPt] at hc
        have hsub : s + 1 + (gridCol s p).val - (s + 1) = (gridCol s p).val := by omega
        have hi1_eq : i₁ = gridCol s p := by
          rw [← hc]; exact Fin.ext hsub
        apply hi₁; rw [hi1_eq]; exact gridMkPt_eta s p
      · have hlt : (gridRow s p).val < s + 1 := (gridRow s p).isLt
        have hnot : ¬ (s + 1 + (gridCol s p).val < s + 1) := by omega
        simp only [gridLinePts, gridPtLines, hlt, hnot, ↓reduceDIte] at hi₁ hEq
        have hr := congrArg (gridRow s) hEq; rw [gridRow_mkPt, gridRow_mkPt] at hr
        have hi1_eq : i₁ = gridRow s p := hr.symm
        apply hi₁; rw [hi1_eq]
        have hfin : (⟨s + 1 + (gridCol s p).val - (s + 1), by have := (gridCol s p).isLt; omega⟩ : Fin (s + 1)) =
            gridCol s p := Fin.ext (by dsimp; omega)
        rw [hfin]; exact gridMkPt_eta s p)
    (by
      intro p q
      simp only [gridCollinear, decide_eq_true_eq]
      constructor
      · intro hrc
        right
        rcases hrc with hr | hc
        · refine ⟨⟨0, by decide⟩, gridCol s q, ?_⟩
          have hlt : (gridRow s p).val < s + 1 := (gridRow s p).isLt
          simp only [gridLinePts, gridPtLines, hlt, ↓reduceDIte]
          have hfin : (⟨(gridRow s p).val, hlt⟩ : Fin (s + 1)) = gridRow s q := Fin.ext (congrArg Fin.val hr)
          rw [hfin]; exact gridMkPt_eta s q
        · refine ⟨⟨1, by decide⟩, gridRow s q, ?_⟩
          have hnot : ¬ (s + 1 + (gridCol s p).val < s + 1) := by omega
          simp only [gridLinePts, gridPtLines, hnot, ↓reduceDIte]
          have hfin : (⟨s + 1 + (gridCol s p).val - (s + 1), by have := (gridCol s p).isLt; omega⟩ : Fin (s + 1)) =
              gridCol s q := Fin.ext (by dsimp; have := congrArg Fin.val hc; omega)
          rw [hfin]; exact gridMkPt_eta s q
      · rintro (rfl | ⟨j, i, hi⟩)
        · exact Or.inl rfl
        · match j with
          | ⟨0, _⟩ =>
            have hlt : (gridRow s p).val < s + 1 := (gridRow s p).isLt
            simp only [gridLinePts, gridPtLines, hlt, ↓reduceDIte] at hi
            left; have hr := congrArg (gridRow s) hi; rw [gridRow_mkPt] at hr; exact hr
          | ⟨1, _⟩ =>
            have hnot : ¬ (s + 1 + (gridCol s p).val < s + 1) := by omega
            simp only [gridLinePts, gridPtLines, hnot, ↓reduceDIte] at hi
            right; have hc := congrArg (gridCol s) hi; rw [gridCol_mkPt] at hc
            rw [← hc]; exact Fin.ext (by dsimp; omega))
    (by
      intro p L hpL
      by_cases hL : L.val < s + 1
      · refine ⟨gridCol s p, ?_, ?_⟩
        · simp only [gridCollinear, gridLinePts, hL, ↓reduceDIte, gridCol_mkPt, or_true, decide_true]
        · intro i' hc'
          simp only [gridCollinear, gridLinePts, hL, ↓reduceDIte, gridRow_mkPt, gridCol_mkPt,
            decide_eq_true_eq] at hc'
          rcases hc' with hr | hc
          · exfalso; apply hpL (gridCol s p)
            simp only [gridLinePts, hL, ↓reduceDIte]
            have hfin : (⟨L.val, hL⟩ : Fin (s + 1)) = gridRow s p := hr.symm
            rw [hfin]; exact gridMkPt_eta s p
          · exact hc.symm
      · refine ⟨gridRow s p, ?_, ?_⟩
        · simp only [gridCollinear, gridLinePts, hL, ↓reduceDIte, gridRow_mkPt, true_or, decide_true]
        · intro i' hc'
          simp only [gridCollinear, gridLinePts, hL, ↓reduceDIte, gridRow_mkPt, gridCol_mkPt,
            decide_eq_true_eq] at hc'
          rcases hc' with hr | hc
          · exact hr.symm
          · exfalso; apply hpL (gridRow s p)
            simp only [gridLinePts, hL, ↓reduceDIte]
            have hfin : (⟨L.val - (s + 1), by have := L.isLt; omega⟩ : Fin (s + 1)) = gridCol s p := hc.symm
            rw [hfin]; exact gridMkPt_eta s p)

theorem gridGQ_allRegular (s : Nat) (hs : 1 ≤ s) : (gridGQ s hs).AllRegular := by
  intro x y hnc
  have hb := (gridGQ s hs).span_bounds hnc
  omega

theorem dualGridGQ_allRegular (t : Nat) (ht : 1 ≤ t) : (gridGQ t ht).dual.AllRegular := by
  intro L₁ L₂ hnc
  -- In `GQ(1, t)`, `L₁ ≁ L₂` means both are rows (or both are columns); their span has all `t + 1` rows (or columns)!
  have hb := ((gridGQ t ht).dual).span_bounds hnc
  -- Any two distinct lines of the same type (both `< t + 1` or both `≥ t + 1`) have the exact same trace (all `t + 1` lines of the opposite type)!
  have hsame : (L₁.val < t + 1 ∧ L₂.val < t + 1) ∨ (¬ L₁.val < t + 1 ∧ ¬ L₂.val < t + 1) := by
    by_cases h1 : L₁.val < t + 1 <;> by_cases h2 : L₂.val < t + 1
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      -- Row `L₁` and column `L₂` intersect at `(L₁, L₂ - (t+1))`, so they ARE collinear!
      let p : Fin ((t + 1) * (t + 1)) := gridMkPt t ⟨L₁.val, h1⟩ ⟨L₂.val - (t + 1), by have := L₂.isLt; omega⟩
      have hp1 : (gridGQ t ht).inc p L₁ = true := by
        simp only [gridGQ, mkFinGQOfTables, decide_eq_true_eq]
        refine ⟨⟨L₂.val - (t + 1), by have := L₂.isLt; omega⟩, ?_⟩
        simp [gridLinePts, h1, p]
      have hp2 : (gridGQ t ht).inc p L₂ = true := by
        simp only [gridGQ, mkFinGQOfTables, decide_eq_true_eq]
        refine ⟨⟨L₁.val, h1⟩, ?_⟩
        simp [gridLinePts, h2, p]
      have hcol : (gridGQ t ht).dual.perp L₁ L₂ = true := by
        rw [FinGQ.perp_iff]; exact Or.inr ⟨p, hp1, hp2⟩
      rw [hnc] at hcol; cases hcol
    · exfalso
      let p : Fin ((t + 1) * (t + 1)) := gridMkPt t ⟨L₂.val, h2⟩ ⟨L₁.val - (t + 1), by have := L₁.isLt; omega⟩
      have hp1 : (gridGQ t ht).inc p L₁ = true := by
        simp only [gridGQ, mkFinGQOfTables, decide_eq_true_eq]
        refine ⟨⟨L₂.val, h2⟩, ?_⟩
        simp [gridLinePts, h1, p]
      have hp2 : (gridGQ t ht).inc p L₂ = true := by
        simp only [gridGQ, mkFinGQOfTables, decide_eq_true_eq]
        refine ⟨⟨L₁.val - (t + 1), by have := L₁.isLt; omega⟩, ?_⟩
        simp [gridLinePts, h2, p]
      have hcol : (gridGQ t ht).dual.perp L₁ L₂ = true := by
        rw [FinGQ.perp_iff]; exact Or.inr ⟨p, hp1, hp2⟩
      rw [hnc] at hcol; cases hcol
    · exact Or.inr ⟨h1, h2⟩
  -- Build the `t + 1` lines of the same type as `L₁, L₂`, all contained in `cl {L₁, L₂}`
  have hge : t + 1 ≤ card ((gridGQ t ht).dual.toSymCtx.cl (pairS L₁ L₂)) := by
    let Ssame : SetF (2 * (t + 1)) := fun L =>
      decide (if L₁.val < t + 1 then L.val < t + 1 else ¬ L.val < t + 1)
    have hScard : card Ssame = t + 1 := by
      have h1 : card (fun L : Fin (2 * (t + 1)) => decide (L.val < t + 1)) = t + 1 := by
        have hcg : ∀ L : Fin (2 * (t + 1)),
            cond (decide (L.val < t + 1)) 1 0 =
            finSum (fun i : Fin (t + 1) => if L.val = i.val then 1 else 0) := by
          intro L
          by_cases hL : L.val < t + 1
          · simp only [hL, decide_true, Bool.cond_true]
            have hcg2 : ∀ i : Fin (t + 1), (if L.val = i.val then 1 else 0) =
                (if i = ⟨L.val, hL⟩ then 1 else 0) := fun i => by
              by_cases h : i = ⟨L.val, hL⟩
              · subst h; simp
              · have hne : L.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
                simp [h, hne]
            rw [finSum_congr hcg2, finSum_single]
          · simp only [hL, decide_false, Bool.cond_false]
            have hno : ∀ i : Fin (t + 1), L.val ≠ i.val := fun i hv => hL (hv ▸ i.isLt)
            simp only [hno, ↓reduceIte, finSum_const, Nat.mul_zero]
        simp only [card]
        rw [finSum_congr hcg, finSum_swap]
        have hterm : ∀ i : Fin (t + 1),
            finSum (fun L : Fin (2 * (t + 1)) => if L.val = i.val then 1 else 0) = 1 := by
          intro i
          have hcg2 : ∀ L : Fin (2 * (t + 1)), (if L.val = i.val then 1 else 0) =
              (if L = ⟨i.val, by have := i.isLt; omega⟩ then 1 else 0) := fun L => by
            by_cases h : L = ⟨i.val, by have := i.isLt; omega⟩
            · subst h; simp
            · have hne : L.val ≠ i.val := fun hv => h (Fin.ext hv)
              simp [h, hne]
          rw [finSum_congr hcg2, finSum_single]
        rw [finSum_congr hterm, finSum_const, Nat.mul_one]
      by_cases h1lt : L₁.val < t + 1
      · have heq : Ssame = (fun L : Fin (2 * (t + 1)) => decide (L.val < t + 1)) := by
          funext L; simp [Ssame, h1lt]
        rw [heq, h1]
      · have hc := card_compl_add (fun L : Fin (2 * (t + 1)) => decide (L.val < t + 1))
        have heq : Ssame = complS (fun L : Fin (2 * (t + 1)) => decide (L.val < t + 1)) := by
          funext L; simp only [Ssame, complS, h1lt, ↓reduceIte]; by_cases h : L.val < t + 1 <;> simp [h]
        rw [heq]; omega
    have hsubS : subS Ssame ((gridGQ t ht).dual.toSymCtx.cl (pairS L₁ L₂)) := by
      intro L hL
      rw [SymCtx.cl, SymCtx.perpOf_iff]
      intro M hMT
      have hM1 : (gridGQ t ht).dual.perp L₁ M = true :=
        (SymCtx.perpOf_iff _ _ _).mp hMT L₁ (by simp [pairS])
      have hM2 : (gridGQ t ht).dual.perp L₂ M = true :=
        (SymCtx.perpOf_iff _ _ _).mp hMT L₂ (by simp [pairS])
      have hMne1 : M ≠ L₁ := fun h => by subst h; rw [(gridGQ t ht).dual.perp_symm, hnc] at hM2; cases hM2
      have hMopp : (L₁.val < t + 1 ∧ ¬ M.val < t + 1) ∨ (¬ L₁.val < t + 1 ∧ M.val < t + 1) := by
        rw [FinGQ.perp_iff] at hM1
        rcases hM1 with hEq | ⟨p, hp1, hpM⟩
        · exact absurd hEq.symm hMne1
        · simp only [FinGQ.dual, gridGQ, mkFinGQOfTables, decide_eq_true_eq] at hp1 hpM
          rcases hp1 with ⟨i1, hi1⟩
          rcases hpM with ⟨iM, hiM⟩
          by_cases h1 : L₁.val < t + 1 <;> by_cases hM : M.val < t + 1
          · exfalso; simp only [gridLinePts, h1, hM, ↓reduceDIte] at hi1 hiM
            have hr1 := congrArg (gridRow t) hi1; rw [gridRow_mkPt] at hr1
            have hrM := congrArg (gridRow t) hiM; rw [gridRow_mkPt] at hrM
            have h1v := congrArg Fin.val (hrM.trans hr1.symm); dsimp only at h1v
            exact hMne1 (Fin.ext h1v)
          · exact Or.inl ⟨h1, hM⟩
          · exact Or.inr ⟨h1, hM⟩
          · exfalso; simp only [gridLinePts, h1, hM, ↓reduceDIte] at hi1 hiM
            have hc1 := congrArg (gridCol t) hi1; rw [gridCol_mkPt] at hc1
            have hcM := congrArg (gridCol t) hiM; rw [gridCol_mkPt] at hcM
            have h1v := congrArg Fin.val (hcM.trans hc1.symm); dsimp only at h1v
            exact hMne1 (Fin.ext (by omega))
      simp only [Ssame, decide_eq_true_eq] at hL
      simp only [FinGQ.toSymCtx, FinGQ.perp_iff]
      right
      rcases hMopp with ⟨h1, hM⟩ | ⟨h1, hM⟩
      · simp only [h1, ↓reduceIte] at hL
        let p := gridMkPt t ⟨L.val, hL⟩ ⟨M.val - (t + 1), by have := M.isLt; omega⟩
        refine ⟨p, ?_, ?_⟩
        · simp only [FinGQ.dual, gridGQ, mkFinGQOfTables, decide_eq_true_eq]
          refine ⟨⟨L.val, hL⟩, ?_⟩; simp [gridLinePts, hM, p]
        · simp only [FinGQ.dual, gridGQ, mkFinGQOfTables, decide_eq_true_eq]
          refine ⟨⟨M.val - (t + 1), by have := M.isLt; omega⟩, ?_⟩; simp [gridLinePts, hL, p]
      · simp only [h1, ↓reduceIte] at hL
        let p := gridMkPt t ⟨M.val, hM⟩ ⟨L.val - (t + 1), by have := L.isLt; omega⟩
        refine ⟨p, ?_, ?_⟩
        · simp only [FinGQ.dual, gridGQ, mkFinGQOfTables, decide_eq_true_eq]
          refine ⟨⟨L.val - (t + 1), by have := L.isLt; omega⟩, ?_⟩; simp [gridLinePts, hM, p]
        · simp only [FinGQ.dual, gridGQ, mkFinGQOfTables, decide_eq_true_eq]
          refine ⟨⟨M.val, hM⟩, ?_⟩; simp [gridLinePts, hL, p]
    have hle := card_le_of_sub hsubS
    rw [hScard] at hle
    exact hle
  omega

-- Classical Symplectic `W(2)` (`15` pts, `15` lines, `GQ(2, 2)`)

def w2Pt : Fin 15 → Fin 2 × Fin 2 × Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0, 0, 1)
  | ⟨1, _⟩ => (0, 0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1, 1)
  | ⟨3, _⟩ => (0, 1, 0, 0)
  | ⟨4, _⟩ => (0, 1, 0, 1)
  | ⟨5, _⟩ => (0, 1, 1, 0)
  | ⟨6, _⟩ => (0, 1, 1, 1)
  | ⟨7, _⟩ => (1, 0, 0, 0)
  | ⟨8, _⟩ => (1, 0, 0, 1)
  | ⟨9, _⟩ => (1, 0, 1, 0)
  | ⟨10, _⟩ => (1, 0, 1, 1)
  | ⟨11, _⟩ => (1, 1, 0, 0)
  | ⟨12, _⟩ => (1, 1, 0, 1)
  | ⟨13, _⟩ => (1, 1, 1, 0)
  | ⟨14, _⟩ => (1, 1, 1, 1)

def w2Bilin (u v : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Fin 2 :=
  u.1 * v.2.1 + u.2.1 * v.1 + u.2.2.1 * v.2.2.2 + u.2.2.2 * v.2.2.1

def w2Col (p q : Fin 15) : Bool := decide (w2Bilin (w2Pt p) (w2Pt q) = 0)

def w2LinePtsTup : Fin 15 → Fin 15 × Fin 15 × Fin 15
  | ⟨0, _⟩ => (0, 3, 4)
  | ⟨1, _⟩ => (0, 7, 8)
  | ⟨2, _⟩ => (0, 11, 12)
  | ⟨3, _⟩ => (1, 3, 5)
  | ⟨4, _⟩ => (1, 7, 9)
  | ⟨5, _⟩ => (1, 11, 13)
  | ⟨6, _⟩ => (2, 3, 6)
  | ⟨7, _⟩ => (2, 7, 10)
  | ⟨8, _⟩ => (2, 11, 14)
  | ⟨9, _⟩ => (4, 9, 14)
  | ⟨10, _⟩ => (4, 10, 13)
  | ⟨11, _⟩ => (5, 8, 14)
  | ⟨12, _⟩ => (5, 10, 12)
  | ⟨13, _⟩ => (6, 8, 13)
  | ⟨14, _⟩ => (6, 9, 12)

def w2LinePts (a : Fin 15) : Fin 3 → Fin 15
  | ⟨0, _⟩ => (w2LinePtsTup a).1
  | ⟨1, _⟩ => (w2LinePtsTup a).2.1
  | ⟨2, _⟩ => (w2LinePtsTup a).2.2

def w2PtLinesTup : Fin 15 → Fin 15 × Fin 15 × Fin 15
  | ⟨0, _⟩ => (0, 1, 2)
  | ⟨1, _⟩ => (3, 4, 5)
  | ⟨2, _⟩ => (6, 7, 8)
  | ⟨3, _⟩ => (0, 3, 6)
  | ⟨4, _⟩ => (0, 9, 10)
  | ⟨5, _⟩ => (3, 11, 12)
  | ⟨6, _⟩ => (6, 13, 14)
  | ⟨7, _⟩ => (1, 4, 7)
  | ⟨8, _⟩ => (1, 11, 13)
  | ⟨9, _⟩ => (4, 9, 14)
  | ⟨10, _⟩ => (7, 10, 12)
  | ⟨11, _⟩ => (2, 5, 8)
  | ⟨12, _⟩ => (2, 12, 14)
  | ⟨13, _⟩ => (5, 10, 13)
  | ⟨14, _⟩ => (8, 9, 11)

def w2PtLines (a : Fin 15) : Fin 3 → Fin 15
  | ⟨0, _⟩ => (w2PtLinesTup a).1
  | ⟨1, _⟩ => (w2PtLinesTup a).2.1
  | ⟨2, _⟩ => (w2PtLinesTup a).2.2

def gqW2 : FinGQ 15 15 2 2 :=
  mkFinGQOfTables (by omega) (by omega) (by omega)
    w2LinePts w2PtLines w2Col
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gqW2_perp_eq (p q : Fin 15) : gqW2.perp p q = w2Col p q :=
  mkFinGQOfTables_perp _ _ _ _ _ _ _ _ _ _ _ _ p q

-- Algebraic hyperbolic-line regularity of `W(2)` (`x ⊕ y ∈ cl {x, y}`!)
def w2Xor (u v : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

theorem w2Bilin_add_right (u v w : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    w2Bilin u (w2Xor v w) = w2Bilin u v + w2Bilin u w := by
  rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩; rcases w with ⟨w0, w1, w2, w3⟩
  revert u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3
  decide

theorem w2_exists_xor (x y : Fin 15) (hne : x ≠ y) :
    ∃ z : Fin 15, z ≠ x ∧ z ≠ y ∧ w2Pt z = w2Xor (w2Pt x) (w2Pt y) := by
  revert x y; decide

theorem gqW2_allRegular : gqW2.AllRegular := by
  intro x y hnc
  have hb := gqW2.span_bounds hnc
  have hxy : x ≠ y := fun h => by subst h; rw [gqW2.perp_refl] at hnc; cases hnc
  rcases w2_exists_xor x y hxy with ⟨z, hzx, hzy, hzvec⟩
  have hzS : gqW2.toSymCtx.cl (pairS x y) z = true := by
    rw [SymCtx.cl, SymCtx.perpOf_iff]
    intro u hu
    have hux : gqW2.perp u x = true := by
      rw [gqW2.perp_symm]; exact (SymCtx.perpOf_iff _ _ _).mp hu x (by simp [pairS])
    have huy : gqW2.perp u y = true := by
      rw [gqW2.perp_symm]; exact (SymCtx.perpOf_iff _ _ _).mp hu y (by simp [pairS])
    simp only [FinGQ.toSymCtx, gqW2_perp_eq, w2Col, decide_eq_true_eq] at hux huy ⊢
    rw [hzvec, w2Bilin_add_right, hux, huy]; rfl
  have hsub : subS (tripleS x y z) (gqW2.toSymCtx.cl (pairS x y)) := fun a ha => by
    simp only [tripleS, decide_eq_true_eq] at ha
    rcases ha with ha | ha | ha
    · rw [ha]; exact gqW2.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])
    · rw [ha]; exact gqW2.toSymCtx.sub_cl (pairS x y) y (by simp [pairS])
    · rw [ha]; exact hzS
  have hge := card_le_of_sub hsub
  rw [card_triple hxy (Ne.symm hzx) (Ne.symm hzy)] at hge
  omega

-- Classical Symplectic `W(3)` (`40` pts, `40` lines in `PG(3, 3)`) & Plücker Dual `Q(4, 3)`

def w3Pt : Fin 40 → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0, 0, 1)
  | ⟨1, _⟩ => (0, 0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1, 1)
  | ⟨3, _⟩ => (0, 0, 1, 2)
  | ⟨4, _⟩ => (0, 1, 0, 0)
  | ⟨5, _⟩ => (0, 1, 0, 1)
  | ⟨6, _⟩ => (0, 1, 0, 2)
  | ⟨7, _⟩ => (0, 1, 1, 0)
  | ⟨8, _⟩ => (0, 1, 1, 1)
  | ⟨9, _⟩ => (0, 1, 1, 2)
  | ⟨10, _⟩ => (0, 1, 2, 0)
  | ⟨11, _⟩ => (0, 1, 2, 1)
  | ⟨12, _⟩ => (0, 1, 2, 2)
  | ⟨13, _⟩ => (1, 0, 0, 0)
  | ⟨14, _⟩ => (1, 0, 0, 1)
  | ⟨15, _⟩ => (1, 0, 0, 2)
  | ⟨16, _⟩ => (1, 0, 1, 0)
  | ⟨17, _⟩ => (1, 0, 1, 1)
  | ⟨18, _⟩ => (1, 0, 1, 2)
  | ⟨19, _⟩ => (1, 0, 2, 0)
  | ⟨20, _⟩ => (1, 0, 2, 1)
  | ⟨21, _⟩ => (1, 0, 2, 2)
  | ⟨22, _⟩ => (1, 1, 0, 0)
  | ⟨23, _⟩ => (1, 1, 0, 1)
  | ⟨24, _⟩ => (1, 1, 0, 2)
  | ⟨25, _⟩ => (1, 1, 1, 0)
  | ⟨26, _⟩ => (1, 1, 1, 1)
  | ⟨27, _⟩ => (1, 1, 1, 2)
  | ⟨28, _⟩ => (1, 1, 2, 0)
  | ⟨29, _⟩ => (1, 1, 2, 1)
  | ⟨30, _⟩ => (1, 1, 2, 2)
  | ⟨31, _⟩ => (1, 2, 0, 0)
  | ⟨32, _⟩ => (1, 2, 0, 1)
  | ⟨33, _⟩ => (1, 2, 0, 2)
  | ⟨34, _⟩ => (1, 2, 1, 0)
  | ⟨35, _⟩ => (1, 2, 1, 1)
  | ⟨36, _⟩ => (1, 2, 1, 2)
  | ⟨37, _⟩ => (1, 2, 2, 0)
  | ⟨38, _⟩ => (1, 2, 2, 1)
  | ⟨39, _⟩ => (1, 2, 2, 2)
  | ⟨_, _⟩ => (0, 0, 0, 1)

def w3Bilin (u v : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 :=
  u.1 * v.2.1 - u.2.1 * v.1 + u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1

def w3Col (p q : Fin 40) : Bool := decide (w3Bilin (w3Pt p) (w3Pt q) = 0)

def w3LinePtsTup : Fin 40 → Fin 40 × Fin 40 × Fin 40 × Fin 40
  | ⟨0, _⟩ => (0, 4, 5, 6)
  | ⟨1, _⟩ => (0, 13, 14, 15)
  | ⟨2, _⟩ => (0, 22, 23, 24)
  | ⟨3, _⟩ => (0, 31, 32, 33)
  | ⟨4, _⟩ => (1, 4, 7, 10)
  | ⟨5, _⟩ => (1, 13, 16, 19)
  | ⟨6, _⟩ => (1, 22, 25, 28)
  | ⟨7, _⟩ => (1, 31, 34, 37)
  | ⟨8, _⟩ => (2, 4, 8, 12)
  | ⟨9, _⟩ => (2, 13, 17, 21)
  | ⟨10, _⟩ => (2, 22, 26, 30)
  | ⟨11, _⟩ => (2, 31, 35, 39)
  | ⟨12, _⟩ => (3, 4, 9, 11)
  | ⟨13, _⟩ => (3, 13, 18, 20)
  | ⟨14, _⟩ => (3, 22, 27, 29)
  | ⟨15, _⟩ => (3, 31, 36, 38)
  | ⟨16, _⟩ => (5, 19, 29, 39)
  | ⟨17, _⟩ => (5, 20, 30, 37)
  | ⟨18, _⟩ => (5, 21, 28, 38)
  | ⟨19, _⟩ => (6, 16, 27, 35)
  | ⟨20, _⟩ => (6, 17, 25, 36)
  | ⟨21, _⟩ => (6, 18, 26, 34)
  | ⟨22, _⟩ => (7, 14, 26, 38)
  | ⟨23, _⟩ => (7, 17, 29, 32)
  | ⟨24, _⟩ => (7, 20, 23, 35)
  | ⟨25, _⟩ => (8, 14, 27, 37)
  | ⟨26, _⟩ => (8, 18, 28, 32)
  | ⟨27, _⟩ => (8, 19, 23, 36)
  | ⟨28, _⟩ => (9, 14, 25, 39)
  | ⟨29, _⟩ => (9, 16, 30, 32)
  | ⟨30, _⟩ => (9, 21, 23, 34)
  | ⟨31, _⟩ => (10, 15, 30, 36)
  | ⟨32, _⟩ => (10, 18, 24, 39)
  | ⟨33, _⟩ => (10, 21, 27, 33)
  | ⟨34, _⟩ => (11, 15, 28, 35)
  | ⟨35, _⟩ => (11, 17, 24, 37)
  | ⟨36, _⟩ => (11, 19, 26, 33)
  | ⟨37, _⟩ => (12, 15, 29, 34)
  | ⟨38, _⟩ => (12, 16, 24, 38)
  | ⟨39, _⟩ => (12, 20, 25, 33)
  | ⟨_, _⟩ => (0, 4, 5, 6)

def w3LinePts (a : Fin 40) : Fin 4 → Fin 40
  | ⟨0, _⟩ => (w3LinePtsTup a).1
  | ⟨1, _⟩ => (w3LinePtsTup a).2.1
  | ⟨2, _⟩ => (w3LinePtsTup a).2.2.1
  | ⟨3, _⟩ => (w3LinePtsTup a).2.2.2

def w3PtLinesTup : Fin 40 → Fin 40 × Fin 40 × Fin 40 × Fin 40
  | ⟨0, _⟩ => (0, 1, 2, 3)
  | ⟨1, _⟩ => (4, 5, 6, 7)
  | ⟨2, _⟩ => (8, 9, 10, 11)
  | ⟨3, _⟩ => (12, 13, 14, 15)
  | ⟨4, _⟩ => (0, 4, 8, 12)
  | ⟨5, _⟩ => (0, 16, 17, 18)
  | ⟨6, _⟩ => (0, 19, 20, 21)
  | ⟨7, _⟩ => (4, 22, 23, 24)
  | ⟨8, _⟩ => (8, 25, 26, 27)
  | ⟨9, _⟩ => (12, 28, 29, 30)
  | ⟨10, _⟩ => (4, 31, 32, 33)
  | ⟨11, _⟩ => (12, 34, 35, 36)
  | ⟨12, _⟩ => (8, 37, 38, 39)
  | ⟨13, _⟩ => (1, 5, 9, 13)
  | ⟨14, _⟩ => (1, 22, 25, 28)
  | ⟨15, _⟩ => (1, 31, 34, 37)
  | ⟨16, _⟩ => (5, 19, 29, 38)
  | ⟨17, _⟩ => (9, 20, 23, 35)
  | ⟨18, _⟩ => (13, 21, 26, 32)
  | ⟨19, _⟩ => (5, 16, 27, 36)
  | ⟨20, _⟩ => (13, 17, 24, 39)
  | ⟨21, _⟩ => (9, 18, 30, 33)
  | ⟨22, _⟩ => (2, 6, 10, 14)
  | ⟨23, _⟩ => (2, 24, 27, 30)
  | ⟨24, _⟩ => (2, 32, 35, 38)
  | ⟨25, _⟩ => (6, 20, 28, 39)
  | ⟨26, _⟩ => (10, 21, 22, 36)
  | ⟨27, _⟩ => (14, 19, 25, 33)
  | ⟨28, _⟩ => (6, 18, 26, 34)
  | ⟨29, _⟩ => (14, 16, 23, 37)
  | ⟨30, _⟩ => (10, 17, 29, 31)
  | ⟨31, _⟩ => (3, 7, 11, 15)
  | ⟨32, _⟩ => (3, 23, 26, 29)
  | ⟨33, _⟩ => (3, 33, 36, 39)
  | ⟨34, _⟩ => (7, 21, 30, 37)
  | ⟨35, _⟩ => (11, 19, 24, 34)
  | ⟨36, _⟩ => (15, 20, 27, 31)
  | ⟨37, _⟩ => (7, 17, 25, 35)
  | ⟨38, _⟩ => (15, 18, 22, 38)
  | ⟨39, _⟩ => (11, 16, 28, 32)
  | ⟨_, _⟩ => (0, 1, 2, 3)

def w3PtLines (a : Fin 40) : Fin 4 → Fin 40
  | ⟨0, _⟩ => (w3PtLinesTup a).1
  | ⟨1, _⟩ => (w3PtLinesTup a).2.1
  | ⟨2, _⟩ => (w3PtLinesTup a).2.2.1
  | ⟨3, _⟩ => (w3PtLinesTup a).2.2.2

def gqW3 : FinGQ 40 40 3 3 :=
  mkFinGQOfTables (by omega) (by omega) (by omega)
    w3LinePts w3PtLines w3Col
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gqW3_perp_eq (p q : Fin 40) : gqW3.perp p q = w3Col p q :=
  mkFinGQOfTables_perp _ _ _ _ _ _ _ _ _ _ _ _ p q

-- Purely algebraic hyperbolic-line proof that `W(3)` is `AllRegular`:
-- For any `x ≠ y`, the 4 projective points `[x], [y], [x + y], [x + 2y]` all lie in `cl {x, y}`!
def w3LinComb (a b : Fin 3) (u v : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  (a * u.1 + b * v.1, a * u.2.1 + b * v.2.1,
   a * u.2.2.1 + b * v.2.2.1, a * u.2.2.2 + b * v.2.2.2)

theorem w3Bilin_linComb_right (a b : Fin 3) (w u v : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
    w3Bilin w (w3LinComb a b u v) = a * w3Bilin w u + b * w3Bilin w v := by
  have h1 : ∀ (x0 x1 y0 y1 z0 z1 p q : Fin 3),
      x0 * (p * y1 + q * z1) - x1 * (p * y0 + q * z0) =
      p * (x0 * y1 - x1 * y0) + q * (x0 * z1 - x1 * z0) := by decide
  have h2 : ∀ (a1 a2 b1 b2 p q : Fin 3),
      (p * a1 + q * b1) + (p * a2 + q * b2) = p * (a1 + a2) + q * (b1 + b2) := by decide
  rcases w with ⟨w0, w1, w2, w3⟩; rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩
  simp only [w3Bilin, w3LinComb]
  have e1 := h1 w0 w1 u0 u1 v0 v1 a b
  have e2 := h1 w2 w3 u2 u3 v2 v3 a b
  have hre : ∀ (p1 p2 q1 q2 : Fin 3), p1 - p2 + q1 - q2 = (p1 - p2) + (q1 - q2) := by decide
  rw [hre, hre, hre, e1, e2, h2]

def w3Encode (u : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Nat :=
  u.1.val * 27 + u.2.1.val * 9 + u.2.2.1.val * 3 + u.2.2.2.val

def w3Lookup (k : Nat) : Fin 40 × Fin 3 :=
  match k with
  | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 1) | 4 => (2, 1) | 5 => (3, 1)
  | 6 => (1, 2) | 7 => (3, 2) | 8 => (2, 2) | 9 => (4, 1) | 10 => (5, 1)
  | 11 => (6, 1) | 12 => (7, 1) | 13 => (8, 1) | 14 => (9, 1) | 15 => (10, 1)
  | 16 => (11, 1) | 17 => (12, 1) | 18 => (4, 2) | 19 => (6, 2) | 20 => (5, 2)
  | 21 => (10, 2) | 22 => (12, 2) | 23 => (11, 2) | 24 => (7, 2) | 25 => (9, 2)
  | 26 => (8, 2) | 27 => (13, 1) | 28 => (14, 1) | 29 => (15, 1) | 30 => (16, 1)
  | 31 => (17, 1) | 32 => (18, 1) | 33 => (19, 1) | 34 => (20, 1) | 35 => (21, 1)
  | 36 => (22, 1) | 37 => (23, 1) | 38 => (24, 1) | 39 => (25, 1) | 40 => (26, 1)
  | 41 => (27, 1) | 42 => (28, 1) | 43 => (29, 1) | 44 => (30, 1) | 45 => (31, 1)
  | 46 => (32, 1) | 47 => (33, 1) | 48 => (34, 1) | 49 => (35, 1) | 50 => (36, 1)
  | 51 => (37, 1) | 52 => (38, 1) | 53 => (39, 1) | 54 => (13, 2) | 55 => (15, 2)
  | 56 => (14, 2) | 57 => (19, 2) | 58 => (21, 2) | 59 => (20, 2) | 60 => (16, 2)
  | 61 => (18, 2) | 62 => (17, 2) | 63 => (31, 2) | 64 => (33, 2) | 65 => (32, 2)
  | 66 => (37, 2) | 67 => (39, 2) | 68 => (38, 2) | 69 => (34, 2) | 70 => (36, 2)
  | 71 => (35, 2) | 72 => (22, 2) | 73 => (24, 2) | 74 => (23, 2) | 75 => (28, 2)
  | 76 => (30, 2) | 77 => (29, 2) | 78 => (25, 2) | 79 => (27, 2) | 80 => (26, 2)
  | _ => (0, 0)

theorem w3_hyperbolic_line_exists (x y : Fin 40) (hne : x ≠ y) :
    let p1 := w3Lookup (w3Encode (w3LinComb 1 1 (w3Pt x) (w3Pt y)))
    let p2 := w3Lookup (w3Encode (w3LinComb 1 2 (w3Pt x) (w3Pt y)))
    p1.1 ≠ x ∧ p1.1 ≠ y ∧ p2.1 ≠ x ∧ p2.1 ≠ y ∧ p1.1 ≠ p2.1 ∧
    w3Pt p1.1 = w3LinComb p1.2 p1.2 (w3Pt x) (w3Pt y) ∧
    w3Pt p2.1 = w3LinComb p2.2 (2 * p2.2) (w3Pt x) (w3Pt y) := by
  revert x y; decide

theorem gqW3_allRegular : gqW3.AllRegular := by
  intro x y hnc
  have hb := gqW3.span_bounds hnc
  have hxy : x ≠ y := fun h => by subst h; rw [gqW3.perp_refl] at hnc; cases hnc
  have hhyp := w3_hyperbolic_line_exists x y hxy
  dsimp only at hhyp
  let z₁ := (w3Lookup (w3Encode (w3LinComb 1 1 (w3Pt x) (w3Pt y)))).1
  let c₁ := (w3Lookup (w3Encode (w3LinComb 1 1 (w3Pt x) (w3Pt y)))).2
  let z₂ := (w3Lookup (w3Encode (w3LinComb 1 2 (w3Pt x) (w3Pt y)))).1
  let c₂ := (w3Lookup (w3Encode (w3LinComb 1 2 (w3Pt x) (w3Pt y)))).2
  rcases hhyp with ⟨hz1x, hz1y, hz2x, hz2y, hz12, hvec1, hvec2⟩
  have hz1x' : z₁ ≠ x := hz1x
  have hz1y' : z₁ ≠ y := hz1y
  have hz2x' : z₂ ≠ x := hz2x
  have hz2y' : z₂ ≠ y := hz2y
  have hz12' : z₁ ≠ z₂ := hz12
  have hmem : ∀ z a b, w3Pt z = w3LinComb a b (w3Pt x) (w3Pt y) →
      gqW3.toSymCtx.cl (pairS x y) z = true := by
    intro z a b hvec
    rw [SymCtx.cl, SymCtx.perpOf_iff]
    intro u hu
    have hux : gqW3.perp u x = true := by
      rw [gqW3.perp_symm]; exact (SymCtx.perpOf_iff _ _ _).mp hu x (by simp [pairS])
    have huy : gqW3.perp u y = true := by
      rw [gqW3.perp_symm]; exact (SymCtx.perpOf_iff _ _ _).mp hu y (by simp [pairS])
    simp only [FinGQ.toSymCtx, gqW3_perp_eq, w3Col, decide_eq_true_eq] at hux huy ⊢
    rw [hvec, w3Bilin_linComb_right, hux, huy]
    have hz0 : ∀ (p q : Fin 3), p * 0 + q * 0 = 0 := by decide
    exact hz0 a b
  have hz1S := hmem z₁ c₁ c₁ hvec1
  have hz2S := hmem z₂ c₂ (2 * c₂) hvec2
  let Q4 : SetF 40 := fun a => decide (a = x ∨ a = y ∨ a = z₁ ∨ a = z₂)
  have hQ4_card : card Q4 = 4 := by
    have h1 : ∀ a : Fin 40, cond (Q4 a) 1 0 =
        (if a = x then 1 else 0) + ((if a = y then 1 else 0) +
        ((if a = z₁ then 1 else 0) + (if a = z₂ then 1 else 0))) := by
      intro a; simp only [Q4]
      by_cases hax : a = x
      · subst hax; simp [hxy, Ne.symm hz1x', Ne.symm hz2x']
      · by_cases hay : a = y
        · subst hay; simp [hax, Ne.symm hz1y', Ne.symm hz2y']
        · by_cases haz1 : a = z₁
          · subst haz1; simp [hax, hay, hz12']
          · by_cases haz2 : a = z₂
            · subst haz2; simp [hax, hay, haz1]
            · simp [hax, hay, haz1, haz2]
    simp only [card]
    rw [finSum_congr h1, finSum_add, finSum_add, finSum_add,
        finSum_single, finSum_single, finSum_single, finSum_single]
  have hsub : subS Q4 (gqW3.toSymCtx.cl (pairS x y)) := fun a ha => by
    simp only [Q4, decide_eq_true_eq] at ha
    rcases ha with ha | ha | ha | ha
    · rw [ha]; exact gqW3.toSymCtx.sub_cl (pairS x y) x (by simp [pairS])
    · rw [ha]; exact gqW3.toSymCtx.sub_cl (pairS x y) y (by simp [pairS])
    · rw [ha]; exact hz1S
    · rw [ha]; exact hz2S
  have hge := card_le_of_sub hsub
  rw [hQ4_card] at hge
  omega

-- Parabolic Quadric `Q(4, 3)` = Point-Line Dual `gqW3.dual` with Explicit Plücker Coordinates in `PG(4, 3)`

def gqQ43 : FinGQ 40 40 3 3 := gqW3.dual

abbrev Vec5F3 := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

def q43Pt : Fin 40 → Vec5F3
  | ⟨0, _⟩ => (0, 0, 1, 0, 0)
  | ⟨1, _⟩ => (0, 0, 0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1, 1, 0)
  | ⟨3, _⟩ => (0, 0, 1, 2, 0)
  | ⟨4, _⟩ => (0, 0, 0, 0, 1)
  | ⟨5, _⟩ => (0, 1, 0, 0, 0)
  | ⟨6, _⟩ => (0, 1, 0, 0, 2)
  | ⟨7, _⟩ => (0, 1, 0, 0, 1)
  | ⟨8, _⟩ => (0, 0, 1, 0, 2)
  | ⟨9, _⟩ => (0, 1, 0, 1, 0)
  | ⟨10, _⟩ => (0, 1, 1, 1, 2)
  | ⟨11, _⟩ => (0, 1, 2, 1, 1)
  | ⟨12, _⟩ => (0, 0, 1, 0, 1)
  | ⟨13, _⟩ => (0, 1, 0, 2, 0)
  | ⟨14, _⟩ => (0, 1, 2, 2, 2)
  | ⟨15, _⟩ => (0, 1, 1, 2, 1)
  | ⟨16, _⟩ => (1, 0, 0, 1, 2)
  | ⟨17, _⟩ => (1, 0, 2, 1, 2)
  | ⟨18, _⟩ => (1, 0, 1, 1, 2)
  | ⟨19, _⟩ => (1, 0, 0, 2, 1)
  | ⟨20, _⟩ => (1, 0, 2, 2, 1)
  | ⟨21, _⟩ => (1, 0, 1, 2, 1)
  | ⟨22, _⟩ => (1, 1, 2, 0, 0)
  | ⟨23, _⟩ => (1, 1, 2, 0, 1)
  | ⟨24, _⟩ => (1, 1, 2, 0, 2)
  | ⟨25, _⟩ => (1, 1, 2, 1, 0)
  | ⟨26, _⟩ => (1, 1, 1, 1, 1)
  | ⟨27, _⟩ => (1, 1, 0, 1, 2)
  | ⟨28, _⟩ => (1, 1, 2, 2, 0)
  | ⟨29, _⟩ => (1, 1, 0, 2, 1)
  | ⟨30, _⟩ => (1, 1, 1, 2, 2)
  | ⟨31, _⟩ => (1, 2, 1, 0, 0)
  | ⟨32, _⟩ => (1, 2, 1, 0, 1)
  | ⟨33, _⟩ => (1, 2, 1, 0, 2)
  | ⟨34, _⟩ => (1, 2, 1, 1, 0)
  | ⟨35, _⟩ => (1, 2, 2, 1, 1)
  | ⟨36, _⟩ => (1, 2, 0, 1, 2)
  | ⟨37, _⟩ => (1, 2, 1, 2, 0)
  | ⟨38, _⟩ => (1, 2, 0, 2, 1)
  | ⟨39, _⟩ => (1, 2, 2, 2, 2)
  | ⟨_, _⟩ => (0, 0, 1, 0, 0)

def q43Quad (x : Vec5F3) : Fin 3 :=
  x.1 * x.1 + x.2.1 * x.2.2.1 + x.2.2.2.1 * x.2.2.2.2

def q43Bilin (x y : Vec5F3) : Fin 3 :=
  2 * x.1 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2.1 * y.2.2.2.2 + x.2.2.2.2 * y.2.2.2.1

def v5Add (x y : Vec5F3) : Vec5F3 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)

def v5Sub (x y : Vec5F3) : Vec5F3 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2.1 - y.2.2.2.1, x.2.2.2.2 - y.2.2.2.2)

def v5Smul (c : Fin 3) (x : Vec5F3) : Vec5F3 :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2)

def v5Zero : Vec5F3 := (0, 0, 0, 0, 0)

def v5Encode (x : Vec5F3) : Fin 243 :=
  ⟨x.1.val * 81 + x.2.1.val * 27 + x.2.2.1.val * 9 + x.2.2.2.1.val * 3 + x.2.2.2.2.val, by
    have := x.1.isLt; have := x.2.1.isLt; have := x.2.2.1.isLt
    have := x.2.2.2.1.isLt; have := x.2.2.2.2.isLt; omega⟩

def v5Decode (k : Fin 243) : Vec5F3 :=
  (⟨k.val / 81, by omega⟩, ⟨(k.val / 27) % 3, by omega⟩,
   ⟨(k.val / 9) % 3, by omega⟩, ⟨(k.val / 3) % 3, by omega⟩, ⟨k.val % 3, by omega⟩)

theorem v5Decode_encode (x : Vec5F3) : v5Decode (v5Encode x) = x := by
  rcases x with ⟨a, b, c, d, e⟩
  revert a b c d e; decide

-- Plücker isomorphism: `gqQ43.perp i j` agrees identically with parabolic quadric orthogonality!
theorem q43_plucker_perp (i j : Fin 40) :
    gqQ43.perp i j = decide (q43Bilin (q43Pt i) (q43Pt j) = 0) := by
  have h1 : ∀ i j : Fin 40, (i = j ∨ ∃ p : Fin 40, (∃ k₁ : Fin 4, w3LinePts i k₁ = p) ∧
      (∃ k₂ : Fin 4, w3LinePts j k₂ = p)) ↔ q43Bilin (q43Pt i) (q43Pt j) = 0 := by
    decide
  have h2 : ∀ i j : Fin 40, gqQ43.perp i j = true ↔ q43Bilin (q43Pt i) (q43Pt j) = 0 := by
    intro a c
    rw [FinGQ.perp_iff]
    simp only [gqQ43, FinGQ.dual, gqW3, mkFinGQOfTables, decide_eq_true_eq]
    exact h1 a c
  cases hp : gqQ43.perp i j
  · cases hb : decide (q43Bilin (q43Pt i) (q43Pt j) = 0)
    · rfl
    · exfalso; rw [(h2 i j).mpr (of_decide_eq_true hb)] at hp; cases hp
  · symm; exact decide_eq_true ((h2 i j).mp hp)

theorem q43Pt_isotropic (i : Fin 40) : q43Quad (q43Pt i) = 0 := by revert i; decide
theorem q43Pt_nonzero (i : Fin 40) : q43Pt i ≠ v5Zero := by revert i; decide

def q43Lookup (k : Nat) : Fin 40 × Fin 3 :=
  match k with
  | 1 => (4, 1) | 2 => (4, 2) | 3 => (1, 1) | 6 => (1, 2) | 9 => (0, 1)
  | 10 => (12, 1) | 11 => (8, 1) | 12 => (2, 1) | 15 => (3, 1) | 18 => (0, 2)
  | 19 => (8, 2) | 20 => (12, 2) | 21 => (3, 2) | 24 => (2, 2) | 27 => (5, 1)
  | 28 => (7, 1) | 29 => (6, 1) | 30 => (9, 1) | 33 => (13, 1) | 41 => (10, 1)
  | 43 => (15, 1) | 49 => (11, 1) | 53 => (14, 1) | 54 => (5, 2) | 55 => (6, 2)
  | 56 => (7, 2) | 57 => (13, 2) | 60 => (9, 2) | 67 => (14, 2) | 71 => (11, 2)
  | 77 => (15, 2) | 79 => (10, 2) | 86 => (16, 1) | 88 => (19, 1) | 95 => (18, 1)
  | 97 => (21, 1) | 104 => (17, 1) | 106 => (20, 1) | 113 => (27, 1) | 115 => (29, 1)
  | 121 => (26, 1) | 125 => (30, 1) | 126 => (22, 1) | 127 => (23, 1) | 128 => (24, 1)
  | 129 => (25, 1) | 132 => (28, 1) | 140 => (36, 1) | 142 => (38, 1) | 144 => (31, 1)
  | 145 => (32, 1) | 146 => (33, 1) | 147 => (34, 1) | 150 => (37, 1) | 157 => (35, 1)
  | 161 => (39, 1) | 167 => (19, 2) | 169 => (16, 2) | 176 => (20, 2) | 178 => (17, 2)
  | 185 => (21, 2) | 187 => (18, 2) | 194 => (38, 2) | 196 => (36, 2) | 202 => (39, 2)
  | 206 => (35, 2) | 207 => (31, 2) | 208 => (33, 2) | 209 => (32, 2) | 210 => (37, 2)
  | 213 => (34, 2) | 221 => (29, 2) | 223 => (27, 2) | 225 => (22, 2) | 226 => (24, 2)
  | 227 => (23, 2) | 228 => (28, 2) | 231 => (25, 2) | 238 => (30, 2) | 242 => (26, 2)
  | _ => (0, 0)

theorem q43_surj_isotropic (v : Vec5F3) (hiso : q43Quad v = 0) (hnz : v ≠ v5Zero) :
    let p := q43Lookup (v5Encode v).val
    p.2 ≠ 0 ∧ v = v5Smul p.2 (q43Pt p.1) := by
  have hall : ∀ (a b c d e : Fin 3),
      q43Quad (a, b, c, d, e) = 0 → (a, b, c, d, e) ≠ v5Zero →
      let p := q43Lookup (v5Encode (a, b, c, d, e)).val
      p.2 ≠ 0 ∧ (a, b, c, d, e) = v5Smul p.2 (q43Pt p.1) := by decide
  rcases v with ⟨a, b, c, d, e⟩
  exact hall a b c d e hiso hnz

theorem q43_nondeg (x : Vec5F3) (hnz : x ≠ v5Zero) :
    ∃ ev : Vec5F3, q43Bilin x ev ≠ 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  have h2ne : ∀ a : Fin 3, a ≠ 0 → 2 * a * 1 + 0 + 0 + 0 + 0 ≠ 0 := by decide
  have h1ne : ∀ a : Fin 3, a ≠ 0 → 2 * 0 * 0 + 0 + a * 1 + 0 + 0 ≠ 0 := by decide
  by_cases h0 : x0 ≠ 0
  · refine ⟨(1, 0, 0, 0, 0), ?_⟩
    simp only [q43Bilin]
    have h : ∀ (a b c d e : Fin 3), a ≠ 0 → 2 * a * 1 + b * 0 + c * 0 + d * 0 + e * 0 ≠ 0 := by decide
    exact h x0 x1 x2 x3 x4 h0
  · by_cases h1 : x1 ≠ 0
    · refine ⟨(0, 0, 1, 0, 0), ?_⟩
      simp only [q43Bilin]
      have h : ∀ (a b c d e : Fin 3), b ≠ 0 → 2 * a * 0 + b * 1 + c * 0 + d * 0 + e * 0 ≠ 0 := by decide
      exact h x0 x1 x2 x3 x4 h1
    · by_cases h2 : x2 ≠ 0
      · refine ⟨(0, 1, 0, 0, 0), ?_⟩
        simp only [q43Bilin]
        have h : ∀ (a b c d e : Fin 3), c ≠ 0 → 2 * a * 0 + b * 0 + c * 1 + d * 0 + e * 0 ≠ 0 := by decide
        exact h x0 x1 x2 x3 x4 h2
      · by_cases h3 : x3 ≠ 0
        · refine ⟨(0, 0, 0, 0, 1), ?_⟩
          simp only [q43Bilin]
          have h : ∀ (a b c d e : Fin 3), d ≠ 0 → 2 * a * 0 + b * 0 + c * 0 + d * 1 + e * 0 ≠ 0 := by decide
          exact h x0 x1 x2 x3 x4 h3
        · by_cases h4 : x4 ≠ 0
          · refine ⟨(0, 0, 0, 1, 0), ?_⟩
            simp only [q43Bilin]
            have h : ∀ (a b c d e : Fin 3), e ≠ 0 → 2 * a * 0 + b * 0 + c * 0 + d * 0 + e * 1 ≠ 0 := by decide
            exact h x0 x1 x2 x3 x4 h4
          · exfalso; apply hnz
            have e0 : x0 = 0 := Classical.byContradiction h0
            have e1 : x1 = 0 := Classical.byContradiction h1
            have e2 : x2 = 0 := Classical.byContradiction h2
            have e3 : x3 = 0 := Classical.byContradiction h3
            have e4 : x4 = 0 := Classical.byContradiction h4
            subst e0; subst e1; subst e2; subst e3; subst e4; rfl

-- Bilinear & quadratic identities over `F_3^5` (only tiny ≤ 4-var `decide` lemmas!)
theorem f3_add_re2 (a1 a2 b1 b2 : Fin 3) : (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2) := by
  revert a1 a2 b1 b2; decide

theorem f3_sub_re2 (a1 a2 b1 b2 : Fin 3) : (a1 - a2) + (b1 - b2) = (a1 + b1) - (a2 + b2) := by
  revert a1 a2 b1 b2; decide

theorem q43Bilin_add_right (x y z : Vec5F3) :
    q43Bilin x (v5Add y z) = q43Bilin x y + q43Bilin x z := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  simp only [q43Bilin, v5Add]
  have e0 : ∀ (p q r : Fin 3), 2 * p * (q + r) = 2 * p * q + 2 * p * r := by decide
  have e1 : ∀ (p q r : Fin 3), p * (q + r) = p * q + p * r := by decide
  rw [e0 x0 y0 z0, e1 x1 y2 z2, e1 x2 y1 z1, e1 x3 y4 z4, e1 x4 y3 z3]
  rw [f3_add_re2 (2 * x0 * y0) (2 * x0 * z0), f3_add_re2 (2 * x0 * y0 + x1 * y2),
      f3_add_re2 (2 * x0 * y0 + x1 * y2 + x2 * y1),
      f3_add_re2 (2 * x0 * y0 + x1 * y2 + x2 * y1 + x3 * y4)]

theorem q43Bilin_sub_right (x y z : Vec5F3) :
    q43Bilin x (v5Sub y z) = q43Bilin x y - q43Bilin x z := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  rcases z with ⟨z0, z1, z2, z3, z4⟩
  simp only [q43Bilin, v5Sub]
  have e0 : ∀ (p q r : Fin 3), 2 * p * (q - r) = 2 * p * q - 2 * p * r := by decide
  have e1 : ∀ (p q r : Fin 3), p * (q - r) = p * q - p * r := by decide
  rw [e0 x0 y0 z0, e1 x1 y2 z2, e1 x2 y1 z1, e1 x3 y4 z4, e1 x4 y3 z3]
  rw [f3_sub_re2 (2 * x0 * y0) (2 * x0 * z0), f3_sub_re2 (2 * x0 * y0 + x1 * y2),
      f3_sub_re2 (2 * x0 * y0 + x1 * y2 + x2 * y1),
      f3_sub_re2 (2 * x0 * y0 + x1 * y2 + x2 * y1 + x3 * y4)]

theorem q43Bilin_smul_right (c : Fin 3) (x y : Vec5F3) :
    q43Bilin x (v5Smul c y) = c * q43Bilin x y := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [q43Bilin, v5Smul]
  have e0 : ∀ (c p q : Fin 3), 2 * p * (c * q) = c * (2 * p * q) := by decide
  have e1 : ∀ (c p q : Fin 3), p * (c * q) = c * (p * q) := by decide
  have ed : ∀ (c a b : Fin 3), c * a + c * b = c * (a + b) := by decide
  rw [e0 c x0 y0, e1 c x1 y2, e1 c x2 y1, e1 c x3 y4, e1 c x4 y3, ed, ed, ed, ed]

theorem q43Bilin_symm (x y : Vec5F3) : q43Bilin x y = q43Bilin y x := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  simp only [q43Bilin]
  have h0 : ∀ (a b : Fin 3), 2 * a * b = 2 * b * a := by decide
  have h1 : ∀ (a b c d : Fin 3), a * b + c * d = d * c + b * a := by decide
  have hadd : ∀ (p q1 q2 r1 r2 : Fin 3), p + q1 + q2 + r1 + r2 = p + (q1 + q2) + (r1 + r2) := by decide
  rw [hadd, hadd, h0 x0 y0, h1 x1 y2 x2 y1, h1 x3 y4 x4 y3]

theorem q43Bilin_zero_right (x : Vec5F3) : q43Bilin x v5Zero = 0 := by
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  simp only [q43Bilin, v5Zero]
  have h : ∀ (a b c d e : Fin 3), 2 * a * 0 + b * 0 + c * 0 + d * 0 + e * 0 = 0 := by decide
  exact h x0 x1 x2 x3 x4

theorem q43Quad_sub_smul (lam mu : Fin 3) (v u : Vec5F3) (hu : q43Quad u = 0) :
    q43Quad (v5Sub (v5Smul lam v) (v5Smul mu u)) =
    lam * lam * q43Quad v - lam * mu * q43Bilin u v := by
  rcases v with ⟨v0, v1, v2, v3, v4⟩
  rcases u with ⟨u0, u1, u2, u3, u4⟩
  simp only [q43Quad, q43Bilin, v5Sub, v5Smul] at hu ⊢
  have hsq : ∀ (l m v u : Fin 3), (l * v - m * u) * (l * v - m * u) =
      l * l * (v * v) + m * m * (u * u) - l * m * (2 * u * v) := by decide
  have hpr : ∀ (l m v1 v2 u1 u2 : Fin 3), (l * v1 - m * u1) * (l * v2 - m * u2) =
      l * l * (v1 * v2) + m * m * (u1 * u2) - l * m * (u1 * v2 + u2 * v1) := by decide
  have hre : ∀ (a1 b1 c1 a2 b2 c2 : Fin 3),
      (a1 + b1 - c1) + (a2 + b2 - c2) = (a1 + a2) + (b1 + b2) - (c1 + c2) := by decide
  have hd : ∀ (k a b : Fin 3), k * a + k * b = k * (a + b) := by decide
  have hba : ∀ (b0 b1 b2 b3 b4 : Fin 3), b0 + (b1 + b2) + (b3 + b4) = b0 + b1 + b2 + b3 + b4 := by decide
  have hzero : ∀ (a b c : Fin 3), a + b * 0 - c = a - c := by decide
  rw [hsq, hpr, hpr, hre, hre, hd, hd, hd, hd, hd, hd, hu, hba, hzero]

-- 3×3 Hollow Symmetric Gram Matrix `[[0, α, β], [α, 0, γ], [β, γ, 0]]` over `F_3` (`det = 2αβγ ≠ 0`!)
theorem f3_gram3_inj (α β γ : Fin 3) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (a b c : Fin 3)
    (h1 : α * b + β * c = 0) (h2 : α * a + γ * c = 0) (h3 : β * a + γ * b = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  revert α β γ a b c; decide

theorem f3_gram3_surj (α β γ : Fin 3) (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (r₁ r₂ r₃ : Fin 3) :
    ∃ a b c : Fin 3, α * b + β * c = r₁ ∧ α * a + γ * c = r₂ ∧ β * a + γ * b = r₃ := by
  revert α β γ r₁ r₂ r₃; decide

-- Pigeonhole `Fin m ↪ Fin n → m ≤ n`
theorem le_of_fin_inj {m n : Nat} (f : Fin m → Fin n) (hinj : ∀ a b, f a = f b → a = b) :
    m ≤ n := by
  have hnd : ((List.finRange m).map f).Nodup :=
    nodup_map_inj (List.nodup_finRange m) (fun a _ b _ h => hinj a b h)
  have hle := nodup_length_le_of_subset hnd (fun y _ => List.mem_finRange y)
  simp only [List.length_map, List.length_finRange] at hle
  exact hle

-- Purely Algebraic Proof that `Q(4, 3)` is `IsAntiregular` (ZERO `40^3` enumeration!)
theorem gqQ43_antiregular : gqQ43.IsAntiregular := by
  refine ⟨by omega, fun x y z htriad => ?_⟩
  have hBne : ∀ p q, gqQ43.perp p q = false → q43Bilin (q43Pt p) (q43Pt q) ≠ 0 := by
    intro p q hnc h0
    have hp := q43_plucker_perp p q
    rw [hnc, h0] at hp; cases hp
  have hBeq : ∀ p q, gqQ43.perp p q = true → q43Bilin (q43Pt p) (q43Pt q) = 0 := by
    intro p q hp
    have h1 := q43_plucker_perp p q
    rw [hp] at h1; exact of_decide_eq_true h1.symm
  have hα : q43Bilin (q43Pt x) (q43Pt y) ≠ 0 := hBne x y htriad.1
  have hβ : q43Bilin (q43Pt x) (q43Pt z) ≠ 0 := hBne x z htriad.2.1
  have hγ : q43Bilin (q43Pt y) (q43Pt z) ≠ 0 := hBne y z htriad.2.2
  have hdiag : ∀ i : Fin 40, q43Bilin (q43Pt i) (q43Pt i) = 0 := fun i => hBeq i i (gqQ43.perp_refl i)
  -- Fact 1: `card (perpOf (tripleS x y z)) ≤ 2` (6 linearly independent vectors in `F_3^5` → `729 ≤ 243`!)
  have hle2 : card (gqQ43.toSymCtx.perpOf (tripleS x y z)) ≤ 2 := by
    exact Classical.byContradiction fun hgt => by
      have hge3 : 3 ≤ card (gqQ43.toSymCtx.perpOf (tripleS x y z)) := by omega
      rcases exists_two_of_two_le_card (by omega : 2 ≤ card (gqQ43.toSymCtx.perpOf (tripleS x y z))) with
        ⟨u₁, u₂, hu12, hu1, hu2⟩
      have hsub12 : subS (pairS u₁ u₂) (gqQ43.toSymCtx.perpOf (tripleS x y z)) := fun a ha => by
        simp only [pairS, decide_eq_true_eq] at ha; rcases ha with rfl | rfl <;> assumption
      have hne12 : pairS u₁ u₂ ≠ gqQ43.toSymCtx.perpOf (tripleS x y z) := fun h => by
        have hc := congrArg card h; rw [card_pair hu12] at hc; omega
      rcases ssubS_exists ⟨hsub12, hne12⟩ with ⟨u₃, hu3, hu3_12⟩
      have hu13 : u₁ ≠ u₃ := fun h => by subst h; simp [pairS] at hu3_12
      have hu23 : u₂ ≠ u₃ := fun h => by subst h; simp [pairS] at hu3_12
      -- `u₁, u₂, u₃` are pairwise non-collinear (all in `{x, y}⊥`)
      have hsubT : subS (gqQ43.toSymCtx.perpOf (tripleS x y z)) (gqQ43.toSymCtx.perpOf (pairS x y)) :=
        gqQ43.toSymCtx.perpOf_anti (fun a ha => by
          simp only [pairS, tripleS, decide_eq_true_eq] at ha ⊢
          rcases ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl))
      have hα' : q43Bilin (q43Pt u₁) (q43Pt u₂) ≠ 0 :=
        hBne u₁ u₂ (gqQ43.trace_coclique htriad.1 (hsubT u₁ hu1) (hsubT u₂ hu2) hu12)
      have hβ' : q43Bilin (q43Pt u₁) (q43Pt u₃) ≠ 0 :=
        hBne u₁ u₃ (gqQ43.trace_coclique htriad.1 (hsubT u₁ hu1) (hsubT u₃ hu3) hu13)
      have hγ' : q43Bilin (q43Pt u₂) (q43Pt u₃) ≠ 0 :=
        hBne u₂ u₃ (gqQ43.trace_coclique htriad.1 (hsubT u₂ hu2) (hsubT u₃ hu3) hu23)
      have horth : ∀ p ∈ [x, y, z], ∀ q ∈ [u₁, u₂, u₃], q43Bilin (q43Pt p) (q43Pt q) = 0 := by
        intro p hp q hq
        have hpT : tripleS x y z p = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          simp only [tripleS, decide_eq_true_eq]; exact hp
        have hqT : gqQ43.toSymCtx.perpOf (tripleS x y z) q = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq
          · rw [hq]; exact hu1
          · rw [hq]; exact hu2
          · rw [hq]; exact hu3
        exact hBeq p q ((SymCtx.perpOf_iff _ _ _).mp hqT p hpT)
      -- Encode `(a1, a2, a3, b1, b2, b3) ∈ F_3^6` (`Fin 729`) into `F_3^5` (`Fin 243`)
      let lin6 (t : Fin 729) : Vec5F3 :=
        let a1 : Fin 3 := ⟨t.val / 243, by omega⟩
        let a2 : Fin 3 := ⟨(t.val / 81) % 3, by omega⟩
        let a3 : Fin 3 := ⟨(t.val / 27) % 3, by omega⟩
        let b1 : Fin 3 := ⟨(t.val / 9) % 3, by omega⟩
        let b2 : Fin 3 := ⟨(t.val / 3) % 3, by omega⟩
        let b3 : Fin 3 := ⟨t.val % 3, by omega⟩
        v5Add (v5Add (v5Smul a1 (q43Pt x)) (v5Add (v5Smul a2 (q43Pt y)) (v5Smul a3 (q43Pt z))))
              (v5Add (v5Smul b1 (q43Pt u₁)) (v5Add (v5Smul b2 (q43Pt u₂)) (v5Smul b3 (q43Pt u₃))))
      have hinj : ∀ t₁ t₂ : Fin 729, v5Encode (lin6 t₁) = v5Encode (lin6 t₂) → t₁ = t₂ := by
        intro t₁ t₂ hEq
        have hvEq : lin6 t₁ = lin6 t₂ := by
          have := congrArg v5Decode hEq; rwa [v5Decode_encode, v5Decode_encode] at this
        have hdot : ∀ w : Vec5F3, q43Bilin w (lin6 t₁) = q43Bilin w (lin6 t₂) :=
          fun w => congrArg (q43Bilin w) hvEq
        -- Subtract coefficients
        let da1 : Fin 3 := ⟨t₁.val / 243, by omega⟩ - ⟨t₂.val / 243, by omega⟩
        let da2 : Fin 3 := ⟨(t₁.val / 81) % 3, by omega⟩ - ⟨(t₂.val / 81) % 3, by omega⟩
        let da3 : Fin 3 := ⟨(t₁.val / 27) % 3, by omega⟩ - ⟨(t₂.val / 27) % 3, by omega⟩
        let db1 : Fin 3 := ⟨(t₁.val / 9) % 3, by omega⟩ - ⟨(t₂.val / 9) % 3, by omega⟩
        let db2 : Fin 3 := ⟨(t₁.val / 3) % 3, by omega⟩ - ⟨(t₂.val / 3) % 3, by omega⟩
        let db3 : Fin 3 := ⟨t₁.val % 3, by omega⟩ - ⟨t₂.val % 3, by omega⟩
        have hlin_eval : ∀ (w : Vec5F3) (t : Fin 729),
            q43Bilin w (lin6 t) =
            (⟨t.val / 243, by omega⟩ : Fin 3) * q43Bilin w (q43Pt x) +
            ((⟨(t.val / 81) % 3, by omega⟩ : Fin 3) * q43Bilin w (q43Pt y) +
             (⟨(t.val / 27) % 3, by omega⟩ : Fin 3) * q43Bilin w (q43Pt z)) +
            ((⟨(t.val / 9) % 3, by omega⟩ : Fin 3) * q43Bilin w (q43Pt u₁) +
             ((⟨(t.val / 3) % 3, by omega⟩ : Fin 3) * q43Bilin w (q43Pt u₂) +
              (⟨t.val % 3, by omega⟩ : Fin 3) * q43Bilin w (q43Pt u₃))) := by
          intro w t; simp only [lin6, q43Bilin_add_right, q43Bilin_smul_right]
        have hsub2 : ∀ (p1 p2 q1 q2 r1 r2 : Fin 3),
            p1 * r1 + q1 * r2 = p2 * r1 + q2 * r2 → r1 * (p1 - p2) + r2 * (q1 - q2) = 0 := by decide
        have hm0 : ∀ a : Fin 3, a * 0 = 0 := by decide
        have ha0l : ∀ a : Fin 3, 0 + a = a := by decide
        have ha0r : ∀ a : Fin 3, a + 0 = a := by decide
        have h0x : q43Bilin (q43Pt x) (q43Pt y) * da2 + q43Bilin (q43Pt x) (q43Pt z) * da3 = 0 := by
          have hd := hdot (q43Pt x); rw [hlin_eval, hlin_eval] at hd
          have hx1 := horth x (by simp) u₁ (by simp)
          have hx2 := horth x (by simp) u₂ (by simp)
          have hx3 := horth x (by simp) u₃ (by simp)
          rw [hdiag x, hx1, hx2, hx3] at hd
          simp only [hm0, ha0l, ha0r] at hd
          exact hsub2 _ _ _ _ _ _ hd
        have h0y : q43Bilin (q43Pt x) (q43Pt y) * da1 + q43Bilin (q43Pt y) (q43Pt z) * da3 = 0 := by
          have hd := hdot (q43Pt y); rw [hlin_eval, hlin_eval] at hd
          have hy1 := horth y (by simp) u₁ (by simp)
          have hy2 := horth y (by simp) u₂ (by simp)
          have hy3 := horth y (by simp) u₃ (by simp)
          rw [hdiag y, q43Bilin_symm (q43Pt y) (q43Pt x), hy1, hy2, hy3] at hd
          simp only [hm0, ha0l, ha0r] at hd
          exact hsub2 _ _ _ _ _ _ hd
        have h0z : q43Bilin (q43Pt x) (q43Pt z) * da1 + q43Bilin (q43Pt y) (q43Pt z) * da2 = 0 := by
          have hd := hdot (q43Pt z); rw [hlin_eval, hlin_eval] at hd
          have hz1 := horth z (by simp) u₁ (by simp)
          have hz2 := horth z (by simp) u₂ (by simp)
          have hz3 := horth z (by simp) u₃ (by simp)
          rw [hdiag z, q43Bilin_symm (q43Pt z) (q43Pt x), q43Bilin_symm (q43Pt z) (q43Pt y),
              hz1, hz2, hz3] at hd
          simp only [hm0, ha0l, ha0r] at hd
          exact hsub2 _ _ _ _ _ _ hd
        rcases f3_gram3_inj _ _ _ hα hβ hγ da1 da2 da3 h0x h0y h0z with ⟨hda1, hda2, hda3⟩
        have h0u1 : q43Bilin (q43Pt u₁) (q43Pt u₂) * db2 + q43Bilin (q43Pt u₁) (q43Pt u₃) * db3 = 0 := by
          have hd := hdot (q43Pt u₁); rw [hlin_eval, hlin_eval] at hd
          have h1 := q43Bilin_symm (q43Pt u₁) (q43Pt x) ▸ horth x (by simp) u₁ (by simp)
          have h2 := q43Bilin_symm (q43Pt u₁) (q43Pt y) ▸ horth y (by simp) u₁ (by simp)
          have h3 := q43Bilin_symm (q43Pt u₁) (q43Pt z) ▸ horth z (by simp) u₁ (by simp)
          rw [hdiag u₁, h1, h2, h3] at hd
          simp only [hm0, ha0l] at hd
          exact hsub2 _ _ _ _ _ _ hd
        have h0u2 : q43Bilin (q43Pt u₁) (q43Pt u₂) * db1 + q43Bilin (q43Pt u₂) (q43Pt u₃) * db3 = 0 := by
          have hd := hdot (q43Pt u₂); rw [hlin_eval, hlin_eval] at hd
          have h1 := q43Bilin_symm (q43Pt u₂) (q43Pt x) ▸ horth x (by simp) u₂ (by simp)
          have h2 := q43Bilin_symm (q43Pt u₂) (q43Pt y) ▸ horth y (by simp) u₂ (by simp)
          have h3 := q43Bilin_symm (q43Pt u₂) (q43Pt z) ▸ horth z (by simp) u₂ (by simp)
          rw [hdiag u₂, q43Bilin_symm (q43Pt u₂) (q43Pt u₁), h1, h2, h3] at hd
          simp only [hm0, ha0l] at hd
          exact hsub2 _ _ _ _ _ _ hd
        have h0u3 : q43Bilin (q43Pt u₁) (q43Pt u₃) * db1 + q43Bilin (q43Pt u₂) (q43Pt u₃) * db2 = 0 := by
          have hd := hdot (q43Pt u₃); rw [hlin_eval, hlin_eval] at hd
          have h1 := q43Bilin_symm (q43Pt u₃) (q43Pt x) ▸ horth x (by simp) u₃ (by simp)
          have h2 := q43Bilin_symm (q43Pt u₃) (q43Pt y) ▸ horth y (by simp) u₃ (by simp)
          have h3 := q43Bilin_symm (q43Pt u₃) (q43Pt z) ▸ horth z (by simp) u₃ (by simp)
          rw [hdiag u₃, q43Bilin_symm (q43Pt u₃) (q43Pt u₁), q43Bilin_symm (q43Pt u₃) (q43Pt u₂),
              h1, h2, h3] at hd
          simp only [hm0, ha0l, ha0r] at hd
          exact hsub2 _ _ _ _ _ _ hd
        rcases f3_gram3_inj _ _ _ hα' hβ' hγ' db1 db2 db3 h0u1 h0u2 h0u3 with ⟨hdb1, hdb2, hdb3⟩
        have hfeq : ∀ (p q : Fin 3), p - q = 0 → p.val = q.val := by decide
        have e1 := hfeq _ _ hda1; have e2 := hfeq _ _ hda2; have e3 := hfeq _ _ hda3
        have e4 := hfeq _ _ hdb1; have e5 := hfeq _ _ hdb2; have e6 := hfeq _ _ hdb3
        dsimp only at e1 e2 e3 e4 e5 e6
        apply Fin.ext; omega
      have hbad := le_of_fin_inj (fun t => v5Encode (lin6 t)) hinj
      omega
  -- Fact 2: `card (perpOf (tripleS x y z)) ≠ 1` (explicit constructive 2nd center `w = B(u, v) v - Q(v) u`!)
  have hne1 : card (gqQ43.toSymCtx.perpOf (tripleS x y z)) ≠ 1 := by
    intro hc1
    rcases (card_eq_one_iff _).mp hc1 with ⟨u, huEq⟩
    have huT : gqQ43.toSymCtx.perpOf (tripleS x y z) u = true := by rw [huEq]; simp [singleS]
    have hux0 : q43Bilin (q43Pt x) (q43Pt u) = 0 :=
      hBeq x u ((SymCtx.perpOf_iff _ _ _).mp huT x (by simp [tripleS]))
    have huy0 : q43Bilin (q43Pt y) (q43Pt u) = 0 :=
      hBeq y u ((SymCtx.perpOf_iff _ _ _).mp huT y (by simp [tripleS]))
    have huz0 : q43Bilin (q43Pt z) (q43Pt u) = 0 :=
      hBeq z u ((SymCtx.perpOf_iff _ _ _).mp huT z (by simp [tripleS]))
    rcases q43_nondeg (q43Pt u) (q43Pt_nonzero u) with ⟨ev, hue⟩
    rcases f3_gram3_surj _ _ _ hα hβ hγ
      (q43Bilin (q43Pt x) ev) (q43Bilin (q43Pt y) ev) (q43Bilin (q43Pt z) ev) with
      ⟨a, b, c, hab1, hab2, hab3⟩
    let vv : Vec5F3 := v5Sub ev (v5Add (v5Smul a (q43Pt x)) (v5Add (v5Smul b (q43Pt y)) (v5Smul c (q43Pt z))))
    have hm0 : ∀ p : Fin 3, p * 0 = 0 := by decide
    have ha0l : ∀ p : Fin 3, 0 + p = p := by decide
    have ha0r : ∀ p : Fin 3, p + 0 = p := by decide
    have hsubself : ∀ p : Fin 3, p - p = 0 := by decide
    have hmcomm : ∀ p q : Fin 3, p * q = q * p := by decide
    have hvx : q43Bilin (q43Pt x) vv = 0 := by
      simp only [vv, q43Bilin_sub_right, q43Bilin_add_right, q43Bilin_smul_right, hdiag x, hm0, ha0l]
      rw [hmcomm b, hmcomm c, hab1, hsubself]
    have hvy : q43Bilin (q43Pt y) vv = 0 := by
      simp only [vv, q43Bilin_sub_right, q43Bilin_add_right, q43Bilin_smul_right, hdiag y,
        q43Bilin_symm (q43Pt y) (q43Pt x), hm0, ha0l]
      rw [hmcomm a, hmcomm c, hab2, hsubself]
    have hvz : q43Bilin (q43Pt z) vv = 0 := by
      simp only [vv, q43Bilin_sub_right, q43Bilin_add_right, q43Bilin_smul_right, hdiag z,
        q43Bilin_symm (q43Pt z) (q43Pt x), q43Bilin_symm (q43Pt z) (q43Pt y), hm0, ha0r]
      rw [hmcomm a, hmcomm b, hab3, hsubself]
    have huv : q43Bilin (q43Pt u) vv ≠ 0 := by
      simp only [vv, q43Bilin_sub_right, q43Bilin_add_right, q43Bilin_smul_right,
        q43Bilin_symm (q43Pt u) (q43Pt x), q43Bilin_symm (q43Pt u) (q43Pt y),
        q43Bilin_symm (q43Pt u) (q43Pt z), hux0, huy0, huz0, hm0, ha0l]
      have hsub0 : ∀ p : Fin 3, p - 0 = p := by decide
      rw [hsub0]; exact hue
    -- Construct the second isotropic center `ww := B(u, v) * v - Q(v) * u`!
    let lam : Fin 3 := q43Bilin (q43Pt u) vv
    let mu : Fin 3 := q43Quad vv
    let ww : Vec5F3 := v5Sub (v5Smul lam vv) (v5Smul mu (q43Pt u))
    have hww_iso : q43Quad ww = 0 := by
      rw [q43Quad_sub_smul lam mu vv (q43Pt u) (q43Pt_isotropic u)]
      have h0 : ∀ (l m : Fin 3), l * l * m - l * m * l = 0 := by decide
      exact h0 lam mu
    have hww_bu : q43Bilin (q43Pt u) ww ≠ 0 := by
      simp only [ww, q43Bilin_sub_right, q43Bilin_smul_right, hdiag u]
      have h0 : ∀ (l m : Fin 3), l ≠ 0 → l * l - m * 0 ≠ 0 := by decide
      exact h0 lam mu huv
    have hww_nz : ww ≠ v5Zero := fun h => hww_bu (by rw [h, q43Bilin_zero_right])
    have hsurj := q43_surj_isotropic ww hww_iso hww_nz
    dsimp only at hsurj
    let u₂ := (q43Lookup (v5Encode ww).val).1
    let sc := (q43Lookup (v5Encode ww).val).2
    rcases hsurj with ⟨hsc, hww_eq⟩
    have hmul0 : ∀ (s a : Fin 3), s ≠ 0 → s * a = 0 → a = 0 := by decide
    have hwx0 : q43Bilin (q43Pt x) ww = 0 := by
      simp only [ww, q43Bilin_sub_right, q43Bilin_smul_right, hvx, hux0]
      have h0 : ∀ (l m : Fin 3), l * 0 - m * 0 = 0 := by decide
      exact h0 lam mu
    have hwy0 : q43Bilin (q43Pt y) ww = 0 := by
      simp only [ww, q43Bilin_sub_right, q43Bilin_smul_right, hvy, huy0]
      have h0 : ∀ (l m : Fin 3), l * 0 - m * 0 = 0 := by decide
      exact h0 lam mu
    have hwz0 : q43Bilin (q43Pt z) ww = 0 := by
      simp only [ww, q43Bilin_sub_right, q43Bilin_smul_right, hvz, huz0]
      have h0 : ∀ (l m : Fin 3), l * 0 - m * 0 = 0 := by decide
      exact h0 lam mu
    rw [hww_eq, q43Bilin_smul_right] at hwx0 hwy0 hwz0 hww_bu
    have hu2T : gqQ43.toSymCtx.perpOf (tripleS x y z) u₂ = true := by
      rw [SymCtx.perpOf_iff]; intro a ha; simp only [tripleS, decide_eq_true_eq] at ha
      simp only [FinGQ.toSymCtx, q43_plucker_perp, decide_eq_true_eq]
      rcases ha with rfl | rfl | rfl
      · exact hmul0 sc _ hsc hwx0
      · exact hmul0 sc _ hsc hwy0
      · exact hmul0 sc _ hsc hwz0
    have hu2_eq : u₂ = u := by
      rw [huEq] at hu2T; simp only [singleS, decide_eq_true_eq] at hu2T; exact hu2T
    change sc * q43Bilin (q43Pt u) (q43Pt u₂) ≠ 0 at hww_bu
    rw [hu2_eq, hdiag u] at hww_bu
    have h0 : ∀ (s : Fin 3), s * 0 = 0 := by decide
    exact hww_bu (h0 sc)
  omega

-- ============================================================================
-- Theorem 8: Classical Models & Cospectral `W(3)` vs `Q(4, 3)` Separation
-- ============================================================================

theorem gq_classical_models_and_cospectral_w3_q43_separation :
    -- (1) `GQ(1, 2)` (`6` pts): modular, height 4, exact count `25`
    ((gridGQ 2 (by omega)).dual.toSymCtx.HasHeight 4 ∧
     (gridGQ 2 (by omega)).dual.toSymCtx.IsGraded ∧
     (gridGQ 2 (by omega)).dual.toSymCtx.IsModular ∧
     (gridGQ 2 (by omega)).dual.toSymCtx.HasConceptCount 25) ∧
    -- (2) `GQ(2, 1)` (`9` pts): graded, height 4, non-modular (defect `1`), exact count `44`
    ((gridGQ 2 (by omega)).toSymCtx.HasHeight 4 ∧
     (gridGQ 2 (by omega)).toSymCtx.IsGraded ∧
     ¬ (gridGQ 2 (by omega)).toSymCtx.IsModular ∧
     (gridGQ 2 (by omega)).toSymCtx.HasConceptCount 44) ∧
    -- (3) `W(2)` (`15` pts): modular, height 4, exact count `67`
    (gqW2.toSymCtx.HasHeight 4 ∧
     gqW2.toSymCtx.IsGraded ∧
     gqW2.toSymCtx.IsModular ∧
     gqW2.toSymCtx.HasConceptCount 67) ∧
    -- (4) Cospectral `SRG(40, 12, 2, 4)` structural separation: `W(3)` vs `Q(4, 3) = W(3).dual`
    (gqW3.toSymCtx.IsSRG 12 2 4 ∧
     gqQ43.toSymCtx.IsSRG 12 2 4 ∧
     gqW3.toSymCtx.HasHeight 4 ∧ gqW3.toSymCtx.IsGraded ∧ gqW3.toSymCtx.IsModular ∧
     gqW3.toSymCtx.HasConceptCount 212 ∧
     gqQ43.toSymCtx.HasHeight 5 ∧ ¬ gqQ43.toSymCtx.IsGraded ∧ ¬ gqQ43.toSymCtx.IsModular ∧
     gqQ43.toSymCtx.HasConceptCount 1202) := by
  have hCount_of_reg : ∀ {v b s t : Nat} (Q : FinGQ v b s t) (N : Nat),
      Q.AllRegular → (t + 1) * N = (t + 1) * (2 + 2 * v + b) + s * s * v →
      Q.toSymCtx.HasConceptCount N := by
    intro v b s t Q N hreg hEq
    rcases Q.toSymCtx.hasConceptCount_exists with ⟨M, hM⟩
    have hM_eq := (Q.gq_concept_count_lower_bound_and_equality hM).2.mpr hreg
    have hMN : M = N := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) (hM_eq.trans hEq.symm)
    rwa [hMN] at hM
  have h12_reg := dualGridGQ_allRegular 2 (by omega)
  have h21_reg := gridGQ_allRegular 2 (by omega)
  have hQ43 := gqQ43.gq_antiregular_height_five_and_exact_count gqQ43_antiregular
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
          ⟨gqW3.is_srg, gqQ43.is_srg, ?_, ?_, ?_, ?_,
           hQ43.1, hQ43.2.2.2.2.1, hQ43.2.2.2.2.2.1, hQ43.2.2.2.2.2.2⟩⟩
  · exact ((gridGQ 2 (by omega)).dual.gq_regular_iff_height_four_iff_graded).1.mp h12_reg
  · exact ((gridGQ 2 (by omega)).dual.gq_regular_iff_height_four_iff_graded).2.mp
      (((gridGQ 2 (by omega)).dual.gq_regular_iff_height_four_iff_graded).1.mp h12_reg)
  · exact ((gridGQ 2 (by omega)).dual.gq_modular_iff_semimodular_iff_regular_zero_defect).1.mpr
      (((gridGQ 2 (by omega)).dual.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mpr
        ⟨h12_reg, Or.inl rfl⟩)
  · exact hCount_of_reg (gridGQ 2 (by omega)).dual 25 h12_reg (by decide)
  · exact ((gridGQ 2 (by omega)).gq_regular_iff_height_four_iff_graded).1.mp h21_reg
  · exact ((gridGQ 2 (by omega)).gq_regular_iff_height_four_iff_graded).2.mp
      (((gridGQ 2 (by omega)).gq_regular_iff_height_four_iff_graded).1.mp h21_reg)
  · intro hmod
    have h := ((gridGQ 2 (by omega)).gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mp
      (((gridGQ 2 (by omega)).gq_modular_iff_semimodular_iff_regular_zero_defect).1.mp hmod)
    rcases h.2 with h1 | h2 <;> omega
  · exact hCount_of_reg (gridGQ 2 (by omega)) 44 h21_reg (by decide)
  · exact (gqW2.gq_regular_iff_height_four_iff_graded).1.mp gqW2_allRegular
  · exact (gqW2.gq_regular_iff_height_four_iff_graded).2.mp
      ((gqW2.gq_regular_iff_height_four_iff_graded).1.mp gqW2_allRegular)
  · exact (gqW2.gq_modular_iff_semimodular_iff_regular_zero_defect).1.mpr
      ((gqW2.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mpr
        ⟨gqW2_allRegular, Or.inr rfl⟩)
  · exact hCount_of_reg gqW2 67 gqW2_allRegular (by decide)
  · exact (gqW3.gq_regular_iff_height_four_iff_graded).1.mp gqW3_allRegular
  · exact (gqW3.gq_regular_iff_height_four_iff_graded).2.mp
      ((gqW3.gq_regular_iff_height_four_iff_graded).1.mp gqW3_allRegular)
  · exact (gqW3.gq_modular_iff_semimodular_iff_regular_zero_defect).1.mpr
      ((gqW3.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mpr
        ⟨gqW3_allRegular, Or.inr rfl⟩)
  · exact hCount_of_reg gqW3 212 gqW3_allRegular (by decide)

-- ============================================================================
-- Section 8: Extremal `Q(5, 2)` vs Dual `H(3, 4)` Duality Fracture (Theorem 9)
-- ============================================================================

abbrev Vec6F2 := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2

def q52Pt : Fin 27 → Vec6F2
  | ⟨0, _⟩ => (0, 0, 0, 1, 0, 0)
  | ⟨1, _⟩ => (0, 0, 1, 0, 0, 0)
  | ⟨2, _⟩ => (0, 0, 1, 1, 0, 1)
  | ⟨3, _⟩ => (0, 0, 1, 1, 1, 0)
  | ⟨4, _⟩ => (0, 0, 1, 1, 1, 1)
  | ⟨5, _⟩ => (0, 1, 0, 0, 0, 0)
  | ⟨6, _⟩ => (0, 1, 0, 1, 0, 0)
  | ⟨7, _⟩ => (0, 1, 1, 0, 0, 0)
  | ⟨8, _⟩ => (0, 1, 1, 1, 0, 1)
  | ⟨9, _⟩ => (0, 1, 1, 1, 1, 0)
  | ⟨10, _⟩ => (0, 1, 1, 1, 1, 1)
  | ⟨11, _⟩ => (1, 0, 0, 0, 0, 0)
  | ⟨12, _⟩ => (1, 0, 0, 1, 0, 0)
  | ⟨13, _⟩ => (1, 0, 1, 0, 0, 0)
  | ⟨14, _⟩ => (1, 0, 1, 1, 0, 1)
  | ⟨15, _⟩ => (1, 0, 1, 1, 1, 0)
  | ⟨16, _⟩ => (1, 0, 1, 1, 1, 1)
  | ⟨17, _⟩ => (1, 1, 0, 0, 0, 1)
  | ⟨18, _⟩ => (1, 1, 0, 0, 1, 0)
  | ⟨19, _⟩ => (1, 1, 0, 0, 1, 1)
  | ⟨20, _⟩ => (1, 1, 0, 1, 0, 1)
  | ⟨21, _⟩ => (1, 1, 0, 1, 1, 0)
  | ⟨22, _⟩ => (1, 1, 0, 1, 1, 1)
  | ⟨23, _⟩ => (1, 1, 1, 0, 0, 1)
  | ⟨24, _⟩ => (1, 1, 1, 0, 1, 0)
  | ⟨25, _⟩ => (1, 1, 1, 0, 1, 1)
  | ⟨26, _⟩ => (1, 1, 1, 1, 0, 0)
  | ⟨_, _⟩ => (0, 0, 0, 1, 0, 0)

def q52Bilin (u v : Vec6F2) : Fin 2 :=
  u.1 * v.2.1 + u.2.1 * v.1 + u.2.2.1 * v.2.2.2.1 + u.2.2.2.1 * v.2.2.1 +
  u.2.2.2.2.1 * v.2.2.2.2.2 + u.2.2.2.2.2 * v.2.2.2.2.1

def q52Xor (u v : Vec6F2) : Vec6F2 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1,
   u.2.2.2.1 + v.2.2.2.1, u.2.2.2.2.1 + v.2.2.2.2.1, u.2.2.2.2.2 + v.2.2.2.2.2)

def q52Col (p q : Fin 27) : Bool := decide (q52Bilin (q52Pt p) (q52Pt q) = 0)

def q52LinePtsTup : Fin 45 → Fin 27 × Fin 27 × Fin 27
  | ⟨0, _⟩ => (0, 5, 6)
  | ⟨1, _⟩ => (0, 11, 12)
  | ⟨2, _⟩ => (0, 17, 20)
  | ⟨3, _⟩ => (0, 18, 21)
  | ⟨4, _⟩ => (0, 19, 22)
  | ⟨5, _⟩ => (1, 5, 7)
  | ⟨6, _⟩ => (1, 11, 13)
  | ⟨7, _⟩ => (1, 17, 23)
  | ⟨8, _⟩ => (1, 18, 24)
  | ⟨9, _⟩ => (1, 19, 25)
  | ⟨10, _⟩ => (2, 5, 8)
  | ⟨11, _⟩ => (2, 11, 14)
  | ⟨12, _⟩ => (2, 17, 26)
  | ⟨13, _⟩ => (2, 21, 25)
  | ⟨14, _⟩ => (2, 22, 24)
  | ⟨15, _⟩ => (3, 5, 9)
  | ⟨16, _⟩ => (3, 11, 15)
  | ⟨17, _⟩ => (3, 18, 26)
  | ⟨18, _⟩ => (3, 20, 25)
  | ⟨19, _⟩ => (3, 22, 23)
  | ⟨20, _⟩ => (4, 5, 10)
  | ⟨21, _⟩ => (4, 11, 16)
  | ⟨22, _⟩ => (4, 19, 26)
  | ⟨23, _⟩ => (4, 20, 24)
  | ⟨24, _⟩ => (4, 21, 23)
  | ⟨25, _⟩ => (6, 13, 26)
  | ⟨26, _⟩ => (6, 14, 23)
  | ⟨27, _⟩ => (6, 15, 24)
  | ⟨28, _⟩ => (6, 16, 25)
  | ⟨29, _⟩ => (7, 12, 26)
  | ⟨30, _⟩ => (7, 14, 20)
  | ⟨31, _⟩ => (7, 15, 21)
  | ⟨32, _⟩ => (7, 16, 22)
  | ⟨33, _⟩ => (8, 12, 23)
  | ⟨34, _⟩ => (8, 13, 20)
  | ⟨35, _⟩ => (8, 15, 19)
  | ⟨36, _⟩ => (8, 16, 18)
  | ⟨37, _⟩ => (9, 12, 24)
  | ⟨38, _⟩ => (9, 13, 21)
  | ⟨39, _⟩ => (9, 14, 19)
  | ⟨40, _⟩ => (9, 16, 17)
  | ⟨41, _⟩ => (10, 12, 25)
  | ⟨42, _⟩ => (10, 13, 22)
  | ⟨43, _⟩ => (10, 14, 18)
  | ⟨44, _⟩ => (10, 15, 17)
  | ⟨_, _⟩ => (0, 5, 6)

def q52LinePts (a : Fin 45) : Fin 3 → Fin 27
  | ⟨0, _⟩ => (q52LinePtsTup a).1
  | ⟨1, _⟩ => (q52LinePtsTup a).2.1
  | ⟨2, _⟩ => (q52LinePtsTup a).2.2

def q52PtLinesTup : Fin 27 → Fin 45 × Fin 45 × Fin 45 × Fin 45 × Fin 45
  | ⟨0, _⟩ => (0, 1, 2, 3, 4)
  | ⟨1, _⟩ => (5, 6, 7, 8, 9)
  | ⟨2, _⟩ => (10, 11, 12, 13, 14)
  | ⟨3, _⟩ => (15, 16, 17, 18, 19)
  | ⟨4, _⟩ => (20, 21, 22, 23, 24)
  | ⟨5, _⟩ => (0, 5, 10, 15, 20)
  | ⟨6, _⟩ => (0, 25, 26, 27, 28)
  | ⟨7, _⟩ => (5, 29, 30, 31, 32)
  | ⟨8, _⟩ => (10, 33, 34, 35, 36)
  | ⟨9, _⟩ => (15, 37, 38, 39, 40)
  | ⟨10, _⟩ => (20, 41, 42, 43, 44)
  | ⟨11, _⟩ => (1, 6, 11, 16, 21)
  | ⟨12, _⟩ => (1, 29, 33, 37, 41)
  | ⟨13, _⟩ => (6, 25, 34, 38, 42)
  | ⟨14, _⟩ => (11, 26, 30, 39, 43)
  | ⟨15, _⟩ => (16, 27, 31, 35, 44)
  | ⟨16, _⟩ => (21, 28, 32, 36, 40)
  | ⟨17, _⟩ => (2, 7, 12, 40, 44)
  | ⟨18, _⟩ => (3, 8, 17, 36, 43)
  | ⟨19, _⟩ => (4, 9, 22, 35, 39)
  | ⟨20, _⟩ => (2, 18, 23, 30, 34)
  | ⟨21, _⟩ => (3, 13, 24, 31, 38)
  | ⟨22, _⟩ => (4, 14, 19, 32, 42)
  | ⟨23, _⟩ => (7, 19, 24, 26, 33)
  | ⟨24, _⟩ => (8, 14, 23, 27, 37)
  | ⟨25, _⟩ => (9, 13, 18, 28, 41)
  | ⟨26, _⟩ => (12, 17, 22, 25, 29)
  | ⟨_, _⟩ => (0, 1, 2, 3, 4)

def q52PtLines (a : Fin 27) : Fin 5 → Fin 45
  | ⟨0, _⟩ => (q52PtLinesTup a).1
  | ⟨1, _⟩ => (q52PtLinesTup a).2.1
  | ⟨2, _⟩ => (q52PtLinesTup a).2.2.1
  | ⟨3, _⟩ => (q52PtLinesTup a).2.2.2.1
  | ⟨4, _⟩ => (q52PtLinesTup a).2.2.2.2

def gqQ52 : FinGQ 27 45 2 4 :=
  mkFinGQOfTables (by omega) (by omega) (by omega)
    q52LinePts q52PtLines q52Col
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gqQ52_perp_eq (p q : Fin 27) : gqQ52.perp p q = q52Col p q :=
  mkFinGQOfTables_perp _ _ _ _ _ _ _ _ _ _ _ _ p q

def gqH34 : FinGQ 45 27 4 2 := gqQ52.dual

-- Purely algebraic `F_2` proof that `H(3, 4) = Q(5, 2).dual` is `AllRegular`!
-- For disjoint lines `L₁ = {a₀, a₁, a₂}` and `L₂ = {b₀, b₁, b₂}` with `aᵢ ⊥ bᵢ`,
-- the 3rd points `{a₀ ⊕ b₀, a₁ ⊕ b₁, a₂ ⊕ b₂}` form a line `L₃ ∈ cl {L₁, L₂}`!
theorem q52_line_xor_any (p q r : Fin 27) (L : Fin 45)
    (hp : gqQ52.inc p L = true) (hq : gqQ52.inc q L = true) (hr : gqQ52.inc r L = true)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    q52Pt r = q52Xor (q52Pt p) (q52Pt q) := by
  have h1 : ∀ (L : Fin 45) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      q52Pt (q52LinePts L k) = q52Xor (q52Pt (q52LinePts L i)) (q52Pt (q52LinePts L j)) := by
    decide
  simp only [gqQ52, mkFinGQOfTables, decide_eq_true_eq] at hp hq hr
  rcases hp with ⟨i, rfl⟩; rcases hq with ⟨j, rfl⟩; rcases hr with ⟨k, rfl⟩
  have hij : i ≠ j := fun h => hpq (by rw [h])
  have hik : i ≠ k := fun h => hpr (by rw [h])
  have hjk : j ≠ k := fun h => hqr (by rw [h])
  exact h1 L i j k hij hik hjk

theorem q52Bilin_xor_both (a0 b0 a1 b1 : Vec6F2)
    (ha : q52Bilin a0 a1 = 0) (hb : q52Bilin b0 b1 = 0)
    (h1 : q52Bilin a0 b1 ≠ 0) (h2 : q52Bilin b0 a1 ≠ 0) :
    q52Bilin (q52Xor a0 b0) (q52Xor a1 b1) = 0 := by
  have hbil : ∀ (u0 u1 v0 v1 : Vec6F2),
      q52Bilin (q52Xor u0 u1) (q52Xor v0 v1) =
      q52Bilin u0 v0 + q52Bilin u0 v1 + q52Bilin u1 v0 + q52Bilin u1 v1 := by
    rintro ⟨a0,a1,a2,a3,a4,a5⟩ ⟨b0,b1,b2,b3,b4,b5⟩ ⟨c0,c1,c2,c3,c4,c5⟩ ⟨d0,d1,d2,d3,d4,d5⟩
    simp only [q52Bilin, q52Xor]
    have hp : ∀ (x y z w : Fin 2), (x + y) * (z + w) = x * z + x * w + y * z + y * w := by decide
    have hsum6 : ∀ (p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 s0 s1 s2 s3 t0 t1 t2 t3 u0 u1 u2 u3 : Fin 2),
        (p0 + p1 + p2 + p3) + (q0 + q1 + q2 + q3) + (r0 + r1 + r2 + r3) +
        (s0 + s1 + s2 + s3) + (t0 + t1 + t2 + t3) + (u0 + u1 + u2 + u3) =
        (p0 + q0 + r0 + s0 + t0 + u0) + (p1 + q1 + r1 + s1 + t1 + u1) +
        (p2 + q2 + r2 + s2 + t2 + u2) + (p3 + q3 + r3 + s3 + t3 + u3) := by
      have ha2 : ∀ (x y z : Fin 2), x + y + z = x + (y + z) := by decide
      have hc2 : ∀ (x y : Fin 2), x + y = y + x := by decide
      intro p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 s0 s1 s2 s3 t0 t1 t2 t3 u0 u1 u2 u3
      -- Use 3-step binary regrouping so `decide` handles tiny arities
      have h2 : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Fin 2),
          (x0 + x1 + x2 + x3) + (y0 + y1 + y2 + y3) =
          (x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) := by decide
      rw [h2 p0 p1 p2 p3 q0 q1 q2 q3, h2 _ _ _ _ r0 r1 r2 r3, h2 _ _ _ _ s0 s1 s2 s3,
          h2 _ _ _ _ t0 t1 t2 t3, h2 _ _ _ _ u0 u1 u2 u3]
    rw [hp, hp, hp, hp, hp, hp, hsum6]
  rw [hbil, ha, hb]
  have hf2 : ∀ (x y : Fin 2), x ≠ 0 → y ≠ 0 → 0 + x + y + 0 = 0 := by decide
  exact hf2 _ _ h1 h2

theorem gqH34_allRegular : gqH34.AllRegular := by
  intro L₁ L₂ hnc
  have hb := gqH34.span_bounds hnc
  have hne12 : L₁ ≠ L₂ := fun h => by subst h; rw [gqH34.perp_refl] at hnc; cases hnc
  -- The 3 points of `L₁` are `a₀, a₁, a₂`, none on `L₂`
  let a0 := q52LinePts L₁ ⟨0, by decide⟩
  let a1 := q52LinePts L₁ ⟨1, by decide⟩
  let a2 := q52LinePts L₁ ⟨2, by decide⟩
  have ha0L1 : gqQ52.inc a0 L₁ = true := by simp only [gqQ52, mkFinGQOfTables, decide_eq_true_eq]; exact ⟨⟨0, by decide⟩, rfl⟩
  have ha1L1 : gqQ52.inc a1 L₁ = true := by simp only [gqQ52, mkFinGQOfTables, decide_eq_true_eq]; exact ⟨⟨1, by decide⟩, rfl⟩
  have ha2L1 : gqQ52.inc a2 L₁ = true := by simp only [gqQ52, mkFinGQOfTables, decide_eq_true_eq]; exact ⟨⟨2, by decide⟩, rfl⟩
  have ha_not_L2 : ∀ p, gqQ52.inc p L₁ = true → gqQ52.inc p L₂ = false := by
    intro p hp1
    cases hp2 : gqQ52.inc p L₂
    · rfl
    · exfalso
      have hcol : gqH34.perp L₁ L₂ = true := by rw [FinGQ.perp_iff]; exact Or.inr ⟨p, hp1, hp2⟩
      rw [hnc] at hcol; cases hcol
  -- Unique projections `b0, b1, b2 ∈ L₂` and transversal lines `T0, T1, T2`
  rcases gqQ52.gq_axiom a0 L₂ (ha_not_L2 a0 ha0L1) with ⟨b0, hb0L2, ⟨T0, ha0T0, hb0T0⟩, huniq0⟩
  rcases gqQ52.gq_axiom a1 L₂ (ha_not_L2 a1 ha1L1) with ⟨b1, hb1L2, ⟨T1, ha1T1, hb1T1⟩, huniq1⟩
  rcases gqQ52.gq_axiom a2 L₂ (ha_not_L2 a2 ha2L1) with ⟨b2, hb2L2, ⟨T2, ha2T2, hb2T2⟩, huniq2⟩
  -- Third point `c0 ∈ T0 \ {a0, b0}` and `c1 ∈ T1 \ {a1, b1}` and `c2 ∈ T2 \ {a2, b2}`
  have hex_third : ∀ (a b : Fin 27) (T : Fin 45), a ≠ b →
      gqQ52.inc a T = true → gqQ52.inc b T = true →
      ∃ c, c ≠ a ∧ c ≠ b ∧ gqQ52.inc c T = true ∧ q52Pt c = q52Xor (q52Pt a) (q52Pt b) := by
    intro a b T hab haT hbT
    have hsub : subS (pairS a b) (gqQ52.lineSet T) := fun u hu => by
      simp only [pairS, decide_eq_true_eq] at hu; rcases hu with rfl | rfl <;> assumption
    have hne : pairS a b ≠ gqQ52.lineSet T := fun h => by
      have hTs : card (gqQ52.lineSet T) = 3 := gqQ52.line_size T
      have hc := congrArg card h; rw [card_pair hab, hTs] at hc; omega
    rcases ssubS_exists ⟨hsub, hne⟩ with ⟨c, hcT, hcP⟩
    have hca : c ≠ a := fun h => by subst h; simp [pairS] at hcP
    have hcb : c ≠ b := fun h => by subst h; simp [pairS] at hcP
    exact ⟨c, hca, hcb, hcT, q52_line_xor_any a b c T haT hbT hcT hab (Ne.symm hca) (Ne.symm hcb)⟩
  have hab0 : a0 ≠ b0 := fun h => by have h1 := ha_not_L2 a0 ha0L1; rw [h, hb0L2] at h1; cases h1
  have hab1 : a1 ≠ b1 := fun h => by have h1 := ha_not_L2 a1 ha1L1; rw [h, hb1L2] at h1; cases h1
  have hab2 : a2 ≠ b2 := fun h => by have h1 := ha_not_L2 a2 ha2L1; rw [h, hb2L2] at h1; cases h1
  rcases hex_third a0 b0 T0 hab0 ha0T0 hb0T0 with ⟨c0, hc0a, hc0b, hc0T0, hc0vec⟩
  rcases hex_third a1 b1 T1 hab1 ha1T1 hb1T1 with ⟨c1, hc1a, hc1b, hc1T1, hc1vec⟩
  rcases hex_third a2 b2 T2 hab2 ha2T2 hb2T2 with ⟨c2, hc2a, hc2b, hc2T2, hc2vec⟩
  -- `a0, a1, a2` are distinct, hence `b0, b1, b2` are distinct!
  have ha01 : a0 ≠ a1 := by
    have h : ∀ L : Fin 45, q52LinePts L ⟨0, by decide⟩ ≠ q52LinePts L ⟨1, by decide⟩ := by decide
    exact h L₁
  have ha02 : a0 ≠ a2 := by
    have h : ∀ L : Fin 45, q52LinePts L ⟨0, by decide⟩ ≠ q52LinePts L ⟨2, by decide⟩ := by decide
    exact h L₁
  have ha12 : a1 ≠ a2 := by
    have h : ∀ L : Fin 45, q52LinePts L ⟨1, by decide⟩ ≠ q52LinePts L ⟨2, by decide⟩ := by decide
    exact h L₁
  have hb01 : b0 ≠ b1 := by
    intro hEq; subst hEq
    -- `b0 ∉ L₁` would be collinear with both `a0` and `a1` on `L₁`, contradicting `gq_axiom`!
    have hb0_not_L1 : gqQ52.inc b0 L₁ = false := by
      cases h : gqQ52.inc b0 L₁
      · rfl
      · exfalso; have := ha_not_L2 b0 h; rw [hb0L2] at this; cases this
    rcases gqQ52.gq_axiom b0 L₁ hb0_not_L1 with ⟨q, _, _, huniq⟩
    have e0 := huniq a0 ha0L1 ⟨T0, hb0T0, ha0T0⟩
    have e1 := huniq a1 ha1L1 ⟨T1, hb1T1, ha1T1⟩
    exact ha01 (e0.trans e1.symm)
  have hb02 : b0 ≠ b2 := by
    intro hEq; subst hEq
    have hb0_not_L1 : gqQ52.inc b0 L₁ = false := by
      cases h : gqQ52.inc b0 L₁
      · rfl
      · exfalso; have := ha_not_L2 b0 h; rw [hb0L2] at this; cases this
    rcases gqQ52.gq_axiom b0 L₁ hb0_not_L1 with ⟨q, _, _, huniq⟩
    exact ha02 ((huniq a0 ha0L1 ⟨T0, hb0T0, ha0T0⟩).trans (huniq a2 ha2L1 ⟨T2, hb2T2, ha2T2⟩).symm)
  have hb12 : b1 ≠ b2 := by
    intro hEq; subst hEq
    have hb1_not_L1 : gqQ52.inc b1 L₁ = false := by
      cases h : gqQ52.inc b1 L₁
      · rfl
      · exfalso; have := ha_not_L2 b1 h; rw [hb1L2] at this; cases this
    rcases gqQ52.gq_axiom b1 L₁ hb1_not_L1 with ⟨q, _, _, huniq⟩
    exact ha12 ((huniq a1 ha1L1 ⟨T1, hb1T1, ha1T1⟩).trans (huniq a2 ha2L1 ⟨T2, hb2T2, ha2T2⟩).symm)
  -- Check `q52Bilin (q52Pt c0) (q52Pt c1) = 0` via our 5-line `F_2` identity!
  have ha01_b : q52Bilin (q52Pt a0) (q52Pt a1) = 0 := by
    have hp : gqQ52.perp a0 a1 = true := by rw [FinGQ.perp_iff]; exact Or.inr ⟨L₁, ha0L1, ha1L1⟩
    rw [gqQ52_perp_eq, q52Col, decide_eq_true_eq] at hp; exact hp
  have hb01_b : q52Bilin (q52Pt b0) (q52Pt b1) = 0 := by
    have hp : gqQ52.perp b0 b1 = true := by rw [FinGQ.perp_iff]; exact Or.inr ⟨L₂, hb0L2, hb1L2⟩
    rw [gqQ52_perp_eq, q52Col, decide_eq_true_eq] at hp; exact hp
  have ha0b1_ne : q52Bilin (q52Pt a0) (q52Pt b1) ≠ 0 := by
    intro h0
    have hp : gqQ52.perp a0 b1 = true := by rw [gqQ52_perp_eq, q52Col, decide_eq_true_eq]; exact h0
    rw [FinGQ.perp_iff] at hp
    rcases hp with hEq | ⟨M, h1, h2⟩
    · rw [hEq] at ha0L1; have := ha_not_L2 b1 ha0L1; rw [hb1L2] at this; cases this
    · exact hb01 (huniq0 b1 hb1L2 ⟨M, h1, h2⟩).symm
  have hb0a1_ne : q52Bilin (q52Pt b0) (q52Pt a1) ≠ 0 := by
    intro h0
    have hp : gqQ52.perp b0 a1 = true := by rw [gqQ52_perp_eq, q52Col, decide_eq_true_eq]; exact h0
    rw [gqQ52.perp_symm, FinGQ.perp_iff] at hp
    rcases hp with hEq | ⟨M, h1, h2⟩
    · rw [hEq] at ha1L1; have := ha_not_L2 b0 ha1L1; rw [hb0L2] at this; cases this
    · exact hb01 (huniq1 b0 hb0L2 ⟨M, h1, h2⟩)
  have hc01_b : q52Bilin (q52Pt c0) (q52Pt c1) = 0 := by
    rw [hc0vec, hc1vec]; exact q52Bilin_xor_both _ _ _ _ ha01_b hb01_b ha0b1_ne hb0a1_ne
  have hc01_perp : gqQ52.perp c0 c1 = true := by
    rw [gqQ52_perp_eq, q52Col, decide_eq_true_eq]; exact hc01_b
  -- `c0 ≠ c1` (otherwise `T0` and `T1` meet at `c0`, making a triangle or sharing `a0, a1`?)
  have hc01_ne : c0 ≠ c1 := by
    intro hEq; subst hEq
    -- `c0` lies on both `T0` (with `a0 ∈ L₁`) and `T1` (with `a1 ∈ L₁`), and `c0 ∉ L₁`!
    have hc0_not_L1 : gqQ52.inc c0 L₁ = false := by
      cases h : gqQ52.inc c0 L₁
      · rfl
      · exfalso
        have hT0L1 : T0 = L₁ := gqQ52.unique_line a0 c0 T0 L₁ (Ne.symm hc0a) ha0T0 hc0T0 ha0L1 h
        subst hT0L1; have := ha_not_L2 b0 hb0T0; rw [hb0L2] at this; cases this
    rcases gqQ52.gq_axiom c0 L₁ hc0_not_L1 with ⟨q, _, _, huniq⟩
    exact ha01 ((huniq a0 ha0L1 ⟨T0, hc0T0, ha0T0⟩).trans (huniq a1 ha1L1 ⟨T1, hc1T1, ha1T1⟩).symm)
  rw [FinGQ.perp_iff] at hc01_perp
  rcases hc01_perp with hEq | ⟨L₃, hc0L3, hc1L3⟩
  · exact absurd hEq hc01_ne
  · -- Show `c2 ∈ L₃` (since `q52Pt c2 = q52Xor (q52Pt c0) (q52Pt c1)`!)
    have hc2L3 : gqQ52.inc c2 L₃ = true := by
      rcases hex_third c0 c1 L₃ hc01_ne hc0L3 hc1L3 with ⟨c2', _, _, hc2'L3, hc2'vec⟩
      have hvec_eq : q52Pt c2' = q52Pt c2 := by
        rw [hc2'vec, hc0vec, hc1vec, hc2vec]
        have ha2v := q52_line_xor_any a0 a1 a2 L₁ ha0L1 ha1L1 ha2L1 ha01 ha02 ha12
        have hb2v := q52_line_xor_any b0 b1 b2 L₂ hb0L2 hb1L2 hb2L2 hb01 hb02 hb12
        rw [ha2v, hb2v]
        rcases q52Pt a0 with ⟨p0,p1,p2,p3,p4,p5⟩; rcases q52Pt a1 with ⟨q0,q1,q2,q3,q4,q5⟩
        rcases q52Pt b0 with ⟨r0,r1,r2,r3,r4,r5⟩; rcases q52Pt b1 with ⟨s0,s1,s2,s3,s4,s5⟩
        have h4 : ∀ (x y z w : Fin 2), (x + z) + (y + w) = (x + y) + (z + w) := by decide
        simp only [q52Xor, h4]
      have hinj : ∀ p q : Fin 27, q52Pt p = q52Pt q → p = q := by decide
      rw [← hinj c2' c2 hvec_eq]; exact hc2'L3
    -- `L₃ ≠ L₁`, `L₃ ≠ L₂`, and `L₃` meets every transversal `M ∈ {L₁, L₂}⊥` (the ONLY transversals are `T0, T1, T2`!)
    have hL3_ne1 : L₃ ≠ L₁ := fun h => by
      subst h
      have hT0L1 : T0 = L₃ := gqQ52.unique_line a0 c0 T0 L₃ (Ne.symm hc0a) ha0T0 hc0T0 ha0L1 hc0L3
      subst hT0L1; have := ha_not_L2 b0 hb0T0; rw [hb0L2] at this; cases this
    have hL3_ne2 : L₃ ≠ L₂ := fun h => by
      subst h
      have hT0L2 : T0 = L₃ := gqQ52.unique_line b0 c0 T0 L₃ (Ne.symm hc0b) hb0T0 hc0T0 hb0L2 hc0L3
      subst hT0L2; have := ha_not_L2 a0 ha0L1; rw [ha0T0] at this; cases this
    have hL3_in : gqH34.toSymCtx.cl (pairS L₁ L₂) L₃ = true := by
      rw [SymCtx.cl, SymCtx.perpOf_iff]
      intro M hMT
      have hM1 : gqH34.perp L₁ M = true := (SymCtx.perpOf_iff _ _ _).mp hMT L₁ (by simp [pairS])
      have hM2 : gqH34.perp L₂ M = true := (SymCtx.perpOf_iff _ _ _).mp hMT L₂ (by simp [pairS])
      have hMne1 : M ≠ L₁ := fun h => by subst h; rw [gqH34.perp_symm, hnc] at hM2; cases hM2
      have hMne2 : M ≠ L₂ := fun h => by subst h; rw [hnc] at hM1; cases hM1
      rw [FinGQ.perp_iff] at hM1 hM2
      rcases hM1 with hEq | ⟨p, hp1, hpM⟩
      · exact absurd hEq.symm hMne1
      rcases hM2 with hEq | ⟨q, hq2, hqM⟩
      · exact absurd hEq.symm hMne2
      -- `p ∈ L₁` must be `a0`, `a1`, or `a2`!
      have hp_cases : p = a0 ∨ p = a1 ∨ p = a2 := by
        simp only [gqH34, FinGQ.dual, gqQ52, mkFinGQOfTables, decide_eq_true_eq] at hp1
        rcases hp1 with ⟨i, rfl⟩
        match i with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      have hM_eq : M = T0 ∨ M = T1 ∨ M = T2 := by
        rcases hp_cases with rfl | rfl | rfl
        · left
          have hqb0 : q = b0 := huniq0 q hq2 ⟨M, hpM, hqM⟩
          subst hqb0; exact gqQ52.unique_line a0 q M T0 hab0 hpM hqM ha0T0 hb0T0
        · right; left
          have hqb1 : q = b1 := huniq1 q hq2 ⟨M, hpM, hqM⟩
          subst hqb1; exact gqQ52.unique_line a1 q M T1 hab1 hpM hqM ha1T1 hb1T1
        · right; right
          have hqb2 : q = b2 := huniq2 q hq2 ⟨M, hpM, hqM⟩
          subst hqb2; exact gqQ52.unique_line a2 q M T2 hab2 hpM hqM ha2T2 hb2T2
      simp only [FinGQ.toSymCtx, FinGQ.perp_iff]
      right
      rcases hM_eq with rfl | rfl | rfl
      · exact ⟨c0, hc0T0, hc0L3⟩
      · exact ⟨c1, hc1T1, hc1L3⟩
      · exact ⟨c2, hc2T2, hc2L3⟩
    have hsub : subS (tripleS L₁ L₂ L₃) (gqH34.toSymCtx.cl (pairS L₁ L₂)) := fun a ha => by
      simp only [tripleS, decide_eq_true_eq] at ha
      rcases ha with ha | ha | ha
      · rw [ha]; exact gqH34.toSymCtx.sub_cl (pairS L₁ L₂) L₁ (by simp [pairS])
      · rw [ha]; exact gqH34.toSymCtx.sub_cl (pairS L₁ L₂) L₂ (by simp [pairS])
      · rw [ha]; exact hL3_in
    have hge := card_le_of_sub hsub
    rw [card_triple hne12 (Ne.symm hL3_ne1) (Ne.symm hL3_ne2)] at hge
    omega

-- ============================================================================
-- Theorem 9: Extremal `GQ(s, s²)` Height ≥ 6 & `Q(5, 2)` vs `H(3, 4)` Duality Fracture
-- ============================================================================

theorem gq_extremal_s_sq_height_six_and_q52_h34_duality :
    -- (1) Universal Bose–Shrikhande height ≥ 6 & non-gradedness for ALL `GQ(s, s²)` (`s ≥ 2`)
    (∀ {v b s : Nat} (Q : FinGQ v b s (s * s)), 2 ≤ s →
      (∀ x y z, Q.IsTriad x y z → card (Q.toSymCtx.perpOf (tripleS x y z)) = s + 1) ∧
      (∃ ch, Q.toSymCtx.StrictChain 6 ch) ∧
      ¬ Q.toSymCtx.IsGraded) ∧
    -- (2) Concrete point-line duality fracture: `Q(5, 2)` (`27` pts) vs `H(3, 4) = Q(5, 2).dual` (`45` pts)
    (gqQ52.toSymCtx.HasHeight 6 ∧ ¬ gqQ52.toSymCtx.IsGraded ∧ ¬ gqQ52.toSymCtx.IsModular ∧
     gqQ52.toSymCtx.HasConceptCount 1253 ∧
     gqH34.toSymCtx.HasHeight 4 ∧ gqH34.toSymCtx.IsGraded ∧ ¬ gqH34.toSymCtx.IsModular ∧
     (∀ x y, gqH34.IsRegularPair x y →
       (card (gqH34.exteriorOf (gqH34.toSymCtx.perpOf (pairS x y))) : Int) = 12) ∧
     gqH34.toSymCtx.HasConceptCount 359) := by
  have hQ52 := gqQ52.gq24_exact_height_six_and_count
  have hH34_h4 := (gqH34.gq_regular_iff_height_four_iff_graded).1.mp gqH34_allRegular
  have hH34_gr := (gqH34.gq_regular_iff_height_four_iff_graded).2.mp hH34_h4
  have hH34_nmod : ¬ gqH34.toSymCtx.IsModular := by
    intro hmod
    have h := (gqH34.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mp
      ((gqH34.gq_modular_iff_semimodular_iff_regular_zero_defect).1.mp hmod)
    rcases h.2 with h1 | h2 <;> omega
  have hH34_def : ∀ x y, gqH34.IsRegularPair x y →
      (card (gqH34.exteriorOf (gqH34.toSymCtx.perpOf (pairS x y))) : Int) = 12 := by
    intro x y hreg
    have h := ((gqH34.gq_exterior_defect_identity_and_payne_thas_bound).1 x y hreg).1
    rw [h]; decide
  have hH34_cnt : gqH34.toSymCtx.HasConceptCount 359 := by
    rcases gqH34.toSymCtx.hasConceptCount_exists with ⟨M, hM⟩
    have hMeq := (gqH34.gq_concept_count_lower_bound_and_equality hM).2.mpr gqH34_allRegular
    have hM359 : M = 359 := by omega
    rwa [hM359] at hM
  refine ⟨?_, hQ52.2.2.1, hQ52.2.2.2.1, hQ52.2.2.2.2.1, hQ52.2.2.2.2.2,
          hH34_h4, hH34_gr, hH34_nmod, hH34_def, hH34_cnt⟩
  intro v b s Q hs2
  refine ⟨fun _ _ _ ht => Q.bose_shrikhande_triad_centers hs2 ht,
          Q.extremal_strictChain6 hs2, ?_⟩
  intro hgr
  have h4 := (Q.gq_regular_iff_height_four_iff_graded).2.mpr hgr
  rcases Q.extremal_strictChain6 hs2 with ⟨ch6, hch6⟩
  have hle := h4.2 6 ch6 hch6; omega

-- ============================================================================
-- Section 9: Non-GQ Strongly Regular Sharp Failure Boundaries (Theorem 10)
-- ============================================================================
-- We separate the GQ concept-lattice theory from general strongly regular
-- graphs on three sharp fronts:
--   (1) Cospectral `SRG(16, 6, 2, 2)` separation:
--       `GQ(3, 1)` (`gridGQ 3`) has height 4, is graded, non-modular (defect 4),
--       with `114` concepts; the cospectral non-GQ Shrikhande graph has maximal
--       chains of both length `4` and length `6` (hence `¬ HasHeight 4`,
--       `¬ HasHeight 5`, `¬ IsGraded`).
--   (2) Triangular graph `T(5)` (`SRG(10, 6, 3, 4)`):
--       non-GQ SRG whose concept lattice is *graded* of *height 6* (breaking the
--       GQ theorem `IsGraded ↔ HasHeight 4`) with exact count `187`.
--   (3) Petersen graph (`SRG(10, 3, 0, 1)`):
--       non-GQ SRG whose concept lattice is *graded* of *height 4* with exact
--       count `37` (showing height-4 gradedness does not characterize GQs among
--       all SRGs).

theorem exists_mem_diff_of_ssub {v : Nat} {A B : SetF v} (h : ssubS A B) :
    ∃ x : Fin v, B x = true ∧ A x = false :=
  Classical.byContradiction fun hno => h.2 (subS_antisymm h.1 fun x hxB => by
    cases hAx : A x
    · exact False.elim (hno ⟨x, hxB, hAx⟩)
    · rfl)

theorem SymCtx.covers_of_cl_insert {v : Nat} (K : SymCtx v) {C D : SetF v}
    (hC : K.IsConcept C) (hD : K.IsConcept D) (hss : ssubS C D)
    (hins : ∀ x : Fin v, D x = true → C x = false → K.cl (unionS C (singleS x)) = D) :
    K.Covers C D := by
  refine ⟨hC, hD, hss, fun E hE hCE hED => ?_⟩
  by_cases hEq : E = C
  · exact Or.inl hEq
  · right
    have hssCE : ssubS C E := ⟨hCE, fun h => hEq h.symm⟩
    rcases exists_mem_diff_of_ssub hssCE with ⟨x, hxE, hxC⟩
    have hxD : D x = true := hED x hxE
    have hsub : subS (unionS C (singleS x)) E := fun z hz => by
      rcases Bool.or_eq_true .. |>.mp hz with hz | hz
      · exact hCE z hz
      · simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hxE
    have hDE : subS D E := by
      rw [← hins x hxD hxC, ← hE]
      exact K.cl_mono hsub
    exact subS_antisymm hED hDE

theorem SymCtx.graded_and_height_of_rank {v : Nat} (K : SymCtx v) (H : Nat)
    (r : SetF v → Nat)
    (hbot : r (K.cl emptyS) = 0)
    (htop : r fullS = H)
    (hcov : ∀ C D, K.Covers C D → r D = r C + 1) :
    K.HasHeight H ∧ K.IsGraded := by
  have hlen : ∀ k ch, K.MaximalChain k ch → k = H := by
    intro k ch hch
    have hstep : ∀ i : Fin (k + 1), r (ch i) = i.val := by
      intro ⟨idx, hidx⟩
      induction idx with
      | zero =>
        change r (ch ⟨0, Nat.zero_lt_succ k⟩) = 0
        rw [hch.2.1, hbot]
      | succ m ih =>
        have hm : m < k := Nat.lt_of_succ_lt_succ hidx
        have hc := hcov _ _ (hch.2.2.2 ⟨m, hm⟩)
        rw [hc, ih (Nat.lt_succ_of_lt hm)]
    have hk := hstep ⟨k, Nat.lt_succ_self k⟩
    rw [hch.2.2.1, htop] at hk
    exact hk.symm
  have hgr : K.IsGraded := fun k₁ ch₁ k₂ ch₂ h1 h2 => by
    rw [hlen k₁ ch₁ h1, hlen k₂ ch₂ h2]
  have hhi : K.HasHeight H := by
    constructor
    · have h0 : K.StrictChain 0 (fun _ => fullS) := ⟨fun _ => K.isConcept_full, fun i => Fin.elim0 i⟩
      rcases K.exists_maximalChain_ge_of_strictChain 0 _ h0 with ⟨m, ch', _, hm⟩
      have hmH : m = H := hlen m ch' hm
      subst hmH
      exact ⟨ch', hm.1, fun i => (hm.2.2.2 i).2.2.1⟩
    · intro k ch hch
      rcases K.exists_maximalChain_ge_of_strictChain k ch hch with ⟨m, ch', hkm, hm⟩
      rw [hlen m ch' hm] at hkm
      exact hkm
  exact ⟨hhi, hgr⟩

def checkRange (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && checkRange P n

theorem checkRange_true {P : Nat → Bool} :
    ∀ n, checkRange P n = true → ∀ i, i < n → P i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkRange_true n h.2 i (by omega)

def checkRange32x32 (P : Nat → Bool) : Bool :=
  checkRange (fun a => checkRange (fun b => P (32 * a + b)) 32) 32

theorem checkRange32x32_true {P : Nat → Bool}
    (h : checkRange32x32 P = true) : ∀ m, m < 1024 → P m = true := by
  intro m hm
  have ha : m / 32 < 32 := by omega
  have hb : m % 32 < 32 := by omega
  have h1 := checkRange_true 32 h (m / 32) ha
  have h2 := checkRange_true 32 h1 (m % 32) hb
  have heq : 32 * (m / 32) + m % 32 = m := by omega
  rwa [heq] at h2

-- Part 9.1: Shrikhande graph (`SRG(16, 6, 2, 2)`)

def shrikRel (a b : Fin 16) : Bool :=
  if a == b then true
  else
    let di := (a.val / 4 + 4 - b.val / 4) % 4
    let dj := (a.val % 4 + 4 - b.val % 4) % 4
    (di == 1 && dj == 0) || (di == 3 && dj == 0) ||
    (di == 0 && dj == 1) || (di == 0 && dj == 3) ||
    (di == 1 && dj == 1) || (di == 3 && dj == 3)

def shrikCtx : SymCtx 16 where
  perp := shrikRel
  refl := by decide
  symm := by decide

theorem shrikCtx_isSRG : shrikCtx.IsSRG 6 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

def setFOfList16 (l : List Nat) : SetF 16 :=
  fun x => l.any (fun a => a == x.val)

def shrikCh4 : Fin 5 → SetF 16
  | ⟨0, _⟩ => emptyS
  | ⟨1, _⟩ => setFOfList16 [12]
  | ⟨2, _⟩ => setFOfList16 [6, 12]
  | ⟨3, _⟩ => setFOfList16 [0, 1, 2, 5, 6, 12, 13]
  | ⟨_, _⟩ => fullS

def shrikCh6 : Fin 7 → SetF 16
  | ⟨0, _⟩ => emptyS
  | ⟨1, _⟩ => setFOfList16 [12]
  | ⟨2, _⟩ => setFOfList16 [0, 12]
  | ⟨3, _⟩ => setFOfList16 [0, 12, 15]
  | ⟨4, _⟩ => setFOfList16 [0, 3, 12, 15]
  | ⟨5, _⟩ => setFOfList16 [0, 3, 10, 11, 12, 14, 15]
  | ⟨_, _⟩ => fullS

theorem shrikCtx_cl_empty : shrikCtx.cl emptyS = emptyS := by
  apply setF_ext; decide

theorem shrikCh4_maximal : shrikCtx.MaximalChain 4 shrikCh4 := by
  have hconc : ∀ i : Fin 5, shrikCtx.IsConcept (shrikCh4 i) := by
    intro i; apply setF_ext; revert i; decide
  have hss : ∀ i : Fin 4, ssubS (shrikCh4 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (shrikCh4 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro x hx; revert i x hx; decide
    · intro hEq
      have hne : ∀ j : Fin 4, ∃ x : Fin 16,
          shrikCh4 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ x ≠
          shrikCh4 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ x := by decide
      rcases hne i with ⟨x, hx⟩
      exact hx (congrFun hEq x)
  have hins : ∀ (i : Fin 4) (x : Fin 16),
      shrikCh4 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ x = true →
      shrikCh4 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x = false →
      shrikCtx.cl (unionS (shrikCh4 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (singleS x)) =
      shrikCh4 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
    intro i x hx1 hx0; apply setF_ext; revert i x hx1 hx0; decide
  refine ⟨hconc, shrikCtx_cl_empty.symm, rfl, fun i =>
    shrikCtx.covers_of_cl_insert (hconc _) (hconc _) (hss i) (hins i)⟩

theorem shrikCh6_maximal : shrikCtx.MaximalChain 6 shrikCh6 := by
  have hconc : ∀ i : Fin 7, shrikCtx.IsConcept (shrikCh6 i) := by
    intro i; apply setF_ext; revert i; decide
  have hss : ∀ i : Fin 6, ssubS (shrikCh6 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (shrikCh6 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro x hx; revert i x hx; decide
    · intro hEq
      have hne : ∀ j : Fin 6, ∃ x : Fin 16,
          shrikCh6 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ x ≠
          shrikCh6 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ x := by decide
      rcases hne i with ⟨x, hx⟩
      exact hx (congrFun hEq x)
  have hins : ∀ (i : Fin 6) (x : Fin 16),
      shrikCh6 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ x = true →
      shrikCh6 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x = false →
      shrikCtx.cl (unionS (shrikCh6 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (singleS x)) =
      shrikCh6 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
    intro i x hx1 hx0; apply setF_ext; revert i x hx1 hx0; decide
  refine ⟨hconc, shrikCtx_cl_empty.symm, rfl, fun i =>
    shrikCtx.covers_of_cl_insert (hconc _) (hconc _) (hss i) (hins i)⟩

-- Part 9.2: Bitmask bridge for `v = 10` (`SetF 10 ↔ Fin 1024`)

def bitMaskRec : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (cond (f ⟨0, Nat.zero_lt_succ k⟩) 1 0) +
                2 * bitMaskRec k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem bitMaskRec_lt : ∀ (k : Nat) (f : Fin k → Bool), bitMaskRec k f < 2 ^ k
  | 0, _ => by simp [bitMaskRec]
  | k + 1, f => by
    simp only [bitMaskRec]
    have ih := bitMaskRec_lt k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have h0 : (cond (f ⟨0, Nat.zero_lt_succ k⟩) 1 0) ≤ 1 := by
      cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem testBit_bitMaskRec : ∀ (k : Nat) (f : Fin k → Bool) (i : Fin k),
    Nat.testBit (bitMaskRec k f) i.val = f i
  | 0, _, i => Fin.elim0 i
  | k + 1, f, ⟨0, _⟩ => by
    simp only [bitMaskRec, Nat.testBit_zero]
    cases h : f ⟨0, Nat.zero_lt_succ k⟩ <;> simp [Nat.add_mod]
  | k + 1, f, ⟨j + 1, hj⟩ => by
    simp only [bitMaskRec, Nat.testBit_succ]
    have hdiv : ((cond (f ⟨0, Nat.zero_lt_succ k⟩) 1 0) +
        2 * bitMaskRec k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) / 2 =
        bitMaskRec k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      cases f ⟨0, Nat.zero_lt_succ k⟩
      · simp
      · simp; omega
    rw [hdiv]
    exact testBit_bitMaskRec k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem bitMaskRec_testBit : ∀ (k : Nat) (m : Nat), m < 2 ^ k →
    bitMaskRec k (fun i => Nat.testBit m i.val) = m
  | 0, m, hm => by simp [bitMaskRec]; omega
  | k + 1, m, hm => by
    simp only [bitMaskRec, Nat.testBit_zero, Nat.testBit_succ]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have ih := bitMaskRec_testBit k (m / 2) (by omega)
    rw [ih]
    have hmod : (cond (decide (m % 2 = 1)) 1 0) = m % 2 := by
      by_cases h : m % 2 = 1
      · simp [h]
      · simp [h]; omega
    rw [hmod]; omega

def setFToMask10 (A : SetF 10) : Fin 1024 :=
  ⟨bitMaskRec 10 A, bitMaskRec_lt 10 A⟩

def maskToSetF10 (m : Nat) : SetF 10 :=
  fun i => Nat.testBit m i.val

theorem maskToSetF10_setFToMask10 (A : SetF 10) :
    maskToSetF10 (setFToMask10 A).val = A :=
  funext (fun i => testBit_bitMaskRec 10 A i)

theorem setFToMask10_maskToSetF10 (m : Fin 1024) :
    setFToMask10 (maskToSetF10 m.val) = m :=
  Fin.ext (bitMaskRec_testBit 10 m.val m.isLt)

def perpMask10Aux (row : Fin 10 → Nat) (m : Nat) : (k : Nat) → k ≤ 10 → Nat
  | 0, _ => 1023
  | k + 1, hk =>
    let prev := perpMask10Aux row m k (Nat.le_of_lt hk)
    if Nat.testBit m k then prev &&& row ⟨k, hk⟩ else prev

def perpMask10 (row : Fin 10 → Nat) (m : Nat) : Nat :=
  perpMask10Aux row m 10 (Nat.le_refl 10)

theorem perpMask10Aux_lt (row : Fin 10 → Nat) (hrow : ∀ j, row j < 1024) (m : Nat) :
    ∀ k (hk : k ≤ 10), perpMask10Aux row m k hk < 1024
  | 0, _ => by simp [perpMask10Aux]
  | k + 1, hk => by
    simp only [perpMask10Aux]
    split
    · have h1 := perpMask10Aux_lt row hrow m k (Nat.le_of_lt hk)
      exact Nat.lt_of_le_of_lt Nat.and_le_left h1
    · exact perpMask10Aux_lt row hrow m k (Nat.le_of_lt hk)

theorem testBit_perpMask10Aux (row : Fin 10 → Nat) (m : Nat) (i : Fin 10) :
    ∀ k (hk : k ≤ 10),
      Nat.testBit (perpMask10Aux row m k hk) i.val =
      decide (∀ j : Fin 10, j.val < k → Nat.testBit m j.val = true → Nat.testBit (row j) i.val = true)
  | 0, _ => by
    have h1023 : ∀ x : Fin 10, Nat.testBit 1023 x.val = true := by decide
    simp only [perpMask10Aux, h1023 i]
    symm; simp
  | k + 1, hk => by
    simp only [perpMask10Aux]
    have ih := testBit_perpMask10Aux row m i k (Nat.le_of_lt hk)
    cases hmk : Nat.testBit m k
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      apply decide_eq_decide.mpr
      constructor
      · intro h j hj hmj
        by_cases hjk : j.val = k
        · rw [hjk, hmk] at hmj; cases hmj
        · exact h j (by omega) hmj
      · intro h j hj hmj; exact h j (by omega) hmj
    · simp only [↓reduceIte, Nat.testBit_and, ih]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ j hj hmj
        by_cases hjk : j.val = k
        · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hjeq; exact h2
        · exact h1 j (by omega) hmj
      · intro h
        exact ⟨fun j hj hmj => h j (by omega) hmj, h ⟨k, hk⟩ (Nat.lt_succ_self k) hmk⟩

theorem perpMask10_spec (K : SymCtx 10) (row : Fin 10 → Nat)
    (hrow : ∀ j i : Fin 10, Nat.testBit (row j) i.val = K.perp j i) (m : Nat) :
    maskToSetF10 (perpMask10 row m) = K.perpOf (maskToSetF10 m) := by
  funext i
  simp only [maskToSetF10, perpMask10, testBit_perpMask10Aux row m i 10 (Nat.le_refl 10), SymCtx.perpOf]
  apply decide_eq_decide.mpr
  constructor
  · intro h j hmj; rw [← hrow j i]; exact h j j.isLt hmj
  · intro h j _ hmj; rw [hrow j i]; exact h j hmj

def clMask10 (row : Fin 10 → Nat) (m : Nat) : Nat :=
  perpMask10 row (perpMask10 row m)

theorem clMask10_lt (row : Fin 10 → Nat) (hrow : ∀ j, row j < 1024) (m : Nat) :
    clMask10 row m < 1024 :=
  perpMask10Aux_lt row hrow _ 10 (Nat.le_refl 10)

theorem clMask10_spec (K : SymCtx 10) (row : Fin 10 → Nat)
    (hrow : ∀ j i : Fin 10, Nat.testBit (row j) i.val = K.perp j i) (m : Nat) :
    maskToSetF10 (clMask10 row m) = K.cl (maskToSetF10 m) := by
  rw [clMask10, perpMask10_spec K row hrow, perpMask10_spec K row hrow, SymCtx.cl]

theorem isConcept_iff_clMask10 (K : SymCtx 10) (row : Fin 10 → Nat)
    (hrow_lt : ∀ j, row j < 1024)
    (hrow : ∀ j i : Fin 10, Nat.testBit (row j) i.val = K.perp j i)
    (C : SetF 10) :
    K.IsConcept C ↔ (clMask10 row (setFToMask10 C).val == (setFToMask10 C).val) = true := by
  simp only [SymCtx.IsConcept, beq_iff_eq]
  constructor
  · intro hC
    have h1 : maskToSetF10 (clMask10 row (setFToMask10 C).val) = C := by
      rw [clMask10_spec K row hrow, maskToSetF10_setFToMask10, hC]
    have h2 := congrArg (fun S => (setFToMask10 S).val) h1
    have hlt := clMask10_lt row hrow_lt (setFToMask10 C).val
    have h3 : (setFToMask10 (maskToSetF10 (clMask10 row (setFToMask10 C).val))).val =
        clMask10 row (setFToMask10 C).val :=
      congrArg Fin.val (setFToMask10_maskToSetF10 ⟨clMask10 row (setFToMask10 C).val, hlt⟩)
    rw [h3] at h2
    exact h2
  · intro hEq
    have h1 := clMask10_spec K row hrow (setFToMask10 C).val
    rw [hEq, maskToSetF10_setFToMask10] at h1
    exact h1.symm

def blockMasks32 (row : Fin 10 → Nat) (a : Fin 32) : List (Fin 1024) :=
  ((List.finRange 32).map (fun b => (⟨32 * a.val + b.val, by omega⟩ : Fin 1024))).filter
    (fun m => clMask10 row m.val == m.val)

theorem length_flatMap_eq_listSum {α β : Type} (f : α → List β) (l : List α) :
    (l.flatMap f).length = listSum (fun a => (f a).length) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, listSum, ih]

theorem nodup_flatMap_disjoint {α β : Type} {f : α → List β} {l : List α}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    apply nodup_append_disjoint (hf a (List.mem_cons_self ..))
    · exact ih hnd.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc)
    · intro x hxa hxt
      rw [List.mem_flatMap] at hxt
      rcases hxt with ⟨b, hbt, hxb⟩
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hbt)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt) hab x hxa hxb

theorem hasConceptCount_of_rowMask10 (K : SymCtx 10) (row : Fin 10 → Nat)
    (hrow_lt : ∀ j, row j < 1024)
    (hrow : ∀ j i : Fin 10, Nat.testBit (row j) i.val = K.perp j i)
    (N : Nat)
    (hlen : listSum (fun a => (blockMasks32 row a).length) (List.finRange 32) = N) :
    K.HasConceptCount N := by
  let ml := (List.finRange 32).flatMap (blockMasks32 row)
  let L := ml.map (fun m => maskToSetF10 m.val)
  have hml_nd : ml.Nodup := by
    apply nodup_flatMap_disjoint (List.nodup_finRange 32)
    · intro a _
      apply List.Pairwise.filter
      apply nodup_map_inj (List.nodup_finRange 32)
      intro b₁ _ b₂ _ hEq
      have hv := congrArg Fin.val hEq; dsimp only at hv; apply Fin.ext; omega
    · intro a _ b _ hab x hxa hxb
      simp only [blockMasks32, List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hxa hxb
      rcases hxa.1 with ⟨b₁, hb₁⟩
      rcases hxb.1 with ⟨b₂, hb₂⟩
      have hv1 := congrArg Fin.val hb₁
      have hv2 := congrArg Fin.val hb₂
      dsimp only at hv1 hv2
      have ha_eq : a = b := Fin.ext (by omega)
      exact hab ha_eq
  refine ⟨L, ?_, ?_, fun C => ?_⟩
  · apply nodup_map_inj hml_nd
    intro m₁ _ m₂ _ hEq
    have h1 := congrArg setFToMask10 hEq
    rw [setFToMask10_maskToSetF10, setFToMask10_maskToSetF10] at h1
    exact h1
  · simp only [L, List.length_map, ml, length_flatMap_eq_listSum, hlen]
  · simp only [L, List.mem_map, ml, List.mem_flatMap, List.mem_finRange, true_and,
      blockMasks32, List.mem_filter]
    constructor
    · rintro ⟨m, ⟨a, ⟨b, _⟩, hm⟩, rfl⟩
      rw [isConcept_iff_clMask10 K row hrow_lt hrow, setFToMask10_maskToSetF10]
      exact hm
    · intro hC
      let m := setFToMask10 C
      refine ⟨m, ⟨⟨m.val / 32, by omega⟩, ⟨⟨m.val % 32, by omega⟩, ?_⟩,
        (isConcept_iff_clMask10 K row hrow_lt hrow C).mp hC⟩, maskToSetF10_setFToMask10 C⟩
      apply Fin.ext; dsimp only; omega

def coverStepOk10 (row : Fin 10 → Nat) (rankM : Nat → Nat) (m : Nat) : Bool :=
  if clMask10 row m == m then
    (List.finRange 10).all fun x =>
      if !Nat.testBit m x.val then
        let d := clMask10 row (m ||| (1 <<< x.val))
        let isCov := (List.finRange 10).all fun y =>
          if Nat.testBit d y.val && !Nat.testBit m y.val then
            clMask10 row (m ||| (1 <<< y.val)) == d
          else true
        !isCov || (rankM d == rankM m + 1)
      else true
  else true

theorem covers_rank_step_of_mask10 (K : SymCtx 10) (row : Fin 10 → Nat)
    (hrow_lt : ∀ j, row j < 1024)
    (hrow : ∀ j i : Fin 10, Nat.testBit (row j) i.val = K.perp j i)
    (rankM : Nat → Nat)
    (hok : checkRange32x32 (coverStepOk10 row rankM) = true) :
    ∀ C D, K.Covers C D →
      rankM (setFToMask10 D).val = rankM (setFToMask10 C).val + 1 := by
  intro C D hcov
  rcases hcov with ⟨hC, hD, hss, hmid⟩
  rcases exists_mem_diff_of_ssub hss with ⟨x, hxD, hxC⟩
  have hins_eq : ∀ y : Fin 10, D y = true → C y = false →
      K.cl (unionS C (singleS y)) = D := by
    intro y hyD hyC
    have hsub1 : subS C (K.cl (unionS C (singleS y))) :=
      subS_trans (fun z hz => Bool.or_eq_true .. |>.mpr (Or.inl hz)) (K.sub_cl _)
    have hsub2 : subS (K.cl (unionS C (singleS y))) D := by
      rw [← hD]
      apply K.cl_mono
      intro z hz
      rcases Bool.or_eq_true .. |>.mp hz with hz | hz
      · exact hss.1 z hz
      · simp only [singleS, decide_eq_true_eq] at hz; subst hz; exact hyD
    rcases hmid _ (K.isConcept_cl _) hsub1 hsub2 with hEq | hEq
    · have hycl : K.cl (unionS C (singleS y)) y = true :=
        K.sub_cl _ y (Bool.or_eq_true .. |>.mpr (Or.inr (by simp [singleS])))
      rw [hEq, hyC] at hycl; cases hycl
    · exact hEq
  let m := (setFToMask10 C).val
  have hm_lt : m < 1024 := (setFToMask10 C).isLt
  have hcl_or : ∀ y : Fin 10,
      clMask10 row (m ||| (1 <<< y.val)) = (setFToMask10 (K.cl (unionS C (singleS y)))).val := by
    intro y
    have hset : maskToSetF10 (m ||| (1 <<< y.val)) = unionS C (singleS y) := by
      apply setF_ext; intro z
      simp only [maskToSetF10, Nat.testBit_or, unionS, singleS]
      have hm_z : Nat.testBit m z.val = C z := testBit_bitMaskRec 10 C z
      have h1_z : Nat.testBit (1 <<< y.val) z.val = decide (z = y) := by
        have h : ∀ (a b : Fin 10), Nat.testBit (1 <<< a.val) b.val = decide (b = a) := by decide
        exact h y z
      rw [hm_z, h1_z]
    have h1 := clMask10_spec K row hrow (m ||| (1 <<< y.val))
    rw [hset] at h1
    have h2 := congrArg (fun S => (setFToMask10 S).val) h1
    have hlt := clMask10_lt row hrow_lt (m ||| (1 <<< y.val))
    have h3 : (setFToMask10 (maskToSetF10 (clMask10 row (m ||| (1 <<< y.val))))).val =
        clMask10 row (m ||| (1 <<< y.val)) :=
      congrArg Fin.val (setFToMask10_maskToSetF10 ⟨_, hlt⟩)
    rw [h3] at h2
    exact h2
  have hd_eq : clMask10 row (m ||| (1 <<< x.val)) = (setFToMask10 D).val := by
    rw [hcl_or x, hins_eq x hxD hxC]
  have hm_conc : (clMask10 row m == m) = true :=
    (isConcept_iff_clMask10 K row hrow_lt hrow C).mp hC
  have hstep := checkRange32x32_true hok m hm_lt
  simp only [coverStepOk10, hm_conc, ↓reduceIte, List.all_eq_true] at hstep
  have hxstep := hstep x (List.mem_finRange x)
  have hmx : Nat.testBit m x.val = false := by
    dsimp only [m, setFToMask10]
    rw [testBit_bitMaskRec 10 C x]; exact hxC
  simp only [hmx, Bool.not_false, ↓reduceIte, hd_eq] at hxstep
  have hisCov : ((List.finRange 10).all fun y =>
      if Nat.testBit (setFToMask10 D).val y.val && !Nat.testBit m y.val then
        clMask10 row (m ||| (1 <<< y.val)) == (setFToMask10 D).val
      else true) = true := by
    rw [List.all_eq_true]
    intro y _
    have hdy : Nat.testBit (setFToMask10 D).val y.val = D y := testBit_bitMaskRec 10 D y
    have hmy : Nat.testBit m y.val = C y := testBit_bitMaskRec 10 C y
    rw [hdy, hmy]
    cases hDy : D y <;> cases hCy : C y <;> simp
    rw [hcl_or y, hins_eq y hDy hCy]
  rw [hisCov] at hxstep
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hxstep
  exact hxstep

def popcount10 (m : Nat) : Nat :=
  (List.finRange 10).foldl (fun acc i => acc + cond (Nat.testBit m i.val) 1 0) 0

-- Part 9.3: Triangular graph `T(5)` (`SRG(10, 6, 3, 4)`)

def t5Pair : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (1, 4)
  | ⟨7, _⟩ => (2, 3)
  | ⟨8, _⟩ => (2, 4)
  | ⟨_, _⟩ => (3, 4)

def t5Rel (a b : Fin 10) : Bool :=
  let (a1, a2) := t5Pair a
  let (b1, b2) := t5Pair b
  (a1 == b1) || (a1 == b2) || (a2 == b1) || (a2 == b2)

def t5Ctx : SymCtx 10 where
  perp := t5Rel
  refl := by decide
  symm := by decide

theorem t5Ctx_isSRG : t5Ctx.IsSRG 6 3 4 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

def t5RowMask (j : Fin 10) : Nat := bitMaskRec 10 (t5Rel j)

theorem t5RowMask_lt (j : Fin 10) : t5RowMask j < 1024 := bitMaskRec_lt 10 (t5Rel j)

theorem t5RowMask_spec (j i : Fin 10) : Nat.testBit (t5RowMask j) i.val = t5Ctx.perp j i :=
  testBit_bitMaskRec 10 (t5Rel j) i

def t5RankMask (m : Nat) : Nat :=
  let c := popcount10 m
  let p := popcount10 (perpMask10 t5RowMask m)
  if c == 0 then 0
  else if c == 1 then 1
  else if c == 2 then 2
  else if c == 3 || (c == 4 && p == 4) then 3
  else if p == 2 then 4
  else if p == 1 then 5
  else 6

theorem t5_coverStepOk : checkRange32x32 (coverStepOk10 t5RowMask t5RankMask) = true := by
  decide

theorem t5Ctx_graded_height6_and_count :
    t5Ctx.HasHeight 6 ∧ t5Ctx.IsGraded ∧ t5Ctx.HasConceptCount 187 := by
  have hcl0 : t5Ctx.cl emptyS = emptyS := by apply setF_ext; decide
  have hbot : t5RankMask (setFToMask10 (t5Ctx.cl emptyS)).val = 0 := by rw [hcl0]; decide
  have htop : t5RankMask (setFToMask10 fullS).val = 6 := by decide
  have hgh := t5Ctx.graded_and_height_of_rank 6 (fun C => t5RankMask (setFToMask10 C).val)
    hbot htop (covers_rank_step_of_mask10 t5Ctx t5RowMask t5RowMask_lt t5RowMask_spec
      t5RankMask t5_coverStepOk)
  have hcnt : t5Ctx.HasConceptCount 187 :=
    hasConceptCount_of_rowMask10 t5Ctx t5RowMask t5RowMask_lt t5RowMask_spec 187 (by decide)
  exact ⟨hgh.1, hgh.2, hcnt⟩

-- Part 9.4: Petersen graph (`SRG(10, 3, 0, 1)`)

def petRel (a b : Fin 10) : Bool :=
  if a == b then true else !t5Rel a b

def petCtx : SymCtx 10 where
  perp := petRel
  refl := by decide
  symm := by decide

theorem petCtx_isSRG : petCtx.IsSRG 3 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

def petRowMask (j : Fin 10) : Nat := bitMaskRec 10 (petRel j)

theorem petRowMask_lt (j : Fin 10) : petRowMask j < 1024 := bitMaskRec_lt 10 (petRel j)

theorem petRowMask_spec (j i : Fin 10) : Nat.testBit (petRowMask j) i.val = petCtx.perp j i :=
  testBit_bitMaskRec 10 (petRel j) i

def petRankMask (m : Nat) : Nat :=
  let c := popcount10 m
  if c == 0 then 0
  else if c == 1 then 1
  else if c == 2 then 2
  else if c == 4 then 3
  else 4

theorem pet_coverStepOk : checkRange32x32 (coverStepOk10 petRowMask petRankMask) = true := by
  decide

theorem petCtx_graded_height4_and_count :
    petCtx.HasHeight 4 ∧ petCtx.IsGraded ∧ petCtx.HasConceptCount 37 := by
  have hcl0 : petCtx.cl emptyS = emptyS := by apply setF_ext; decide
  have hbot : petRankMask (setFToMask10 (petCtx.cl emptyS)).val = 0 := by rw [hcl0]; decide
  have htop : petRankMask (setFToMask10 fullS).val = 4 := by decide
  have hgh := petCtx.graded_and_height_of_rank 4 (fun C => petRankMask (setFToMask10 C).val)
    hbot htop (covers_rank_step_of_mask10 petCtx petRowMask petRowMask_lt petRowMask_spec
      petRankMask pet_coverStepOk)
  have hcnt : petCtx.HasConceptCount 37 :=
    hasConceptCount_of_rowMask10 petCtx petRowMask petRowMask_lt petRowMask_spec 37 (by decide)
  exact ⟨hgh.1, hgh.2, hcnt⟩

-- ============================================================================
-- Theorem 10: Non-GQ Strongly Regular Sharp Failure Boundaries
-- ============================================================================

theorem non_gq_srg_sharp_failure_boundaries :
    -- (1) Cospectral `SRG(16, 6, 2, 2)` separation: `GQ(3, 1)` vs Shrikhande
    ((gridGQ 3 (by omega)).toSymCtx.IsSRG 6 2 2 ∧
     (gridGQ 3 (by omega)).toSymCtx.HasHeight 4 ∧
     (gridGQ 3 (by omega)).toSymCtx.IsGraded ∧
     ¬ (gridGQ 3 (by omega)).toSymCtx.IsModular ∧
     (∀ x y, (gridGQ 3 (by omega)).IsRegularPair x y →
        (card ((gridGQ 3 (by omega)).exteriorOf ((gridGQ 3 (by omega)).toSymCtx.perpOf (pairS x y))) : Int) = 4) ∧
     (gridGQ 3 (by omega)).toSymCtx.HasConceptCount 114) ∧
    (shrikCtx.IsSRG 6 2 2 ∧
     shrikCtx.MaximalChain 4 shrikCh4 ∧
     shrikCtx.MaximalChain 6 shrikCh6 ∧
     ¬ shrikCtx.HasHeight 4 ∧
     ¬ shrikCtx.HasHeight 5 ∧
     ¬ shrikCtx.IsGraded) ∧
    -- (2) `T(5)` (`SRG(10, 6, 3, 4)`): graded of height `6`, exact count `187`
    (t5Ctx.IsSRG 6 3 4 ∧ t5Ctx.HasHeight 6 ∧ t5Ctx.IsGraded ∧ t5Ctx.HasConceptCount 187) ∧
    -- (3) Petersen (`SRG(10, 3, 0, 1)`): graded of height `4`, exact count `37`
    (petCtx.IsSRG 3 0 1 ∧ petCtx.HasHeight 4 ∧ petCtx.IsGraded ∧ petCtx.HasConceptCount 37) := by
  let G3 := gridGQ 3 (by omega)
  have hG3_srg : G3.toSymCtx.IsSRG 6 2 2 := by
    have h := (G3.gq_basic_counting_srg_and_line_chains).2.2.1
    simpa [G3, gridGQ] using h
  have hG3_reg : G3.AllRegular := gridGQ_allRegular 3 (by omega)
  have hG3_h4 : G3.toSymCtx.HasHeight 4 :=
    (G3.gq_regular_iff_height_four_iff_graded).1.mp hG3_reg
  have hG3_gr : G3.toSymCtx.IsGraded :=
    (G3.gq_regular_iff_height_four_iff_graded).2.mp hG3_h4
  have hG3_nmod : ¬ G3.toSymCtx.IsModular := by
    intro hmod
    have h := (G3.gq_modular_iff_semimodular_iff_regular_zero_defect).2.2.1.mp
      ((G3.gq_modular_iff_semimodular_iff_regular_zero_defect).1.mp hmod)
    rcases h.2 with h1 | h1 <;> omega
  have hG3_def : ∀ x y, G3.IsRegularPair x y →
      (card (G3.exteriorOf (G3.toSymCtx.perpOf (pairS x y))) : Int) = 4 := by
    intro x y hreg
    have h := ((G3.gq_exterior_defect_identity_and_payne_thas_bound).1 x y hreg).1
    rw [h]; decide
  have hG3_cnt : G3.toSymCtx.HasConceptCount 114 := by
    rcases G3.toSymCtx.hasConceptCount_exists with ⟨M, hM⟩
    have hMeq := (G3.gq_concept_count_lower_bound_and_equality hM).2.mpr hG3_reg
    have hM114 : M = 114 := by omega
    rwa [hM114] at hM
  have hShrik_nh4 : ¬ shrikCtx.HasHeight 4 := by
    intro h4
    have hsc : shrikCtx.StrictChain 6 shrikCh6 :=
      ⟨shrikCh6_maximal.1, fun i => (shrikCh6_maximal.2.2.2 i).2.2.1⟩
    have hle := h4.2 6 shrikCh6 hsc; omega
  have hShrik_nh5 : ¬ shrikCtx.HasHeight 5 := by
    intro h5
    have hsc : shrikCtx.StrictChain 6 shrikCh6 :=
      ⟨shrikCh6_maximal.1, fun i => (shrikCh6_maximal.2.2.2 i).2.2.1⟩
    have hle := h5.2 6 shrikCh6 hsc; omega
  have hShrik_ngr : ¬ shrikCtx.IsGraded := by
    intro hgr
    have h := hgr 4 shrikCh4 6 shrikCh6 shrikCh4_maximal shrikCh6_maximal
    omega
  exact ⟨⟨hG3_srg, hG3_h4, hG3_gr, hG3_nmod, hG3_def, hG3_cnt⟩,
         ⟨shrikCtx_isSRG, shrikCh4_maximal, shrikCh6_maximal, hShrik_nh4, hShrik_nh5, hShrik_ngr⟩,
         ⟨t5Ctx_isSRG, t5Ctx_graded_height6_and_count.1, t5Ctx_graded_height6_and_count.2.1,
          t5Ctx_graded_height6_and_count.2.2⟩,
         ⟨petCtx_isSRG, petCtx_graded_height4_and_count.1, petCtx_graded_height4_and_count.2.1,
          petCtx_graded_height4_and_count.2.2⟩⟩

end GQConceptLattice
