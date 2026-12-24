module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Condorcet Rigidity of Left-Orderable Groups

This file formalizes the cross-domain rigidity theory linking left-orderable groups (`20F60`)
with social choice / Condorcet domains (`91B14`) over native Mathlib `Group`, `Subgroup`,
`MonoidHom`, `LinearOrder`, `Finset.card`, and `ℚ`.

## Main Theorems

1. `odd_voter_majority_antisym_trichotomy` (**M1**): For every odd voter count `2k + 1` on any
   group `G`, pointwise majority automatically satisfies `1 ∉ M`, antisymmetry, trichotomy,
   and unanimity; `maj3` coincides with `majOdd` at `k = 1`; and `IsCondorcetDomain G` is
   equivalent to multiplicative closure of `maj3`. Also provides an explicit equivalence between
   positive cones `LeftOrder G` and left-invariant Mathlib `LinearOrder G`.
2. `condorcet_obstruction_iff_magnitude_reversal` (**M2**): Exact non-abelian obstruction
   equivalence `¬ IsCondorcetDomain G ↔ ∃ P₁ P₂ P₃ a b, IsMagRevPair P₁ P₂ P₃ a b`.
3. `condorcet_implies_all_left_orders_conradian` (**M3**): Pure-algebraic Conradian rigidity
   `IsCondorcetDomain G → ∀ P : LeftOrder G, IsConradian P` without topology or finite generation.
4. `convex_subgroup_flip_preserves_left_order` (**M4a**) and
   `condorcet_implies_global_convex_chain` (**M4b**): Involutive convex-subgroup sign flipping on
   native Mathlib `Subgroup G` and global inclusion comparability of all convex subgroups across
   all left orders whenever `IsCondorcetDomain G` holds.
5. `klein_tower_complete_classification_and_condorcet` (**M5**): Complete classification
   `LeftOrder (KleinTower r) ≃ (Fin r → Bool)` for all `r : ℕ`, non-abelianness for `r ≥ 2`,
   and unconditional closure under all odd voter counts `2k + 1`.
6. `infinite_klein_tower_uncountable_condorcet_boundary` (**M6**) and `kinf_not_finitely_generated`:
   Uncountable non-finitely-generated direct limit `KInf` with Cantor uncountability and `majOdd` closure.
7. `z2_condorcet_failure_and_incomparable_convex_subgroups` (**M7**): Minimal `ℤ × ℤ`
   (`Multiplicative (ℤ × ℤ)`) 3-order Condorcet violation and incomparable convex `Subgroup`s.
8. `bs12_rational_nonconradian_and_condorcet_failure` (**M8**): Exact Baumslag–Solitar group
   `BS(1, 2)` built directly over native Mathlib `ℚ`, pure-rational 3-order Condorcet violation,
   and explicit non-Conradian rational left order.
9. `condorcet_quotient_descent_and_arrow_contrast` (**M9**): Surjective `MonoidHom` quotient
   descent ruling out all left-orderable groups surjecting onto `ℤ × ℤ`, contrasted with an
   explicit unanimous, anonymous, IIA, strictly non-dictatorial 3-voter aggregation rule on `K_2`.
-/

@[expose] public section

namespace LeftOrderCondorcet

universe u

/-! ## Section 1: Left Orders, Mathlib `LinearOrder` Bridge, and Odd-Voter Majority (M1) -/

/-- A **strict left-invariant total order** on a group `G`, parameterized by its strict positive
cone `pos : G → Prop` (`u < v ↔ pos (u⁻¹ * v)`). -/
structure LeftOrder (G : Type u) [Group G] where
  pos : G → Prop
  mul_closed : ∀ {x y : G}, pos x → pos y → pos (x * y)
  antisym : ∀ {x : G}, pos x → ¬ pos x⁻¹
  trichotomy : ∀ {x : G}, x ≠ 1 → pos x ∨ pos x⁻¹

@[ext]
theorem LeftOrder.ext {G : Type u} [Group G] {P Q : LeftOrder G}
    (h : ∀ x : G, P.pos x ↔ Q.pos x) : P = Q := by
  cases P; cases Q
  congr
  funext x
  exact propext (h x)

lemma LeftOrder.not_one {G : Type u} [Group G] (P : LeftOrder G) : ¬ P.pos 1 := fun h => by
  have h1 := P.antisym h
  rw [inv_one] at h1
  exact h1 h

lemma LeftOrder.ne_one_of_pos {G : Type u} [Group G] (P : LeftOrder G) {x : G} (h : P.pos x) :
    x ≠ 1 := fun h1 => P.not_one (h1 ▸ h)

lemma LeftOrder.inv_pos_of_not_pos {G : Type u} [Group G] (P : LeftOrder G) {x : G}
    (hne : x ≠ 1) (hnp : ¬ P.pos x) : P.pos x⁻¹ :=
  (P.trichotomy hne).resolve_left hnp

lemma LeftOrder.npow_pos {G : Type u} [Group G] (P : LeftOrder G) {x : G} (hx : P.pos x) :
    ∀ n : ℕ, 0 < n → P.pos (x ^ n)
  | 0, h => by omega
  | 1, _ => by simpa using hx
  | n + 2, _ => by
    rw [pow_succ]
    exact P.mul_closed (P.npow_pos hx (n + 1) (Nat.succ_pos n)) hx

/-- Strict relation induced by a positive cone `P : LeftOrder G`: `u < v ↔ P.pos (u⁻¹ * v)`. -/
def LeftOrder.lt {G : Type u} [Group G] (P : LeftOrder G) (u v : G) : Prop :=
  P.pos (u⁻¹ * v)

/-- Non-strict relation induced by `P : LeftOrder G`: `u ≤ v ↔ u = v ∨ P.pos (u⁻¹ * v)`. -/
def LeftOrder.le {G : Type u} [Group G] (P : LeftOrder G) (u v : G) : Prop :=
  u = v ∨ P.pos (u⁻¹ * v)

/-- Explicit bridge from a positive cone `LeftOrder G` to a native Mathlib `LinearOrder G`. -/
@[instance_reducible]
noncomputable def LeftOrder.toLinearOrder {G : Type u} [Group G] (P : LeftOrder G) :
    LinearOrder G := by
  classical
  exact
    { le := P.le
      lt := P.lt
      le_refl := fun a => Or.inl rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · right
            have hmul := P.mul_closed hab hbc
            simpa [mul_assoc] using hmul
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro hlt
          refine ⟨Or.inr hlt, ?_⟩
          rintro (rfl | hba)
          · exact P.not_one (by simpa [LeftOrder.lt] using hlt)
          · have hinv := P.antisym hlt
            rw [mul_inv_rev, inv_inv] at hinv
            exact hinv hba
        · rintro ⟨rfl | hab, hnot⟩
          · exact False.elim (hnot (Or.inl rfl))
          · exact hab
      le_antisymm := fun a b hab hba => by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exfalso
            have hinv := P.antisym hab
            rw [mul_inv_rev, inv_inv] at hinv
            exact hinv hba
      le_total := fun a b => by
        by_cases hab : a = b
        · exact Or.inl (Or.inl hab)
        · have hne : a⁻¹ * b ≠ 1 := fun h => hab (inv_mul_eq_one.mp h)
          rcases P.trichotomy hne with hp | hi
          · exact Or.inl (Or.inr hp)
          · rw [mul_inv_rev, inv_inv] at hi
            exact Or.inr (Or.inr hi)
      toDecidableLE := Classical.decRel P.le }

/-- Left-invariance of the Mathlib `LinearOrder G` induced by `P : LeftOrder G`. -/
lemma LeftOrder.toLinearOrder_mul_lt_mul_left {G : Type u} [Group G] (P : LeftOrder G)
    (a b c : G) (h : P.lt b c) : P.lt (a * b) (a * c) := by
  unfold LeftOrder.lt at h ⊢
  simpa [mul_inv_rev, mul_assoc] using h

/-- Inverse bridge: every left-invariant Mathlib `LinearOrder G` defines a positive cone
`LeftOrder G` with `pos x ↔ 1 < x`. -/
def LeftOrder.ofLinearOrder {G : Type u} [Group G] (L : LinearOrder G)
    (hmul : ∀ a b c : G, L.lt b c → L.lt (a * b) (a * c)) : LeftOrder G where
  pos x := L.lt 1 x
  mul_closed {x y} hx hy := by
    let : LinearOrder G := L
    have h1 : x < x * y := by simpa using hmul x 1 y hy
    exact lt_trans hx h1
  antisym {x} hx hxi := by
    let : LinearOrder G := L
    have h1 : x < 1 := by simpa using hmul x 1 x⁻¹ hxi
    exact lt_asymm hx h1
  trichotomy {x} hne := by
    let : LinearOrder G := L
    rcases lt_trichotomy (1 : G) x with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim (hne heq.symm)
    · right
      simpa using hmul x⁻¹ x 1 hgt

/-- Exact round-trip identity: `ofLinearOrder` recovers `P` from `P.toLinearOrder`. -/
lemma LeftOrder.ofLinearOrder_toLinearOrder {G : Type u} [Group G] (P : LeftOrder G) :
    LeftOrder.ofLinearOrder P.toLinearOrder (P.toLinearOrder_mul_lt_mul_left) = P := by
  ext x
  change P.pos (1⁻¹ * x) ↔ P.pos x
  simp

/-- Exact round-trip identity on strict order relations for any left-invariant `LinearOrder G`. -/
lemma LeftOrder.toLinearOrder_ofLinearOrder_lt {G : Type u} [Group G] (L : LinearOrder G)
    (hmul : ∀ a b c : G, L.lt b c → L.lt (a * b) (a * c)) (u v : G) :
    (LeftOrder.ofLinearOrder L hmul).lt u v ↔ L.lt u v := by
  change L.lt 1 (u⁻¹ * v) ↔ L.lt u v
  constructor
  · intro h
    simpa using hmul u 1 (u⁻¹ * v) h
  · intro h
    simpa using hmul u⁻¹ u v h

/-- **Main Bridge Theorem (`left_order_linear_order_bridge`, M1)**:
Positive-cone left orders `LeftOrder G` are in exact order-preserving correspondence with
left-invariant Mathlib `LinearOrder G` instances. -/
theorem left_order_linear_order_bridge {G : Type u} [Group G] :
    (∀ (P : LeftOrder G) (a b c : G),
      P.toLinearOrder.lt b c → P.toLinearOrder.lt (a * b) (a * c)) ∧
    (∀ P : LeftOrder G,
      LeftOrder.ofLinearOrder P.toLinearOrder (P.toLinearOrder_mul_lt_mul_left) = P) ∧
    (∀ (L : LinearOrder G) (hmul : ∀ a b c : G, L.lt b c → L.lt (a * b) (a * c)) (u v : G),
      (LeftOrder.ofLinearOrder L hmul).lt u v ↔ L.lt u v) :=
  ⟨fun P => P.toLinearOrder_mul_lt_mul_left,
   LeftOrder.ofLinearOrder_toLinearOrder,
   LeftOrder.toLinearOrder_ofLinearOrder_lt⟩

/-- Opposite (reversed) left order: `P⁻¹` has positive cone `{x | x⁻¹ ∈ P}`. -/
def oppOrder {G : Type u} [Group G] (P : LeftOrder G) : LeftOrder G where
  pos x := P.pos x⁻¹
  mul_closed {x y} hx hy := by
    rw [mul_inv_rev]
    exact P.mul_closed hy hx
  antisym {x} hx hxi := by
    rw [inv_inv] at hxi
    exact P.antisym hxi hx
  trichotomy {x} hne := by
    rcases P.trichotomy hne with hp | hi
    · right; rw [inv_inv]; exact hp
    · left; exact hi

/-- Conjugate left order `h * P * h⁻¹`: `x ∈ h P h⁻¹ ↔ h⁻¹ * x * h ∈ P`. -/
def conjOrder {G : Type u} [Group G] (P : LeftOrder G) (h : G) : LeftOrder G where
  pos x := P.pos (h⁻¹ * x * h)
  mul_closed {x y} hx hy := by
    have hmul : h⁻¹ * (x * y) * h = (h⁻¹ * x * h) * (h⁻¹ * y * h) := by
      simp [mul_assoc]
    rw [hmul]
    exact P.mul_closed hx hy
  antisym {x} hx hxi := by
    have hinv : (h⁻¹ * x * h)⁻¹ = h⁻¹ * x⁻¹ * h := by
      simp [mul_inv_rev, mul_assoc]
    rw [← hinv] at hxi
    exact P.antisym hx hxi
  trichotomy {x} hne := by
    have hcne : h⁻¹ * x * h ≠ 1 := fun h1 => hne (by
      have h2 : x = h * (h⁻¹ * x * h) * h⁻¹ := by simp [mul_assoc]
      rw [h2, h1]; simp)
    rcases P.trichotomy hcne with hp | hi
    · left; exact hp
    · right
      have hinv : (h⁻¹ * x * h)⁻¹ = h⁻¹ * x⁻¹ * h := by
        simp [mul_inv_rev, mul_assoc]
      rwa [hinv] at hi

/-- Pointwise `(2k + 1)`-voter majority positive set using native Mathlib `Finset.card`. -/
noncomputable def majOdd {G : Type u} [Group G] {k : ℕ}
    (ps : Fin (2 * k + 1) → LeftOrder G) (x : G) : Prop := by
  classical
  exact k + 1 ≤ (Finset.univ.filter (fun i => (ps i).pos x)).card

/-- Explicit 3-voter majority positive set:
`maj3 P₁ P₂ P₃ x ↔ (x ∈ P₁ ∩ P₂) ∨ (x ∈ P₁ ∩ P₃) ∨ (x ∈ P₂ ∩ P₃)`. -/
def maj3 {G : Type u} [Group G] (P₁ P₂ P₃ : LeftOrder G) (x : G) : Prop :=
  (P₁.pos x ∧ P₂.pos x) ∨ (P₁.pos x ∧ P₃.pos x) ∨ (P₂.pos x ∧ P₃.pos x)

/-- A group `G` has a **Condorcet left-order domain** iff `LO(G)` is closed under 3-voter
pointwise majority `maj3`. -/
def IsCondorcetDomain (G : Type u) [Group G] : Prop :=
  ∀ P₁ P₂ P₃ : LeftOrder G, ∃ M : LeftOrder G, ∀ x : G, M.pos x ↔ maj3 P₁ P₂ P₃ x

/-- **Main Theorem 1 (`odd_voter_majority_antisym_trichotomy`, M1)**:
For any group `G` and any odd voter count `2k + 1`:
1. `majOdd ps` automatically satisfies `1 ∉ M`, antisymmetry, trichotomy, and unanimity;
2. `majOdd ps` defines a valid `LeftOrder G` iff `majOdd ps` is multiplicatively closed;
3. For `k = 1` (3 voters), `majOdd` coincides identically with `maj3`;
4. `IsCondorcetDomain G` is equivalent to multiplicative closure of `maj3`. -/
theorem odd_voter_majority_antisym_trichotomy {G : Type u} [Group G] :
    (∀ (k : ℕ) (ps : Fin (2 * k + 1) → LeftOrder G),
      ¬ majOdd ps 1 ∧
      (∀ x, majOdd ps x → ¬ majOdd ps x⁻¹) ∧
      (∀ x, x ≠ 1 → majOdd ps x ∨ majOdd ps x⁻¹) ∧
      (∀ x, (∀ i, (ps i).pos x) → majOdd ps x) ∧
      ((∃ M : LeftOrder G, ∀ x, M.pos x ↔ majOdd ps x) ↔
        ∀ x y, majOdd ps x → majOdd ps y → majOdd ps (x * y))) ∧
    (∀ (P₁ P₂ P₃ : LeftOrder G) (x : G),
      majOdd (k := 1) (fun i => match i with | ⟨0,_⟩ => P₁ | ⟨1,_⟩ => P₂ | ⟨2,_⟩ => P₃) x ↔
      maj3 P₁ P₂ P₃ x) ∧
    (IsCondorcetDomain G ↔
      ∀ (P₁ P₂ P₃ : LeftOrder G) (x y : G),
        maj3 P₁ P₂ P₃ x → maj3 P₁ P₂ P₃ y → maj3 P₁ P₂ P₃ (x * y)) := by
  classical
  have hodd : ∀ (k : ℕ) (ps : Fin (2 * k + 1) → LeftOrder G),
      ¬ majOdd ps 1 ∧
      (∀ x, majOdd ps x → ¬ majOdd ps x⁻¹) ∧
      (∀ x, x ≠ 1 → majOdd ps x ∨ majOdd ps x⁻¹) ∧
      (∀ x, (∀ i, (ps i).pos x) → majOdd ps x) ∧
      ((∃ M : LeftOrder G, ∀ x, M.pos x ↔ majOdd ps x) ↔
        ∀ x y, majOdd ps x → majOdd ps y → majOdd ps (x * y)) := by
    intro k ps
    have hnot1 : ¬ majOdd ps 1 := by
      unfold majOdd
      have hemp : (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos 1)) = ∅ := by
        ext i; simp [(ps i).not_one]
      rw [hemp]
      simp
    have hsum_compl : ∀ x : G, x ≠ 1 →
        (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x)).card +
        (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x⁻¹)).card = 2 * k + 1 := by
      intro x hx1
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x))
          (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x⁻¹)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (ps i).antisym (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
      have hunion :
          (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x)) ∪
          (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x⁻¹)) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (ps i).trichotomy hx1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hanti : ∀ x, majOdd ps x → ¬ majOdd ps x⁻¹ := by
      intro x hx hxi
      by_cases hx1 : x = 1
      · subst hx1; exact hnot1 hx
      · have hs := hsum_compl x hx1
        unfold majOdd at hx hxi
        omega
    have htrich : ∀ x, x ≠ 1 → majOdd ps x ∨ majOdd ps x⁻¹ := by
      intro x hx1
      have hs := hsum_compl x hx1
      unfold majOdd
      omega
    have hunan : ∀ x, (∀ i, (ps i).pos x) → majOdd ps x := by
      intro x hall
      unfold majOdd
      have hallF : (Finset.univ.filter (fun i : Fin (2 * k + 1) => (ps i).pos x)) = Finset.univ := by
        ext i; simp [hall i]
      rw [hallF, Finset.card_univ, Fintype.card_fin]
      omega
    refine ⟨hnot1, hanti, htrich, hunan, ?_⟩
    constructor
    · rintro ⟨M, hM⟩ x y hx hy
      exact (hM _).mp (M.mul_closed ((hM x).mpr hx) ((hM y).mpr hy))
    · intro hmul
      exact ⟨⟨majOdd ps, fun hx hy => hmul _ _ hx hy, fun hx => hanti _ hx, fun hne => htrich _ hne⟩,
             fun _ => Iff.rfl⟩
  have hmaj3_eq : ∀ (P₁ P₂ P₃ : LeftOrder G) (x : G),
      majOdd (k := 1) (fun i => match i with | ⟨0,_⟩ => P₁ | ⟨1,_⟩ => P₂ | ⟨2,_⟩ => P₃) x ↔
      maj3 P₁ P₂ P₃ x := by
    intro P₁ P₂ P₃ x
    unfold majOdd maj3
    let f : Fin 3 → Prop := fun i => (match i with | ⟨0,_⟩ => P₁ | ⟨1,_⟩ => P₂ | ⟨2,_⟩ => P₃).pos x
    have hcard : (Finset.univ.filter f).card =
        (if P₁.pos x then 1 else 0) + (if P₂.pos x then 1 else 0) + (if P₃.pos x then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_three]
    change 1 + 1 ≤ (Finset.univ.filter f).card ↔ _
    rw [hcard]
    by_cases h1 : P₁.pos x <;> by_cases h2 : P₂.pos x <;> by_cases h3 : P₃.pos x <;>
      simp [h1, h2, h3]
  refine ⟨hodd, hmaj3_eq, ?_⟩
  constructor
  · intro hc P₁ P₂ P₃ x y hx hy
    rcases hc P₁ P₂ P₃ with ⟨M, hM⟩
    exact (hM _).mp (M.mul_closed ((hM x).mpr hx) ((hM y).mpr hy))
  · intro hmul P₁ P₂ P₃
    let ps : Fin 3 → LeftOrder G := fun i => match i with | ⟨0,_⟩ => P₁ | ⟨1,_⟩ => P₂ | ⟨2,_⟩ => P₃
    have hcl : ∀ x y, majOdd (k := 1) ps x → majOdd (k := 1) ps y → majOdd (k := 1) ps (x * y) := by
      intro x y hx hy
      exact (hmaj3_eq P₁ P₂ P₃ _).mpr
        (hmul P₁ P₂ P₃ x y ((hmaj3_eq P₁ P₂ P₃ x).mp hx) ((hmaj3_eq P₁ P₂ P₃ y).mp hy))
    rcases (hodd 1 ps).2.2.2.2.mpr hcl with ⟨M, hM⟩
    exact ⟨M, fun x => (hM x).trans (hmaj3_eq P₁ P₂ P₃ x)⟩

/-! ## Section 2: Non-Abelian Obstruction (M2) & Pure-Algebraic Conradian Rigidity (M3) -/

/-- Exact non-abelian magnitude-reversing independent pair:
`a <₁ 1 <₁ b`, `1 <₂ a <₂ b`, and `1 <₃ b <₃ a`. -/
def IsMagRevPair {G : Type u} [Group G] (P₁ P₂ P₃ : LeftOrder G) (a b : G) : Prop :=
  P₁.pos a⁻¹ ∧ P₁.pos b ∧
  P₂.pos a ∧ P₂.pos (a⁻¹ * b) ∧
  P₃.pos b ∧ P₃.pos (b⁻¹ * a)

/-- **Main Theorem 2 (`condorcet_obstruction_iff_magnitude_reversal`, M2)**:
Exact non-abelian algebraic obstruction for arbitrary groups `G` (zero commutativity assumed):
`¬ IsCondorcetDomain G ↔ ∃ P₁ P₂ P₃ a b, IsMagRevPair P₁ P₂ P₃ a b`. -/
theorem condorcet_obstruction_iff_magnitude_reversal {G : Type u} [Group G] :
    ¬ IsCondorcetDomain G ↔
      ∃ (P₁ P₂ P₃ : LeftOrder G) (a b : G), IsMagRevPair P₁ P₂ P₃ a b := by
  rw [odd_voter_majority_antisym_trichotomy.2.2]
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨Q₁, Q₂, Q₃, x, y, hx, hy, hxy⟩
    have hfrom_split : ∀ (A B C : LeftOrder G),
        A.pos x → A.pos y →
        B.pos x → ¬ B.pos y → ¬ B.pos (x * y) →
        ¬ C.pos x → C.pos y → ¬ C.pos (x * y) →
        ∃ (P₁ P₂ P₃ : LeftOrder G) (a b : G), IsMagRevPair P₁ P₂ P₃ a b := by
      intro A B C hAx hAy hBx hBy hBxy hCx hCy hCxy
      have hxy_ne : x * y ≠ 1 := A.ne_one_of_pos (A.mul_closed hAx hAy)
      have hBxyi : B.pos (x * y)⁻¹ := B.inv_pos_of_not_pos hxy_ne hBxy
      have hCxyi : C.pos (x * y)⁻¹ := C.inv_pos_of_not_pos hxy_ne hCxy
      refine ⟨A, oppOrder B, C, x⁻¹, y, ?_, hAy, ?_, ?_, hCy, ?_⟩
      · rw [inv_inv]; exact hAx
      · dsimp [oppOrder]; rw [inv_inv]; exact hBx
      · dsimp [oppOrder]; rw [mul_inv_rev, inv_inv]
        rw [mul_inv_rev] at hBxyi; exact hBxyi
      · rw [mul_inv_rev] at hCxyi; exact hCxyi
    by_cases h1x : Q₁.pos x <;> by_cases h2x : Q₂.pos x <;> by_cases h3x : Q₃.pos x <;>
      by_cases h1y : Q₁.pos y <;> by_cases h2y : Q₂.pos y <;> by_cases h3y : Q₃.pos y
    all_goals
      first
      | (exfalso; simp only [maj3, h1x, h2x, h3x, h1y, h2y, h3y] at hx hy; simp_all; done)
      | (exfalso; exact hxy (Or.inl ⟨Q₁.mul_closed h1x h1y, Q₂.mul_closed h2x h2y⟩))
      | (exfalso; exact hxy (Or.inr (Or.inl ⟨Q₁.mul_closed h1x h1y, Q₃.mul_closed h3x h3y⟩)))
      | (exfalso; exact hxy (Or.inr (Or.inr ⟨Q₂.mul_closed h2x h2y, Q₃.mul_closed h3x h3y⟩)))
      | exact hfrom_split Q₁ Q₂ Q₃ h1x h1y h2x h2y (fun h => hxy (Or.inl ⟨Q₁.mul_closed h1x h1y, h⟩))
          h3x h3y (fun h => hxy (Or.inr (Or.inl ⟨Q₁.mul_closed h1x h1y, h⟩)))
      | exact hfrom_split Q₁ Q₃ Q₂ h1x h1y h3x h3y (fun h => hxy (Or.inr (Or.inl ⟨Q₁.mul_closed h1x h1y, h⟩)))
          h2x h2y (fun h => hxy (Or.inl ⟨Q₁.mul_closed h1x h1y, h⟩))
      | exact hfrom_split Q₂ Q₁ Q₃ h2x h2y h1x h1y (fun h => hxy (Or.inl ⟨h, Q₂.mul_closed h2x h2y⟩))
          h3x h3y (fun h => hxy (Or.inr (Or.inr ⟨Q₂.mul_closed h2x h2y, h⟩)))
      | exact hfrom_split Q₃ Q₁ Q₂ h3x h3y h1x h1y (fun h => hxy (Or.inr (Or.inl ⟨h, Q₃.mul_closed h3x h3y⟩)))
          h2x h2y (fun h => hxy (Or.inr (Or.inr ⟨h, Q₃.mul_closed h3x h3y⟩)))
      | exact hfrom_split Q₂ Q₃ Q₁ h2x h2y h3x h3y (fun h => hxy (Or.inr (Or.inr ⟨Q₂.mul_closed h2x h2y, h⟩)))
          h1x h1y (fun h => hxy (Or.inl ⟨h, Q₂.mul_closed h2x h2y⟩))
      | exact hfrom_split Q₃ Q₂ Q₁ h3x h3y h2x h2y (fun h => hxy (Or.inr (Or.inr ⟨h, Q₃.mul_closed h3x h3y⟩)))
          h1x h1y (fun h => hxy (Or.inr (Or.inl ⟨h, Q₃.mul_closed h3x h3y⟩)))
  · rintro ⟨P₁, P₂, P₃, a, b, h1ai, h1b, h2a, h2ab, h3b, h3ba⟩ hall
    have hx : maj3 P₁ (oppOrder P₂) P₃ a⁻¹ :=
      Or.inl ⟨h1ai, by dsimp [oppOrder]; rw [inv_inv]; exact h2a⟩
    have hy : maj3 P₁ (oppOrder P₂) P₃ b :=
      Or.inr (Or.inl ⟨h1b, h3b⟩)
    have hxy := hall P₁ (oppOrder P₂) P₃ a⁻¹ b hx hy
    have hn2 : ¬ (oppOrder P₂).pos (a⁻¹ * b) := P₂.antisym h2ab
    have hn3 : ¬ P₃.pos (a⁻¹ * b) := fun hpos => by
      have hna := P₃.antisym hpos
      rw [mul_inv_rev, inv_inv] at hna
      exact hna h3ba
    rcases hxy with ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩
    · exact hn2 h2
    · exact hn3 h3
    · exact hn2 h2

/-- Exponent-2 Conradian left-order predicate:
`∀ f g ∈ P, g <_P f * g^2` (i.e., `g⁻¹ * f * g^2 ∈ P`). -/
def IsConradian {G : Type u} [Group G] (P : LeftOrder G) : Prop :=
  ∀ f g : G, P.pos f → P.pos g → P.pos (g⁻¹ * (f * (g * g)))

/-- **Main Theorem 3 (`condorcet_implies_all_left_orders_conradian`, M3)**:
Pure-algebraic Conradian rigidity in full generality (no topology, no finite generation):
if `IsCondorcetDomain G`, then every `P : LeftOrder G` satisfies `IsConradian P`. -/
theorem condorcet_implies_all_left_orders_conradian {G : Type u} [Group G]
    (hcond : IsCondorcetDomain G) (P : LeftOrder G) : IsConradian P := by
  intro f g hf hg
  by_contra hnc
  have hne : g⁻¹ * (f * (g * g)) ≠ 1 := fun hz => by
    have hfg1 : f * g = 1 := by
      have h1 : f * g * g = g := by
        have := congrArg (g * ·) hz
        simpa [mul_assoc] using this
      exact mul_right_cancel (b := g) (by simpa using h1)
    exact P.not_one (hfg1 ▸ P.mul_closed hf hg)
  have hinv_pos : P.pos (g⁻¹ * (f * (g * g)))⁻¹ := P.inv_pos_of_not_pos hne hnc
  have hsimp : (g⁻¹ * (f * (g * g)))⁻¹ = g⁻¹ * (f * g)⁻¹ * g := by
    simp [mul_inv_rev, mul_assoc]
  rw [hsimp] at hinv_pos
  have hmag : IsMagRevPair (oppOrder (conjOrder P g)) (conjOrder P g⁻¹) P g (f * g) := by
    refine ⟨?_, ?_, ?_, ?_, P.mul_closed hf hg, ?_⟩
    · dsimp [oppOrder, conjOrder]
      simpa [mul_assoc] using hg
    · dsimp [oppOrder, conjOrder]
      exact hinv_pos
    · dsimp [conjOrder]
      simpa [mul_assoc] using hg
    · dsimp [conjOrder]
      simpa [mul_assoc] using hf
    · have hEq : (f * g)⁻¹ * g = g * (g⁻¹ * (f * g)⁻¹ * g) := by simp [mul_assoc]
      rw [hEq]
      exact P.mul_closed hg hinv_pos
  exact (condorcet_obstruction_iff_magnitude_reversal.mpr ⟨_, _, _, _, _, hmag⟩) hcond

/-! ## Section 3: Convex Subgroup Sign-Flipping & Global Convex Chain (M4) -/

/-- A native Mathlib `Subgroup G` is **convex** with respect to `P : LeftOrder G` iff
whenever `c ∈ C` and `1 <_P x <_P c` (`P.pos x ∧ P.pos (x⁻¹ * c)`), we have `x ∈ C`. -/
def IsConvexSubgroup {G : Type u} [Group G] (P : LeftOrder G) (C : Subgroup G) : Prop :=
  ∀ {x c : G}, c ∈ C → P.pos x → P.pos (x⁻¹ * c) → x ∈ C

/-- Every positive element `y ∈ P \ C` strictly dominates every element `c ∈ C` on both sides
(`c * y ∈ P` and `y * c ∈ P`), with no normality hypothesis on `C`. -/
lemma convex_pos_out_dominates {G : Type u} [Group G] {P : LeftOrder G} {C : Subgroup G}
    (hC : IsConvexSubgroup P C) {y c : G} (hyP : P.pos y) (hyC : y ∉ C) (hcC : c ∈ C) :
    P.pos (c * y) ∧ P.pos (y * c) := by
  have hcy : P.pos (c * y) := by
    by_contra hncy
    by_cases h1 : c * y = 1
    · have hyEq : y = c⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact hyC (hyEq ▸ C.inv_mem hcC)
    · have hi : P.pos (c * y)⁻¹ := P.inv_pos_of_not_pos h1 hncy
      rw [mul_inv_rev] at hi
      exact hyC (hC (C.inv_mem hcC) hyP hi)
  have hyc : P.pos (y * c) := by
    by_contra hnyc
    by_cases h1 : y * c = 1
    · have hyEq : y = c⁻¹ := eq_inv_of_mul_eq_one_left h1
      exact hyC (hyEq ▸ C.inv_mem hcC)
    · have hi : P.pos (y * c)⁻¹ := P.inv_pos_of_not_pos h1 hnyc
      have hdiff : ((y * c)⁻¹)⁻¹ * c⁻¹ = y := by simp [mul_assoc]
      have hmem_inv : (y * c)⁻¹ ∈ C := hC (C.inv_mem hcC) hi (by rw [hdiff]; exact hyP)
      have hmem_yc : y * c ∈ C := by simpa using C.inv_mem hmem_inv
      have hy_mem : y ∈ C := by
        have hEq : (y * c) * c⁻¹ = y := by simp [mul_assoc]
        rw [← hEq]
        exact C.mul_mem hmem_yc (C.inv_mem hcC)
      exact hyC hy_mem
  exact ⟨hcy, hyc⟩

/-- Sign-flipped left order `flipConvexOrder P C hC`: reverse `P` inside the convex subgroup `C`
and keep `P` unchanged outside `C`. -/
def flipConvexOrder {G : Type u} [Group G] (P : LeftOrder G) (C : Subgroup G)
    (hC : IsConvexSubgroup P C) : LeftOrder G where
  pos x := (x ∉ C ∧ P.pos x) ∨ (x ∈ C ∧ P.pos x⁻¹)
  mul_closed {x y} hx hy := by
    rcases hx with ⟨hxC, hxP⟩ | ⟨hxC, hxPi⟩ <;> rcases hy with ⟨hyC, hyP⟩ | ⟨hyC, hyPi⟩
    · left
      refine ⟨fun hxyC => hxC (hC hxyC hxP (by simpa [mul_assoc] using hyP)),
              P.mul_closed hxP hyP⟩
    · left
      refine ⟨fun hxyC => hxC (by
                have hEq : (x * y) * y⁻¹ = x := by simp
                rw [← hEq]; exact C.mul_mem hxyC (C.inv_mem hyC)),
              (convex_pos_out_dominates hC hxP hxC hyC).2⟩
    · left
      refine ⟨fun hxyC => hyC (by
                have hEq : x⁻¹ * (x * y) = y := by simp
                rw [← hEq]; exact C.mul_mem (C.inv_mem hxC) hxyC),
              (convex_pos_out_dominates hC hyP hyC hxC).1⟩
    · right
      exact ⟨C.mul_mem hxC hyC, by rw [mul_inv_rev]; exact P.mul_closed hyPi hxPi⟩
  antisym {x} hx hxi := by
    rcases hx with ⟨hxC, hxP⟩ | ⟨hxC, hxPi⟩ <;> rcases hxi with ⟨hxiC, hxiP⟩ | ⟨hxiC, hxiPi⟩
    · exact P.antisym hxP hxiP
    · exact hxC (by simpa using C.inv_mem hxiC)
    · exact hxiC (C.inv_mem hxC)
    · rw [inv_inv] at hxiPi; exact P.antisym hxiPi hxPi
  trichotomy {x} hne := by
    by_cases hxC : x ∈ C
    · rcases P.trichotomy hne with hp | hi
      · right; right; exact ⟨C.inv_mem hxC, by rw [inv_inv]; exact hp⟩
      · left; right; exact ⟨hxC, hi⟩
    · have hxiC : x⁻¹ ∉ C := fun hi => hxC (by simpa using C.inv_mem hi)
      rcases P.trichotomy hne with hp | hi
      · left; left; exact ⟨hxC, hp⟩
      · right; left; exact ⟨hxiC, hi⟩

/-- **Main Theorem 4 (`convex_subgroup_flip_preserves_left_order`, M4a)**:
For any group `G`, any `P : LeftOrder G`, and any convex `C : Subgroup G`:
1. `flipConvexOrder P C hC` preserves `P` outside `C` and reverses `P` inside `C`;
2. `C` remains convex in `flipConvexOrder P C hC`;
3. Flipping twice is involutive and recovers `P`. -/
theorem convex_subgroup_flip_preserves_left_order {G : Type u} [Group G] (P : LeftOrder G)
    (C : Subgroup G) (hC : IsConvexSubgroup P C) :
    (∀ x, x ∉ C → ((flipConvexOrder P C hC).pos x ↔ P.pos x)) ∧
    (∀ x, x ∈ C → ((flipConvexOrder P C hC).pos x ↔ P.pos x⁻¹)) ∧
    IsConvexSubgroup (flipConvexOrder P C hC) C ∧
    ∀ hC' : IsConvexSubgroup (flipConvexOrder P C hC) C,
      flipConvexOrder (flipConvexOrder P C hC) C hC' = P := by
  have hout : ∀ x, x ∉ C → ((flipConvexOrder P C hC).pos x ↔ P.pos x) := by
    intro x hnc
    constructor
    · rintro (⟨_, hp⟩ | ⟨hc, _⟩)
      · exact hp
      · exact False.elim (hnc hc)
    · intro hp; exact Or.inl ⟨hnc, hp⟩
  have hin : ∀ x, x ∈ C → ((flipConvexOrder P C hC).pos x ↔ P.pos x⁻¹) := by
    intro x hc
    constructor
    · rintro (⟨hnc, _⟩ | ⟨_, hpi⟩)
      · exact False.elim (hnc hc)
      · exact hpi
    · intro hpi; exact Or.inr ⟨hc, hpi⟩
  have hC' : IsConvexSubgroup (flipConvexOrder P C hC) C := by
    intro x c hc hx hxc
    by_contra hnx
    have hxP : P.pos x := (hout x hnx).mp hx
    have hxiC : x⁻¹ * c ∉ C := fun hmem => hnx (by
      have hEq : c * (x⁻¹ * c)⁻¹ = x := by simp [mul_inv_rev]
      rw [← hEq]; exact C.mul_mem hc (C.inv_mem hmem))
    have hxcP : P.pos (x⁻¹ * c) := (hout _ hxiC).mp hxc
    exact hnx (hC hc hxP hxcP)
  refine ⟨hout, hin, hC', fun hCf => ?_⟩
  ext x
  by_cases hxC : x ∈ C
  · have h1 : (flipConvexOrder (flipConvexOrder P C hC) C hCf).pos x ↔
        (flipConvexOrder P C hC).pos x⁻¹ := by
      constructor
      · rintro (⟨hnc, _⟩ | ⟨_, hi⟩)
        · exact False.elim (hnc hxC)
        · exact hi
      · intro hi; exact Or.inr ⟨hxC, hi⟩
    rw [h1, hin x⁻¹ (C.inv_mem hxC), inv_inv]
  · constructor
    · rintro (⟨_, hp⟩ | ⟨hc, _⟩)
      · exact (hout x hxC).mp hp
      · exact False.elim (hxC hc)
    · intro hp; exact Or.inl ⟨hxC, (hout x hxC).mpr hp⟩

/-- **Main Theorem 5 (`condorcet_implies_global_convex_chain`, M4b)**:
If `IsCondorcetDomain G`, then any two convex subgroups `C₁` (of `P : LeftOrder G`) and
`C₂` (of `Q : LeftOrder G`) are comparable under inclusion in `Subgroup G`: `C₁ ≤ C₂ ∨ C₂ ≤ C₁`. -/
theorem condorcet_implies_global_convex_chain {G : Type u} [Group G] (hcond : IsCondorcetDomain G)
    (P Q : LeftOrder G) (C₁ C₂ : Subgroup G)
    (hC₁ : IsConvexSubgroup P C₁) (hC₂ : IsConvexSubgroup Q C₂) :
    C₁ ≤ C₂ ∨ C₂ ≤ C₁ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h12, h21⟩
  have h1 : ∃ a, a ∈ C₁ ∧ a ∉ C₂ := by
    by_contra hno; push Not at hno; exact h12 hno
  have h2 : ∃ b, b ∈ C₂ ∧ b ∉ C₁ := by
    by_contra hno; push Not at hno; exact h21 hno
  rcases h1 with ⟨a₀, ha0C1, ha0nC2⟩
  rcases h2 with ⟨b₀, hb0C2, hb0nC1⟩
  have ha0_ne : a₀ ≠ 1 := fun h => ha0nC2 (h ▸ C₂.one_mem)
  have hb0_ne : b₀ ≠ 1 := fun h => hb0nC1 (h ▸ C₁.one_mem)
  have hex_a : ∃ a, a ∈ C₁ ∧ a ∉ C₂ ∧ P.pos a := by
    rcases P.trichotomy ha0_ne with hp | hi
    · exact ⟨a₀, ha0C1, ha0nC2, hp⟩
    · exact ⟨a₀⁻¹, C₁.inv_mem ha0C1, fun hc => ha0nC2 (by simpa using C₂.inv_mem hc), hi⟩
  have hex_b : ∃ b, b ∈ C₂ ∧ b ∉ C₁ ∧ P.pos b := by
    rcases P.trichotomy hb0_ne with hp | hi
    · exact ⟨b₀, hb0C2, hb0nC1, hp⟩
    · exact ⟨b₀⁻¹, C₂.inv_mem hb0C2, fun hc => hb0nC1 (by simpa using C₁.inv_mem hc), hi⟩
  rcases hex_a with ⟨a, haC1, hanC2, haP⟩
  rcases hex_b with ⟨b, hbC2, hbnC1, hbP⟩
  have hP_ab : P.pos (a⁻¹ * b) :=
    (convex_pos_out_dominates hC₁ hbP hbnC1 (C₁.inv_mem haC1)).1
  let P₁ := flipConvexOrder P C₁ hC₁
  have hP1_ai : P₁.pos a⁻¹ := Or.inr ⟨C₁.inv_mem haC1, by rw [inv_inv]; exact haP⟩
  have hP1_b : P₁.pos b := Or.inl ⟨hbnC1, hbP⟩
  have hC2_opp : IsConvexSubgroup (oppOrder Q) C₂ := by
    intro x c hc hxi hxci
    dsimp [oppOrder] at hxi hxci
    rw [mul_inv_rev, inv_inv] at hxci
    have hdiff : (c⁻¹ * x)⁻¹ * c⁻¹ = x⁻¹ := by simp [mul_inv_rev, mul_assoc]
    have hmem : c⁻¹ * x ∈ C₂ := hC₂ (C₂.inv_mem hc) hxci (by rw [hdiff]; exact hxi)
    have hEq : c * (c⁻¹ * x) = x := by simp
    rw [← hEq]
    exact C₂.mul_mem hc hmem
  have ha_ne : a ≠ 1 := P.ne_one_of_pos haP
  have hb_ne : b ≠ 1 := P.ne_one_of_pos hbP
  have hex_Q1 : ∃ Q₁ : LeftOrder G, IsConvexSubgroup Q₁ C₂ ∧ Q₁.pos a := by
    rcases Q.trichotomy ha_ne with hQa | hQai
    · exact ⟨Q, hC₂, hQa⟩
    · exact ⟨oppOrder Q, hC2_opp, hQai⟩
  rcases hex_Q1 with ⟨Q₁, hC2_Q1, hQ1a⟩
  have hex_P3 : ∃ P₃ : LeftOrder G, IsConvexSubgroup P₃ C₂ ∧ P₃.pos a ∧ P₃.pos b := by
    rcases Q₁.trichotomy hb_ne with hQb | hQbi
    · exact ⟨Q₁, hC2_Q1, hQ1a, hQb⟩
    · have hf := convex_subgroup_flip_preserves_left_order Q₁ C₂ hC2_Q1
      exact ⟨flipConvexOrder Q₁ C₂ hC2_Q1, hf.2.2.1, (hf.1 a hanC2).mpr hQ1a, (hf.2.1 b hbC2).mpr hQbi⟩
  rcases hex_P3 with ⟨P₃, hC2_P3, hP3a, hP3b⟩
  have hP3_ba : P₃.pos (b⁻¹ * a) :=
    (convex_pos_out_dominates hC2_P3 hP3a hanC2 (C₂.inv_mem hbC2)).1
  have hmag : IsMagRevPair P₁ P P₃ a b := ⟨hP1_ai, hP1_b, haP, hP_ab, hP3b, hP3_ba⟩
  exact (condorcet_obstruction_iff_magnitude_reversal.mpr ⟨P₁, P, P₃, a, b, hmag⟩) hcond

/-! ## Section 4: Tararin Klein-Bottle Towers $K_r$ (M5) & Uncountable Boundary $K_\infty$ (M6) -/

/-- Upper-coordinate parity sum `∑_{j > i} y_j (mod 2)` on `Fin k → ℤ`. -/
def upperParityAux : (k : ℕ) → (Fin k → ℤ) → ℕ → Bool
  | 0, _, _ => false
  | m + 1, f, i =>
    xor (upperParityAux m (fun j => f j.castSucc) i)
      (if i < m then decide (f ⟨m, Nat.lt_succ_self m⟩ % 2 ≠ 0) else false)

/-- Alternating conjugation sign `(-1)^{∑_{j > i} y_j} ∈ {+1, -1}`. -/
def upperSign {r : ℕ} (y : Fin r → ℤ) (i : Fin r) : ℤ :=
  if upperParityAux r y i.val then -1 else 1

lemma int_mod2_add (a b : ℤ) :
    decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [hab, ha, hb] <;> decide

lemma int_mod2_sign_mul (s : Bool) (z : ℤ) :
    decide (((if s then (-1 : ℤ) else 1) * z) % 2 ≠ 0) = decide (z % 2 ≠ 0) := by
  cases s
  · simp
  · simp only [↓reduceIte]
    have h : (-1 : ℤ) * z = -z := by ring
    rw [h]
    have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hz with hz | hz
    · have hnz : (-z) % 2 = 0 := by omega
      simp [hz, hnz]
    · have hnz : (-z) % 2 = 1 := by omega
      simp [hz, hnz]

lemma upperParityAux_zero (k i : ℕ) : upperParityAux k (fun _ => 0) i = false := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [upperParityAux, ih, Bool.false_xor]
    split_ifs <;> rfl

lemma upperParityAux_congr {k : ℕ} (f g : Fin k → ℤ) (i : ℕ)
    (h : ∀ j : Fin k, i < j.val → decide (f j % 2 ≠ 0) = decide (g j % 2 ≠ 0)) :
    upperParityAux k f i = upperParityAux k g i := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [upperParityAux]
    have h1 := ih (fun j => f j.castSucc) (fun j => g j.castSucc)
      (fun j hj => h j.castSucc hj)
    rw [h1]
    by_cases him : i < m
    · simp only [him, ↓reduceIte, h ⟨m, Nat.lt_succ_self m⟩ him]
    · simp [him]

lemma upperParityAux_xor {k : ℕ} (f g : Fin k → ℤ) (i : ℕ) :
    upperParityAux k (fun j => f j + g j) i =
      xor (upperParityAux k f i) (upperParityAux k g i) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [upperParityAux, ih]
    by_cases him : i < m
    · simp only [him, ↓reduceIte, int_mod2_add]
      cases upperParityAux m (fun j => f j.castSucc) i <;>
        cases upperParityAux m (fun j => g j.castSucc) i <;>
        cases decide (f ⟨m, Nat.lt_succ_self m⟩ % 2 ≠ 0) <;>
        cases decide (g ⟨m, Nat.lt_succ_self m⟩ % 2 ≠ 0) <;> rfl
    · simp [him]

lemma upperParityAux_zero_above {k : ℕ} (y : Fin k → ℤ) (j : ℕ)
    (h : ∀ i : Fin k, j < i.val → y i = 0) : upperParityAux k y j = false := by
  rw [upperParityAux_congr y (fun _ => 0) j (fun i hi => by rw [h i hi])]
  exact upperParityAux_zero k j

/-- Finite-rank Tararin Klein-bottle tower `K_r` (`r : ℕ`), with coordinates `val : Fin r → ℤ`
and twisted semidirect multiplication `(x * y)_i = (-1)^{∑_{j > i} y_j} x_i + y_i`. -/
@[ext]
structure KleinTower (r : ℕ) where
  val : Fin r → ℤ

def ktMul {r : ℕ} (x y : KleinTower r) : KleinTower r :=
  ⟨fun i => upperSign y.val i * x.val i + y.val i⟩

def ktInv {r : ℕ} (x : KleinTower r) : KleinTower r :=
  ⟨fun i => -(upperSign x.val i * x.val i)⟩

lemma upperParityAux_ktMul {r : ℕ} (x y : KleinTower r) (i : ℕ) :
    upperParityAux r (ktMul x y).val i =
      xor (upperParityAux r x.val i) (upperParityAux r y.val i) := by
  rw [← upperParityAux_xor x.val y.val i]
  apply upperParityAux_congr
  intro j _
  change decide (((if upperParityAux r y.val j.val then (-1 : ℤ) else 1) * x.val j + y.val j) % 2 ≠ 0) =
    decide ((x.val j + y.val j) % 2 ≠ 0)
  rw [int_mod2_add, int_mod2_sign_mul, int_mod2_add]

lemma upperSign_mul {r : ℕ} (x y : KleinTower r) (i : Fin r) :
    upperSign (ktMul x y).val i = upperSign x.val i * upperSign y.val i := by
  dsimp [upperSign]
  rw [upperParityAux_ktMul]
  cases upperParityAux r x.val i.val <;> cases upperParityAux r y.val i.val <;> rfl

lemma upperSign_sq {r : ℕ} (x : KleinTower r) (i : Fin r) :
    upperSign x.val i * upperSign x.val i = 1 := by
  dsimp [upperSign]
  cases upperParityAux r x.val i.val <;> rfl

instance instGroupKleinTower (r : ℕ) : Group (KleinTower r) where
  one := ⟨fun _ => 0⟩
  mul := ktMul
  inv := ktInv
  mul_assoc x y z := by
    ext i
    change upperSign z.val i * (upperSign y.val i * x.val i + y.val i) + z.val i =
      upperSign (ktMul y z).val i * x.val i + (upperSign z.val i * y.val i + z.val i)
    rw [upperSign_mul]
    ring
  one_mul x := by
    ext i
    change upperSign x.val i * 0 + x.val i = x.val i
    ring
  mul_one x := by
    ext i
    change upperSign (fun _ => 0) i * x.val i + 0 = x.val i
    have h1 : upperSign (fun _ : Fin r => (0 : ℤ)) i = 1 := by
      dsimp [upperSign]; rw [upperParityAux_zero]; rfl
    rw [h1]; ring
  inv_mul_cancel x := by
    ext i
    change upperSign x.val i * (-(upperSign x.val i * x.val i)) + x.val i = 0
    have hsq := upperSign_sq x i
    calc upperSign x.val i * (-(upperSign x.val i * x.val i)) + x.val i
        = -((upperSign x.val i * upperSign x.val i) * x.val i) + x.val i := by ring
      _ = -(1 * x.val i) + x.val i := by rw [hsq]
      _ = 0 := by ring

/-- Highest nonzero coordinate index of a vector `x : Fin k → ℤ`. -/
def topCoordAux : (k : ℕ) → (Fin k → ℤ) → Option (Fin k)
  | 0, _ => none
  | m + 1, x =>
    if x ⟨m, Nat.lt_succ_self m⟩ ≠ 0 then some ⟨m, Nat.lt_succ_self m⟩
    else (topCoordAux m (fun j => x j.castSucc)).map Fin.castSucc

lemma topCoordAux_none_iff {k : ℕ} (x : Fin k → ℤ) :
    topCoordAux k x = none ↔ ∀ i : Fin k, x i = 0 := by
  induction k with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ m ih =>
    simp only [topCoordAux]
    split_ifs with hm
    · exact ⟨False.elim, fun hall => False.elim (hm (hall ⟨m, Nat.lt_succ_self m⟩))⟩
    · have hm0 : x ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
      rw [Option.map_eq_none_iff, ih]
      constructor
      · intro h i
        by_cases him : i.val < m
        · exact h ⟨i.val, him⟩
        · have hiLt := i.isLt
          have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hm0
      · intro hall j; exact hall j.castSucc

lemma topCoordAux_some_spec {k : ℕ} (x : Fin k → ℤ) (j : Fin k)
    (h : topCoordAux k x = some j) :
    x j ≠ 0 ∧ ∀ i : Fin k, j.val < i.val → x i = 0 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    simp only [topCoordAux] at h
    split_ifs at h with hm
    · cases h
      exact ⟨hm, fun i hi => by have := i.isLt; dsimp at hi; omega⟩
    · have hm0 : x ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
      rw [Option.map_eq_some_iff] at h
      rcases h with ⟨j', hj', rfl⟩
      rcases ih (fun a => x a.castSucc) j' hj' with ⟨hnz, hzero⟩
      refine ⟨hnz, fun i hi => ?_⟩
      by_cases him : i.val < m
      · exact hzero ⟨i.val, him⟩ hi
      · have hiLt := i.isLt
        have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hm0

lemma topCoordAux_eq_some_of {k : ℕ} (x : Fin k → ℤ) (j : Fin k)
    (hnz : x j ≠ 0) (hzero : ∀ i : Fin k, j.val < i.val → x i = 0) :
    topCoordAux k x = some j := by
  cases h : topCoordAux k x with
  | none =>
    exact False.elim (hnz ((topCoordAux_none_iff x).mp h j))
  | some j' =>
    rcases topCoordAux_some_spec x j' h with ⟨hnz', hzero'⟩
    have heq : j' = j := by
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hnz (hzero' j hlt)
      · exact hnz' (hzero j' hgt)
    rw [heq]

/-- Sign-vector left order `kleinOrder r ε` on `KleinTower r`: positive iff the highest nonzero
coordinate `j` has sign matching `ε j`. -/
def kleinOrder (r : ℕ) (ε : Fin r → Bool) : LeftOrder (KleinTower r) where
  pos x := match topCoordAux r x.val with
    | none => False
    | some j => if ε j then 0 < x.val j else x.val j < 0
  mul_closed {x y} hx hy := by
    cases htx : topCoordAux r x.val with
    | none => rw [htx] at hx; exact False.elim hx
    | some jx =>
      cases hty : topCoordAux r y.val with
      | none => rw [hty] at hy; exact False.elim hy
      | some jy =>
        rw [htx] at hx; rw [hty] at hy
        rcases topCoordAux_some_spec x.val jx htx with ⟨hnzx, hzerox⟩
        rcases topCoordAux_some_spec y.val jy hty with ⟨hnzy, hzeroy⟩
        rcases Nat.lt_trichotomy jx.val jy.val with hlt | heq | hgt
        · have htop : topCoordAux r (x * y).val = some jy := by
            apply topCoordAux_eq_some_of
            · change upperSign y.val jy * x.val jy + y.val jy ≠ 0
              rw [hzerox jy hlt]; simp [hnzy]
            · intro i hi
              change upperSign y.val i * x.val i + y.val i = 0
              rw [hzerox i (Nat.lt_trans hlt hi), hzeroy i hi]; simp
          rw [htop]
          change if ε jy then 0 < upperSign y.val jy * x.val jy + y.val jy
                 else upperSign y.val jy * x.val jy + y.val jy < 0
          rw [hzerox jy hlt]; simpa using hy
        · have hjeq : jx = jy := Fin.ext heq
          subst hjeq
          have hsign : upperSign y.val jx = 1 := by
            dsimp [upperSign]; rw [upperParityAux_zero_above y.val jx.val hzeroy]; rfl
          have hsum_pos : if ε jx then 0 < x.val jx + y.val jx else x.val jx + y.val jx < 0 := by
            cases hε : ε jx <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢ <;> omega
          have hsum_nz : x.val jx + y.val jx ≠ 0 := by
            cases hε : ε jx <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hsum_pos <;> omega
          have htop : topCoordAux r (x * y).val = some jx := by
            apply topCoordAux_eq_some_of
            · change upperSign y.val jx * x.val jx + y.val jx ≠ 0
              rw [hsign, one_mul]; exact hsum_nz
            · intro i hi
              change upperSign y.val i * x.val i + y.val i = 0
              rw [hzerox i hi, hzeroy i hi]; simp
          rw [htop]
          change if ε jx then 0 < upperSign y.val jx * x.val jx + y.val jx
                 else upperSign y.val jx * x.val jx + y.val jx < 0
          rw [hsign, one_mul]; exact hsum_pos
        · have hsign : upperSign y.val jx = 1 := by
            dsimp [upperSign]
            rw [upperParityAux_zero_above y.val jx.val (fun i hi => hzeroy i (Nat.lt_trans hgt hi))]; rfl
          have htop : topCoordAux r (x * y).val = some jx := by
            apply topCoordAux_eq_some_of
            · change upperSign y.val jx * x.val jx + y.val jx ≠ 0
              rw [hsign, one_mul, hzeroy jx hgt, add_zero]; exact hnzx
            · intro i hi
              change upperSign y.val i * x.val i + y.val i = 0
              rw [hzerox i hi, hzeroy i (Nat.lt_trans hgt hi)]; simp
          rw [htop]
          change if ε jx then 0 < upperSign y.val jx * x.val jx + y.val jx
                 else upperSign y.val jx * x.val jx + y.val jx < 0
          rw [hsign, one_mul, hzeroy jx hgt, add_zero]; exact hx
  antisym {x} hx hxi := by
    cases htx : topCoordAux r x.val with
    | none => rw [htx] at hx; exact False.elim hx
    | some j =>
      rw [htx] at hx
      rcases topCoordAux_some_spec x.val j htx with ⟨hnz, hzero⟩
      have hsign : upperSign x.val j = 1 := by
        dsimp [upperSign]; rw [upperParityAux_zero_above x.val j.val hzero]; rfl
      have htopi : topCoordAux r (x⁻¹).val = some j := by
        apply topCoordAux_eq_some_of
        · change -(upperSign x.val j * x.val j) ≠ 0; rw [hsign, one_mul]; omega
        · intro i hi; change -(upperSign x.val i * x.val i) = 0; rw [hzero i hi]; simp
      rw [htopi] at hxi
      change (if ε j then 0 < -(upperSign x.val j * x.val j)
              else -(upperSign x.val j * x.val j) < 0) at hxi
      rw [hsign, one_mul] at hxi
      cases hε : ε j <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hx hxi <;> omega
  trichotomy {x} hne := by
    cases htx : topCoordAux r x.val with
    | none =>
      exfalso; apply hne; ext i; exact (topCoordAux_none_iff x.val).mp htx i
    | some j =>
      rcases topCoordAux_some_spec x.val j htx with ⟨hnz, hzero⟩
      have hsign : upperSign x.val j = 1 := by
        dsimp [upperSign]; rw [upperParityAux_zero_above x.val j.val hzero]; rfl
      have htopi : topCoordAux r (x⁻¹).val = some j := by
        apply topCoordAux_eq_some_of
        · change -(upperSign x.val j * x.val j) ≠ 0; rw [hsign, one_mul]; omega
        · intro i hi; change -(upperSign x.val i * x.val i) = 0; rw [hzero i hi]; simp
      rw [htopi]
      change (if ε j then 0 < x.val j else x.val j < 0) ∨
        (if ε j then 0 < -(upperSign x.val j * x.val j)
         else -(upperSign x.val j * x.val j) < 0)
      rw [hsign, one_mul]
      cases hε : ε j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Basis generator `t_k` of `KleinTower r`: `1` at coordinate `k` and `0` elsewhere. -/
def ktGen {r : ℕ} (k : Fin r) : KleinTower r :=
  ⟨fun i => if i = k then 1 else 0⟩

/-- **Main Theorem 6 (`klein_tower_complete_classification_and_condorcet`, M5)**:
Complete classification and Condorcet rigidity for all finite Tararin Klein-bottle towers
`KleinTower r` (`r : ℕ`):
1. `KleinTower r` is non-abelian for every `r ≥ 2`;
2. Exact bijection `LeftOrder (KleinTower r) ≃ (Fin r → Bool)` (cardinality `2^r` in `klein_tower_left_order_card`);
3. Unconditional closure under every odd voter count `2k + 1` and `IsCondorcetDomain (KleinTower r)`. -/
theorem klein_tower_complete_classification_and_condorcet :
    (∀ (r : ℕ) (hr : 2 ≤ r),
      ktGen (⟨1, by omega⟩ : Fin r) * ktGen (⟨0, by omega⟩ : Fin r) ≠
      ktGen (⟨0, by omega⟩ : Fin r) * ktGen (⟨1, by omega⟩ : Fin r)) ∧
    (∀ (r : ℕ) (ε₁ ε₂ : Fin r → Bool), kleinOrder r ε₁ = kleinOrder r ε₂ → ε₁ = ε₂) ∧
    (∀ (r : ℕ) (P : LeftOrder (KleinTower r)), ∃ ε : Fin r → Bool, P = kleinOrder r ε) ∧
    (∀ (r : ℕ), Nonempty (LeftOrder (KleinTower r) ≃ (Fin r → Bool))) ∧
    (∀ (r k : ℕ) (ps : Fin (2 * k + 1) → LeftOrder (KleinTower r)),
      ∃ M : LeftOrder (KleinTower r), ∀ x, M.pos x ↔ majOdd ps x) ∧
    (∀ r : ℕ, IsCondorcetDomain (KleinTower r)) := by
  classical
  have hpar_gen : ∀ (m : ℕ) (k : Fin m) (idx : ℕ), idx < k.val →
      upperParityAux m (fun a : Fin m => if a = k then (1 : ℤ) else 0) idx = true := by
    intro m; induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ s ihs =>
      intro k idx hlt
      simp only [upperParityAux]
      by_cases hks : k.val = s
      · have h0 : upperParityAux s (fun a : Fin s => if a.castSucc = k then (1 : ℤ) else 0) idx = false := by
          apply upperParityAux_zero_above; intro a _
          have : a.castSucc ≠ k := fun h => by
            have hv := congrArg Fin.val h; dsimp [Fin.castSucc] at hv; have := a.isLt; omega
          simp [this]
        have hlt' : idx < s := by omega
        have hkeq : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = k := Fin.ext hks.symm
        simp [h0, hlt', hkeq]
      · let k' : Fin s := ⟨k.val, by have := k.isLt; omega⟩
        have hrec := ihs k' idx hlt
        have hc : upperParityAux s (fun a : Fin s => if a.castSucc = k then (1 : ℤ) else 0) idx =
            upperParityAux s (fun a : Fin s => if a = k' then (1 : ℤ) else 0) idx := by
          apply upperParityAux_congr; intro a _
          by_cases ha : a = k'
          · have ha' : a.castSucc = k := Fin.ext (by rw [ha]; rfl)
            simp only [ha', ↓reduceIte]
            simp only [ha, ↓reduceIte]
          · have ha' : a.castSucc ≠ k := fun h => ha (Fin.ext (by simpa [k'] using congrArg Fin.val h))
            simp only [ha', ↓reduceIte]
            simp only [ha, ↓reduceIte]
        have hne : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) ≠ k := fun h => hks (congrArg Fin.val h).symm
        rw [hc, hrec]; simp [hne]
  have hnonab : ∀ (r : ℕ) (hr : 2 ≤ r),
      ktGen (⟨1, by omega⟩ : Fin r) * ktGen (⟨0, by omega⟩ : Fin r) ≠
      ktGen (⟨0, by omega⟩ : Fin r) * ktGen (⟨1, by omega⟩ : Fin r) := by
    intro r hr heq
    have h0 := congrFun (congrArg KleinTower.val heq) (⟨0, by omega⟩ : Fin r)
    change upperSign (ktGen ⟨0, by omega⟩).val ⟨0, by omega⟩ * (ktGen ⟨1, by omega⟩).val ⟨0, by omega⟩ +
        (ktGen ⟨0, by omega⟩).val ⟨0, by omega⟩ =
      upperSign (ktGen ⟨1, by omega⟩).val ⟨0, by omega⟩ * (ktGen ⟨0, by omega⟩).val ⟨0, by omega⟩ +
        (ktGen ⟨1, by omega⟩).val ⟨0, by omega⟩ at h0
    have hp1 : upperSign (ktGen (⟨1, by omega⟩ : Fin r)).val ⟨0, by omega⟩ = -1 := by
      dsimp [upperSign, ktGen]
      rw [hpar_gen r ⟨1, by omega⟩ 0 Nat.zero_lt_one]
      rfl
    rw [hp1] at h0
    simp [ktGen] at h0
  have hinj : ∀ (r : ℕ) (ε₁ ε₂ : Fin r → Bool), kleinOrder r ε₁ = kleinOrder r ε₂ → ε₁ = ε₂ := by
    intro r ε₁ ε₂ heq
    funext k
    have htop : topCoordAux r (ktGen k).val = some k := by
      apply topCoordAux_eq_some_of
      · simp [ktGen]
      · intro i hi; dsimp [ktGen]; have : i ≠ k := fun h => by subst h; omega
        simp [this]
    have hpt : (kleinOrder r ε₁).pos (ktGen k) = (kleinOrder r ε₂).pos (ktGen k) := by rw [heq]
    dsimp [kleinOrder] at hpt
    rw [htop] at hpt
    simp only [ktGen, ↓reduceIte] at hpt
    cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> rw [h1, h2] at hpt <;> simp at hpt
  have hsurj : ∀ (r : ℕ) (P : LeftOrder (KleinTower r)), ∃ ε : Fin r → Bool, P = kleinOrder r ε := by
    intro r P
    let ε : Fin r → Bool := fun k => decide (P.pos (ktGen k))
    refine ⟨ε, ?_⟩
    have hstrong : ∀ (m : ℕ) (x : KleinTower r) (j : Fin r),
        topCoordAux r x.val = some j → j.val < m → (P.pos x ↔ (kleinOrder r ε).pos x) := by
      intro m
      induction m with
      | zero => intro _ _ _ h; omega
      | succ d ih =>
        intro x j htop hjlt
        rcases topCoordAux_some_spec x.val j htop with ⟨hnz, hzero⟩
        have hpos_of_gt : ∀ (Q : LeftOrder (KleinTower r)),
            Q.pos (ktGen j) →
            (∀ (g : KleinTower r) (j' : Fin r), topCoordAux r g.val = some j' → j'.val < j.val →
              (Q.pos g ↔ ¬ Q.pos ⟨fun i => -g.val i⟩)) →
            ∀ (y : KleinTower r), topCoordAux r y.val = some j → 0 < y.val j → Q.pos y := by
          intro Q hQj hflip y hty hypos
          rcases topCoordAux_some_spec y.val j hty with ⟨_, hyz⟩
          let g : KleinTower r := ⟨fun i => if i.val < j.val then y.val i else 0⟩
          have hpow_gen : ∀ n : ℕ, (ktGen j ^ n).val = fun i => if i = j then (n : ℤ) else 0 := by
            intro n; induction n with
            | zero => funext i; change (0 : ℤ) = _; split_ifs <;> rfl
            | succ s ihs =>
              rw [pow_succ']
              funext i
              change upperSign (ktGen j ^ s).val i * (ktGen j).val i + (ktGen j ^ s).val i = _
              rw [ihs]
              by_cases hij : i = j
              · subst i
                have hsign : upperSign (fun a => if a = j then (s : ℤ) else 0) j = 1 := by
                  dsimp [upperSign]
                  rw [upperParityAux_zero_above _ j.val (fun a ha => by
                    have : a ≠ j := fun h => by subst h; omega
                    simp [this])]; rfl
                simp [ktGen, hsign]; omega
              · simp [ktGen, hij]
          let n := (y.val j).natAbs
          have hn_pos : 0 < n := Int.natAbs_pos.mpr (by omega)
          have hn_cast : (n : ℤ) = y.val j := Int.natAbs_of_nonneg (by omega)
          have hy_decomp : y = ktGen j ^ n * g := by
            ext i
            change y.val i = upperSign g.val i * (ktGen j ^ n).val i + g.val i
            rw [hpow_gen n]
            by_cases hij : i = j
            · subst i
              have hsign : upperSign g.val j = 1 := by
                dsimp [upperSign]
                rw [upperParityAux_zero_above g.val j.val (fun a ha => by dsimp [g]; split_ifs <;> omega)]; rfl
              have hgj : g.val j = 0 := by dsimp [g]; simp
              simp [hsign, hgj, hn_cast]
            · simp only [hij, ↓reduceIte, mul_zero, zero_add]
              dsimp [g]
              by_cases hilt : i.val < j.val
              · simp [hilt]
              · simp only [hilt, ↓reduceIte]
                have hgt : j.val < i.val := by
                  have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
                exact hyz i hgt
          have hconj_id : ktGen j * g = ⟨fun i => -g.val i⟩ * ktGen j := by
            ext i
            change upperSign g.val i * (ktGen j).val i + g.val i =
              upperSign (ktGen j).val i * (-g.val i) + (ktGen j).val i
            by_cases hij : i = j
            · subst i
              have hsg : upperSign g.val j = 1 := by
                dsimp [upperSign]
                rw [upperParityAux_zero_above g.val j.val (fun a ha => by dsimp [g]; split_ifs <;> omega)]; rfl
              have hgj : g.val j = 0 := by dsimp [g]; simp
              simp [ktGen, hsg, hgj]
            · simp only [ktGen, hij, ↓reduceIte, mul_zero, zero_add, add_zero]
              by_cases hilt : i.val < j.val
              · have hst : upperSign (fun a : Fin r => if a = j then (1 : ℤ) else 0) i = -1 := by
                  dsimp [upperSign]; rw [hpar_gen r j i.val hilt]; rfl
                rw [hst]; ring
              · have hg0 : g.val i = 0 := by dsimp [g]; simp [hilt]
                rw [hg0]; simp
          have htg_pos : Q.pos (ktGen j * g) := by
            cases htg : topCoordAux r g.val with
            | none =>
              have hg_one : g = 1 := by ext i; exact (topCoordAux_none_iff g.val).mp htg i
              rw [hg_one, mul_one]; exact hQj
            | some j' =>
              have hj'lt : j'.val < j.val := by
                have hnz' := (topCoordAux_some_spec g.val j' htg).1
                dsimp [g] at hnz'
                by_cases h : j'.val < j.val
                · exact h
                · simp [h] at hnz'
              by_cases hQg : Q.pos g
              · exact Q.mul_closed hQj hQg
              · have hQneg : Q.pos ⟨fun i => -g.val i⟩ := by
                  by_contra hn; exact hQg ((hflip g j' htg hj'lt).mpr hn)
                rw [hconj_id]
                exact Q.mul_closed hQneg hQj
          rw [hy_decomp]
          have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
          rw [hn1, pow_succ, mul_assoc]
          by_cases hn_eq1 : n - 1 = 0
          · rw [hn_eq1, pow_zero, one_mul]; exact htg_pos
          · exact Q.mul_closed (Q.npow_pos hQj (n - 1) (by omega)) htg_pos
        have hflip_P : ∀ (g : KleinTower r) (j' : Fin r), topCoordAux r g.val = some j' → j'.val < j.val →
            (P.pos g ↔ ¬ P.pos ⟨fun i => -g.val i⟩) := by
          intro g j' htg hj'lt
          have htop_neg : topCoordAux r (fun i => -g.val i) = some j' := by
            rcases topCoordAux_some_spec g.val j' htg with ⟨hnz', hzero'⟩
            apply topCoordAux_eq_some_of
            · omega
            · intro i hi; rw [hzero' i hi]; rfl
          rw [ih g j' htg (by omega), ih ⟨fun i => -g.val i⟩ j' htop_neg (by omega)]
          dsimp [kleinOrder]
          rw [htg, htop_neg]
          have hnz' := (topCoordAux_some_spec g.val j' htg).1
          cases hε : ε j' <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] <;> omega
        have hflip_opp : ∀ (g : KleinTower r) (j' : Fin r), topCoordAux r g.val = some j' → j'.val < j.val →
            ((oppOrder P).pos g ↔ ¬ (oppOrder P).pos ⟨fun i => -g.val i⟩) := by
          intro g j' htg hj'lt
          have hne_g : g ≠ 1 := fun h => (topCoordAux_some_spec g.val j' htg).1 (by rw [h]; rfl)
          have hne_ng : (⟨fun i => -g.val i⟩ : KleinTower r) ≠ 1 := fun h => by
            have h1 := (topCoordAux_some_spec g.val j' htg).1
            have h2 := congrFun (congrArg KleinTower.val h) j'
            change -g.val j' = 0 at h2; omega
          have hopp_iff : ∀ u, u ≠ 1 → ((oppOrder P).pos u ↔ ¬ P.pos u) := fun u hu =>
            ⟨fun hi hp => P.antisym hp hi, fun hnp => P.inv_pos_of_not_pos hu hnp⟩
          rw [hopp_iff g hne_g, hopp_iff _ hne_ng]
          have hf := hflip_P g j' htg hj'lt
          tauto
        have ht_ne : ktGen j ≠ 1 := fun h => by
          have := congrFun (congrArg KleinTower.val h) j
          change (if j = j then (1 : ℤ) else 0) = 0 at this
          simp at this
        have hsign : upperSign x.val j = 1 := by
          dsimp [upperSign]; rw [upperParityAux_zero_above x.val j.val hzero]; rfl
        have htop_inv : topCoordAux r (x⁻¹).val = some j := by
          apply topCoordAux_eq_some_of
          · change -(upperSign x.val j * x.val j) ≠ 0; rw [hsign, one_mul]; omega
          · intro i hi; change -(upperSign x.val i * x.val i) = 0; rw [hzero i hi]; simp
        have hinv_j : (x⁻¹).val j = -x.val j := by
          change -(upperSign x.val j * x.val j) = -x.val j; rw [hsign, one_mul]
        dsimp [kleinOrder]; rw [htop]
        by_cases hPj : P.pos (ktGen j)
        · have hεt : ε j = true := decide_eq_true hPj
          simp only [hεt, ↓reduceIte]
          constructor
          · intro hPx
            by_contra hle
            have hinv_pos : 0 < (x⁻¹).val j := by omega
            exact P.antisym hPx (hpos_of_gt P hPj hflip_P x⁻¹ htop_inv hinv_pos)
          · intro hxpos
            exact hpos_of_gt P hPj hflip_P x htop hxpos
        · have hεf : ε j = false := decide_eq_false hPj
          have hQj : (oppOrder P).pos (ktGen j) := P.inv_pos_of_not_pos ht_ne hPj
          simp only [hεf, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hPx
            by_contra hge
            have hxpos : 0 < x.val j := by omega
            have hQpos : (oppOrder P).pos x := hpos_of_gt (oppOrder P) hQj hflip_opp x htop hxpos
            exact P.antisym hPx hQpos
          · intro hxneg
            have hinv_pos : 0 < (x⁻¹).val j := by omega
            have hQi : (oppOrder P).pos x⁻¹ := hpos_of_gt (oppOrder P) hQj hflip_opp x⁻¹ htop_inv hinv_pos
            dsimp [oppOrder] at hQi; rwa [inv_inv] at hQi
    ext x
    cases htx : topCoordAux r x.val with
    | none =>
      have hx1 : x = 1 := by ext i; exact (topCoordAux_none_iff x.val).mp htx i
      subst hx1; dsimp [kleinOrder]; rw [htx]
      exact ⟨fun h => False.elim (P.not_one h), False.elim⟩
    | some j =>
      exact hstrong r x j htx j.isLt
  have hEquiv : ∀ r : ℕ, Nonempty (LeftOrder (KleinTower r) ≃ (Fin r → Bool)) := by
    intro r
    exact ⟨(Equiv.ofBijective (kleinOrder r) ⟨hinj r, fun P => let ⟨ε, hε⟩ := hsurj r P; ⟨ε, hε.symm⟩⟩).symm⟩
  have hodd_kt : ∀ (r k : ℕ) (ps : Fin (2 * k + 1) → LeftOrder (KleinTower r)),
      ∃ M : LeftOrder (KleinTower r), ∀ x, M.pos x ↔ majOdd ps x := by
    intro r k ps
    let ε_maj : Fin r → Bool := fun j => decide (majOdd ps (ktGen j))
    refine ⟨kleinOrder r ε_maj, fun x => ?_⟩
    have hps_eq : ∀ i : Fin (2 * k + 1),
        ps i = kleinOrder r (fun j => decide ((ps i).pos (ktGen j))) := by
      intro i
      rcases hsurj r (ps i) with ⟨εi, hεi⟩
      have hsame : εi = fun j => decide ((ps i).pos (ktGen j)) := by
        funext j
        have htop : topCoordAux r (ktGen j).val = some j := by
          apply topCoordAux_eq_some_of
          · simp [ktGen]
          · intro a ha; dsimp [ktGen]; have : a ≠ j := fun h => by subst h; omega
            simp [this]
        have hpt : (ps i).pos (ktGen j) ↔ εi j = true := by
          rw [hεi]; dsimp [kleinOrder]; rw [htop]; simp only [ktGen, ↓reduceIte]
          cases εi j <;> simp
        cases hval : εi j
        · symm; exact decide_eq_false (fun h => by have := hpt.mp h; rw [hval] at this; cases this)
        · symm; exact decide_eq_true (hpt.mpr hval)
      rw [← hsame]; exact hεi
    cases htx : topCoordAux r x.val with
    | none =>
      have hx1 : x = 1 := by ext i; exact (topCoordAux_none_iff x.val).mp htx i
      subst hx1; dsimp [kleinOrder]; rw [htx]
      exact ⟨False.elim, fun h => (odd_voter_majority_antisym_trichotomy.1 k ps).1 h⟩
    | some j =>
      rcases topCoordAux_some_spec x.val j htx with ⟨hnz, _⟩
      dsimp [kleinOrder]; rw [htx]
      have ht_ne : ktGen j ≠ 1 := fun h => by
        have := congrFun (congrArg KleinTower.val h) j
        change (if j = j then (1 : ℤ) else 0) = 0 at this
        simp at this
      have hpos_iff_gen : 0 < x.val j → ∀ i : Fin (2 * k + 1), (ps i).pos x ↔ (ps i).pos (ktGen j) := by
        intro hxpos i
        have hpos_i : (ps i).pos x ↔ (kleinOrder r (fun j => decide ((ps i).pos (ktGen j)))).pos x :=
          Iff.of_eq (congrArg (fun P => P.pos x) (hps_eq i))
        rw [hpos_i]; dsimp [kleinOrder]; rw [htx]
        by_cases hp : (ps i).pos (ktGen j)
        · simp [hp, hxpos]
        · have hnot : ¬ x.val j < 0 := by omega
          simp [hp, hnot]
      have hneg_iff_gen : x.val j < 0 → ∀ i : Fin (2 * k + 1), (ps i).pos x ↔ (ps i).pos (ktGen j)⁻¹ := by
        intro hxneg i
        have hpos_i : (ps i).pos x ↔ (kleinOrder r (fun j => decide ((ps i).pos (ktGen j)))).pos x :=
          Iff.of_eq (congrArg (fun P => P.pos x) (hps_eq i))
        rw [hpos_i]; dsimp [kleinOrder]; rw [htx]
        by_cases hp : (ps i).pos (ktGen j)
        · have hni : ¬ (ps i).pos (ktGen j)⁻¹ := (ps i).antisym hp
          have hnot : ¬ 0 < x.val j := by omega
          simp [hp, hnot, hni]
        · have hi : (ps i).pos (ktGen j)⁻¹ := (ps i).inv_pos_of_not_pos ht_ne hp
          simp [hp, hxneg, hi]
      have hmaj_congr : ∀ {a b : KleinTower r}, (∀ i, (ps i).pos a ↔ (ps i).pos b) →
          (majOdd ps a ↔ majOdd ps b) := by
        intro a b hab
        unfold majOdd
        have hf : Finset.univ.filter (fun i => (ps i).pos a) =
            Finset.univ.filter (fun i => (ps i).pos b) := by
          ext i; simp [hab i]
        rw [hf]
      by_cases hmaj : majOdd ps (ktGen j)
      · have hεt : ε_maj j = true := decide_eq_true hmaj
        simp only [hεt, ↓reduceIte]
        by_cases hxpos : 0 < x.val j
        · rw [hmaj_congr (hpos_iff_gen hxpos)]
          exact ⟨fun _ => hmaj, fun _ => hxpos⟩
        · have hxneg : x.val j < 0 := by omega
          rw [hmaj_congr (hneg_iff_gen hxneg)]
          have hnm : ¬ majOdd ps (ktGen j)⁻¹ :=
            (odd_voter_majority_antisym_trichotomy.1 k ps).2.1 (ktGen j) hmaj
          exact ⟨fun h => False.elim (hxpos h), fun h => False.elim (hnm h)⟩
      · have hεf : ε_maj j = false := decide_eq_false hmaj
        simp only [hεf, Bool.false_eq_true, ↓reduceIte]
        have hmi : majOdd ps (ktGen j)⁻¹ :=
          ((odd_voter_majority_antisym_trichotomy.1 k ps).2.2.1 (ktGen j) ht_ne).resolve_left hmaj
        by_cases hxneg : x.val j < 0
        · rw [hmaj_congr (hneg_iff_gen hxneg)]
          exact ⟨fun _ => hmi, fun _ => hxneg⟩
        · have hxpos : 0 < x.val j := by omega
          rw [hmaj_congr (hpos_iff_gen hxpos)]
          exact ⟨fun h => False.elim (hxneg h), fun h => False.elim (hmaj h)⟩
  refine ⟨hnonab, hinj, hsurj, hEquiv, hodd_kt, fun r P₁ P₂ P₃ => ?_⟩
  let ps : Fin 3 → LeftOrder (KleinTower r) := fun i => match i with | ⟨0,_⟩ => P₁ | ⟨1,_⟩ => P₂ | ⟨2,_⟩ => P₃
  rcases hodd_kt r 1 ps with ⟨M, hM⟩
  exact ⟨M, fun x => (hM x).trans (odd_voter_majority_antisym_trichotomy.2.1 P₁ P₂ P₃ x)⟩

/-! ### Infinite Uncountable Direct Limit `KInf` (M6) -/

/-- Finitely supported sequences `ℕ → ℤ`, forming the direct limit `K_∞ = ⋃_r K_r`. -/
structure KleinTowerInf where
  seq : ℕ → ℤ
  bound : ℕ
  zero_above : ∀ i : ℕ, bound ≤ i → seq i = 0

def ktiEquiv (a b : KleinTowerInf) : Prop := ∀ i : ℕ, a.seq i = b.seq i

/-- Exact quotient `KInf := Quot ktiEquiv` (finitely supported integer sequences). -/
abbrev KInf := Quot ktiEquiv

def parityRange (f : ℕ → ℤ) (i : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => xor (parityRange f i m) (if i < m then decide (f m % 2 ≠ 0) else false)

lemma parityRange_ge (f : ℕ → ℤ) (i B₁ B₂ : ℕ) (hle : B₁ ≤ B₂)
    (hz : ∀ m, B₁ ≤ m → f m = 0) : parityRange f i B₂ = parityRange f i B₁ := by
  induction B₂ with
  | zero =>
    have : B₁ = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases heq : B₁ = m + 1
    · subst heq; rfl
    · have hle' : B₁ ≤ m := by omega
      simp only [parityRange, ih hle', hz m hle']
      split_ifs <;> simp

lemma parityRange_congr (f g : ℕ → ℤ) (i B : ℕ)
    (h : ∀ m, i < m → decide (f m % 2 ≠ 0) = decide (g m % 2 ≠ 0)) :
    parityRange f i B = parityRange g i B := by
  induction B with
  | zero => rfl
  | succ m ih =>
    simp only [parityRange, ih]
    by_cases him : i < m
    · simp only [him, ↓reduceIte, h m him]
    · simp [him]

lemma parityRange_xor (f g : ℕ → ℤ) (i B : ℕ) :
    parityRange (fun m => f m + g m) i B = xor (parityRange f i B) (parityRange g i B) := by
  induction B with
  | zero => rfl
  | succ m ih =>
    simp only [parityRange, ih]
    by_cases him : i < m
    · simp only [him, ↓reduceIte, int_mod2_add]
      cases parityRange f i m <;> cases parityRange g i m <;>
        cases decide (f m % 2 ≠ 0) <;> cases decide (g m % 2 ≠ 0) <;> rfl
    · simp [him]

def ktiSign (y : KleinTowerInf) (i : ℕ) : ℤ :=
  if parityRange y.seq i y.bound then -1 else 1

lemma ktiSign_eq_of_equiv {a b : KleinTowerInf} (h : ktiEquiv a b) (i : ℕ) :
    ktiSign a i = ktiSign b i := by
  dsimp [ktiSign]
  let B := max a.bound b.bound
  have h1 : parityRange a.seq i B = parityRange a.seq i a.bound :=
    parityRange_ge a.seq i a.bound B (Nat.le_max_left _ _) a.zero_above
  have h2 : parityRange b.seq i B = parityRange b.seq i b.bound :=
    parityRange_ge b.seq i b.bound B (Nat.le_max_right _ _) b.zero_above
  have hc : parityRange a.seq i B = parityRange b.seq i B :=
    parityRange_congr a.seq b.seq i B (fun m _ => by rw [h m])
  rw [← h1, ← h2, hc]

def ktiOne : KleinTowerInf := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

def ktiMulRaw (x y : KleinTowerInf) : KleinTowerInf where
  seq i := ktiSign y i * x.seq i + y.seq i
  bound := max x.bound y.bound
  zero_above i hi := by
    rw [x.zero_above i (Nat.le_trans (Nat.le_max_left _ _) hi),
        y.zero_above i (Nat.le_trans (Nat.le_max_right _ _) hi)]
    simp

def ktiInvRaw (x : KleinTowerInf) : KleinTowerInf where
  seq i := -(ktiSign x i * x.seq i)
  bound := x.bound
  zero_above i hi := by rw [x.zero_above i hi]; simp

lemma ktiSign_mul (x y : KleinTowerInf) (i : ℕ) :
    ktiSign (ktiMulRaw x y) i = ktiSign x i * ktiSign y i := by
  dsimp [ktiSign]
  let B := max x.bound y.bound
  have hxB : parityRange x.seq i B = parityRange x.seq i x.bound :=
    parityRange_ge x.seq i x.bound B (Nat.le_max_left _ _) x.zero_above
  have hyB : parityRange y.seq i B = parityRange y.seq i y.bound :=
    parityRange_ge y.seq i y.bound B (Nat.le_max_right _ _) y.zero_above
  have hm : parityRange (ktiMulRaw x y).seq i B =
      xor (parityRange x.seq i B) (parityRange y.seq i B) := by
    rw [← parityRange_xor]
    apply parityRange_congr
    intro m _
    change decide (((if parityRange y.seq m y.bound then (-1 : ℤ) else 1) * x.seq m + y.seq m) % 2 ≠ 0) =
      decide ((x.seq m + y.seq m) % 2 ≠ 0)
    rw [int_mod2_add, int_mod2_sign_mul, int_mod2_add]
  change (if parityRange (ktiMulRaw x y).seq i B then (-1 : ℤ) else 1) = _
  rw [hm, hxB, hyB]
  cases parityRange x.seq i x.bound <;> cases parityRange y.seq i y.bound <;> rfl

lemma ktiSign_sq (x : KleinTowerInf) (i : ℕ) : ktiSign x i * ktiSign x i = 1 := by
  dsimp [ktiSign]; cases parityRange x.seq i x.bound <;> rfl

def kinfEval (x : KInf) (i : ℕ) : ℤ :=
  Quot.lift (fun a : KleinTowerInf => a.seq i) (fun _ _ h => h i) x

lemma kinf_ext {x y : KInf} (h : ∀ i, kinfEval x i = kinfEval y i) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact Quot.sound h

instance instGroupKInf : Group KInf where
  one := Quot.mk _ ktiOne
  mul x y := Quot.lift₂ (fun a b => Quot.mk _ (ktiMulRaw a b))
    (fun a b₁ b₂ hb => Quot.sound fun i => by dsimp [ktiMulRaw]; rw [ktiSign_eq_of_equiv hb i, hb i])
    (fun a₁ a₂ b ha => Quot.sound fun i => by dsimp [ktiMulRaw]; rw [ha i]) x y
  inv x := Quot.lift (fun a => Quot.mk _ (ktiInvRaw a))
    (fun a b h => Quot.sound fun i => by dsimp [ktiInvRaw]; rw [ktiSign_eq_of_equiv h i, h i]) x
  mul_assoc x y z :=
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      Quot.sound fun i => by
        change ktiSign c i * (ktiSign b i * a.seq i + b.seq i) + c.seq i =
          ktiSign (ktiMulRaw b c) i * a.seq i + (ktiSign c i * b.seq i + c.seq i)
        rw [ktiSign_mul b c i]
        ring
  one_mul x := Quot.inductionOn x fun a => Quot.sound fun i => by dsimp [ktiMulRaw, ktiOne]; ring
  mul_one x := Quot.inductionOn x fun a => Quot.sound fun i => by
    dsimp [ktiMulRaw, ktiOne, ktiSign, parityRange]; ring
  inv_mul_cancel x := Quot.inductionOn x fun a => Quot.sound fun i => by
    dsimp [ktiMulRaw, ktiInvRaw, ktiOne]
    have hsq := ktiSign_sq a i
    calc ktiSign a i * (-(ktiSign a i * a.seq i)) + a.seq i
        = -((ktiSign a i * ktiSign a i) * a.seq i) + a.seq i := by ring
      _ = -(1 * a.seq i) + a.seq i := by rw [hsq]
      _ = 0 := by ring

def kinfEmbedRaw (r : ℕ) (x : KleinTower r) : KInf :=
  Quot.mk _ ⟨fun i => if h : i < r then x.val ⟨i, h⟩ else 0, r, fun i hi => by
    have hnot : ¬ i < r := by omega
    simp [hnot]⟩

def kinfTrunc (r : ℕ) (x : KInf) : KleinTower r :=
  ⟨fun i => kinfEval x i.val⟩

lemma parityRange_embed (r : ℕ) (y : KleinTower r) (i : ℕ) :
    ∀ k : ℕ, (hk : k ≤ r) →
      parityRange (fun m => if h : m < r then y.val ⟨m, h⟩ else 0) i k =
      upperParityAux k (fun a : Fin k => y.val ⟨a.val, by omega⟩) i := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [parityRange, upperParityAux, ih (by omega)]
    by_cases him : i < m
    · have hmr : m < r := by omega
      simp [him, hmr]
    · simp [him]

/-- Canonical embedding `KleinTower r →* KInf` as a native Mathlib `MonoidHom`. -/
def kinfEmbed (r : ℕ) : KleinTower r →* KInf where
  toFun := kinfEmbedRaw r
  map_one' := by
    apply kinf_ext; intro i
    change (if h : i < r then (0 : ℤ) else 0) = (0 : ℤ)
    by_cases hi : i < r <;> simp [hi]
  map_mul' x y := by
    apply kinf_ext; intro i
    change (if h : i < r then upperSign y.val ⟨i, h⟩ * x.val ⟨i, h⟩ + y.val ⟨i, h⟩ else 0) =
      ktiSign ⟨fun m => if h : m < r then y.val ⟨m, h⟩ else 0, r, fun m hm => by
          have hnot : ¬ m < r := by omega
          simp [hnot]⟩ i *
        (if h : i < r then x.val ⟨i, h⟩ else 0) +
        (if h : i < r then y.val ⟨i, h⟩ else 0)
    by_cases hi : i < r
    · simp only [hi, ↓reduceDIte]
      have hsign : ktiSign ⟨fun m => if h : m < r then y.val ⟨m, h⟩ else 0, r, fun m hm => by
            have hnot : ¬ m < r := by omega
            simp [hnot]⟩ i =
          upperSign y.val ⟨i, hi⟩ := by
        dsimp [ktiSign, upperSign]
        rw [parityRange_embed r y i r (Nat.le_refl r)]
      rw [hsign]
    · simp [hi]

lemma kinf_exists_bound (x : KInf) : ∃ r : ℕ, ∀ i, r ≤ i → kinfEval x i = 0 :=
  Quot.inductionOn x fun a => ⟨a.bound, a.zero_above⟩

def kinfRestrictOrder (r : ℕ) (P : LeftOrder KInf) : LeftOrder (KleinTower r) where
  pos x := P.pos (kinfEmbed r x)
  mul_closed hx hy := by rw [map_mul]; exact P.mul_closed hx hy
  antisym hx hxi := by rw [map_inv] at hxi; exact P.antisym hx hxi
  trichotomy {x} hne := by
    have hne' : kinfEmbed r x ≠ 1 := fun h => hne (by
      ext i
      have hi := congrArg (fun z => kinfEval z i.val) h
      change (if h : i.val < r then x.val ⟨i.val, h⟩ else 0) = 0 at hi
      change x.val i = 0
      simpa [i.isLt] using hi)
    rcases P.trichotomy hne' with hp | hi
    · exact Or.inl hp
    · rw [← map_inv] at hi; exact Or.inr hi

def kinfGen (k : ℕ) : KInf :=
  kinfEmbed (k + 1) (ktGen ⟨k, Nat.lt_succ_self k⟩)

def kinfOrder (ε : ℕ → Bool) : LeftOrder KInf where
  pos x := ∃ r : ℕ, (∀ i, r ≤ i → kinfEval x i = 0) ∧
    (kleinOrder r (fun j => ε j.val)).pos (kinfTrunc r x)
  mul_closed {x y} hx hy := by
    rcases hx with ⟨r₁, hr1, hx1⟩
    rcases hy with ⟨r₂, hr2, hy2⟩
    let r := max r₁ r₂
    have hle1 : r₁ ≤ r := Nat.le_max_left _ _
    have hle2 : r₂ ≤ r := Nat.le_max_right _ _
    have liftPos : ∀ (r₀ : ℕ) (z : KInf), r₀ ≤ r →
        (∀ i, r₀ ≤ i → kinfEval z i = 0) →
        (kleinOrder r₀ (fun j => ε j.val)).pos (kinfTrunc r₀ z) →
        (kleinOrder r (fun j => ε j.val)).pos (kinfTrunc r z) := by
      intro r₀ z hle hz hpos
      cases ht : topCoordAux r₀ (kinfTrunc r₀ z).val with
      | none => dsimp [kleinOrder] at hpos; rw [ht] at hpos; exact False.elim hpos
      | some j =>
        dsimp [kleinOrder] at hpos ⊢; rw [ht] at hpos
        rcases topCoordAux_some_spec (kinfTrunc r₀ z).val j ht with ⟨hnz, hzero⟩
        have htopr : topCoordAux r (kinfTrunc r z).val = some ⟨j.val, by omega⟩ := by
          apply topCoordAux_eq_some_of
          · exact hnz
          · intro i hi
            by_cases hir : i.val < r₀
            · exact hzero ⟨i.val, hir⟩ hi
            · exact hz i.val (by omega)
        rw [htopr]; exact hpos
    have hx_emb : kinfEmbed r (kinfTrunc r x) = x := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval x i else 0) = kinfEval x i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr1 i (by omega)).symm
    have hy_emb : kinfEmbed r (kinfTrunc r y) = y := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval y i else 0) = kinfEval y i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr2 i (by omega)).symm
    have hxy_emb : kinfEmbed r (kinfTrunc r x * kinfTrunc r y) = x * y := by
      rw [map_mul, hx_emb, hy_emb]
    refine ⟨r, fun i hi => ?_, ?_⟩
    · rw [← hxy_emb]
      change (if h : i < r then _ else 0) = 0
      have hnot : ¬ i < r := by omega
      simp [hnot]
    · have htr_eq : kinfTrunc r (x * y) = kinfTrunc r x * kinfTrunc r y := by
        ext i; dsimp [kinfTrunc]; rw [← hxy_emb]
        change (if h : i.val < r then (kinfTrunc r x * kinfTrunc r y).val ⟨i.val, h⟩ else 0) = _
        simp only [i.isLt, ↓reduceDIte]; rfl
      rw [htr_eq]
      exact (kleinOrder r (fun j => ε j.val)).mul_closed
        (liftPos r₁ x hle1 hr1 hx1) (liftPos r₂ y hle2 hr2 hy2)
  antisym {x} hx hxi := by
    rcases hx with ⟨r₁, hr1, hx1⟩
    rcases hxi with ⟨r₂, hr2, hxi2⟩
    let r := max r₁ r₂
    have liftPos : ∀ (r₀ : ℕ) (z : KInf), r₀ ≤ r →
        (∀ i, r₀ ≤ i → kinfEval z i = 0) →
        (kleinOrder r₀ (fun j => ε j.val)).pos (kinfTrunc r₀ z) →
        (kleinOrder r (fun j => ε j.val)).pos (kinfTrunc r z) := by
      intro r₀ z hle hz hpos
      cases ht : topCoordAux r₀ (kinfTrunc r₀ z).val with
      | none => dsimp [kleinOrder] at hpos; rw [ht] at hpos; exact False.elim hpos
      | some j =>
        dsimp [kleinOrder] at hpos ⊢; rw [ht] at hpos
        rcases topCoordAux_some_spec (kinfTrunc r₀ z).val j ht with ⟨hnz, hzero⟩
        have htopr : topCoordAux r (kinfTrunc r z).val = some ⟨j.val, by omega⟩ := by
          apply topCoordAux_eq_some_of
          · exact hnz
          · intro i hi
            by_cases hir : i.val < r₀
            · exact hzero ⟨i.val, hir⟩ hi
            · exact hz i.val (by omega)
        rw [htopr]; exact hpos
    have hx_emb : kinfEmbed r (kinfTrunc r x) = x := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval x i else 0) = kinfEval x i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr1 i (by omega)).symm
    have htr_inv : kinfTrunc r x⁻¹ = (kinfTrunc r x)⁻¹ := by
      have hinv_emb : kinfEmbed r (kinfTrunc r x)⁻¹ = x⁻¹ := by rw [map_inv, hx_emb]
      ext i; dsimp [kinfTrunc]; rw [← hinv_emb]
      change (if h : i.val < r then (kinfTrunc r x)⁻¹.val ⟨i.val, h⟩ else 0) = _
      simp only [i.isLt, ↓reduceDIte]; rfl
    have h1 := liftPos r₁ x (Nat.le_max_left _ _) hr1 hx1
    have h2 := liftPos r₂ x⁻¹ (Nat.le_max_right _ _) hr2 hxi2
    rw [htr_inv] at h2
    exact (kleinOrder r (fun j => ε j.val)).antisym h1 h2
  trichotomy {x} hne := by
    rcases kinf_exists_bound x with ⟨r, hr⟩
    have hx_emb : kinfEmbed r (kinfTrunc r x) = x := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval x i else 0) = kinfEval x i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr i (by omega)).symm
    have htr_ne : kinfTrunc r x ≠ 1 := fun h => hne (by rw [← hx_emb, h, map_one])
    have hinv_emb : kinfEmbed r (kinfTrunc r x)⁻¹ = x⁻¹ := by rw [map_inv, hx_emb]
    have htr_inv : kinfTrunc r x⁻¹ = (kinfTrunc r x)⁻¹ := by
      ext i; dsimp [kinfTrunc]; rw [← hinv_emb]
      change (if h : i.val < r then (kinfTrunc r x)⁻¹.val ⟨i.val, h⟩ else 0) = _
      simp only [i.isLt, ↓reduceDIte]; rfl
    rcases (kleinOrder r (fun j => ε j.val)).trichotomy htr_ne with hp | hi
    · exact Or.inl ⟨r, hr, hp⟩
    · refine Or.inr ⟨r, fun i hi' => ?_, by rw [htr_inv]; exact hi⟩
      rw [← hinv_emb]
      change (if h : i < r then _ else 0) = 0
      have hnot : ¬ i < r := by omega
      simp [hnot]

lemma kinfOrder_gen_iff (ε : ℕ → Bool) (k : ℕ) :
    (kinfOrder ε).pos (kinfGen k) ↔ ε k = true := by
  constructor
  · rintro ⟨r, hr, hpos⟩
    have hkr : k < r := by
      by_contra hge
      have hz := hr k (by omega)
      change (if h : k < k + 1 then (ktGen ⟨k, Nat.lt_succ_self k⟩).val ⟨k, h⟩ else 0) = 0 at hz
      simp [ktGen] at hz
    have htop : topCoordAux r (kinfTrunc r (kinfGen k)).val = some ⟨k, hkr⟩ := by
      apply topCoordAux_eq_some_of
      · change (if h : k < k + 1 then (ktGen ⟨k, Nat.lt_succ_self k⟩).val ⟨k, h⟩ else 0) ≠ 0
        simp [ktGen]
      · intro i hi
        dsimp at hi
        change (if h : i.val < k + 1 then (ktGen ⟨k, Nat.lt_succ_self k⟩).val ⟨i.val, h⟩ else 0) = 0
        have hnot : ¬ i.val < k + 1 := by omega
        simp [hnot]
    dsimp [kleinOrder] at hpos
    rw [htop] at hpos
    dsimp only at hpos
    have hval : (kinfTrunc r (kinfGen k)).val ⟨k, hkr⟩ = 1 := by
      change (if h : k < k + 1 then (ktGen ⟨k, Nat.lt_succ_self k⟩).val ⟨k, h⟩ else 0) = 1
      simp [ktGen]
    rw [hval] at hpos
    cases hε : ε k <;> simp [hε] at hpos ⊢
  · intro hε
    refine ⟨k + 1, fun i hi => ?_, ?_⟩
    · change (if h : i < k + 1 then _ else 0) = 0
      have hnot : ¬ i < k + 1 := by omega
      simp [hnot]
    · have htr : kinfTrunc (k + 1) (kinfGen k) = ktGen ⟨k, Nat.lt_succ_self k⟩ := by
        ext i
        change (if h : i.val < k + 1 then (ktGen ⟨k, Nat.lt_succ_self k⟩).val ⟨i.val, h⟩ else 0) = _
        simp [i.isLt]
      rw [htr]
      have htop : topCoordAux (k + 1) (ktGen ⟨k, Nat.lt_succ_self k⟩).val =
          some ⟨k, Nat.lt_succ_self k⟩ := by
        apply topCoordAux_eq_some_of
        · simp [ktGen]
        · intro i hi; have := i.isLt; dsimp at hi; omega
      dsimp [kleinOrder]; rw [htop]; simp [ktGen, hε]

/-- **Main Theorem 7 (`infinite_klein_tower_uncountable_condorcet_boundary`, M6)**:
Uncountable non-finitely-generated boundary (non-finite generation proved in `kinf_not_finitely_generated`):
1. `kinfOrder : (ℕ → Bool) → LeftOrder KInf` is injective;
2. `LO(KInf)` is **uncountable** (Cantor diagonalization: `¬ ∃ f : ℕ → LeftOrder KInf, Function.Surjective f`);
3. Yet `IsCondorcetDomain KInf` still holds unconditionally. -/
theorem infinite_klein_tower_uncountable_condorcet_boundary :
    (∀ ε₁ ε₂ : ℕ → Bool, kinfOrder ε₁ = kinfOrder ε₂ → ε₁ = ε₂) ∧
    (¬ ∃ f : ℕ → LeftOrder KInf, Function.Surjective f) ∧
    IsCondorcetDomain KInf := by
  classical
  have hinj : ∀ ε₁ ε₂ : ℕ → Bool, kinfOrder ε₁ = kinfOrder ε₂ → ε₁ = ε₂ := by
    intro ε₁ ε₂ heq
    funext k
    have hpt : (kinfOrder ε₁).pos (kinfGen k) ↔ (kinfOrder ε₂).pos (kinfGen k) := by rw [heq]
    have hiff := (kinfOrder_gen_iff ε₁ k).symm.trans (hpt.trans (kinfOrder_gen_iff ε₂ k))
    cases h1 : ε₁ k <;> cases h2 : ε₂ k <;> simp [h1, h2] at hiff ⊢
  have huncount : ¬ ∃ f : ℕ → LeftOrder KInf, Function.Surjective f := by
    rintro ⟨f, hsurj⟩
    let diag : ℕ → Bool := fun n => !decide ((f n).pos (kinfGen n))
    rcases hsurj (kinfOrder diag) with ⟨n, hn⟩
    have hgen := kinfOrder_gen_iff diag n
    rw [← hn] at hgen
    by_cases hp : (f n).pos (kinfGen n)
    · have hd : diag n = false := by simp [diag, hp]
      have ht := hgen.mp hp; rw [hd] at ht; cases ht
    · have hd : diag n = true := by simp [diag, hp]
      exact hp (hgen.mpr hd)
  have hcond : IsCondorcetDomain KInf := by
    rw [odd_voter_majority_antisym_trichotomy.2.2]
    intro P₁ P₂ P₃ x y hx hy
    rcases kinf_exists_bound x with ⟨r₁, hr1⟩
    rcases kinf_exists_bound y with ⟨r₂, hr2⟩
    let r := max r₁ r₂
    have hx_emb : kinfEmbed r (kinfTrunc r x) = x := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval x i else 0) = kinfEval x i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr1 i (by omega)).symm
    have hy_emb : kinfEmbed r (kinfTrunc r y) = y := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval y i else 0) = kinfEval y i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr2 i (by omega)).symm
    let Q₁ := kinfRestrictOrder r P₁
    let Q₂ := kinfRestrictOrder r P₂
    let Q₃ := kinfRestrictOrder r P₃
    have hcl := odd_voter_majority_antisym_trichotomy.2.2.mp
      (klein_tower_complete_classification_and_condorcet.2.2.2.2.2 r)
      Q₁ Q₂ Q₃ (kinfTrunc r x) (kinfTrunc r y)
      (by dsimp [maj3, Q₁, Q₂, Q₃, kinfRestrictOrder]; rw [hx_emb]; exact hx)
      (by dsimp [maj3, Q₁, Q₂, Q₃, kinfRestrictOrder]; rw [hy_emb]; exact hy)
    dsimp [maj3, Q₁, Q₂, Q₃, kinfRestrictOrder] at hcl
    rwa [map_mul, hx_emb, hy_emb] at hcl
  exact ⟨hinj, huncount, hcond⟩

/-! ## Section 5: Minimal Counterexamples — `ℤ × ℤ` (M7) & Native-`ℚ` `BS(1, 2)` (M8) -/

/-- Native Mathlib multiplicative group wrapper on `ℤ × ℤ`. -/
abbrev Z2 := Multiplicative (ℤ × ℤ)

/-- Integer linear lexicographic order on `Z2 = Multiplicative (ℤ × ℤ)` defined by two linear
functionals with nonzero determinant `a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
def z2LexOrder (a₁ b₁ a₂ b₂ : ℤ) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) : LeftOrder Z2 where
  pos x :=
    let p := Multiplicative.toAdd x
    a₁ * p.1 + b₁ * p.2 > 0 ∨ (a₁ * p.1 + b₁ * p.2 = 0 ∧ a₂ * p.1 + b₂ * p.2 > 0)
  mul_closed {x y} hx hy := by
    have h1 : a₁ * (Multiplicative.toAdd (x * y)).1 + b₁ * (Multiplicative.toAdd (x * y)).2 =
        (a₁ * (Multiplicative.toAdd x).1 + b₁ * (Multiplicative.toAdd x).2) +
        (a₁ * (Multiplicative.toAdd y).1 + b₁ * (Multiplicative.toAdd y).2) := by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; ring
    have h2 : a₂ * (Multiplicative.toAdd (x * y)).1 + b₂ * (Multiplicative.toAdd (x * y)).2 =
        (a₂ * (Multiplicative.toAdd x).1 + b₂ * (Multiplicative.toAdd x).2) +
        (a₂ * (Multiplicative.toAdd y).1 + b₂ * (Multiplicative.toAdd y).2) := by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; ring
    dsimp only; rw [h1, h2]
    rcases hx with hx1 | ⟨hx1, hx2⟩ <;> rcases hy with hy1 | ⟨hy1, hy2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, by omega⟩
  antisym {x} hx hxi := by
    have h1 : a₁ * (Multiplicative.toAdd x⁻¹).1 + b₁ * (Multiplicative.toAdd x⁻¹).2 =
        -(a₁ * (Multiplicative.toAdd x).1 + b₁ * (Multiplicative.toAdd x).2) := by
      simp only [toAdd_inv, Prod.fst_neg, Prod.snd_neg]; ring
    have h2 : a₂ * (Multiplicative.toAdd x⁻¹).1 + b₂ * (Multiplicative.toAdd x⁻¹).2 =
        -(a₂ * (Multiplicative.toAdd x).1 + b₂ * (Multiplicative.toAdd x).2) := by
      simp only [toAdd_inv, Prod.fst_neg, Prod.snd_neg]; ring
    dsimp only at hx hxi; rw [h1, h2] at hxi
    rcases hx with hx1 | ⟨hx1, hx2⟩ <;> rcases hxi with hi1 | ⟨hi1, hi2⟩ <;> omega
  trichotomy {x} hne := by
    have h1 : a₁ * (Multiplicative.toAdd x⁻¹).1 + b₁ * (Multiplicative.toAdd x⁻¹).2 =
        -(a₁ * (Multiplicative.toAdd x).1 + b₁ * (Multiplicative.toAdd x).2) := by
      simp only [toAdd_inv, Prod.fst_neg, Prod.snd_neg]; ring
    have h2 : a₂ * (Multiplicative.toAdd x⁻¹).1 + b₂ * (Multiplicative.toAdd x⁻¹).2 =
        -(a₂ * (Multiplicative.toAdd x).1 + b₂ * (Multiplicative.toAdd x).2) := by
      simp only [toAdd_inv, Prod.fst_neg, Prod.snd_neg]; ring
    dsimp only; rw [h1, h2]
    set p := Multiplicative.toAdd x
    by_cases hgt : a₁ * p.1 + b₁ * p.2 > 0
    · exact Or.inl (Or.inl hgt)
    · by_cases hlt : a₁ * p.1 + b₁ * p.2 < 0
      · exact Or.inr (Or.inl (by omega))
      · have hz1 : a₁ * p.1 + b₁ * p.2 = 0 := by omega
        by_cases hgt2 : a₂ * p.1 + b₂ * p.2 > 0
        · exact Or.inl (Or.inr ⟨hz1, hgt2⟩)
        · by_cases hlt2 : a₂ * p.1 + b₂ * p.2 < 0
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
          · exfalso
            have hz2 : a₂ * p.1 + b₂ * p.2 = 0 := by omega
            have hx1_mul : (a₁ * b₂ - a₂ * b₁) * p.1 = 0 := by
              calc (a₁ * b₂ - a₂ * b₁) * p.1
                  = b₂ * (a₁ * p.1 + b₁ * p.2) - b₁ * (a₂ * p.1 + b₂ * p.2) := by ring
                _ = b₂ * 0 - b₁ * 0 := by rw [hz1, hz2]
                _ = 0 := by ring
            have hx2_mul : (a₁ * b₂ - a₂ * b₁) * p.2 = 0 := by
              calc (a₁ * b₂ - a₂ * b₁) * p.2
                  = a₁ * (a₂ * p.1 + b₂ * p.2) - a₂ * (a₁ * p.1 + b₁ * p.2) := by ring
                _ = a₁ * 0 - a₂ * 0 := by rw [hz1, hz2]
                _ = 0 := by ring
            have hx1 : p.1 = 0 := (mul_eq_zero.mp hx1_mul).resolve_left hdet
            have hx2 : p.2 = 0 := (mul_eq_zero.mp hx2_mul).resolve_left hdet
            apply hne
            apply Multiplicative.toAdd.injective
            exact Prod.ext hx1 hx2

/-- Coordinate axis subgroups `{(0, n)}` and `{(n, 0)}` of `Z2 = Multiplicative (ℤ × ℤ)`. -/
def z2SubgroupY : Subgroup Z2 where
  carrier := {x | (Multiplicative.toAdd x).1 = 0}
  one_mem' := rfl
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add] at *; omega
  inv_mem' ha := by simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.fst_neg] at *; omega

def z2SubgroupX : Subgroup Z2 where
  carrier := {x | (Multiplicative.toAdd x).2 = 0}
  one_mem' := rfl
  mul_mem' ha hb := by simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.snd_add] at *; omega
  inv_mem' ha := by simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.snd_neg] at *; omega

/-- **Main Theorem 8 (`z2_condorcet_failure_and_incomparable_convex_subgroups`, M7)**:
On `Z2 = Multiplicative (ℤ × ℤ)`:
1. Three explicit integer lexicographic left orders violate `maj3` at `(0, 1)`, `(2, 0)`,
   and `(0, 1) * (2, 0) = (2, 1)`, proving `¬ IsCondorcetDomain Z2`;
2. `z2SubgroupY` is convex in `P₁`, `z2SubgroupX` is convex in `P₃`, and neither is contained
   in the other (`¬ z2SubgroupY ≤ z2SubgroupX ∧ ¬ z2SubgroupX ≤ z2SubgroupY`). -/
theorem z2_condorcet_failure_and_incomparable_convex_subgroups :
    let P₁ := z2LexOrder 1 0 0 1 (by decide)
    let P₂ := z2LexOrder (-1) 1 0 1 (by decide)
    let P₃ := z2LexOrder 0 (-1) 1 0 (by decide)
    let u : Z2 := Multiplicative.ofAdd (0, 1)
    let v : Z2 := Multiplicative.ofAdd (2, 0)
    (maj3 P₁ P₂ P₃ u ∧ maj3 P₁ P₂ P₃ v ∧ ¬ maj3 P₁ P₂ P₃ (u * v) ∧
      ¬ IsCondorcetDomain Z2) ∧
    (IsConvexSubgroup P₁ z2SubgroupY ∧
      IsConvexSubgroup P₃ z2SubgroupX ∧
      ¬ z2SubgroupY ≤ z2SubgroupX ∧ ¬ z2SubgroupX ≤ z2SubgroupY) := by
  let P₁ := z2LexOrder 1 0 0 1 (by decide)
  let P₂ := z2LexOrder (-1) 1 0 1 (by decide)
  let P₃ := z2LexOrder 0 (-1) 1 0 (by decide)
  let u : Z2 := Multiplicative.ofAdd (0, 1)
  let v : Z2 := Multiplicative.ofAdd (2, 0)
  have hu : maj3 P₁ P₂ P₃ u := Or.inl ⟨Or.inr ⟨by decide, by decide⟩, Or.inl (by decide)⟩
  have hv : maj3 P₁ P₂ P₃ v := Or.inr (Or.inl ⟨Or.inl (by decide), Or.inr ⟨by decide, by decide⟩⟩)
  have huv : ¬ maj3 P₁ P₂ P₃ (u * v) := by
    rintro (⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩)
    · dsimp [P₂, z2LexOrder, u, v] at h2; omega
    · dsimp [P₃, z2LexOrder, u, v] at h3; omega
    · dsimp [P₂, z2LexOrder, u, v] at h2; omega
  have hnot : ¬ IsCondorcetDomain Z2 := fun hc =>
    huv (odd_voter_majority_antisym_trichotomy.2.2.mp hc P₁ P₂ P₃ u v hu hv)
  have hC1 : IsConvexSubgroup P₁ z2SubgroupY := by
    intro x c hc hx1 hxc
    change (Multiplicative.toAdd c).1 = 0 at hc
    change (Multiplicative.toAdd x).1 = 0
    dsimp [P₁, z2LexOrder] at hx1 hxc
    omega
  have hC2 : IsConvexSubgroup P₃ z2SubgroupX := by
    intro x c hc hx3 hxc
    change (Multiplicative.toAdd c).2 = 0 at hc
    change (Multiplicative.toAdd x).2 = 0
    dsimp [P₃, z2LexOrder] at hx3 hxc
    omega
  refine ⟨⟨hu, hv, huv, hnot⟩, ⟨hC1, hC2, ?_, ?_⟩⟩
  · intro hle
    have hmem : Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ∈ z2SubgroupX := hle rfl
    change (1 : ℤ) = 0 at hmem
    omega
  · intro hle
    have hmem : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ∈ z2SubgroupY := hle rfl
    change (1 : ℤ) = 0 at hmem
    omega

/-! ### Exact Baumslag–Solitar Group `BS(1, 2)` Directly Over Native Mathlib `ℚ` (M8) -/

/-- Dyadic rational predicate on native Mathlib `ℚ`: `c ∈ ℤ[1/2]` iff `c = a * 2^(-k)` for some
`a : ℤ` and `k : ℕ`. -/
def IsDyadic (c : ℚ) : Prop :=
  ∃ (a : ℤ) (k : ℕ), c = (a : ℚ) * (2 : ℚ) ^ (-(k : ℤ))

lemma isDyadic_zero : IsDyadic 0 := ⟨0, 0, by norm_num⟩

lemma isDyadic_one : IsDyadic 1 := ⟨1, 0, by norm_num⟩

lemma isDyadic_add {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x + y) := by
  rcases hx with ⟨a, k₁, rfl⟩
  rcases hy with ⟨b, k₂, rfl⟩
  refine ⟨a * (2 : ℤ) ^ k₂ + b * (2 : ℤ) ^ k₁, k₁ + k₂, ?_⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  push_cast
  have h1 : (2 : ℚ) ^ k₂ * (2 : ℚ) ^ (-((k₁ : ℤ) + (k₂ : ℤ))) = (2 : ℚ) ^ (-(k₁ : ℤ)) := by
    rw [← zpow_natCast (2 : ℚ) k₂, ← zpow_add₀ h2]; congr 1; omega
  have h2' : (2 : ℚ) ^ k₁ * (2 : ℚ) ^ (-((k₁ : ℤ) + (k₂ : ℤ))) = (2 : ℚ) ^ (-(k₂ : ℤ)) := by
    rw [← zpow_natCast (2 : ℚ) k₁, ← zpow_add₀ h2]; congr 1; omega
  calc (a : ℚ) * (2 : ℚ) ^ (-(k₁ : ℤ)) + (b : ℚ) * (2 : ℚ) ^ (-(k₂ : ℤ))
      = (a : ℚ) * ((2 : ℚ) ^ k₂ * (2 : ℚ) ^ (-((k₁ : ℤ) + (k₂ : ℤ)))) +
        (b : ℚ) * ((2 : ℚ) ^ k₁ * (2 : ℚ) ^ (-((k₁ : ℤ) + (k₂ : ℤ)))) := by rw [h1, h2']
    _ = ((a : ℚ) * (2 : ℚ) ^ k₂ + (b : ℚ) * (2 : ℚ) ^ k₁) * (2 : ℚ) ^ (-((k₁ : ℤ) + (k₂ : ℤ))) := by ring

lemma isDyadic_neg {x : ℚ} (hx : IsDyadic x) : IsDyadic (-x) := by
  rcases hx with ⟨a, k, rfl⟩
  exact ⟨-a, k, by push_cast; ring⟩

lemma isDyadic_mul_zpow (m : ℤ) {x : ℚ} (hx : IsDyadic x) : IsDyadic ((2 : ℚ) ^ m * x) := by
  rcases hx with ⟨a, k, rfl⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  cases m with
  | ofNat n =>
    refine ⟨a * (2 : ℤ) ^ n, k, ?_⟩
    push_cast
    change (2 : ℚ) ^ (n : ℤ) * ((a : ℚ) * (2 : ℚ) ^ (-(k : ℤ))) =
      (a : ℚ) * (2 : ℚ) ^ n * (2 : ℚ) ^ (-(k : ℤ))
    rw [zpow_natCast]
    ring
  | negSucc n =>
    refine ⟨a, k + n + 1, ?_⟩
    have hexp : Int.negSucc n + (-(k : ℤ)) = -((k + n + 1 : ℕ) : ℤ) := by omega
    calc (2 : ℚ) ^ Int.negSucc n * ((a : ℚ) * (2 : ℚ) ^ (-(k : ℤ)))
        = (a : ℚ) * ((2 : ℚ) ^ Int.negSucc n * (2 : ℚ) ^ (-(k : ℤ))) := by ring
      _ = (a : ℚ) * (2 : ℚ) ^ (Int.negSucc n + (-(k : ℤ))) := by rw [zpow_add₀ h2]
      _ = (a : ℚ) * (2 : ℚ) ^ (-((k + n + 1 : ℕ) : ℤ)) := by rw [hexp]

/-- Exact Baumslag–Solitar group `BS(1, 2) = ℤ[1/2] ⋊ ℤ` inside `ℤ × ℚ`, acting on `ℚ` by
`g(u) = 2^m * u + c`. -/
@[ext]
structure BS12 where
  m : ℤ
  c : ℚ
  hc : IsDyadic c

instance instGroupBS12 : Group BS12 where
  one := ⟨0, 0, isDyadic_zero⟩
  mul g₁ g₂ := ⟨g₁.m + g₂.m, g₁.c + (2 : ℚ) ^ g₁.m * g₂.c,
    isDyadic_add g₁.hc (isDyadic_mul_zpow g₁.m g₂.hc)⟩
  inv g := ⟨-g.m, -((2 : ℚ) ^ (-g.m) * g.c),
    isDyadic_neg (isDyadic_mul_zpow (-g.m) g.hc)⟩
  mul_assoc g₁ g₂ g₃ := by
    ext
    · change g₁.m + g₂.m + g₃.m = g₁.m + (g₂.m + g₃.m); omega
    · change g₁.c + (2 : ℚ) ^ g₁.m * g₂.c + (2 : ℚ) ^ (g₁.m + g₂.m) * g₃.c =
        g₁.c + (2 : ℚ) ^ g₁.m * (g₂.c + (2 : ℚ) ^ g₂.m * g₃.c)
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
  one_mul g := by
    ext
    · change 0 + g.m = g.m; omega
    · change (0 : ℚ) + (2 : ℚ) ^ (0 : ℤ) * g.c = g.c; simp
  mul_one g := by
    ext
    · change g.m + 0 = g.m; omega
    · change g.c + (2 : ℚ) ^ g.m * 0 = g.c; simp
  inv_mul_cancel g := by
    ext
    · change -g.m + g.m = 0; omega
    · change -((2 : ℚ) ^ (-g.m) * g.c) + (2 : ℚ) ^ (-g.m) * g.c = 0; ring

/-- Affine action of `BS12` on native Mathlib `ℚ`: `evalBS g u = 2^{g.m} * u + g.c`. -/
def evalBS (g : BS12) (u : ℚ) : ℚ :=
  (2 : ℚ) ^ g.m * u + g.c

lemma evalBS_mul (g₁ g₂ : BS12) (u : ℚ) : evalBS (g₁ * g₂) u = evalBS g₁ (evalBS g₂ u) := by
  change (2 : ℚ) ^ (g₁.m + g₂.m) * u + (g₁.c + (2 : ℚ) ^ g₁.m * g₂.c) =
    (2 : ℚ) ^ g₁.m * ((2 : ℚ) ^ g₂.m * u + g₂.c) + g₁.c
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

lemma evalBS_one (u : ℚ) : evalBS (1 : BS12) u = u := by
  change (2 : ℚ) ^ (0 : ℤ) * u + 0 = u; simp

lemma evalBS_mono (g : BS12) {u v : ℚ} (h : u < v) : evalBS g u < evalBS g v := by
  have hpow : (0 : ℚ) < (2 : ℚ) ^ g.m := zpow_pos (by norm_num) g.m
  unfold evalBS
  nlinarith

/-- Pure-rational dynamical left order `bsRatOrder α tiePos` on `BS(1, 2)` over native `ℚ`. -/
def bsRatOrder (α : ℚ) (tiePos : Bool) : LeftOrder BS12 where
  pos g := α < evalBS g α ∨ (evalBS g α = α ∧ if tiePos then 0 < g.m else g.m < 0)
  mul_closed {g₁ g₂} h₁ h₂ := by
    rw [evalBS_mul]
    rcases h₁ with h1lt | ⟨h1eq, h1m⟩ <;> rcases h₂ with h2lt | ⟨h2eq, h2m⟩
    · exact Or.inl (lt_trans h1lt (evalBS_mono g₁ h2lt))
    · rw [h2eq]; exact Or.inl h1lt
    · have h := evalBS_mono g₁ h2lt; rw [h1eq] at h; exact Or.inl h
    · right; rw [h2eq, h1eq]; refine ⟨rfl, ?_⟩
      change if tiePos then 0 < g₁.m + g₂.m else g₁.m + g₂.m < 0
      cases tiePos <;> simp at h1m h2m ⊢ <;> omega
  antisym {g} hg hgi := by
    have hcomp : evalBS g (evalBS g⁻¹ α) = α := by
      rw [← evalBS_mul, mul_inv_cancel, evalBS_one]
    rcases hg with h1lt | ⟨h1eq, h1m⟩ <;> rcases hgi with h2lt | ⟨h2eq, h2m⟩
    · have h := evalBS_mono g h2lt; rw [hcomp] at h; linarith
    · rw [h2eq] at hcomp; linarith
    · have h := evalBS_mono g h2lt; rw [hcomp, h1eq] at h; linarith
    · change (if tiePos then 0 < -g.m else -g.m < 0) at h2m
      cases tiePos <;> simp at h1m h2m <;> omega
  trichotomy {g} hne := by
    rcases lt_trichotomy α (evalBS g α) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · have hinv_eq : evalBS g⁻¹ α = α := by
        calc evalBS g⁻¹ α = evalBS g⁻¹ (evalBS g α) := congrArg (evalBS g⁻¹) heq
          _ = α := by rw [← evalBS_mul, inv_mul_cancel, evalBS_one]
      have hm_ne : g.m ≠ 0 := fun hm0 => hne (by
        ext
        · exact hm0
        · change g.c = 0
          unfold evalBS at heq; rw [hm0, zpow_zero, one_mul] at heq; linarith)
      cases tiePos <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hltm : g.m < 0
        · exact Or.inl (Or.inr ⟨heq.symm, hltm⟩)
        · exact Or.inr (Or.inr ⟨hinv_eq, by change -g.m < 0; omega⟩)
      · by_cases hgtm : 0 < g.m
        · exact Or.inl (Or.inr ⟨heq.symm, hgtm⟩)
        · exact Or.inr (Or.inr ⟨hinv_eq, by change 0 < -g.m; omega⟩)
    · right; left
      have h1 := evalBS_mono g⁻¹ hgt
      rwa [← evalBS_mul, inv_mul_cancel, evalBS_one] at h1

/-- Standard lexicographic left order `bsLexNegPos` on `BS(1, 2)`:
`g > 1 ↔ g.m < 0 ∨ (g.m = 0 ∧ 0 < g.c)`. -/
def bsLexNegPos : LeftOrder BS12 where
  pos g := g.m < 0 ∨ (g.m = 0 ∧ 0 < g.c)
  mul_closed {g₁ g₂} h₁ h₂ := by
    change g₁.m + g₂.m < 0 ∨ (g₁.m + g₂.m = 0 ∧ 0 < g₁.c + (2 : ℚ) ^ g₁.m * g₂.c)
    rcases h₁ with h1 | ⟨hm1, hc1⟩ <;> rcases h₂ with h2 | ⟨hm2, hc2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; rw [hm1, hm2, zpow_zero, one_mul]; exact ⟨rfl, by linarith⟩
  antisym {g} hg hgi := by
    change -g.m < 0 ∨ (-g.m = 0 ∧ 0 < -((2 : ℚ) ^ (-g.m) * g.c)) at hgi
    rcases hg with h1 | ⟨hm1, hc1⟩ <;> rcases hgi with h2 | ⟨hm2, hc2⟩
    · omega
    · omega
    · omega
    · rw [hm1] at hc2; simp at hc2; linarith
  trichotomy {g} hne := by
    change (g.m < 0 ∨ (g.m = 0 ∧ 0 < g.c)) ∨
      (-g.m < 0 ∨ (-g.m = 0 ∧ 0 < -((2 : ℚ) ^ (-g.m) * g.c)))
    by_cases hlt : g.m < 0
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : 0 < g.m
      · exact Or.inr (Or.inl (by omega))
      · have hm0 : g.m = 0 := by omega
        rcases lt_trichotomy (0 : ℚ) g.c with hpos | heq | hneg
        · exact Or.inl (Or.inr ⟨hm0, hpos⟩)
        · exact False.elim (hne (BS12.ext hm0 heq.symm))
        · exact Or.inr (Or.inr ⟨by omega, by rw [hm0]; simp; linarith⟩)

/-- Canonical generators `t = (1, 0)` and `a = (0, 1)` of `BS(1, 2)`. -/
def bsT : BS12 := ⟨1, 0, isDyadic_zero⟩
def bsA : BS12 := ⟨0, 1, isDyadic_one⟩

/-- **Main Theorem 9 (`bs12_rational_nonconradian_and_condorcet_failure`, M8)**:
On the exact Baumslag–Solitar group `BS(1, 2) = ℤ[1/2] ⋊ ℤ` over native Mathlib `ℚ`:
1. Exact Baumslag–Solitar relation `t * a * t⁻¹ = a * a`;
2. Pure-rational 3-order Condorcet violation on `(t, a, t * a)` proving `¬ IsCondorcetDomain BS12`;
3. Explicit non-Conradian rational left order `bsRatOrder (1 / 3) true` witnessed by
   `f = (-2, 1/2)` and `g = (-2, 1)`. -/
theorem bs12_rational_nonconradian_and_condorcet_failure :
    let P₁ := bsRatOrder 0 true
    let P₂ := oppOrder (bsRatOrder (-3 / 2 : ℚ) true)
    let P₃ := bsLexNegPos
    (bsT * bsA * bsT⁻¹ = bsA * bsA) ∧
    (maj3 P₁ P₂ P₃ bsT ∧ maj3 P₁ P₂ P₃ bsA ∧ ¬ maj3 P₁ P₂ P₃ (bsT * bsA) ∧
      ¬ IsCondorcetDomain BS12) ∧
    ¬ IsConradian (bsRatOrder (1 / 3 : ℚ) true) := by
  let P₁ := bsRatOrder 0 true
  let P₂ := oppOrder (bsRatOrder (-3 / 2 : ℚ) true)
  let P₃ := bsLexNegPos
  have hrel : bsT * bsA * bsT⁻¹ = bsA * bsA := by
    ext
    · change (1 + 0 + (-1 : ℤ)) = 0 + 0; omega
    · change (0 : ℚ) + (2 : ℚ) ^ (1 : ℤ) * 1 + (2 : ℚ) ^ (1 + 0 : ℤ) * -((2 : ℚ) ^ (-1 : ℤ) * 0) =
        1 + (2 : ℚ) ^ (0 : ℤ) * 1
      norm_num
  have ht1 : P₁.pos bsT := Or.inr ⟨by unfold evalBS bsT; norm_num, by decide⟩
  have ht2 : P₂.pos bsT := Or.inl (by
    change (-3 / 2 : ℚ) < (2 : ℚ) ^ (-1 : ℤ) * (-3 / 2 : ℚ) + -((2 : ℚ) ^ (-1 : ℤ) * 0)
    norm_num)
  have ha1 : P₁.pos bsA := Or.inl (by unfold evalBS bsA; norm_num)
  have ha3 : P₃.pos bsA := Or.inr ⟨rfl, by unfold bsA; norm_num⟩
  have hta_in_pos2 : (bsRatOrder (-3 / 2 : ℚ) true).pos (bsT * bsA) := Or.inl (by
    change (-3 / 2 : ℚ) < (2 : ℚ) ^ (1 + 0 : ℤ) * (-3 / 2 : ℚ) + (0 + (2 : ℚ) ^ (1 : ℤ) * 1)
    norm_num)
  have hta_n2 : ¬ P₂.pos (bsT * bsA) := (bsRatOrder (-3 / 2 : ℚ) true).antisym hta_in_pos2
  have hta_n3 : ¬ P₃.pos (bsT * bsA) := by
    rintro (h1 | ⟨h2, _⟩)
    · change (1 + 0 : ℤ) < 0 at h1; omega
    · change (1 + 0 : ℤ) = 0 at h2; omega
  have hmaj_t : maj3 P₁ P₂ P₃ bsT := Or.inl ⟨ht1, ht2⟩
  have hmaj_a : maj3 P₁ P₂ P₃ bsA := Or.inr (Or.inl ⟨ha1, ha3⟩)
  have hmaj_ta : ¬ maj3 P₁ P₂ P₃ (bsT * bsA) := by
    rintro (⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h2, _⟩)
    · exact hta_n2 h2
    · exact hta_n3 h3
    · exact hta_n2 h2
  have hnot_cond : ¬ IsCondorcetDomain BS12 := fun hc =>
    hmaj_ta (odd_voter_majority_antisym_trichotomy.2.2.mp hc P₁ P₂ P₃ bsT bsA hmaj_t hmaj_a)
  have hnoncon : ¬ IsConradian (bsRatOrder (1 / 3 : ℚ) true) := by
    intro hcon
    let f : BS12 := ⟨-2, 1 / 2, ⟨1, 1, by norm_num⟩⟩
    let g : BS12 := ⟨-2, 1, isDyadic_one⟩
    have hf : (bsRatOrder (1 / 3 : ℚ) true).pos f := Or.inl (by unfold evalBS f; norm_num)
    have hg : (bsRatOrder (1 / 3 : ℚ) true).pos g := Or.inl (by unfold evalBS g; norm_num)
    have hbad := hcon f g hf hg
    have hlt_opp : evalBS (g⁻¹ * (f * (g * g))) (1 / 3 : ℚ) < (1 / 3 : ℚ) := by
      rw [evalBS_mul, evalBS_mul, evalBS_mul]
      change (2 : ℚ) ^ (-(-2 : ℤ)) *
          ((2 : ℚ) ^ (-2 : ℤ) * ((2 : ℚ) ^ (-2 : ℤ) * ((2 : ℚ) ^ (-2 : ℤ) * (1 / 3 : ℚ) + 1) + 1) + 1 / 2) +
          -((2 : ℚ) ^ (-(-2 : ℤ)) * 1) < (1 / 3 : ℚ)
      norm_num
    rcases hbad with h1 | ⟨h2, _⟩ <;> linarith
  exact ⟨hrel, ⟨hmaj_t, hmaj_a, hmaj_ta, hnot_cond⟩, hnoncon⟩

/-! ## Section 6: Quotient Descent Theorem & Arrow Non-Dictatorship Contrast (M9) -/

/-- Lexicographic pullback of a left order `Q : LeftOrder H` along a native Mathlib `MonoidHom`
`φ : G →* H`, breaking kernel ties with `K : LeftOrder G`. -/
def lexPullbackOrder {G H : Type u} [Group G] [Group H] (φ : G →* H)
    (K : LeftOrder G) (Q : LeftOrder H) : LeftOrder G where
  pos x := Q.pos (φ x) ∨ (φ x = 1 ∧ K.pos x)
  mul_closed {x y} hx hy := by
    rw [map_mul]
    rcases hx with h1 | ⟨h1, hk1⟩ <;> rcases hy with h2 | ⟨h2, hk2⟩
    · exact Or.inl (Q.mul_closed h1 h2)
    · rw [h2, mul_one]; exact Or.inl h1
    · rw [h1, one_mul]; exact Or.inl h2
    · rw [h1, h2, one_mul]; exact Or.inr ⟨rfl, K.mul_closed hk1 hk2⟩
  antisym {x} hx hxi := by
    rw [map_inv] at hxi
    rcases hx with h1 | ⟨h1, hk1⟩ <;> rcases hxi with h2 | ⟨h2, hk2⟩
    · exact Q.antisym h1 h2
    · rw [inv_eq_one] at h2; exact Q.not_one (h2 ▸ h1)
    · rw [h1, inv_one] at h2; exact Q.not_one h2
    · exact K.antisym hk1 hk2
  trichotomy {x} hne := by
    rw [map_inv]
    by_cases hφ1 : φ x = 1
    · rcases K.trichotomy hne with hp | hi
      · exact Or.inl (Or.inr ⟨hφ1, hp⟩)
      · exact Or.inr (Or.inr ⟨by rw [hφ1, inv_one], hi⟩)
    · rcases Q.trichotomy hφ1 with hp | hi
      · exact Or.inl (Or.inl hp)
      · exact Or.inr (Or.inl hi)

/-- **Main Theorem 10 (`condorcet_quotient_descent_and_arrow_contrast`, M9)**:
1. **Surjective `MonoidHom` Quotient Descent**: if `G` is left-orderable and `φ : G →* H` is
   surjective, then `IsCondorcetDomain G → IsCondorcetDomain H`;
2. **Universal Rank `≥ 2` Abelian Obstruction**: no left-orderable group with a surjective
   `MonoidHom` onto `Z2 = Multiplicative (ℤ × ℤ)` can be a Condorcet domain;
3. **Arrow Non-Dictatorship Contrast on `KleinTower 2`**: `maj3` defines a closed aggregation
   operator `F` on `LeftOrder (KleinTower 2)` that is unanimous, anonymous, IIA, and strictly
   non-dictatorial. -/
theorem condorcet_quotient_descent_and_arrow_contrast :
    (∀ {G H : Type} [Group G] [Group H] (φ : G →* H),
      Function.Surjective φ → Nonempty (LeftOrder G) →
      IsCondorcetDomain G → IsCondorcetDomain H) ∧
    (∀ {G : Type} [Group G] (φ : G →* Z2),
      Function.Surjective φ → Nonempty (LeftOrder G) →
      ¬ IsCondorcetDomain G) ∧
    (∃ F : LeftOrder (KleinTower 2) → LeftOrder (KleinTower 2) → LeftOrder (KleinTower 2) →
        LeftOrder (KleinTower 2),
      (∀ P₁ P₂ P₃ x, (F P₁ P₂ P₃).pos x ↔ maj3 P₁ P₂ P₃ x) ∧
      (∀ P, F P P P = P) ∧
      (∀ P₁ P₂ P₃, F P₁ P₂ P₃ = F P₂ P₁ P₃ ∧ F P₁ P₂ P₃ = F P₁ P₃ P₂) ∧
      (∀ P₁ P₂ P₃ Q₁ Q₂ Q₃ x,
        (P₁.pos x ↔ Q₁.pos x) → (P₂.pos x ↔ Q₂.pos x) → (P₃.pos x ↔ Q₃.pos x) →
        ((F P₁ P₂ P₃).pos x ↔ (F Q₁ Q₂ Q₃).pos x)) ∧
      (¬ ∀ P₁ P₂ P₃, F P₁ P₂ P₃ = P₁) ∧
      (¬ ∀ P₁ P₂ P₃, F P₁ P₂ P₃ = P₂) ∧
      (¬ ∀ P₁ P₂ P₃, F P₁ P₂ P₃ = P₃)) := by
  have hdescent : ∀ {G H : Type} [Group G] [Group H] (φ : G →* H),
      Function.Surjective φ → Nonempty (LeftOrder G) →
      IsCondorcetDomain G → IsCondorcetDomain H := by
    intro G H _ _ φ hsurj ⟨K⟩ hcondG
    rw [odd_voter_majority_antisym_trichotomy.2.2] at hcondG ⊢
    intro Q₁ Q₂ Q₃ u v hu hv
    rcases hsurj u with ⟨x, rfl⟩
    rcases hsurj v with ⟨y, rfl⟩
    let P₁ := lexPullbackOrder φ K Q₁
    let P₂ := lexPullbackOrder φ K Q₂
    let P₃ := lexPullbackOrder φ K Q₃
    have hx : maj3 P₁ P₂ P₃ x := by
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨Or.inl h1, Or.inl h2⟩
      · exact Or.inr (Or.inl ⟨Or.inl h1, Or.inl h3⟩)
      · exact Or.inr (Or.inr ⟨Or.inl h2, Or.inl h3⟩)
    have hy : maj3 P₁ P₂ P₃ y := by
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨Or.inl h1, Or.inl h2⟩
      · exact Or.inr (Or.inl ⟨Or.inl h1, Or.inl h3⟩)
      · exact Or.inr (Or.inr ⟨Or.inl h2, Or.inl h3⟩)
    have hxy := hcondG P₁ P₂ P₃ x y hx hy
    have hxy_ne1 : φ x * φ y ≠ 1 := fun h1 => by
      have hy_inv : φ y = (φ x)⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hanti := (odd_voter_majority_antisym_trichotomy.1 1
        (fun i => match i with | ⟨0,_⟩ => Q₁ | ⟨1,_⟩ => Q₂ | ⟨2,_⟩ => Q₃)).2.1 (φ x)
      have hu' := (odd_voter_majority_antisym_trichotomy.2.1 Q₁ Q₂ Q₃ (φ x)).mpr hu
      have hv' := (odd_voter_majority_antisym_trichotomy.2.1 Q₁ Q₂ Q₃ (φ y)).mpr hv
      rw [hy_inv] at hv'
      exact hanti hu' hv'
    rw [← map_mul] at hxy_ne1 ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h1.resolve_right (fun h => hxy_ne1 h.1), h2.resolve_right (fun h => hxy_ne1 h.1)⟩
    · exact Or.inr (Or.inl ⟨h1.resolve_right (fun h => hxy_ne1 h.1), h3.resolve_right (fun h => hxy_ne1 h.1)⟩)
    · exact Or.inr (Or.inr ⟨h2.resolve_right (fun h => hxy_ne1 h.1), h3.resolve_right (fun h => hxy_ne1 h.1)⟩)
  refine ⟨hdescent,
    fun φ hsurj hne hcond =>
      z2_condorcet_failure_and_incomparable_convex_subgroups.1.2.2.2 (hdescent φ hsurj hne hcond), ?_⟩
  let hK2 := klein_tower_complete_classification_and_condorcet.2.2.2.2.2 2
  let F : LeftOrder (KleinTower 2) → LeftOrder (KleinTower 2) → LeftOrder (KleinTower 2) →
      LeftOrder (KleinTower 2) :=
    fun P₁ P₂ P₃ => Classical.choose (hK2 P₁ P₂ P₃)
  have hF : ∀ P₁ P₂ P₃ x, (F P₁ P₂ P₃).pos x ↔ maj3 P₁ P₂ P₃ x :=
    fun P₁ P₂ P₃ => Classical.choose_spec (hK2 P₁ P₂ P₃)
  let Ppp := kleinOrder 2 (fun _ => true)
  let Pmm := kleinOrder 2 (fun _ => false)
  have hne_pp_mm : Ppp ≠ Pmm := fun h => by
    have heq := klein_tower_complete_classification_and_condorcet.2.1 2 _ _ h
    have h0 := congrFun heq 0; cases h0
  refine ⟨F, hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P; ext x; rw [hF]; unfold maj3; tauto
  · intro P₁ P₂ P₃
    constructor
    · ext x; rw [hF, hF]; unfold maj3; tauto
    · ext x; rw [hF, hF]; unfold maj3; tauto
  · intro P₁ P₂ P₃ Q₁ Q₂ Q₃ x h1 h2 h3
    rw [hF, hF]; unfold maj3; rw [h1, h2, h3]
  · intro h1
    have hval : F Pmm Ppp Ppp = Ppp := by ext x; rw [hF]; unfold maj3; tauto
    rw [h1] at hval; exact hne_pp_mm hval.symm
  · intro h2
    have hval : F Ppp Pmm Ppp = Ppp := by ext x; rw [hF]; unfold maj3; tauto
    rw [h2] at hval; exact hne_pp_mm hval.symm
  · intro h3
    have hval : F Ppp Ppp Pmm = Ppp := by ext x; rw [hF]; unfold maj3; tauto
    rw [h3] at hval; exact hne_pp_mm hval.symm

/-! ## Section 7: Cardinality, Non-Finite Generation, and Odd-Voter Closure on `KInf` -/

/-- Exact cardinality `|LO(KleinTower r)| = 2 ^ r` via the bijection `LeftOrder (KleinTower r) ≃ (Fin r → Bool)`. -/
theorem klein_tower_left_order_card (r : ℕ) :
    ∃ _ : Fintype (LeftOrder (KleinTower r)),
      Fintype.card (LeftOrder (KleinTower r)) = 2 ^ r := by
  classical
  rcases klein_tower_complete_classification_and_condorcet.2.2.2.1 r with ⟨e⟩
  let _ : Fintype (LeftOrder (KleinTower r)) := Fintype.ofEquiv (Fin r → Bool) e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- `KInf` is not finitely generated: no `Finset KInf` generates `⊤ : Subgroup KInf`. -/
theorem kinf_not_finitely_generated :
    ∀ S : Finset KInf, Subgroup.closure (S : Set KInf) ≠ ⊤ := by
  classical
  intro S htop
  have hbound : ∃ R : ℕ, ∀ x ∈ S, ∀ i, R ≤ i → kinfEval x i = 0 := by
    clear htop
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    | @insert a s _ ih =>
      rcases ih with ⟨R₁, hR1⟩
      rcases kinf_exists_bound a with ⟨R₂, hR2⟩
      refine ⟨max R₁ R₂, fun x hx i hi => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hR2 i (le_trans (Nat.le_max_right _ _) hi)
      · exact hR1 x hxs i (le_trans (Nat.le_max_left _ _) hi)
  rcases hbound with ⟨R, hR⟩
  let H : Subgroup KInf :=
    { carrier := {x : KInf | ∀ i, R ≤ i → kinfEval x i = 0}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {x y} hx hy i hi => by
        induction x using Quot.ind with
        | _ a =>
          induction y using Quot.ind with
          | _ b =>
            change ktiSign b i * a.seq i + b.seq i = 0
            have ha : a.seq i = 0 := hx i hi
            have hb : b.seq i = 0 := hy i hi
            rw [ha, hb]; ring
      inv_mem' := fun {x} hx i hi => by
        induction x using Quot.ind with
        | _ a =>
          change -(ktiSign a i * a.seq i) = 0
          have ha : a.seq i = 0 := hx i hi
          rw [ha]; ring }
  have hsub : Subgroup.closure (S : Set KInf) ≤ H :=
    (Subgroup.closure_le H).mpr (fun x hx => hR x (Finset.mem_coe.mp hx))
  have hmem : kinfGen R ∈ H := hsub (by rw [htop]; trivial)
  have hzero : kinfEval (kinfGen R) R = 0 := hmem R (le_refl R)
  have hone : kinfEval (kinfGen R) R = 1 := by
    change (if h : R < R + 1 then (ktGen ⟨R, Nat.lt_succ_self R⟩).val ⟨R, h⟩ else 0) = 1
    simp [ktGen]
  omega

/-- All odd-voter majority closure on `KInf`: for every `k : ℕ` and profile
`ps : Fin (2 * k + 1) → LeftOrder KInf`, `majOdd ps` is itself a `LeftOrder KInf`. -/
theorem kinf_odd_voter_condorcet (k : ℕ) (ps : Fin (2 * k + 1) → LeftOrder KInf) :
    ∃ M : LeftOrder KInf, ∀ x : KInf, M.pos x ↔ majOdd ps x := by
  classical
  let ε : ℕ → Bool := fun n => decide (majOdd ps (kinfGen n))
  refine ⟨kinfOrder ε, ?_⟩
  have hfwd : ∀ x : KInf, majOdd ps x → (kinfOrder ε).pos x := by
    intro x hmaj
    rcases kinf_exists_bound x with ⟨r, hr⟩
    have hx_emb : kinfEmbed r (kinfTrunc r x) = x := by
      apply kinf_ext; intro i
      change (if h : i < r then kinfEval x i else 0) = kinfEval x i
      by_cases hi : i < r
      · simp [hi]
      · simp [hi]; exact (hr i (by omega)).symm
    let qs : Fin (2 * k + 1) → LeftOrder (KleinTower r) := fun i => kinfRestrictOrder r (ps i)
    rcases klein_tower_complete_classification_and_condorcet.2.2.2.2.1 r k qs with ⟨Mr, hMr⟩
    rcases klein_tower_complete_classification_and_condorcet.2.2.1 r Mr with ⟨εr, hMr_eq⟩
    have hε_eq : εr = fun j : Fin r => ε j.val := by
      funext j
      have hgen_emb : kinfEmbed r (ktGen j) = kinfGen j.val := by
        apply kinf_ext; intro i
        change (if h : i < r then (ktGen j).val ⟨i, h⟩ else 0) =
          (if h : i < j.val + 1 then (ktGen ⟨j.val, Nat.lt_succ_self j.val⟩).val ⟨i, h⟩ else 0)
        by_cases hij : i = j.val
        · subst hij
          simp [j.isLt, ktGen]
        · by_cases hir : i < r <;> by_cases hij1 : i < j.val + 1 <;>
            simp [hir, hij1, ktGen, Fin.ext_iff, hij]
      have htop : topCoordAux r (ktGen j).val = some j := by
        apply topCoordAux_eq_some_of
        · simp [ktGen]
        · intro i hi
          have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hi
          simp [ktGen, hne]
      have hiff : (εr j = true) ↔ majOdd ps (kinfGen j.val) := by
        have h1 : (kleinOrder r εr).pos (ktGen j) ↔ (εr j = true) := by
          dsimp [kleinOrder]; rw [htop]; simp [ktGen]
        have h2 : (kleinOrder r εr).pos (ktGen j) ↔ majOdd qs (ktGen j) := by
          rw [← hMr_eq]; exact hMr (ktGen j)
        have h3 : majOdd qs (ktGen j) ↔ majOdd ps (kinfGen j.val) := by
          simp [majOdd, qs, kinfRestrictOrder, hgen_emb]
        exact h1.symm.trans (h2.trans h3)
      dsimp [ε]
      cases hval : εr j
      · symm; apply decide_eq_false; intro hm; have ht := hiff.mpr hm; rw [hval] at ht; cases ht
      · symm; exact decide_eq_true (hiff.mp hval)
    have hmaj_q : majOdd qs (kinfTrunc r x) := by
      simpa [majOdd, qs, kinfRestrictOrder, hx_emb] using hmaj
    have hpos_r : (kleinOrder r (fun j => ε j.val)).pos (kinfTrunc r x) := by
      rw [← hε_eq, ← hMr_eq]
      exact (hMr (kinfTrunc r x)).mpr hmaj_q
    exact ⟨r, hr, hpos_r⟩
  intro x
  constructor
  · intro hx
    have hne : x ≠ 1 := (kinfOrder ε).ne_one_of_pos hx
    rcases (odd_voter_majority_antisym_trichotomy.1 k ps).2.2.1 x hne with hm | hmi
    · exact hm
    · exact False.elim ((kinfOrder ε).antisym hx (hfwd x⁻¹ hmi))
  · exact hfwd x

end LeftOrderCondorcet
