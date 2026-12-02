module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Quandle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Synchronous Pairwise Gossip Consensus on Involutory Quandles (Keis) (`20N02 → 93A14`)

Unified Lean 4 + Mathlib (`v4.37.0-rc1`) formalization for **Case `20-2` (`R10`)** under the v4.0
acceptance and verification standard, built natively on `Mathlib.Algebra.Quandle` (`Shelf`, `Rack`,
`Quandle`, `Quandle.Conj`, `Quandle.Dihedral`, `ShelfHom`), `Mathlib.Combinatorics.SimpleGraph.Basic`
(`SimpleGraph`), `Group`, `CommGroup`, `MonoidHom`, `ZMod`, and `Fintype.card`.

## Overview of Main Results (`M1`–`M9`)
- **Section 1 (M1 — Mathlib `Quandle`-Based Kei Setup & Displacement Cubing Law)**:
  `kei_displacement_cubing_law`: `Inn(Q)` equivariance of `psi (x, y) = (y ◃ x, x ◃ y)`, the
  `k`-step displacement cubing law in `Equiv.Perm Q`, and exact faithful kei consensus horizon.
- **Section 2 (M2 — Core-Group Cubing & Finite 3-Group Dichotomy)**:
  `core_group_cubing_and_three_group_dichotomy`: `x_k⁻¹ * y_k = (x⁻¹ * y) ^ ((-3 : ℤ) ^ k)`,
  exact pairwise horizon `x_k = y_k ↔ (x⁻¹ * y) ^ (3 ^ k) = 1`, global `k`-step consensus,
  zero non-diagonal collapse iff 3-torsion-free (for ALL groups), and abelian `psi`-injectivity
  iff 3-torsion-free.
- **Section 3 (M3 — Universal Exponent-3 3-Node 6-Cycle Trap)**:
  `exp3_three_node_six_cycle_trap`: exact `P_3`/`K_3` consensus characterization, universal 6-cycle
  of 6 pairwise distinct non-consensus states, and exact finite basin cardinality `N^2`.
- **Section 4 (M4 — Star-Graph 1-Step Horizon)**:
  `star_graph_one_step_horizon`: `StarTrapped` invariance on `K_{1, n-1}` (`n ≥ 4`), exact 1-step
  consensus horizon, and exact finite basin cardinality `N * (1 + (n - 1) * (N - 1))`.
- **Section 5 (M5 — Abelianization Mod-3 Product Conservation Obstruction)**:
  `abelianization_mod3_sum_conservation`: product invariance along every `Reachable` path via
  Mathlib `MonoidHom` & `Finset.prod`, `3 ∣ n` permanent obstruction, and surjective fiber bound
  `M * |Basin| ≤ N^n`.
- **Section 6 (M6 — Universal `R_3` Matching-Number `ν(Γ) ≥ 2` Global Consensus Phase Transition)**:
  `r3_matching_two_global_consensus`: constructive 100% consensus for all `n ≥ 4` with `n % 3 ≠ 0`
  and all connected `SimpleGraph (Fin n)` with `ν(Γ) ≥ 2`, plus sharp `n = 4, 5, 6` witnesses.
- **Section 7 (M7, M8, M9 — Concrete Witnesses & Failure Boundaries)**:
  `heisenberg_f3_nonabelian_witness` (`Heis_3(𝔽_3)`), `dihedral_kei_r3_r5_r9_r6_spectrum`
  (`R_3, R_5, R_6, R_9` + `r9ToR3`), `faithfulness_and_involutivity_failure_boundaries`
  (`R_4`, `Quandle.Conj Heis3`, `S4ThreeCycle`), and `non_kei_alexander_mod5_degeneration`
  (`Alex5` on `ZMod 5`).
-/

@[expose] public section

namespace KeiGossipConsensus

open scoped Quandles
open Finset

/-! ## Section 1 (M1): Mathlib `Quandle`-Based Kei Setup & Universal Displacement Cubing Law -/

/-- An involutory quandle (kei, Takasaki 1942), extending Mathlib's `Quandle` directly. -/
class Kei (Q : Type u) extends Quandle Q where
  invol : ∀ x y : Q, x ◃ (x ◃ y) = y

lemma Kei.isInvolutory (Q : Type u) [Kei Q] : Rack.IsInvolutory Q :=
  Kei.invol

/-- Mathlib's `Quandle.Dihedral n` (`ZMod n`, `a ◃ b = 2 * a - b`) is natively a `Kei`. -/
instance (n : ℕ) : Kei (Quandle.Dihedral n) where
  invol := Quandle.dihedralAct.inv n

/-- A quandle `Q` is faithful iff its inner action `x ↦ Rack.act' x : Equiv.Perm Q` is injective. -/
def IsFaithful (Q : Type u) [Quandle Q] : Prop :=
  Function.Injective (Rack.act' (R := Q))

/-- Synchronous pairwise gossip operator `Ψ(x, y) = (y ◃ x, x ◃ y)` on any Mathlib `Quandle`. -/
def psi {Q : Type u} [Quandle Q] (p : Q × Q) : Q × Q :=
  (p.2 ◃ p.1, p.1 ◃ p.2)

/-- `k`-step synchronous pairwise gossip iteration `Ψ^[k]`. -/
def psiIter {Q : Type u} [Quandle Q] (k : ℕ) (p : Q × Q) : Q × Q :=
  psi^[k] p

/-- Single synchronous pairwise gossip update along edge `e = (u, v)` (`u ≠ v`). -/
def edgeStep {Q : Type u} [Quandle Q] {n : ℕ} (e : Fin n × Fin n) (s : Fin n → Q) : Fin n → Q :=
  if e.1 = e.2 then s
  else fun w => if w = e.1 then s e.2 ◃ s e.1 else if w = e.2 then s e.1 ◃ s e.2 else s w

/-- Sequential application of a list of gossip edges. -/
def applyEdges {Q : Type u} [Quandle Q] {n : ℕ} : List (Fin n × Fin n) → (Fin n → Q) → (Fin n → Q)
  | [], s => s
  | e :: es, s => applyEdges es (edgeStep e s)

lemma applyEdges_append {Q : Type u} [Quandle Q] {n : ℕ}
    (es₁ es₂ : List (Fin n × Fin n)) (s : Fin n → Q) :
    applyEdges (es₁ ++ es₂) s = applyEdges es₂ (applyEdges es₁ s) := by
  induction es₁ generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (edgeStep e s)

/-- Reachability under synchronous pairwise gossip along edges of a Mathlib `SimpleGraph (Fin n)`. -/
inductive Reachable {Q : Type u} [Quandle Q] {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    (Fin n → Q) → (Fin n → Q) → Prop where
  | refl (s : Fin n → Q) : Reachable Γ s s
  | step {s t : Fin n → Q} {u v : Fin n} (hadj : Γ.Adj u v)
      (hr : Reachable Γ (edgeStep (u, v) s) t) : Reachable Γ s t

lemma Reachable.trans {Q : Type u} [Quandle Q] {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s t r : Fin n → Q} (h1 : Reachable Γ s t) (h2 : Reachable Γ t r) : Reachable Γ s r := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

lemma Reachable.single {Q : Type u} [Quandle Q] {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s : Fin n → Q} {u v : Fin n} (hadj : Γ.Adj u v) :
    Reachable Γ s (edgeStep (u, v) s) :=
  Reachable.step hadj (Reachable.refl _)

lemma reachable_of_applyEdges {Q : Type u} [Quandle Q] {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (es : List (Fin n × Fin n)) (s : Fin n → Q) (hvalid : ∀ e ∈ es, Γ.Adj e.1 e.2) :
    Reachable Γ s (applyEdges es s) := by
  induction es generalizing s with
  | nil => exact Reachable.refl s
  | cons e rest ih =>
    have he : Γ.Adj e.1 e.2 := hvalid e (List.Mem.head _)
    exact Reachable.step he (ih (edgeStep e s) fun e' hm => hvalid e' (List.Mem.tail _ hm))

/-- Global consensus predicate on `Fin n → Q`. -/
def IsConsensus {Q : Type u} {n : ℕ} (s : Fin n → Q) : Prop :=
  ∀ u v : Fin n, s u = s v

/-- Consensus reachability on a Mathlib `SimpleGraph (Fin n)`. -/
def ReachesConsensus {Q : Type u} [Quandle Q] {n : ℕ} (Γ : SimpleGraph (Fin n)) (s : Fin n → Q) : Prop :=
  ∃ t : Fin n → Q, Reachable Γ s t ∧ IsConsensus t

lemma shelfHom_edgeStep {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] {n : ℕ}
    (φ : Q₁ →◃ Q₂) (e : Fin n × Fin n) (s : Fin n → Q₁) :
    (fun w => φ (edgeStep e s w)) = edgeStep e (fun w => φ (s w)) := by
  funext w
  unfold edgeStep
  by_cases h12 : e.1 = e.2
  · simp [h12]
  · simp only [h12, ↓reduceIte]
    by_cases hw1 : w = e.1
    · simp [hw1]
    · by_cases hw2 : w = e.2
      · subst hw2; simp [Ne.symm h12]
      · simp [hw1, hw2]

lemma shelfHom_reachable {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] {n : ℕ}
    {Γ : SimpleGraph (Fin n)} (φ : Q₁ →◃ Q₂) {s t : Fin n → Q₁} (hr : Reachable Γ s t) :
    Reachable Γ (fun w => φ (s w)) (fun w => φ (t w)) := by
  induction hr with
  | refl _ => exact Reachable.refl _
  | step hadj _ ih =>
    rw [shelfHom_edgeStep] at ih
    exact Reachable.step hadj ih

lemma shelfHom_reachesConsensus {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] {n : ℕ}
    {Γ : SimpleGraph (Fin n)} (φ : Q₁ →◃ Q₂) {s : Fin n → Q₁} (hrc : ReachesConsensus Γ s) :
    ReachesConsensus Γ (fun w => φ (s w)) := by
  rcases hrc with ⟨t, hr, hcons⟩
  exact ⟨fun w => φ (t w), shelfHom_reachable φ hr, fun u v => congrArg φ (hcons u v)⟩

lemma kei_act'_inv {Q : Type u} [Kei Q] (x : Q) : (Rack.act' x)⁻¹ = Rack.act' x := by
  ext y; exact Rack.involutory_invAct_eq_act (Kei.invol) x y

lemma kei_act'_sq {Q : Type u} [Kei Q] (x : Q) : Rack.act' x * Rack.act' x = 1 := by
  ext y; exact Kei.invol x y

lemma kei_one_step_cubing {Q : Type u} [Kei Q] (x y : Q) :
    Rack.act' (y ◃ x) * Rack.act' (x ◃ y) = (Rack.act' y * Rack.act' x) ^ 3 := by
  rw [Rack.ad_conj, Rack.ad_conj, kei_act'_inv, kei_act'_inv]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- **Main Theorem M1 (`kei_displacement_cubing_law`)**:
For every involutory quandle (`Kei Q`, built on Mathlib `Quandle`):
1. `Inn(Q)` equivariance of `Ψ`: `(z ◃ (y ◃ x), z ◃ (x ◃ y)) = psi (z ◃ x, z ◃ y)`;
2. `k`-step displacement cubing law in `Equiv.Perm Q`:
   `Rack.act' x_k * Rack.act' y_k = (Rack.act' x * Rack.act' y) ^ (3^k)` (even `k`)
   and `= (Rack.act' y * Rack.act' x) ^ (3^k)` (odd `k`);
3. Faithful kei exact consensus horizon:
   `x_k = y_k ↔ (Rack.act' x * Rack.act' y) ^ (3^k) = 1`. -/
theorem kei_displacement_cubing_law {Q : Type u} [Kei Q] :
    (∀ x y z : Q, (z ◃ (psi (x, y)).1, z ◃ (psi (x, y)).2) = psi (z ◃ x, z ◃ y)) ∧
    (∀ (x y : Q) (k : ℕ),
      (k % 2 = 0 →
        Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2 =
        (Rack.act' x * Rack.act' y) ^ (3 ^ k)) ∧
      (k % 2 = 1 →
        Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2 =
        (Rack.act' y * Rack.act' x) ^ (3 ^ k))) ∧
    (IsFaithful Q → ∀ (x y : Q) (k : ℕ),
      (psiIter k (x, y)).1 = (psiIter k (x, y)).2 ↔
      (Rack.act' x * Rack.act' y) ^ (3 ^ k) = 1) := by
  have hequiv : ∀ x y z : Q, (z ◃ (psi (x, y)).1, z ◃ (psi (x, y)).2) = psi (z ◃ x, z ◃ y) :=
    fun _ _ _ => Prod.ext Shelf.self_distrib Shelf.self_distrib
  have hswap : ∀ x y : Q,
      Rack.act' (psi (x, y)).2 * Rack.act' (psi (x, y)).1 = (Rack.act' x * Rack.act' y) ^ 3 :=
    fun x y => kei_one_step_cubing y x
  have hcub : ∀ (x y : Q) (k : ℕ),
      (k % 2 = 0 →
        Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2 =
        (Rack.act' x * Rack.act' y) ^ (3 ^ k)) ∧
      (k % 2 = 1 →
        Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2 =
        (Rack.act' y * Rack.act' x) ^ (3 ^ k)) := by
    intro x y k
    induction k with
    | zero =>
      refine ⟨fun _ => by simp [psiIter], fun h => by omega⟩
    | succ m ih =>
      have hstep : psiIter (m + 1) (x, y) = psi (psiIter m (x, y)) :=
        Function.iterate_succ_apply' psi m (x, y)
      have hinv_pair : (Rack.act' x * Rack.act' y)⁻¹ = Rack.act' y * Rack.act' x := by
        rw [mul_inv_rev, kei_act'_inv, kei_act'_inv]
      have hinv_pair' : (Rack.act' y * Rack.act' x)⁻¹ = Rack.act' x * Rack.act' y := by
        rw [mul_inv_rev, kei_act'_inv, kei_act'_inv]
      have hstep_disp : ∀ u v : Q,
          Rack.act' (psi (u, v)).1 * Rack.act' (psi (u, v)).2 = (Rack.act' u * Rack.act' v)⁻¹ ^ 3 := by
        intro u v
        rw [mul_inv_rev, kei_act'_inv, kei_act'_inv]
        exact kei_one_step_cubing u v
      constructor
      · intro heven
        have hodd : m % 2 = 1 := by omega
        rw [hstep, hstep_disp, ih.2 hodd, ← inv_pow, hinv_pair', ← pow_mul, ← pow_succ]
      · intro hodd
        have heven : m % 2 = 0 := by omega
        rw [hstep, hstep_disp, ih.1 heven, ← inv_pow, hinv_pair, ← pow_mul, ← pow_succ]
  refine ⟨hequiv, hcub, fun hfaith x y k => ?_⟩
  have hinv_eq1 : ((Rack.act' x * Rack.act' y) ^ (3 ^ k) = 1) ↔
      ((Rack.act' y * Rack.act' x) ^ (3 ^ k) = 1) := by
    have hinv : (Rack.act' x * Rack.act' y)⁻¹ = Rack.act' y * Rack.act' x := by
      rw [mul_inv_rev, kei_act'_inv, kei_act'_inv]
    rw [← hinv, inv_pow, inv_eq_one]
  have hdisp_eq1 : (psiIter k (x, y)).1 = (psiIter k (x, y)).2 ↔
      Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2 = 1 := by
    constructor
    · intro h; rw [h, kei_act'_sq]
    · intro h
      have heq : Rack.act' (psiIter k (x, y)).1 = Rack.act' (psiIter k (x, y)).2 := by
        calc Rack.act' (psiIter k (x, y)).1
            = Rack.act' (psiIter k (x, y)).1 * (Rack.act' (psiIter k (x, y)).2 * Rack.act' (psiIter k (x, y)).2) := by
                rw [kei_act'_sq, mul_one]
          _ = (Rack.act' (psiIter k (x, y)).1 * Rack.act' (psiIter k (x, y)).2) * Rack.act' (psiIter k (x, y)).2 := by
                rw [mul_assoc]
          _ = Rack.act' (psiIter k (x, y)).2 := by rw [h, one_mul]
      exact hfaith heq
  rw [hdisp_eq1]
  by_cases hpar : k % 2 = 0
  · rw [(hcub x y k).1 hpar]
  · have hodd : k % 2 = 1 := by omega
    rw [(hcub x y k).2 hodd, ← hinv_eq1]

/-! ## Section 2 (M2): Core-Group Cubing Law & Finite 3-Group Dichotomy -/

/-- Core kei `Core(G)` of any Mathlib `[Group G]`, with left action `y ◃ x = y * x⁻¹ * y`. -/
@[ext]
structure Core (G : Type u) where
  val : G
deriving DecidableEq

instance {G : Type u} [Fintype G] : Fintype (Core G) :=
  Fintype.ofEquiv G ⟨Core.mk, Core.val, fun _ => rfl, fun _ => rfl⟩

instance Core.kei {G : Type u} [Group G] : Kei (Core G) where
  act y x := ⟨y.val * x.val⁻¹ * y.val⟩
  invAct y x := ⟨y.val * x.val⁻¹ * y.val⟩
  self_distrib := by
    intro ⟨x⟩ ⟨y⟩ ⟨z⟩; apply Core.ext; group
  left_inv := fun ⟨x⟩ ⟨y⟩ => by apply Core.ext; group
  right_inv := fun ⟨x⟩ ⟨y⟩ => by apply Core.ext; group
  fix := fun {x} => by apply Core.ext; group
  invol := fun ⟨x⟩ ⟨y⟩ => by apply Core.ext; group

/-- Explicit kei isomorphism `Core (Multiplicative (ZMod n)) ≃◃ Quandle.Dihedral n`. -/
def coreZModToDihedral (n : ℕ) : Core (Multiplicative (ZMod n)) →◃ Quandle.Dihedral n where
  toFun x := Multiplicative.toAdd x.val
  map_act' := by
    intro ⟨x⟩ ⟨y⟩
    change (Multiplicative.toAdd x + (-Multiplicative.toAdd y) + Multiplicative.toAdd x : ZMod n) =
      2 * Multiplicative.toAdd x - Multiplicative.toAdd y
    ring

lemma core_k_step_disp {G : Type u} [Group G] (x y : Core G) (k : ℕ) :
    ((psiIter k (x, y)).1.val)⁻¹ * (psiIter k (x, y)).2.val =
    (x.val⁻¹ * y.val) ^ ((-3 : ℤ) ^ k) := by
  induction k with
  | zero => simp [psiIter]
  | succ m ih =>
    have hstep : psiIter (m + 1) (x, y) = psi (psiIter m (x, y)) :=
      Function.iterate_succ_apply' psi m (x, y)
    rw [hstep]
    set u := (psiIter m (x, y)).1.val
    set v := (psiIter m (x, y)).2.val
    have h1 : (v * u⁻¹ * v)⁻¹ * (u * v⁻¹ * u) = (u⁻¹ * v) ^ (-3 : ℤ) := by
      have : (u⁻¹ * v) ^ (-3 : ℤ) = (v⁻¹ * u) ^ (3 : ℕ) := by
        rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev, inv_inv]
      rw [this, pow_succ, pow_succ, pow_one]; group
    change (v * u⁻¹ * v)⁻¹ * (u * v⁻¹ * u) = _
    rw [h1, ih, ← zpow_mul, ← pow_succ]

lemma core_k_step_eq_iff {G : Type u} [Group G] (x y : Core G) (k : ℕ) :
    (psiIter k (x, y)).1 = (psiIter k (x, y)).2 ↔ (x.val⁻¹ * y.val) ^ (3 ^ k) = 1 := by
  have hiff1 : (psiIter k (x, y)).1 = (psiIter k (x, y)).2 ↔
      ((psiIter k (x, y)).1.val)⁻¹ * (psiIter k (x, y)).2.val = 1 := by
    constructor
    · intro h; rw [h, inv_mul_cancel]
    · intro h; apply Core.ext; exact inv_mul_eq_one.mp h
  rw [hiff1, core_k_step_disp]
  rcases neg_one_pow_eq_or ℤ k with hpar | hpar
  · have hpow : (-3 : ℤ) ^ k = ((3 ^ k : ℕ) : ℤ) := by
      rw [show (-3 : ℤ) = (-1) * 3 by norm_num, mul_pow, hpar, one_mul]; push_cast; rfl
    rw [hpow, zpow_natCast]
  · have hpow : (-3 : ℤ) ^ k = -((3 ^ k : ℕ) : ℤ) := by
      rw [show (-3 : ℤ) = (-1) * 3 by norm_num, mul_pow, hpar, neg_one_mul]; push_cast; rfl
    rw [hpow, zpow_neg, zpow_natCast, inv_eq_one]

/-- **Main Theorem M2 (`core_group_cubing_and_three_group_dichotomy`)**:
On `Core(G)` for any Mathlib `[Group G]`:
1. `x_k⁻¹ * y_k = (x⁻¹ * y) ^ ((-3 : ℤ) ^ k)`;
2. Exact pairwise horizon `x_k = y_k ↔ (x⁻¹ * y) ^ (3 ^ k) = 1`;
3. Global `k`-step consensus `↔ ∀ g : G, g ^ (3 ^ k) = 1`;
4. Zero non-diagonal collapse (all `k`) `↔` 3-torsion-free (for ALL groups `G`);
5. For abelian groups `G`, `Function.Injective psi ↔` 3-torsion-free. -/
theorem core_group_cubing_and_three_group_dichotomy {G : Type u} [Group G] :
    (∀ (x y : Core G) (k : ℕ),
      ((psiIter k (x, y)).1.val)⁻¹ * (psiIter k (x, y)).2.val =
      (x.val⁻¹ * y.val) ^ ((-3 : ℤ) ^ k)) ∧
    (∀ (x y : Core G) (k : ℕ),
      (psiIter k (x, y)).1 = (psiIter k (x, y)).2 ↔ (x.val⁻¹ * y.val) ^ (3 ^ k) = 1) ∧
    (∀ k : ℕ, (∀ x y : Core G, (psiIter k (x, y)).1 = (psiIter k (x, y)).2) ↔
      (∀ g : G, g ^ (3 ^ k) = 1)) ∧
    ((∀ (k : ℕ) (x y : Core G), (psiIter k (x, y)).1 = (psiIter k (x, y)).2 → x = y) ↔
      (∀ g : G, g ^ 3 = 1 → g = 1)) ∧
    ((∀ a b : G, a * b = b * a) →
      (Function.Injective (psi (Q := Core G)) ↔ (∀ g : G, g ^ 3 = 1 → g = 1))) := by
  refine ⟨core_k_step_disp, core_k_step_eq_iff, ?_, ?_, ?_⟩
  · intro k; constructor
    · intro hall g
      have h := (core_k_step_eq_iff ⟨1⟩ ⟨g⟩ k).mp (hall ⟨1⟩ ⟨g⟩)
      simpa using h
    · intro hexp x y
      exact (core_k_step_eq_iff x y k).mpr (hexp _)
  · constructor
    · intro hno g hg3
      have h := hno 1 ⟨1⟩ ⟨g⟩ ((core_k_step_eq_iff ⟨1⟩ ⟨g⟩ 1).mpr (by simpa using hg3))
      exact (congrArg Core.val h).symm
    · intro htf k x y h
      have hpow : (x.val⁻¹ * y.val) ^ (3 ^ k) = 1 := (core_k_step_eq_iff x y k).mp h
      have h1 : ∀ m : ℕ, ∀ g : G, g ^ (3 ^ m) = 1 → g = 1 := by
        intro m; induction m with
        | zero => intro g hg; simpa using hg
        | succ r ih =>
          intro g hg
          rw [pow_succ, pow_mul] at hg
          exact ih g (htf (g ^ (3 ^ r)) hg)
      have heq : x.val⁻¹ * y.val = 1 := h1 k _ hpow
      exact Core.ext (inv_mul_eq_one.mp heq)
  · intro hab; constructor
    · intro hinj g hg3
      have hpsi : psi (Core.mk (1 : G), Core.mk g) = psi (Core.mk g, Core.mk 1) := by
        ext
        · change g * 1⁻¹ * g = 1 * g⁻¹ * 1
          have hg2 : g * g = g⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hg3)
          simpa using hg2
        · change 1 * g⁻¹ * 1 = g * 1⁻¹ * g
          have hg2 : g * g = g⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hg3)
          simpa using hg2.symm
      have heq := hinj hpsi
      exact (congrArg (fun p : Core G × Core G => p.1.val) heq).symm
    · intro htf ⟨⟨x₁⟩, ⟨y₁⟩⟩ ⟨⟨x₂⟩, ⟨y₂⟩⟩ hpsi
      have h1 : y₁ * x₁⁻¹ * y₁ = y₂ * x₂⁻¹ * y₂ := congrArg (fun p => p.1.val) hpsi
      have h2 : x₁ * y₁⁻¹ * x₁ = x₂ * y₂⁻¹ * x₂ := congrArg (fun p => p.2.val) hpsi
      have hmul_comm : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
        intro a b; simp only [pow_succ, pow_zero, one_mul]
        calc a * b * (a * b) * (a * b)
            = a * (b * a) * (b * a) * b := by simp only [mul_assoc]
          _ = a * (a * b) * (a * b) * b := by rw [hab b a]
          _ = a * a * (b * a) * (b * b) := by simp only [mul_assoc]
          _ = a * a * (a * b) * (b * b) := by rw [hab b a]
          _ = a * a * a * (b * b * b) := by simp only [mul_assoc]
      -- In abelian `G`: `(y₁ * x₁⁻¹ * y₁) * (x₁ * y₁⁻¹ * x₁) = x₁ * y₁` and
      -- `(y₁ * x₁⁻¹ * y₁) * (x₁ * y₁⁻¹ * x₁)⁻¹ = (x₁⁻¹ * y₁) ^ 3`!
      have hprod : x₁ * y₁ = x₂ * y₂ := by
        have hp : (y₁ * x₁⁻¹ * y₁) * (x₁ * y₁⁻¹ * x₁) = (y₂ * x₂⁻¹ * y₂) * (x₂ * y₂⁻¹ * x₂) := by
          rw [h1, h2]
        have hsimp : ∀ a b : G, (b * a⁻¹ * b) * (a * b⁻¹ * a) = a * b := by
          intro a b
          calc (b * a⁻¹ * b) * (a * b⁻¹ * a)
              = b * (a⁻¹ * (b * a)) * (b⁻¹ * a) := by simp only [mul_assoc]
            _ = b * (a⁻¹ * (a * b)) * (b⁻¹ * a) := by rw [hab b a]
            _ = b * b * (b⁻¹ * a) := by simp only [inv_mul_cancel_left, mul_assoc]
            _ = b * (b * b⁻¹) * a := by simp only [mul_assoc]
            _ = b * a := by simp
            _ = a * b := hab b a
        rw [hsimp, hsimp] at hp; exact hp
      have hcube_x : (x₁ * x₂⁻¹) ^ 3 = 1 := by
        have hrel : (x₁ * y₁⁻¹ * x₁) * (x₁ * y₁) = x₁ ^ 3 := by
          have : x₁ * y₁⁻¹ * x₁ * (x₁ * y₁) = x₁ * x₁ * x₁ * (y₁⁻¹ * y₁) := by
            calc x₁ * y₁⁻¹ * x₁ * (x₁ * y₁)
                = x₁ * (y₁⁻¹ * x₁) * (x₁ * y₁) := by simp only [mul_assoc]
              _ = x₁ * (x₁ * y₁⁻¹) * (x₁ * y₁) := by rw [hab y₁⁻¹ x₁]
              _ = x₁ * x₁ * (y₁⁻¹ * x₁) * y₁ := by simp only [mul_assoc]
              _ = x₁ * x₁ * (x₁ * y₁⁻¹) * y₁ := by rw [hab y₁⁻¹ x₁]
              _ = x₁ * x₁ * x₁ * (y₁⁻¹ * y₁) := by simp only [mul_assoc]
          rw [this, inv_mul_cancel, mul_one]; simp [pow_succ]
        have hrel2 : (x₂ * y₂⁻¹ * x₂) * (x₂ * y₂) = x₂ ^ 3 := by
          have : x₂ * y₂⁻¹ * x₂ * (x₂ * y₂) = x₂ * x₂ * x₂ * (y₂⁻¹ * y₂) := by
            calc x₂ * y₂⁻¹ * x₂ * (x₂ * y₂)
                = x₂ * (y₂⁻¹ * x₂) * (x₂ * y₂) := by simp only [mul_assoc]
              _ = x₂ * (x₂ * y₂⁻¹) * (x₂ * y₂) := by rw [hab y₂⁻¹ x₂]
              _ = x₂ * x₂ * (y₂⁻¹ * x₂) * y₂ := by simp only [mul_assoc]
              _ = x₂ * x₂ * (x₂ * y₂⁻¹) * y₂ := by rw [hab y₂⁻¹ x₂]
              _ = x₂ * x₂ * x₂ * (y₂⁻¹ * y₂) := by simp only [mul_assoc]
          rw [this, inv_mul_cancel, mul_one]; simp [pow_succ]
        have hx3 : x₁ ^ 3 = x₂ ^ 3 := by rw [← hrel, ← hrel2, h2, hprod]
        rw [hmul_comm, inv_pow, hx3, mul_inv_cancel]
      have hx : x₁ = x₂ := mul_inv_eq_one.mp (htf _ hcube_x)
      have hy : y₁ = y₂ := by rw [hx] at hprod; exact mul_left_cancel hprod
      exact Prod.ext (Core.ext hx) (Core.ext hy)

/-! ## Section 3 (M3): Universal Exponent-3 3-Node 6-Cycle Trap -/

/-- Exponent-3 group predicate `∀ g : G, g ^ 3 = 1`. -/
def IsExp3 (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ^ 3 = 1

lemma exp3_sq_eq_inv {G : Type u} [Group G] (h3 : IsExp3 G) (g : G) : g * g = g⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using h3 g)

lemma exp3_core_symm {G : Type u} [Group G] (h3 : IsExp3 G) (x y : Core G) :
    y ◃ x = x ◃ y := by
  have h := (core_k_step_eq_iff x y 1).mpr (by simpa using h3 (x.val⁻¹ * y.val))
  exact h

lemma exp3_core_ne_left {G : Type u} [Group G] (h3 : IsExp3 G) {x y : Core G} (hne : x ≠ y) :
    y ◃ x ≠ x := by
  intro heq
  apply hne
  have hval : y.val * x.val⁻¹ * y.val = x.val := congrArg Core.val heq
  have h2 : (x.val⁻¹ * y.val) * (x.val⁻¹ * y.val) = 1 := by
    calc (x.val⁻¹ * y.val) * (x.val⁻¹ * y.val)
        = x.val⁻¹ * (y.val * x.val⁻¹ * y.val) := by group
      _ = x.val⁻¹ * x.val := by rw [hval]
      _ = 1 := inv_mul_cancel _
  have hinv := exp3_sq_eq_inv h3 (x.val⁻¹ * y.val)
  have h1 : (x.val⁻¹ * y.val)⁻¹ = 1 := hinv.symm.trans h2
  exact Core.ext (inv_mul_eq_one.mp (inv_eq_one.mp h1))

lemma exp3_core_ne_right {G : Type u} [Group G] (h3 : IsExp3 G) {x y : Core G} (hne : x ≠ y) :
    y ◃ x ≠ y := by
  rw [exp3_core_symm h3]; exact exp3_core_ne_left h3 hne.symm

/-- Path graph `P_3` (`0 - 1 - 2`) as a Mathlib `SimpleGraph (Fin 3)`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h1] at h2; revert h2; decide)⟩

/-- Complete graph `K_3` as a Mathlib `SimpleGraph (Fin 3)`. -/
def complete3Graph : SimpleGraph (Fin 3) := ⊤

lemma exp3_k3_invariant {G : Type u} [Group G] (h3 : IsExp3 G)
    {s : Fin 3 → Core G} (hne : s 2 ≠ s 1 ◃ s 0) {u v : Fin 3} (hadj : complete3Graph.Adj u v) :
    edgeStep (u, v) s 2 ≠ edgeStep (u, v) s 1 ◃ edgeStep (u, v) s 0 := by
  have huv : u ≠ v := hadj
  have hperm : ∀ a b c : Core G, c = b ◃ a → a = c ◃ b ∧ b = a ◃ c := by
    intro a b c h
    constructor
    · rw [h, exp3_core_symm h3 b (b ◃ a), Kei.invol]
    · rw [h, exp3_core_symm h3 a b, Kei.invol]
  have hneq_perm : ∀ a b c : Core G, c ≠ b ◃ a → a ≠ c ◃ b ∧ b ≠ a ◃ c := by
    intro a b c h
    exact ⟨fun ha => h ((hperm b c a ha).2), fun hb => h ((hperm c a b hb).1)⟩
  have h01 : ∀ {e0 e1 : Fin 3}, (e0 = 0 ∧ e1 = 1) ∨ (e0 = 1 ∧ e1 = 0) →
      edgeStep (e0, e1) s 2 ≠ edgeStep (e0, e1) s 1 ◃ edgeStep (e0, e1) s 0 := by
    rintro e0 e1 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [edgeStep, show ((0 : Fin 3) = 1) = False by decide,
        show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
        show ((1 : Fin 3) = 0) = False by decide, ↓reduceIte]
      rw [exp3_core_symm h3 (s 1) (s 0), Quandle.fix]; exact hne
    · simp only [edgeStep, show ((1 : Fin 3) = 0) = False by decide,
        show ((2 : Fin 3) = 1) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
        show ((0 : Fin 3) = 1) = False by decide, ↓reduceIte]
      rw [exp3_core_symm h3 (s 1) (s 0), Quandle.fix]; exact hne
  have h02 : ∀ {e0 e1 : Fin 3}, (e0 = 0 ∧ e1 = 2) ∨ (e0 = 2 ∧ e1 = 0) →
      edgeStep (e0, e1) s 2 ≠ edgeStep (e0, e1) s 1 ◃ edgeStep (e0, e1) s 0 := by
    rintro e0 e1 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [edgeStep, show ((0 : Fin 3) = 2) = False by decide, show ((2 : Fin 3) = 0) = False by decide,
        show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ↓reduceIte]
      intro heq
      have h1 : s 1 = s 0 ◃ s 2 := by
        have hp := (hperm (s 0 ◃ s 2) (s 1) (s 0 ◃ s 2) (by
          rw [exp3_core_symm h3 (s 0) (s 2)] at heq; exact heq)).2
        rw [Quandle.fix] at hp; exact hp
      exact (hneq_perm (s 0) (s 1) (s 2) hne).2 h1
    · simp only [edgeStep, show ((2 : Fin 3) = 0) = False by decide, show ((0 : Fin 3) = 2) = False by decide,
        show ((1 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide, ↓reduceIte]
      intro heq
      have h1 : s 1 = s 0 ◃ s 2 := by
        have hp := (hperm (s 0 ◃ s 2) (s 1) (s 0 ◃ s 2) (by
          rw [exp3_core_symm h3 (s 0) (s 2)] at heq; exact heq)).2
        rw [Quandle.fix] at hp; exact hp
      exact (hneq_perm (s 0) (s 1) (s 2) hne).2 h1
  have h12 : ∀ {e0 e1 : Fin 3}, (e0 = 1 ∧ e1 = 2) ∨ (e0 = 2 ∧ e1 = 1) →
      edgeStep (e0, e1) s 2 ≠ edgeStep (e0, e1) s 1 ◃ edgeStep (e0, e1) s 0 := by
    rintro e0 e1 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [edgeStep, show ((1 : Fin 3) = 2) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
        show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, ↓reduceIte]
      intro heq
      have h1 : s 0 = s 2 ◃ s 1 := by
        have hp := (hperm (s 0) (s 2 ◃ s 1) (s 2 ◃ s 1) (by
          rw [exp3_core_symm h3 (s 2) (s 1)] at heq; exact heq)).1
        rw [Quandle.fix] at hp; exact hp
      exact (hneq_perm (s 0) (s 1) (s 2) hne).1 h1
    · simp only [edgeStep, show ((2 : Fin 3) = 1) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
        show ((0 : Fin 3) = 2) = False by decide, show ((0 : Fin 3) = 1) = False by decide, ↓reduceIte]
      intro heq
      have h1 : s 0 = s 2 ◃ s 1 := by
        have hp := (hperm (s 0) (s 2 ◃ s 1) (s 2 ◃ s 1) (by
          rw [exp3_core_symm h3 (s 2) (s 1)] at heq; exact heq)).1
        rw [Quandle.fix] at hp; exact hp
      exact (hneq_perm (s 0) (s 1) (s 2) hne).1 h1
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact h01 (Or.inl ⟨rfl, rfl⟩)
  · exact h02 (Or.inl ⟨rfl, rfl⟩)
  · exact h01 (Or.inr ⟨rfl, rfl⟩)
  · exact absurd rfl huv
  · exact h12 (Or.inl ⟨rfl, rfl⟩)
  · exact h02 (Or.inr ⟨rfl, rfl⟩)
  · exact h12 (Or.inr ⟨rfl, rfl⟩)
  · exact absurd rfl huv

lemma exp3_k3_invariant_reachable {G : Type u} [Group G] (h3 : IsExp3 G)
    {s t : Fin 3 → Core G} (hr : Reachable complete3Graph s t) (hne : s 2 ≠ s 1 ◃ s 0) :
    t 2 ≠ t 1 ◃ t 0 := by
  induction hr with
  | refl _ => exact hne
  | step hadj _ ih => exact ih (exp3_k3_invariant h3 hne hadj)

lemma exp3_p3_reachable_to_k3 {Q : Type u} [Quandle Q] {s t : Fin 3 → Q}
    (hr : Reachable path3Graph s t) : Reachable complete3Graph s t := by
  induction hr with
  | refl _ => exact Reachable.refl _
  | step hadj _ ih =>
    have hne : _ ≠ _ := path3Graph.ne_of_adj hadj
    exact Reachable.step hne ih

/-- **Main Theorem M3 (`exp3_three_node_six_cycle_trap`)**:
For every exponent-3 group `G`:
1. On both `P_3` and `K_3`, `s` reaches consensus iff `s 2 = s 1 ◃ s 0`;
2. For any `a ≠ c : Core G`, alternating edges `(0, 1)` and `(1, 2)` from `(a, a, c)` generates a
   6-cycle of 6 pairwise distinct non-consensus states returning to `(a, a, c)` in 6 steps;
3. For any finite exponent-3 group `G` (`[Fintype G] [DecidableEq G]`), the exact basin cardinality
   is `Fintype.card { s : Fin 3 → Core G // s 2 = s 1 ◃ s 0 } = (Fintype.card G) ^ 2`. -/
theorem exp3_three_node_six_cycle_trap :
    (∀ {G : Type u} [Group G], IsExp3 G → ∀ s : Fin 3 → Core G,
      (ReachesConsensus path3Graph s ↔ s 2 = s 1 ◃ s 0) ∧
      (ReachesConsensus complete3Graph s ↔ s 2 = s 1 ◃ s 0)) ∧
    (∀ {G : Type u} [Group G], IsExp3 G → ∀ a c : Core G, a ≠ c →
      let s0 : Fin 3 → Core G := ![a, a, c]
      let s1 := edgeStep (1, 2) s0
      let s2 := edgeStep (0, 1) s1
      let s3 := edgeStep (1, 2) s2
      let s4 := edgeStep (0, 1) s3
      let s5 := edgeStep (1, 2) s4
      let s6 := edgeStep (0, 1) s5
      s6 = s0 ∧ [s0, s1, s2, s3, s4, s5].Nodup ∧
      ∀ st ∈ [s0, s1, s2, s3, s4, s5], ¬ IsConsensus st) ∧
    (∀ {G : Type u} [Group G] [Fintype G] [DecidableEq G], IsExp3 G →
      Fintype.card { s : Fin 3 → Core G // s 2 = s 1 ◃ s 0 } = (Fintype.card G) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ h3 s
    have hsuff : s 2 = s 1 ◃ s 0 → ReachesConsensus path3Graph s := by
      intro heq
      refine ⟨edgeStep (0, 1) s, Reachable.single (Or.inl ⟨rfl, rfl⟩), fun u v => ?_⟩
      fin_cases u <;> fin_cases v <;>
        simp [edgeStep, heq, exp3_core_symm h3]
    have hnec_k3 : ReachesConsensus complete3Graph s → s 2 = s 1 ◃ s 0 := by
      rintro ⟨t, hr, hcons⟩
      by_contra hne
      have ht := exp3_k3_invariant_reachable h3 hr hne
      have h01 : t 0 = t 1 := hcons 0 1
      have h21 : t 2 = t 1 := hcons 2 1
      rw [h01, h21, Quandle.fix] at ht
      exact ht rfl
    exact ⟨⟨fun h => hnec_k3 (let ⟨t, hr, hc⟩ := h; ⟨t, exp3_p3_reachable_to_k3 hr, hc⟩), hsuff⟩,
           ⟨hnec_k3, fun h => let ⟨t, hr, hc⟩ := hsuff h; ⟨t, exp3_p3_reachable_to_k3 hr, hc⟩⟩⟩
  · intro G _ h3 a c hac
    dsimp only
    let b : Core G := c ◃ a
    have hab : a ≠ b := (exp3_core_ne_left h3 hac).symm
    have hbc : b ≠ c := exp3_core_ne_right h3 hac
    have hca : c ≠ a := hac.symm
    have hba_eq : b ◃ a = c := by dsimp only [b]; rw [exp3_core_symm h3 a (c ◃ a), exp3_core_symm h3 a c, Kei.invol]
    have hbc_eq : b ◃ c = a := by dsimp only [b]; rw [exp3_core_symm h3 c (c ◃ a), Kei.invol]
    have hca_eq : c ◃ a = b := rfl
    have hab_eq : a ◃ b = c := by rw [exp3_core_symm h3, hba_eq]
    have hcb_eq : c ◃ b = a := by rw [exp3_core_symm h3, hbc_eq]
    have hac_eq : a ◃ c = b := by rw [exp3_core_symm h3, hca_eq]
    have hs1 : edgeStep (1, 2) ![a, a, c] = ![a, b, b] := by
      funext i; fin_cases i <;> simp [edgeStep, hca_eq, hac_eq]
    have hs2 : edgeStep (0, 1) ![a, b, b] = ![c, c, b] := by
      funext i; fin_cases i <;> simp [edgeStep, hba_eq, hab_eq]
    have hs3 : edgeStep (1, 2) ![c, c, b] = ![c, a, a] := by
      funext i; fin_cases i <;> simp [edgeStep, hbc_eq, hcb_eq]
    have hs4 : edgeStep (0, 1) ![c, a, a] = ![b, b, a] := by
      funext i; fin_cases i <;> simp [edgeStep, hac_eq, hca_eq]
    have hs5 : edgeStep (1, 2) ![b, b, a] = ![b, c, c] := by
      funext i; fin_cases i <;> simp [edgeStep, hab_eq, hba_eq]
    have hs6 : edgeStep (0, 1) ![b, c, c] = ![a, a, c] := by
      funext i; fin_cases i <;> simp [edgeStep, hcb_eq, hbc_eq]
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have hne_vec : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : Core G,
        (x₁ ≠ x₂ ∨ y₁ ≠ y₂ ∨ z₁ ≠ z₂) → (![x₁, y₁, z₁] : Fin 3 → Core G) ≠ ![x₂, y₂, z₂] := by
      intro x₁ y₁ z₁ x₂ y₂ z₂ h heq
      rcases h with h | h | h
      · exact h (congrFun heq 0)
      · exact h (congrFun heq 1)
      · exact h (congrFun heq 2)
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hne_vec _ _ _ _ _ _ (Or.inr (Or.inl hab)),
               hne_vec _ _ _ _ _ _ (Or.inl hac),
               hne_vec _ _ _ _ _ _ (Or.inl hac),
               hne_vec _ _ _ _ _ _ (Or.inl hab),
               hne_vec _ _ _ _ _ _ (Or.inl hab)⟩,
              ⟨hne_vec _ _ _ _ _ _ (Or.inl hac),
               hne_vec _ _ _ _ _ _ (Or.inl hac),
               hne_vec _ _ _ _ _ _ (Or.inl hab),
               hne_vec _ _ _ _ _ _ (Or.inl hab)⟩,
              ⟨hne_vec _ _ _ _ _ _ (Or.inr (Or.inl hca)),
               hne_vec _ _ _ _ _ _ (Or.inl hbc.symm),
               hne_vec _ _ _ _ _ _ (Or.inl hbc.symm)⟩,
              ⟨hne_vec _ _ _ _ _ _ (Or.inl hbc.symm),
               hne_vec _ _ _ _ _ _ (Or.inl hbc.symm)⟩,
              hne_vec _ _ _ _ _ _ (Or.inr (Or.inl hbc))⟩
    · intro st hmem hcons
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hac (hcons 0 2)
      · exact hab (hcons 0 1)
      · exact hbc.symm (hcons 0 2)
      · exact hca (hcons 0 1)
      · exact hab.symm (hcons 0 2)
      · exact hbc (hcons 0 1)
  · intro G _ _ _ _
    let e : { s : Fin 3 → Core G // s 2 = s 1 ◃ s 0 } ≃ G × G :=
      { toFun := fun s => ((s.1 0).val, (s.1 1).val)
        invFun := fun p => ⟨![Core.mk p.1, Core.mk p.2, Core.mk p.2 ◃ Core.mk p.1], rfl⟩
        left_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext; funext i; fin_cases i
          · rfl
          · rfl
          · exact hs.symm
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, sq]

/-! ## Section 4 (M4): Star-Graph `K_{1, n-1}` (`n ≥ 4`) 1-Step Horizon Theorem -/

/-- Star graph `K_{1, n-1}` centered at vertex `0` as a Mathlib `SimpleGraph (Fin n)`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- A state on `K_{1, n-1}` is `StarTrapped` iff it is non-consensus and the hub `0` agrees
with at least one leaf `j ≠ 0`. -/
def StarTrapped {Q : Type u} {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Q) : Prop :=
  (∃ u v : Fin n, s u ≠ s v) ∧ (∃ j : Fin n, j.val ≠ 0 ∧ s j = s ⟨0, hn⟩)

lemma starTrapped_step {G : Type u} [Group G] (h3 : IsExp3 G) {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Core G} {u v : Fin n} (hadj : (starGraph n).Adj u v)
    (htrap : StarTrapped hn s) : StarTrapped hn (edgeStep (u, v) s) := by
  have hstep_symm : ∀ a b : Fin n, edgeStep (a, b) s = edgeStep (b, a) s := by
    intro a b; funext w; unfold edgeStep
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte]
      by_cases hwa : w = a
      · subst hwa; simp [hab]
      · by_cases hwb : w = b
        · subst hwb; simp [hba]
        · simp [hwa, hwb]
  have hleaf : ∀ k : Fin n, k.val ≠ 0 → StarTrapped hn (edgeStep (⟨0, hn⟩, k) s) := by
    intro k hk0
    have h0k : (⟨0, hn⟩ : Fin n) ≠ k := fun e => hk0 (congrArg Fin.val e).symm
    by_cases hsk : s k = s ⟨0, hn⟩
    · have hfix : edgeStep (⟨0, hn⟩, k) s = s := by
        funext w; unfold edgeStep; simp only [h0k, ↓reduceIte]
        by_cases hw0 : w = ⟨0, hn⟩
        · subst hw0; simp [hsk, Quandle.fix]
        · by_cases hwk : w = k
          · subst hwk; simp [hw0, hsk, Quandle.fix]
          · simp [hw0, hwk]
      rw [hfix]; exact htrap
    · rcases htrap with ⟨_, ⟨j, hj0, hsj⟩⟩
      have hjk : j ≠ k := fun e => hsk (e ▸ hsj)
      have hj_ne0 : j ≠ ⟨0, hn⟩ := fun e => hj0 (congrArg Fin.val e)
      have hnew0 : edgeStep (⟨0, hn⟩, k) s ⟨0, hn⟩ = s k ◃ s ⟨0, hn⟩ := by
        unfold edgeStep; simp [h0k]
      have hnewk : edgeStep (⟨0, hn⟩, k) s k = s k ◃ s ⟨0, hn⟩ := by
        unfold edgeStep; simp [h0k, h0k.symm, exp3_core_symm h3]
      have hnewj : edgeStep (⟨0, hn⟩, k) s j = s ⟨0, hn⟩ := by
        unfold edgeStep; simp [h0k, hj_ne0, hjk, hsj]
      refine ⟨⟨⟨0, hn⟩, j, ?_⟩, ⟨k, hk0, hnewk.trans hnew0.symm⟩⟩
      rw [hnew0, hnewj]
      exact exp3_core_ne_left h3 (Ne.symm hsk)
  rcases hadj with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
  · have hu : u = ⟨0, hn⟩ := Fin.ext hu0
    rw [hu]; exact hleaf v hv0
  · have hv : v = ⟨0, hn⟩ := Fin.ext hv0
    rw [hv, hstep_symm]; exact hleaf u hu0

lemma starTrapped_reachable {G : Type u} [Group G] (h3 : IsExp3 G) {n : ℕ} (hn : 1 ≤ n)
    {s t : Fin n → Core G} (hr : Reachable (starGraph n) s t) (htrap : StarTrapped hn s) :
    StarTrapped hn t := by
  induction hr with
  | refl _ => exact htrap
  | step hadj _ ih => exact ih (starTrapped_step h3 hn hadj htrap)

open Classical in
/-- **Main Theorem M4 (`star_graph_one_step_horizon`)**:
For every exponent-3 group `G` and every `n ≥ 4`:
1. `StarTrapped` is strictly invariant along every `Reachable` path on `K_{1, n-1}`;
2. Exact 1-step consensus horizon characterization: `s` reaches consensus on `K_{1, n-1}` iff
   either `IsConsensus s` or there is a unique leaf `j ≠ 0` with `s j ≠ s 0` and all other leaves
   `i ∉ {0, j}` equal `s j ◃ s 0` (solving in 1 step along edge `(0, j)`);
3. For any finite exponent-3 group `G` (`[Fintype G] [DecidableEq G]`), the exact basin cardinality
   is `N * (1 + (n - 1) * (N - 1))` where `N = Fintype.card G`. -/
theorem star_graph_one_step_horizon :
    (∀ {G : Type u} [Group G], IsExp3 G → ∀ {n : ℕ} (hn : 1 ≤ n) {s t : Fin n → Core G},
      Reachable (starGraph n) s t → StarTrapped hn s → StarTrapped hn t) ∧
    (∀ {G : Type u} [Group G], IsExp3 G → ∀ {n : ℕ} (hn : 4 ≤ n) (s : Fin n → Core G),
      ReachesConsensus (starGraph n) s ↔
      (IsConsensus s ∨ ∃ j : Fin n, j.val ≠ 0 ∧ s j ≠ s ⟨0, by omega⟩ ∧
        ∀ i : Fin n, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, by omega⟩)) ∧
    (∀ {G : Type u} [Group G] [Fintype G] [DecidableEq G], IsExp3 G → ∀ (n : ℕ) (hn : 4 ≤ n),
      let P : (Fin n → Core G) → Prop := fun s =>
        IsConsensus s ∨ ∃ j : Fin n, j.val ≠ 0 ∧ s j ≠ s ⟨0, by omega⟩ ∧
          ∀ i : Fin n, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, by omega⟩;
      Fintype.card { s : Fin n → Core G // P s } =
        Fintype.card G * (1 + (n - 1) * (Fintype.card G - 1))) := by
  classical
  refine ⟨fun h3 _ hn _ _ hr ht => starTrapped_reachable h3 hn hr ht, ?_, ?_⟩
  · intro G _ h3 n hn s
    have hn1 : 1 ≤ n := by omega
    constructor
    · rintro ⟨t, hr, hcons⟩
      cases hr with
      | refl _ => exact Or.inl hcons
      | @step _ _ u v hadj hr' =>
        have hstep_not_trap : ¬ StarTrapped hn1 (edgeStep (u, v) s) := by
          intro htr
          have htr' := starTrapped_reachable h3 hn1 hr' htr
          rcases htr'.1 with ⟨a, b, hab⟩
          exact hab (hcons a b)
        have hstep_symm : ∀ a b : Fin n, edgeStep (a, b) s = edgeStep (b, a) s := by
          intro a b; funext w; unfold edgeStep
          by_cases hab : a = b
          · subst hab; simp
          · have hba : b ≠ a := Ne.symm hab
            simp only [hab, hba, ↓reduceIte]
            by_cases hwa : w = a
            · subst hwa; simp [hab]
            · by_cases hwb : w = b
              · subst hwb; simp [hba]
              · simp [hwa, hwb]
        have hfrom_leaf : ∀ j : Fin n, j.val ≠ 0 →
            ¬ StarTrapped hn1 (edgeStep (⟨0, hn1⟩, j) s) →
            IsConsensus s ∨ (s j ≠ s ⟨0, hn1⟩ ∧
              ∀ i : Fin n, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, hn1⟩) := by
          intro j hj0 hnt
          have h0j : (⟨0, hn1⟩ : Fin n) ≠ j := fun e => hj0 (congrArg Fin.val e).symm
          have hnew0 : edgeStep (⟨0, hn1⟩, j) s ⟨0, hn1⟩ = s j ◃ s ⟨0, hn1⟩ := by
            unfold edgeStep; simp [h0j]
          have hnewj : edgeStep (⟨0, hn1⟩, j) s j = s j ◃ s ⟨0, hn1⟩ := by
            unfold edgeStep; simp [h0j, h0j.symm, exp3_core_symm h3]
          -- Since `edgeStep (0, j) s` has hub = leaf `j`, not being `StarTrapped` forces it to be consensus!
          have hcons_step : IsConsensus (edgeStep (⟨0, hn1⟩, j) s) := by
            intro a b; by_contra hab
            exact hnt ⟨⟨a, b, hab⟩, ⟨j, hj0, hnewj.trans hnew0.symm⟩⟩
          by_cases hsj : s j = s ⟨0, hn1⟩
          · left
            have hfix : edgeStep (⟨0, hn1⟩, j) s = s := by
              funext w; unfold edgeStep; simp only [h0j, ↓reduceIte]
              by_cases hw0 : w = ⟨0, hn1⟩
              · subst hw0; simp [hsj, Quandle.fix]
              · by_cases hwj : w = j
                · subst hwj; simp [hw0, hsj, Quandle.fix]
                · simp [hw0, hwj]
            rwa [hfix] at hcons_step
          · right; refine ⟨hsj, fun i hi0 hij => ?_⟩
            have hi_ne0 : i ≠ ⟨0, hn1⟩ := fun e => hi0 (congrArg Fin.val e)
            have hnewi : edgeStep (⟨0, hn1⟩, j) s i = s i := by
              unfold edgeStep; simp [h0j, hi_ne0, hij]
            rw [← hnewi, hcons_step i ⟨0, hn1⟩, hnew0]
        rcases hadj with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
        · have hu : u = ⟨0, hn1⟩ := Fin.ext hu0
          rw [hu] at hstep_not_trap
          rcases hfrom_leaf v hv0 hstep_not_trap with hc | ⟨h1, h2⟩
          · exact Or.inl hc
          · exact Or.inr ⟨v, hv0, h1, h2⟩
        · have hv : v = ⟨0, hn1⟩ := Fin.ext hv0
          rw [hv, hstep_symm] at hstep_not_trap
          rcases hfrom_leaf u hu0 hstep_not_trap with hc | ⟨h1, h2⟩
          · exact Or.inl hc
          · exact Or.inr ⟨u, hu0, h1, h2⟩
    · rintro (hc | ⟨j, hj0, hsj, hrest⟩)
      · exact ⟨s, Reachable.refl s, hc⟩
      · have h0j : (⟨0, hn1⟩ : Fin n) ≠ j := fun e => hj0 (congrArg Fin.val e).symm
        refine ⟨edgeStep (⟨0, hn1⟩, j) s, Reachable.single (Or.inl ⟨rfl, hj0⟩), fun a b => ?_⟩
        have hval : ∀ w : Fin n, edgeStep (⟨0, hn1⟩, j) s w = s j ◃ s ⟨0, hn1⟩ := by
          intro w; unfold edgeStep; simp only [h0j, ↓reduceIte]
          by_cases hw0 : w = ⟨0, hn1⟩
          · simp [hw0]
          · by_cases hwj : w = j
            · simp [hwj, exp3_core_symm h3]
            · simp only [hw0, hwj, ↓reduceIte]
              exact hrest w (fun hv => hw0 (Fin.ext hv)) hwj
        rw [hval a, hval b]
  · intro G _ _ _ h3 n hn
    dsimp only
    have hn1 : 1 ≤ n := by omega
    let Leaf := { j : Fin n // j.val ≠ 0 }
    let Diff := { p : G × G // p.1 ≠ p.2 }
    -- Uniqueness of the outlier leaf `j` when `n ≥ 4` (there are ≥ 2 other leaves!)
    have huniq_leaf : ∀ (s : Fin n → Core G) (j₁ j₂ : Fin n),
        j₁.val ≠ 0 → s j₁ ≠ s ⟨0, hn1⟩ → (∀ i : Fin n, i.val ≠ 0 → i ≠ j₁ → s i = s j₁ ◃ s ⟨0, hn1⟩) →
        j₂.val ≠ 0 → s j₂ ≠ s ⟨0, hn1⟩ → (∀ i : Fin n, i.val ≠ 0 → i ≠ j₂ → s i = s j₂ ◃ s ⟨0, hn1⟩) →
        j₁ = j₂ := by
      intro s j₁ j₂ hj₁0 hne₁ hrest₁ hj₂0 hne₂ hrest₂
      by_contra h12
      -- Pick a third leaf `k ∉ {0, j₁, j₂}` (exists since `n ≥ 4`)
      have hex_k : ∃ k : Fin n, k.val ≠ 0 ∧ k ≠ j₁ ∧ k ≠ j₂ := by
        have hsub : (Finset.univ.filter fun k : Fin n => k.val ≠ 0 ∧ k ≠ j₁ ∧ k ≠ j₂).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hcov : (Finset.univ : Finset (Fin n)) ⊆ {⟨0, hn1⟩, j₁, j₂} := by
            intro k _
            by_contra hnot
            have hk : k ∈ Finset.univ.filter (fun k : Fin n => k.val ≠ 0 ∧ k ≠ j₁ ∧ k ≠ j₂) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              exact ⟨fun h0 => hnot.1 (Fin.ext h0), hnot.2.1, hnot.2.2⟩
            rw [hemp] at hk; exact Finset.notMem_empty k hk
          have hc := Finset.card_le_card hcov
          rw [Finset.card_univ, Fintype.card_fin] at hc
          have h3le : ({⟨0, hn1⟩, j₁, j₂} : Finset (Fin n)).card ≤ 3 := by
            calc ({⟨0, hn1⟩, j₁, j₂} : Finset (Fin n)).card
                ≤ ({j₁, j₂} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({j₂} : Finset (Fin n)).card + 1 + 1 := by
                    have := Finset.card_insert_le j₁ {j₂}; omega
              _ = 3 := by simp
          omega
        rcases hsub with ⟨k, hk⟩
        exact ⟨k, (Finset.mem_filter.mp hk).2⟩
      rcases hex_k with ⟨k, hk0, hkj₁, hkj₂⟩
      have heq1 : s k = s j₁ ◃ s ⟨0, hn1⟩ := hrest₁ k hk0 hkj₁
      have heq2 : s k = s j₂ ◃ s ⟨0, hn1⟩ := hrest₂ k hk0 hkj₂
      have hact_eq : s j₁ ◃ s ⟨0, hn1⟩ = s j₂ ◃ s ⟨0, hn1⟩ := heq1.symm.trans heq2
      -- Also `s j₂ = s j₁ ◃ s 0` (since `j₂ ≠ j₁`), so `s j₂ = s j₂ ◃ s 0`, contradicting `exp3_core_ne_right`!
      have hsj2 : s j₂ = s j₁ ◃ s ⟨0, hn1⟩ := hrest₁ j₂ hj₂0 (Ne.symm h12)
      rw [hact_eq] at hsj2
      exact exp3_core_ne_right h3 (Ne.symm hne₂) hsj2.symm
    let Basin := { s : Fin n → Core G //
      IsConsensus s ∨ ∃ j : Fin n, j.val ≠ 0 ∧ s j ≠ s ⟨0, hn1⟩ ∧
        ∀ i : Fin n, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, hn1⟩ }
    let mkOutlier : Leaf × Diff → Fin n → Core G := fun ⟨⟨j, _⟩, ⟨⟨a, b⟩, _⟩⟩ i =>
      if i.val = 0 then Core.mk a else if i = j then Core.mk b else Core.mk b ◃ Core.mk a
    let fwd : G ⊕ (Leaf × Diff) → Basin
      | Sum.inl c => ⟨fun _ => Core.mk c, Or.inl fun _ _ => rfl⟩
      | Sum.inr ⟨⟨j, hj0⟩, ⟨⟨a, b⟩, hne⟩⟩ =>
          ⟨mkOutlier (⟨j, hj0⟩, ⟨(a, b), hne⟩), Or.inr ⟨j, hj0, by
            dsimp only [mkOutlier]
            simp only [hj0, ↓reduceIte]
            exact fun e => hne (congrArg Core.val e).symm, fun i hi0 hij => by
            dsimp only [mkOutlier]
            simp only [hi0, ↓reduceIte, hij, hj0]⟩⟩
    have hbij : Function.Bijective fwd := by
      constructor
      · rintro (c₁ | ⟨⟨j₁, hj₁⟩, ⟨⟨a₁, b₁⟩, hne₁⟩⟩) (c₂ | ⟨⟨j₂, hj₂⟩, ⟨⟨a₂, b₂⟩, hne₂⟩⟩) h
        · have := congrFun (congrArg Subtype.val h) ⟨0, hn1⟩
          exact congrArg Sum.inl (congrArg Core.val this)
        · exfalso
          have h0 := congrFun (congrArg Subtype.val h) ⟨0, hn1⟩
          have hj := congrFun (congrArg Subtype.val h) j₂
          dsimp only [fwd, mkOutlier] at h0 hj
          simp only [↓reduceIte, hj₂] at h0 hj
          exact hne₂ (congrArg Core.val (h0.symm.trans hj))
        · exfalso
          have h0 := congrFun (congrArg Subtype.val h) ⟨0, hn1⟩
          have hj := congrFun (congrArg Subtype.val h) j₁
          dsimp only [fwd, mkOutlier] at h0 hj
          simp only [↓reduceIte, hj₁] at h0 hj
          exact hne₁ (congrArg Core.val (h0.trans hj.symm))
        · have hfun : mkOutlier (⟨j₁, hj₁⟩, ⟨(a₁, b₁), hne₁⟩) = mkOutlier (⟨j₂, hj₂⟩, ⟨(a₂, b₂), hne₂⟩) :=
            congrArg Subtype.val h
          have hj_eq : j₁ = j₂ := huniq_leaf (mkOutlier (⟨j₁, hj₁⟩, ⟨(a₁, b₁), hne₁⟩)) j₁ j₂
            hj₁ (by dsimp [mkOutlier]; simp [hj₁, Ne.symm hne₁])
            (fun i hi0 hij => by dsimp [mkOutlier]; simp [hi0, hij, hj₁])
            hj₂ (by rw [hfun]; dsimp [mkOutlier]; simp [hj₂, Ne.symm hne₂])
            (fun i hi0 hij => by rw [hfun]; dsimp [mkOutlier]; simp [hi0, hij, hj₂])
          have ha : a₁ = a₂ := by
            have h0 := congrFun hfun ⟨0, hn1⟩
            dsimp [mkOutlier] at h0; exact congrArg Core.val h0
          have hb : b₁ = b₂ := by
            have hj' := congrFun hfun j₁
            dsimp [mkOutlier] at hj'; simp only [hj_eq, hj₂, ↓reduceIte] at hj'
            exact congrArg Core.val hj'
          congr 1; apply Prod.ext
          · exact Subtype.ext hj_eq
          · exact Subtype.ext (Prod.ext ha hb)
      · rintro ⟨s, hc | ⟨j, hj0, hsj, hrest⟩⟩
        · refine ⟨Sum.inl (s ⟨0, hn1⟩).val, Subtype.ext (funext fun i => ?_)⟩
          exact (hc i ⟨0, hn1⟩).symm
        · have hne : (s ⟨0, hn1⟩).val ≠ (s j).val := fun e => hsj (Core.ext e.symm)
          refine ⟨Sum.inr (⟨j, hj0⟩, ⟨((s ⟨0, hn1⟩).val, (s j).val), hne⟩),
            Subtype.ext (funext fun i => ?_)⟩
          dsimp only [fwd, mkOutlier]
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceIte]; exact congrArg s (Fin.ext hi0.symm)
          · by_cases hij : i = j
            · subst hij; simp [hi0]
            · simp only [hi0, hij, ↓reduceIte]; exact (hrest i hi0 hij).symm
    have hcard_eq : Fintype.card Basin = Fintype.card (G ⊕ (Leaf × Diff)) :=
      (Fintype.card_of_bijective hbij).symm
    have hcard_leaf : Fintype.card Leaf = n - 1 := by
      have h1 : Fintype.card Leaf = (Finset.univ.filter fun j : Fin n => j.val ≠ 0).card :=
        Fintype.card_subtype _
      have h2 : (Finset.univ.filter fun j : Fin n => j.val ≠ 0) =
          Finset.univ.erase ⟨0, hn1⟩ := by
        ext j; simp [Fin.ext_iff]
      rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hcard_diff : Fintype.card Diff = Fintype.card G * (Fintype.card G - 1) := by
      have h1 : Fintype.card Diff = (Finset.univ.filter fun p : G × G => p.1 ≠ p.2).card :=
        Fintype.card_subtype _
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (G × G)))
        (p := fun p : G × G => p.1 = p.2)
      have hdiag : (Finset.univ.filter fun p : G × G => p.1 = p.2).card = Fintype.card G := by
        let eDiag : { p : G × G // p.1 = p.2 } ≃ G :=
          ⟨fun p => p.1.1, fun g => ⟨(g, g), rfl⟩,
           fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h), fun _ => rfl⟩
        rw [← Fintype.card_subtype, Fintype.card_congr eDiag]
      have htot : (Finset.univ : Finset (G × G)).card = Fintype.card G * Fintype.card G := by
        rw [Finset.card_univ, Fintype.card_prod]
      have hpart' : (Finset.univ.filter fun p : G × G => p.1 = p.2).card +
          (Finset.univ.filter fun p : G × G => p.1 ≠ p.2).card = (Finset.univ : Finset (G × G)).card := hpart
      rw [← h1, hdiag, htot] at hpart'
      have hpos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      have hmul : Fintype.card G * (Fintype.card G - 1) + Fintype.card G = Fintype.card G * Fintype.card G := by
        cases hN : Fintype.card G with
        | zero => omega
        | succ k => simp [Nat.mul_succ, Nat.add_comm]
      omega
    rw [hcard_eq, Fintype.card_sum, Fintype.card_prod, hcard_leaf, hcard_diff]
    ring

/-! ## Section 5 (M5): Abelianization Mod-3 Product Conservation Obstruction -/

lemma abel_exp3_pair_conserved {G A : Type*} [Group G] [CommGroup A]
    (hA3 : IsExp3 A) (φ : G →* A) (x y : Core G) :
    φ (y ◃ x).val * φ (x ◃ y).val = φ x.val * φ y.val := by
  have hx3 : φ x.val ^ 3 = 1 := hA3 (φ x.val)
  have hy3 : φ y.val ^ 3 = 1 := hA3 (φ y.val)
  change φ (y.val * x.val⁻¹ * y.val) * φ (x.val * y.val⁻¹ * x.val) = φ x.val * φ y.val
  simp only [map_mul, map_inv]
  have h1 : φ y.val * (φ x.val)⁻¹ * φ y.val * (φ x.val * (φ y.val)⁻¹ * φ x.val) =
      φ x.val * φ y.val := by
    calc φ y.val * (φ x.val)⁻¹ * φ y.val * (φ x.val * (φ y.val)⁻¹ * φ x.val)
        = (φ y.val * (φ y.val)⁻¹) * (φ x.val * (φ x.val)⁻¹) * (φ x.val * φ y.val) := by
            simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = φ x.val * φ y.val := by simp
  exact h1

lemma abel_exp3_edgeStep_conserved {G A : Type*} [Group G] [CommGroup A]
    (hA3 : IsExp3 A) (φ : G →* A) {n : ℕ} (e : Fin n × Fin n) (s : Fin n → Core G) :
    (∏ w : Fin n, φ (edgeStep e s w).val) = ∏ w : Fin n, φ (s w).val := by
  by_cases h12 : e.1 = e.2
  · simp [edgeStep, h12]
  · have he1 : e.1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have he2 : e.2 ∈ (Finset.univ.erase e.1) := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ he1, ← Finset.mul_prod_erase _ _ he2]
    symm
    rw [← Finset.mul_prod_erase _ _ he1, ← Finset.mul_prod_erase _ _ he2]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    · have h1 : edgeStep e s e.1 = s e.2 ◃ s e.1 := by unfold edgeStep; simp [h12]
      have h2 : edgeStep e s e.2 = s e.1 ◃ s e.2 := by unfold edgeStep; simp [h12, Ne.symm h12]
      rw [h1, h2, abel_exp3_pair_conserved hA3 φ]
    · apply Finset.prod_congr rfl; intro w hw
      have hw2 : w ≠ e.2 := (Finset.mem_erase.mp hw).1
      have hw1 : w ≠ e.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      unfold edgeStep; simp [h12, hw1, hw2]

lemma abel_exp3_reachable_conserved {G A : Type*} [Group G] [CommGroup A]
    (hA3 : IsExp3 A) (φ : G →* A) {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s t : Fin n → Core G} (hr : Reachable Γ s t) :
    (∏ w : Fin n, φ (t w).val) = ∏ w : Fin n, φ (s w).val := by
  induction hr with
  | refl _ => rfl
  | step _ _ ih => rw [ih, abel_exp3_edgeStep_conserved hA3 φ]

open Classical in
/-- **Main Theorem M5 (`abelianization_mod3_sum_conservation`)**:
For any Mathlib `[Group G]`, abelian exponent-3 `[CommGroup A]`, `MonoidHom` `φ : G →* A`,
and `SimpleGraph (Fin n)` `Γ`:
1. The global product `∏ w, φ (s w).val` is strictly invariant along every `Reachable` path;
2. Whenever `3 ∣ n` and `∏ w, φ (s w).val ≠ 1`, `s` can NEVER reach consensus on ANY graph `Γ`;
3. When `G, A` are finite, `1 ≤ n`, `3 ∣ n`, and `φ` is surjective, the exact fiber bound holds:
   `Fintype.card A * Fintype.card { s : Fin n → Core G // ReachesConsensus Γ s } ≤ (Fintype.card G) ^ n`. -/
theorem abelianization_mod3_sum_conservation :
    (∀ {G A : Type*} [Group G] [CommGroup A], IsExp3 A → ∀ (φ : G →* A) {n : ℕ}
      {Γ : SimpleGraph (Fin n)} {s t : Fin n → Core G},
      Reachable Γ s t → (∏ w : Fin n, φ (t w).val) = ∏ w : Fin n, φ (s w).val) ∧
    (∀ {G A : Type*} [Group G] [CommGroup A], IsExp3 A → ∀ (φ : G →* A) {n : ℕ},
      3 ∣ n → ∀ (Γ : SimpleGraph (Fin n)) (s : Fin n → Core G),
      (∏ w : Fin n, φ (s w).val) ≠ 1 → ¬ ReachesConsensus Γ s) ∧
    (∀ {G A : Type*} [Group G] [CommGroup A] [Fintype G] [Fintype A] [DecidableEq G] [DecidableEq A],
      IsExp3 A → ∀ (φ : G →* A), Function.Surjective φ →
      ∀ {n : ℕ}, 1 ≤ n → 3 ∣ n → ∀ (Γ : SimpleGraph (Fin n)),
      Fintype.card A * Fintype.card { s : Fin n → Core G // ReachesConsensus Γ s } ≤
        (Fintype.card G) ^ n) := by
  classical
  refine ⟨fun hA3 φ _ _ _ _ hr => abel_exp3_reachable_conserved hA3 φ hr, ?_, ?_⟩
  · intro G A _ _ hA3 φ n hdvd Γ s hne ⟨t, hr, hcons⟩
    apply hne
    rw [← abel_exp3_reachable_conserved hA3 φ hr]
    rcases hdvd with ⟨q, rfl⟩
    by_cases hq : q = 0
    · subst hq; simp
    · have hpos : 0 < 3 * q := by omega
      let c := t ⟨0, hpos⟩
      have hall : ∀ w : Fin (3 * q), φ (t w).val = φ c.val := fun w => congrArg (fun z : Core G => φ z.val) (hcons w ⟨0, hpos⟩)
      simp only [hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, hA3 (φ c.val), one_pow]
  · intro G A _ _ _ _ _ _ hA3 φ hsurj n hn hdvd Γ
    let P : (Fin n → Core G) → A := fun s => ∏ w : Fin n, φ (s w).val
    let Fiber (a : A) := { s : Fin n → Core G // P s = a }
    have hbasin_le : Fintype.card { s : Fin n → Core G // ReachesConsensus Γ s } ≤ Fintype.card (Fiber 1) := by
      have hincl : ∀ s : Fin n → Core G, ReachesConsensus Γ s → P s = 1 := by
        intro s hrc; by_contra hne
        rcases hrc with ⟨t, hr, hcons⟩
        apply hne; dsimp only [P]
        rw [← abel_exp3_reachable_conserved hA3 φ hr]
        rcases hdvd with ⟨q, hq⟩
        have hall : ∀ w : Fin n, φ (t w).val = φ (t ⟨0, hn⟩).val := fun w =>
          congrArg (fun z : Core G => φ z.val) (hcons w ⟨0, hn⟩)
        let c : A := φ (t ⟨0, hn⟩).val
        have hall' : ∀ w : Fin n, φ (t w).val = c := hall
        simp only [hall', Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hq, pow_mul, hA3 c, one_pow]
      exact Fintype.card_le_of_injective
        (fun x : { s : Fin n → Core G // ReachesConsensus Γ s } => (⟨x.1, hincl x.1 x.2⟩ : Fiber 1))
        (fun x y h => Subtype.ext (congrArg (Subtype.val : Fiber 1 → _) h))
    have hfiber_eq : ∀ a : A, Fintype.card (Fiber a) = Fintype.card (Fiber 1) := by
      intro a
      obtain ⟨g, hg⟩ := hsurj a
      let shift (u : G) (s : Fin n → Core G) : Fin n → Core G := fun w =>
        if w = ⟨0, hn⟩ then ⟨u * (s w).val⟩ else s w
      have hP_shift : ∀ (u : G) (s : Fin n → Core G), P (shift u s) = φ u * P s := by
        intro u s; dsimp only [P]
        have h0 : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0]
        symm
        rw [← Finset.mul_prod_erase _ _ h0, ← mul_assoc]
        congr 1
        · dsimp only [shift]; simp [map_mul]
        · apply Finset.prod_congr rfl; intro w hw
          have hw0 : w ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hw).1
          dsimp only [shift]; simp [hw0]
      let e : Fiber 1 ≃ Fiber a :=
        { toFun := fun ⟨s, hs⟩ => ⟨shift g s, by rw [hP_shift, hg, hs, mul_one]⟩
          invFun := fun ⟨s, hs⟩ => ⟨shift g⁻¹ s, by rw [hP_shift, map_inv, hg, hs, inv_mul_cancel]⟩
          left_inv := fun ⟨s, _⟩ => by
            apply Subtype.ext; funext w; dsimp only [shift]
            split_ifs; exact Core.ext (inv_mul_cancel_left g _); rfl
          right_inv := fun ⟨s, _⟩ => by
            apply Subtype.ext; funext w; dsimp only [shift]
            split_ifs; exact Core.ext (mul_inv_cancel_left g _); rfl }
      exact (Fintype.card_congr e).symm
    have htotal : Fintype.card (Σ a : A, Fiber a) = (Fintype.card G) ^ n := by
      let eTot : (Σ a : A, Fiber a) ≃ (Fin n → Core G) :=
        { toFun := fun x => x.2.1
          invFun := fun s => ⟨P s, ⟨s, rfl⟩⟩
          left_inv := fun ⟨a, ⟨s, hs⟩⟩ => by subst hs; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eTot, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hcardC : Fintype.card (Core G) = Fintype.card G :=
        Fintype.card_congr ⟨Core.val, Core.mk, fun _ => rfl, fun _ => rfl⟩
      rw [hcardC]
    have hsum : Fintype.card A * Fintype.card (Fiber 1) = (Fintype.card G) ^ n := by
      rw [← htotal, Fintype.card_sigma]
      simp [hfiber_eq]
    calc Fintype.card A * Fintype.card { s : Fin n → Core G // ReachesConsensus Γ s }
        ≤ Fintype.card A * Fintype.card (Fiber 1) := Nat.mul_le_mul_left _ hbasin_le
      _ = (Fintype.card G) ^ n := hsum

/-! ## Section 6 (M6): Universal `R_3` Matching-Number `ν(Γ) ≥ 2` Global Consensus Phase Transition -/

/-- `Fintype` instance on `Multiplicative α` lifted from `Fintype α`. -/
instance {α : Type u} [Fintype α] : Fintype (Multiplicative α) :=
  Fintype.ofEquiv α Multiplicative.ofAdd

/-- Dihedral kei `R_3 = Core (Multiplicative (ZMod 3))`. -/
abbrev R3 := Core (Multiplicative (ZMod 3))

lemma zmod3_isExp3 : IsExp3 (Multiplicative (ZMod 3)) := by
  intro g; revert g; decide

/-- Canonical bijection `R3 → Fin 3` (definitional via `ZMod 3 = Fin 3`). -/
def r3ToFin3 (x : R3) : Fin 3 := Multiplicative.toAdd x.val

/-- Inverse bijection `Fin 3 → R3`. -/
def fin3ToR3 (a : Fin 3) : R3 := Core.mk (Multiplicative.ofAdd a)

lemma r3ToFin3_fin3ToR3 (a : Fin 3) : r3ToFin3 (fin3ToR3 a) = a := rfl
lemma fin3ToR3_r3ToFin3 (x : R3) : fin3ToR3 (r3ToFin3 x) = x := rfl

/-- Directed walk inside a `SimpleGraph (Fin n)`. -/
def IsWalkFrom {n : ℕ} (Γ : SimpleGraph (Fin n)) : Fin n → List (Fin n) → Fin n → Prop
  | u, [], v => u = v
  | u, w :: ws, v => Γ.Adj u w ∧ IsWalkFrom Γ w ws v

/-- Walk restricted to vertices marked `active = true`. -/
def IsActiveWalk {n : ℕ} (active : Fin n → Bool) (Γ : SimpleGraph (Fin n)) :
    Fin n → List (Fin n) → Fin n → Prop
  | u, [], v => active u = true ∧ u = v
  | u, w :: ws, v => active u = true ∧ Γ.Adj u w ∧ IsActiveWalk active Γ w ws v

/-- Graph connectedness via finite walks. -/
def IsConnected {n : ℕ} (Γ : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ ws : List (Fin n), IsWalkFrom Γ u ws v

/-- Matching number `ν(Γ) ≥ 2`: two vertex-disjoint edges in `Γ`. -/
def HasMatchingTwo {n : ℕ} (Γ : SimpleGraph (Fin n)) : Prop :=
  ∃ a b c d : Fin n, Γ.Adj a b ∧ Γ.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

lemma exists_min_nat (P : ℕ → Prop) (h : ∃ k, P k) :
    ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
  have haux : ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ k, P k ∧ ∀ m, m < k → ¬ P m := by
    intro n; induction n with
    | zero =>
      rintro ⟨k, hk, hPk⟩
      have hk0 : k = 0 := by omega
      subst hk0; exact ⟨0, hPk, fun m hm => by omega⟩
    | succ r ih =>
      intro hex
      by_cases hle : ∃ k, k ≤ r ∧ P k
      · exact ih hle
      · rcases hex with ⟨k, hkr, hPk⟩
        have hkeq : k = r + 1 := by
          by_contra hne; exact hle ⟨k, by omega, hPk⟩
        subst hkeq
        exact ⟨r + 1, hPk, fun m hm hPm => hle ⟨m, by omega, hPm⟩⟩
  rcases h with ⟨k, hPk⟩
  exact haux k ⟨k, le_refl k, hPk⟩

/-- Shortest-walk `P_4` extraction: every connected `SimpleGraph (Fin n)` with `ν(Γ) ≥ 2`
contains an injective 4-vertex path `p : Fin 4 → Fin n`. -/
lemma connected_matching_two_has_P4 {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : IsConnected Γ) (hm2 : HasMatchingTwo Γ) :
    ∃ p : Fin 4 → Fin n,
      (∀ i j : Fin 4, p i = p j → i = j) ∧
      Γ.Adj (p 0) (p 1) ∧ Γ.Adj (p 1) (p 2) ∧ Γ.Adj (p 2) (p 3) := by
  rcases hm2 with ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
  have hab_ne : a ≠ b := Γ.ne_of_adj hab
  have hcd_ne : c ≠ d := Γ.ne_of_adj hcd
  let P (L : ℕ) : Prop :=
    ∃ (u v : Fin n) (ws : List (Fin n)),
      (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧ ws.length = L ∧ IsWalkFrom Γ u ws v
  have hex : ∃ L, P L := by
    rcases hconn a c with ⟨ws, hws⟩
    exact ⟨ws.length, a, c, ws, Or.inl rfl, Or.inl rfl, rfl, hws⟩
  rcases exists_min_nat P hex with ⟨L, ⟨u, v, ws, hu, hv, hlen, hwalk⟩, hmin⟩
  have hba : Γ.Adj b a := (Γ.adj_comm a b).mp hab
  have hdc : Γ.Adj d c := (Γ.adj_comm c d).mp hcd
  have hother_ab : ∃ a' : Fin n, (a' = a ∨ a' = b) ∧ a' ≠ u ∧ Γ.Adj a' u := by
    rcases hu with rfl | rfl
    · exact ⟨b, Or.inr rfl, hab_ne.symm, hba⟩
    · exact ⟨a, Or.inl rfl, hab_ne, hab⟩
  have hother_cd : ∃ c' : Fin n, (c' = c ∨ c' = d) ∧ c' ≠ v ∧ Γ.Adj v c' := by
    rcases hv with rfl | rfl
    · exact ⟨d, Or.inr rfl, hcd_ne.symm, hcd⟩
    · exact ⟨c, Or.inl rfl, hcd_ne, hdc⟩
  rcases hother_ab with ⟨a', ha'ab, ha'u, ha'u_adj⟩
  rcases hother_cd with ⟨c', hc'cd, hc'v, hvc'_adj⟩
  have hab_disj_cd : ∀ x y : Fin n, (x = a ∨ x = b) → (y = c ∨ y = d) → x ≠ y := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> assumption
  cases ws with
  | nil =>
    exact False.elim (hab_disj_cd u v hu hv hwalk)
  | cons w₁ rest =>
    rcases hwalk with ⟨huw₁, hrest⟩
    cases rest with
    | nil =>
      have hw₁v : w₁ = v := hrest
      subst hw₁v
      let p : Fin 4 → Fin n := ![a', u, w₁, c']
      have hp_inj : ∀ i j : Fin 4, p i = p j → i = j := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
        · exact absurd hij ha'u
        · exact absurd hij (hab_disj_cd a' w₁ ha'ab hv)
        · exact absurd hij (hab_disj_cd a' c' ha'ab hc'cd)
        · exact absurd hij.symm ha'u
        · exact absurd hij (hab_disj_cd u w₁ hu hv)
        · exact absurd hij (hab_disj_cd u c' hu hc'cd)
        · exact absurd hij.symm (hab_disj_cd a' w₁ ha'ab hv)
        · exact absurd hij.symm (hab_disj_cd u w₁ hu hv)
        · exact absurd hij hc'v.symm
        · exact absurd hij.symm (hab_disj_cd a' c' ha'ab hc'cd)
        · exact absurd hij.symm (hab_disj_cd u c' hu hc'cd)
        · exact absurd hij.symm hc'v.symm
      exact ⟨p, hp_inj, ha'u_adj, huw₁, hvc'_adj⟩
    | cons w₂ rest₂ =>
      rcases hrest with ⟨hw₁w₂, hrest₂⟩
      have hw₁_not_ab : w₁ ≠ a ∧ w₁ ≠ b := by
        constructor <;> intro heq <;> subst heq <;>
        exact hmin (w₂ :: rest₂).length (by simp at hlen ⊢; omega)
          ⟨w₁, v, w₂ :: rest₂, by first | exact Or.inl rfl | exact Or.inr rfl, hv, rfl, hw₁w₂, hrest₂⟩
      have hw₂_not_ab : w₂ ≠ a ∧ w₂ ≠ b := by
        constructor <;> intro heq <;> subst heq <;>
        exact hmin rest₂.length (by simp at hlen ⊢; omega)
          ⟨w₂, v, rest₂, by first | exact Or.inl rfl | exact Or.inr rfl, hv, rfl, hrest₂⟩
      have hw₁_ne_a' : w₁ ≠ a' := by rcases ha'ab with rfl | rfl; exact hw₁_not_ab.1; exact hw₁_not_ab.2
      have hw₁_ne_u : w₁ ≠ u := by rcases hu with rfl | rfl; exact hw₁_not_ab.1; exact hw₁_not_ab.2
      have hw₂_ne_a' : w₂ ≠ a' := by rcases ha'ab with rfl | rfl; exact hw₂_not_ab.1; exact hw₂_not_ab.2
      have hw₂_ne_u : w₂ ≠ u := by rcases hu with rfl | rfl; exact hw₂_not_ab.1; exact hw₂_not_ab.2
      have hw₁_ne_w₂ : w₁ ≠ w₂ := Γ.ne_of_adj hw₁w₂
      let p : Fin 4 → Fin n := ![a', u, w₁, w₂]
      have hp_inj : ∀ i j : Fin 4, p i = p j → i = j := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
        · exact absurd hij ha'u
        · exact absurd hij hw₁_ne_a'.symm
        · exact absurd hij hw₂_ne_a'.symm
        · exact absurd hij.symm ha'u
        · exact absurd hij hw₁_ne_u.symm
        · exact absurd hij hw₂_ne_u.symm
        · exact absurd hij hw₁_ne_a'
        · exact absurd hij hw₁_ne_u
        · exact absurd hij hw₁_ne_w₂
        · exact absurd hij hw₂_ne_a'
        · exact absurd hij hw₂_ne_u
        · exact absurd hij hw₁_ne_w₂.symm
      exact ⟨p, hp_inj, ha'u_adj, huw₁, hw₁w₂⟩

/-! ### 6.2 Kernel-Verified `P_4` Consensus & Non-Monochromatic Steering Tables on `R_3` -/

abbrev State4 := Fin 3 × Fin 3 × Fin 3 × Fin 3

def r3Op (x y : Fin 3) : Fin 3 :=
  ⟨(2 * y.val + (3 - x.val)) % 3, Nat.mod_lt _ (by omega)⟩

lemma r3_act_eq (x y : R3) : y ◃ x = fin3ToR3 (r3Op (r3ToFin3 x) (r3ToFin3 y)) := by
  revert x y; decide

lemma r3Op_comm (a b : Fin 3) : r3Op a b = r3Op b a := by
  revert a b; decide

def p4Step (e : Fin 3) (st : State4) : State4 :=
  let (a, b, c, d) := st
  match e with
  | ⟨0, _⟩ => let z := r3Op a b; (z, z, c, d)
  | ⟨1, _⟩ => let z := r3Op b c; (a, z, z, d)
  | ⟨2, _⟩ => let z := r3Op c d; (a, b, z, z)

def p4Apply : List (Fin 3) → State4 → State4
  | [], st => st
  | e :: es, st => p4Apply es (p4Step e st)

def get4 (st : State4) (v : Fin 4) : Fin 3 :=
  match v with
  | ⟨0, _⟩ => st.1
  | ⟨1, _⟩ => st.2.1
  | ⟨2, _⟩ => st.2.2.1
  | ⟨3, _⟩ => st.2.2.2

def isMono4 (st : State4) : Bool :=
  decide (st.1 = st.2.1 ∧ st.2.1 = st.2.2.1 ∧ st.2.2.1 = st.2.2.2)

def othersDisagree4 (st : State4) (v : Fin 4) : Bool :=
  match v with
  | ⟨0, _⟩ => decide (st.2.1 ≠ st.2.2.1 ∨ st.2.2.1 ≠ st.2.2.2)
  | ⟨1, _⟩ => decide (st.1 ≠ st.2.2.1 ∨ st.2.2.1 ≠ st.2.2.2)
  | ⟨2, _⟩ => decide (st.1 ≠ st.2.1 ∨ st.2.1 ≠ st.2.2.2)
  | ⟨3, _⟩ => decide (st.1 ≠ st.2.1 ∨ st.2.1 ≠ st.2.2.1)

def p4SolveNorm (b c d : ℕ) : List (Fin 3) :=
  match b, c, d with
  | 0, 0, 1 => [2, 1, 0, 1, 0, 2]
  | 0, 1, 0 => [1, 0, 2]
  | 0, 1, 1 => [1, 0, 1, 0, 2]
  | 0, 1, 2 => [2]
  | 1, 0, 0 => [1, 0, 2]
  | 1, 0, 1 => [0, 2]
  | 1, 0, 2 => [0, 1, 0, 2]
  | 1, 1, 0 => [0, 2]
  | 1, 1, 1 => [0, 1, 0, 1, 0, 2]
  | 1, 1, 2 => [0, 1, 0, 2]
  | 1, 2, 0 => [1]
  | 1, 2, 1 => [2, 1, 0, 2]
  | 1, 2, 2 => [0]
  | _, _, _ => []

def p4Solve (st : State4) : List (Fin 3) :=
  let a := st.1.val
  let b := (st.2.1.val + 3 - a) % 3
  let c := (st.2.2.1.val + 3 - a) % 3
  let d := (st.2.2.2.val + 3 - a) % 3
  let first := if b != 0 then b else if c != 0 then c else d
  if first == 2 then p4SolveNorm ((2 * b) % 3) ((2 * c) % 3) ((2 * d) % 3)
  else p4SolveNorm b c d

def p4DriveNorm (b c d v t : ℕ) : List (Fin 3) :=
  match b, c, d, v, t with
  | 0, 0, 1, 0, 0 => [] | 0, 0, 1, 0, 1 => [2, 1, 0, 1, 0] | 0, 0, 1, 0, 2 => [2, 1, 0]
  | 0, 0, 1, 1, 0 => [] | 0, 0, 1, 1, 1 => [2, 1] | 0, 0, 1, 1, 2 => [2, 1, 0]
  | 0, 1, 0, 0, 0 => [] | 0, 1, 0, 0, 1 => [1, 0] | 0, 1, 0, 0, 2 => [2, 1, 0]
  | 0, 1, 0, 1, 0 => [] | 0, 1, 0, 1, 1 => [1, 0] | 0, 1, 0, 1, 2 => [1]
  | 0, 1, 1, 0, 0 => [] | 0, 1, 1, 0, 1 => [1, 0] | 0, 1, 1, 0, 2 => [1, 0, 1, 0]
  | 0, 1, 1, 1, 0 => [] | 0, 1, 1, 1, 1 => [1, 0] | 0, 1, 1, 1, 2 => [1]
  | 0, 1, 2, 0, 0 => [] | 0, 1, 2, 0, 1 => [1, 0] | 0, 1, 2, 0, 2 => [1, 0, 1, 0]
  | 0, 1, 2, 1, 0 => [] | 0, 1, 2, 1, 1 => [1, 0] | 0, 1, 2, 1, 2 => [1]
  | 1, 0, 0, 0, 0 => [] | 1, 0, 0, 0, 1 => [1, 0] | 1, 0, 0, 0, 2 => [0]
  | 1, 0, 0, 1, 0 => [0, 1, 0] | 1, 0, 0, 1, 1 => [0, 1] | 1, 0, 0, 1, 2 => [0]
  | 1, 0, 1, 0, 0 => [] | 1, 0, 1, 0, 1 => [1, 0] | 1, 0, 1, 0, 2 => [0]
  | 1, 0, 1, 1, 0 => [2, 1] | 1, 0, 1, 1, 1 => [] | 1, 0, 1, 1, 2 => [0]
  | 1, 0, 2, 0, 0 => [] | 1, 0, 2, 0, 1 => [1, 0] | 1, 0, 2, 0, 2 => [0]
  | 1, 0, 2, 1, 0 => [0, 1, 0] | 1, 0, 2, 1, 1 => [] | 1, 0, 2, 1, 2 => [0]
  | 1, 1, 0, 0, 0 => [] | 1, 1, 0, 0, 1 => [0, 1, 0] | 1, 1, 0, 0, 2 => [0]
  | 1, 1, 0, 1, 0 => [0, 1] | 1, 1, 0, 1, 1 => [] | 1, 1, 0, 1, 2 => [0]
  | 1, 1, 1, 0, 0 => [0, 1, 0, 1, 0] | 1, 1, 1, 0, 1 => [0, 1, 0] | 1, 1, 1, 0, 2 => [0]
  | 1, 1, 1, 1, 0 => [0, 1] | 1, 1, 1, 1, 1 => [] | 1, 1, 1, 1, 2 => [0]
  | 1, 1, 2, 0, 0 => [] | 1, 1, 2, 0, 1 => [0, 1, 0] | 1, 1, 2, 0, 2 => [0]
  | 1, 1, 2, 1, 0 => [0, 1] | 1, 1, 2, 1, 1 => [] | 1, 1, 2, 1, 2 => [0]
  | 1, 2, 0, 0, 0 => [] | 1, 2, 0, 0, 1 => [0, 2, 1, 0] | 1, 2, 0, 0, 2 => [0]
  | 1, 2, 0, 1, 0 => [0, 2, 1] | 1, 2, 0, 1, 1 => [] | 1, 2, 0, 1, 2 => [0]
  | 1, 2, 1, 0, 0 => [] | 1, 2, 1, 0, 1 => [2, 1, 0] | 1, 2, 1, 0, 2 => [0]
  | 1, 2, 1, 1, 0 => [1] | 1, 2, 1, 1, 1 => [] | 1, 2, 1, 1, 2 => [0]
  | 1, 2, 2, 0, 0 => [] | 1, 2, 2, 0, 1 => [1, 2, 1, 0] | 1, 2, 2, 0, 2 => [1, 2, 1, 0, 1, 0]
  | 1, 2, 2, 1, 0 => [1] | 1, 2, 2, 1, 1 => [] | 1, 2, 2, 1, 2 => [1, 2, 1]
  | _, _, _, _, _ => []

def revEdge3 (e : Fin 3) : Fin 3 :=
  ⟨2 - e.val, by omega⟩

def p4DriveHalf (st : State4) (v : ℕ) (t : Fin 3) : List (Fin 3) :=
  let a := st.1.val
  let b := (st.2.1.val + 3 - a) % 3
  let c := (st.2.2.1.val + 3 - a) % 3
  let d := (st.2.2.2.val + 3 - a) % 3
  let td := (t.val + 3 - a) % 3
  let first := if b != 0 then b else if c != 0 then c else d
  if first == 2 then p4DriveNorm ((2 * b) % 3) ((2 * c) % 3) ((2 * d) % 3) v ((2 * td) % 3)
  else p4DriveNorm b c d v td

def p4Drive (st : State4) (v : Fin 4) (t : Fin 3) : List (Fin 3) :=
  if v.val < 2 then p4DriveHalf st v.val t
  else (p4DriveHalf (st.2.2.2, st.2.2.1, st.2.1, st.1) (3 - v.val) t).map revEdge3

lemma p4Solve_sound :
    ∀ (a b c d : Fin 3), isMono4 (p4Apply (p4Solve (a, b, c, d)) (a, b, c, d)) = true := by
  decide

lemma p4Drive_sound :
    ∀ (a b c d : Fin 3) (v : Fin 4) (t : Fin 3),
      isMono4 (a, b, c, d) = false →
      get4 (p4Apply (p4Drive (a, b, c, d) v t) (a, b, c, d)) v = t ∧
      othersDisagree4 (p4Apply (p4Drive (a, b, c, d) v t) (a, b, c, d)) v = true := by
  decide

def readP4 {n : ℕ} (p : Fin 4 → Fin n) (s : Fin n → R3) : State4 :=
  (r3ToFin3 (s (p 0)), r3ToFin3 (s (p 1)), r3ToFin3 (s (p 2)), r3ToFin3 (s (p 3)))

def embedP4Edge {n : ℕ} (p : Fin 4 → Fin n) (e : Fin 3) : Fin n × Fin n :=
  match e with
  | ⟨0, _⟩ => (p 0, p 1)
  | ⟨1, _⟩ => (p 1, p 2)
  | ⟨2, _⟩ => (p 2, p 3)

lemma embedP4_apply {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (p : Fin 4 → Fin n) (hinj : ∀ i j : Fin 4, p i = p j → i = j)
    (he0 : Γ.Adj (p 0) (p 1)) (he1 : Γ.Adj (p 1) (p 2)) (he2 : Γ.Adj (p 2) (p 3))
    (es : List (Fin 3)) (s : Fin n → R3) :
    Reachable Γ s (applyEdges (es.map (embedP4Edge p)) s) ∧
    readP4 p (applyEdges (es.map (embedP4Edge p)) s) = p4Apply es (readP4 p s) ∧
    (∀ w : Fin n, (∀ i : Fin 4, w ≠ p i) → applyEdges (es.map (embedP4Edge p)) s w = s w) := by
  have hpne : ∀ i j : Fin 4, i ≠ j → p i ≠ p j := fun i j h heq => h (hinj i j heq)
  induction es generalizing s with
  | nil => exact ⟨Reachable.refl s, rfl, fun _ _ => rfl⟩
  | cons e rest ih =>
    have hadj : Γ.Adj (embedP4Edge p e).1 (embedP4Edge p e).2 := by
      fin_cases e; exact he0; exact he1; exact he2
    have hstep_read : readP4 p (edgeStep (embedP4Edge p e) s) = p4Step e (readP4 p s) := by
      fin_cases e
      · simp only [embedP4Edge, readP4, p4Step, edgeStep, hpne 0 1 (by decide),
          hpne 1 0 (by decide), hpne 2 0 (by decide), hpne 2 1 (by decide),
          hpne 3 0 (by decide), hpne 3 1 (by decide), ↓reduceIte,
          r3_act_eq, r3ToFin3_fin3ToR3, exp3_core_symm zmod3_isExp3]
        rw [r3Op_comm (r3ToFin3 (s (p 1)))]
      · simp only [embedP4Edge, readP4, p4Step, edgeStep, hpne 1 2 (by decide),
          hpne 0 1 (by decide), hpne 0 2 (by decide), hpne 2 1 (by decide),
          hpne 3 1 (by decide), hpne 3 2 (by decide), ↓reduceIte,
          r3_act_eq, r3ToFin3_fin3ToR3, exp3_core_symm zmod3_isExp3]
        rw [r3Op_comm (r3ToFin3 (s (p 2)))]
      · simp only [embedP4Edge, readP4, p4Step, edgeStep, hpne 2 3 (by decide),
          hpne 0 2 (by decide), hpne 0 3 (by decide), hpne 1 2 (by decide),
          hpne 1 3 (by decide), hpne 3 2 (by decide), ↓reduceIte,
          r3_act_eq, r3ToFin3_fin3ToR3, exp3_core_symm zmod3_isExp3]
        rw [r3Op_comm (r3ToFin3 (s (p 3)))]
    have hstep_out : ∀ w : Fin n, (∀ i : Fin 4, w ≠ p i) → edgeStep (embedP4Edge p e) s w = s w := by
      intro w hw
      fin_cases e
      · simp [embedP4Edge, edgeStep, hpne 0 1 (by decide), hw 0, hw 1]
      · simp [embedP4Edge, edgeStep, hpne 1 2 (by decide), hw 1, hw 2]
      · simp [embedP4Edge, edgeStep, hpne 2 3 (by decide), hw 2, hw 3]
    rcases ih (edgeStep (embedP4Edge p e) s) with ⟨hreach, hread, hout⟩
    refine ⟨Reachable.step hadj hreach, ?_, fun w hw => ?_⟩
    · simp only [List.map_cons, applyEdges, p4Apply]; rw [hread, hstep_read]
    · simp only [List.map_cons, applyEdges]; rw [hout w hw, hstep_out w hw]

/-! ### 6.3 Disagreement Pulling, Maximum-Distance Inductive Freezing & Global Consensus -/

def pullEdges {n : ℕ} : Fin n → List (Fin n) → List (Fin n × Fin n)
  | _, [] => []
  | u, v :: vs => pullEdges v vs ++ [(u, v)]

lemma applyEdges_outside {Q : Type u} [Quandle Q] {n : ℕ}
    (es : List (Fin n × Fin n)) (s : Fin n → Q) (w : Fin n)
    (hout : ∀ e ∈ es, w ≠ e.1 ∧ w ≠ e.2) :
    applyEdges es s w = s w := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have hw : w ≠ e.1 ∧ w ≠ e.2 := hout e (List.Mem.head _)
    have h1 : edgeStep e s w = s w := by
      unfold edgeStep; split_ifs <;> simp [hw.1, hw.2]
    rw [applyEdges, ih (edgeStep e s) fun e' hm => hout e' (List.Mem.tail _ hm), h1]

lemma pullEdges_valid {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {u endv : Fin n} {ws : List (Fin n)} (hw : IsWalkFrom Γ u ws endv) :
    ∀ e ∈ pullEdges u ws, Γ.Adj e.1 e.2 := by
  induction ws generalizing u with
  | nil => intro e hm; cases hm
  | cons v vs ih =>
    rcases hw with ⟨huv, hrest⟩
    intro e hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact ih hrest e hm1
    · have : e = (u, v) := by simpa using hm2
      rw [this]; exact huv

lemma pullEdges_verts {n : ℕ} (u : Fin n) (ws : List (Fin n)) (e : Fin n × Fin n)
    (hm : e ∈ pullEdges u ws) :
    (e.1 = u ∨ e.1 ∈ ws) ∧ (e.2 = u ∨ e.2 ∈ ws) := by
  induction ws generalizing u with
  | nil => cases hm
  | cons v vs ih =>
    rcases List.mem_append.mp hm with hm1 | hm2
    · rcases ih v hm1 with ⟨h1, h2⟩
      exact ⟨Or.inr (by rcases h1 with rfl | h1'; exact List.Mem.head _; exact List.Mem.tail _ h1'),
             Or.inr (by rcases h2 with rfl | h2'; exact List.Mem.head _; exact List.Mem.tail _ h2')⟩
    · have : e = (u, v) := by simpa using hm2
      rw [this]; exact ⟨Or.inl rfl, Or.inr (List.Mem.head _)⟩

lemma pullEdges_ne_color {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (c : R3) (s : Fin n → R3) {u endv : Fin n} {ws : List (Fin n)}
    (hwalk : IsWalkFrom Γ u ws endv) (hnodup : (u :: ws).Nodup)
    (hpre : ∀ x, (x = u ∨ x ∈ ws) → x ≠ endv → s x = c) (hend : s endv ≠ c) :
    applyEdges (pullEdges u ws) s u ≠ c := by
  induction ws generalizing u with
  | nil =>
    have huv : u = endv := hwalk; subst huv; exact hend
  | cons v vs ih =>
    rcases hwalk with ⟨huv_adj, hrest⟩
    obtain ⟨hu_not_in, hnodup_v⟩ := List.nodup_cons.mp hnodup
    have hpre_v : ∀ x, (x = v ∨ x ∈ vs) → x ≠ endv → s x = c := by
      intro x hx hxne; apply hpre x _ hxne
      rcases hx with rfl | hxv; exact Or.inr (List.Mem.head _); exact Or.inr (List.Mem.tail _ hxv)
    have hne_v := ih hrest hnodup_v hpre_v
    have hu_not_end : u ≠ endv := by
      have hend_in : ∀ (a : Fin n) (xs : List (Fin n)), IsWalkFrom Γ a xs endv → endv = a ∨ endv ∈ xs := by
        intro a xs; induction xs generalizing a with
        | nil => intro h; exact Or.inl h.symm
        | cons w ws' ih' =>
          rintro ⟨_, hrest'⟩
          rcases ih' w hrest' with rfl | hm; exact Or.inr (List.Mem.head _); exact Or.inr (List.Mem.tail _ hm)
      intro hu_eq; subst hu_eq
      rcases hend_in v vs hrest with rfl | hm
      · exact hu_not_in (List.Mem.head _)
      · exact hu_not_in (List.Mem.tail _ hm)
    have hu_unch : applyEdges (pullEdges v vs) s u = s u := by
      apply applyEdges_outside; intro e hm
      rcases pullEdges_verts v vs e hm with ⟨h1, h2⟩
      constructor
      · intro h; subst h; rcases h1 with rfl | hm1; exact hu_not_in (List.Mem.head _); exact hu_not_in (List.Mem.tail _ hm1)
      · intro h; subst h; rcases h2 with rfl | hm2; exact hu_not_in (List.Mem.head _); exact hu_not_in (List.Mem.tail _ hm2)
    have hsu : s u = c := hpre u (Or.inl rfl) hu_not_end
    have huv_ne : u ≠ v := Γ.ne_of_adj huv_adj
    simp only [pullEdges, applyEdges_append, applyEdges, edgeStep, huv_ne, ↓reduceIte]
    rw [hu_unch, hsu]
    exact exp3_core_ne_left zmod3_isExp3 (Ne.symm hne_v)

lemma activeWalk_split_at_mem {n : ℕ} {active : Fin n → Bool} {Γ : SimpleGraph (Fin n)}
    {u v x : Fin n} {ws : List (Fin n)} (hw : IsActiveWalk active Γ u ws v) (hx : x ∈ ws) :
    ∃ ws₁ ws₂ : List (Fin n), ws₁.length ≤ ws.length ∧ ws₂.length < ws.length ∧
      IsActiveWalk active Γ u ws₁ x ∧ IsActiveWalk active Γ x ws₂ v := by
  induction ws generalizing u with
  | nil => cases hx
  | cons w rest ih =>
    rcases hw with ⟨hau, huw, hrest⟩
    have haw : active w = true := by cases rest with | nil => exact hrest.1 | cons _ _ => exact hrest.1
    rcases List.mem_cons.mp hx with rfl | hxrest
    · exact ⟨[x], rest, by simp, by simp, ⟨hau, huw, haw, rfl⟩, hrest⟩
    · rcases ih hrest hxrest with ⟨ws₁, ws₂, h1, h2, hw₁, hw₂⟩
      exact ⟨w :: ws₁, ws₂, by simp; omega, by simp; omega, ⟨hau, huw, hw₁⟩, hw₂⟩

lemma activeWalk_split_strict {n : ℕ} {active : Fin n → Bool} {Γ : SimpleGraph (Fin n)}
    {u v x : Fin n} {ws : List (Fin n)} (hw : IsActiveWalk active Γ u ws v) (hx : x ∈ ws) (hxv : x ≠ v) :
    ∃ ws₁ : List (Fin n), ws₁.length < ws.length ∧ IsActiveWalk active Γ u ws₁ x := by
  induction ws generalizing u with
  | nil => cases hx
  | cons w rest ih =>
    rcases hw with ⟨hau, huw, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hxrest
    · cases rest with
      | nil => exact absurd hrest.2 hxv
      | cons _ _ => exact ⟨[x], by simp, ⟨hau, huw, hrest.1, rfl⟩⟩
    · rcases ih hrest hxrest with ⟨ws₁, h1, hw₁⟩
      exact ⟨w :: ws₁, by simp; omega, ⟨hau, huw, hw₁⟩⟩

lemma activeWalk_min_nodup {n : ℕ} {active : Fin n → Bool} {Γ : SimpleGraph (Fin n)}
    {S : Fin n → Prop} {u v : Fin n} {ws : List (Fin n)}
    (hSu : S u) (hw : IsActiveWalk active Γ u ws v)
    (hmin : ∀ u' ws', S u' → IsActiveWalk active Γ u' ws' v → ws.length ≤ ws'.length) :
    (u :: ws).Nodup := by
  have haux : ∀ (a : Fin n) (xs : List (Fin n)),
      IsActiveWalk active Γ a xs v →
      (∀ xs', IsActiveWalk active Γ a xs' v → xs.length ≤ xs'.length) →
      (a :: xs).Nodup := by
    intro a xs hwa hmina
    induction xs generalizing a with
    | nil => exact List.nodup_singleton a
    | cons b bs ih =>
      rcases hwa with ⟨haa, hab, hrest⟩
      have hminb : ∀ bs', IsActiveWalk active Γ b bs' v → bs.length ≤ bs'.length := by
        intro bs' hbs'; have hle := hmina (b :: bs') ⟨haa, hab, hbs'⟩; simp at hle; omega
      refine List.nodup_cons.mpr ⟨fun ha_in => ?_, ih b hrest hminb⟩
      have hwa' : IsActiveWalk active Γ a (b :: bs) v := ⟨haa, hab, hrest⟩
      rcases activeWalk_split_at_mem hwa' ha_in with ⟨_, ws₂, _, hlt, _, hw₂⟩
      have hle := hmina ws₂ hw₂; omega
  exact haux u ws hw fun xs' hxs' => hmin u xs' hSu hxs'

lemma activeWalk_all_active {n : ℕ} {active : Fin n → Bool} {Γ : SimpleGraph (Fin n)}
    {u v : Fin n} {ws : List (Fin n)} (hw : IsActiveWalk active Γ u ws v) :
    active u = true ∧ ∀ x ∈ ws, active x = true := by
  induction ws generalizing u with
  | nil => exact ⟨hw.1, fun _ hm => by cases hm⟩
  | cons w rest ih =>
    rcases hw with ⟨hau, _, hrest⟩
    rcases ih hrest with ⟨haw, hall⟩
    refine ⟨hau, fun x hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hmr; exact haw; exact hall x hmr

lemma activeWalk_to_walk {n : ℕ} {active : Fin n → Bool} {Γ : SimpleGraph (Fin n)}
    {u v : Fin n} {ws : List (Fin n)} (hw : IsActiveWalk active Γ u ws v) :
    IsWalkFrom Γ u ws v := by
  induction ws generalizing u with
  | nil => exact hw.2
  | cons _ _ ih => exact ⟨hw.2.1, ih hw.2.2⟩

lemma walk_to_activeWalk_true {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {u v : Fin n} {ws : List (Fin n)} (hw : IsWalkFrom Γ u ws v) :
    IsActiveWalk (fun _ => true) Γ u ws v := by
  induction ws generalizing u with
  | nil => exact ⟨rfl, hw⟩
  | cons _ _ ih => exact ⟨rfl, hw.1, ih hw.2⟩

lemma reach_p4_nonmono {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hconn : IsConnected Γ) (p : Fin 4 → Fin n) (hinj : ∀ i j : Fin 4, p i = p j → i = j)
    (s : Fin n → R3) (hnc : ¬ IsConsensus s) :
    ∃ s', Reachable Γ s s' ∧ ∃ i j : Fin 4, s' (p i) ≠ s' (p j) := by
  by_cases hnm : ∃ i j : Fin 4, s (p i) ≠ s (p j)
  · exact ⟨s, Reachable.refl s, hnm⟩
  · let c : R3 := s (p 0)
    have hp4_c : ∀ i : Fin 4, s (p i) = c := fun i =>
      Classical.byContradiction fun hne => hnm ⟨i, 0, hne⟩
    have hex_diff : ∃ w : Fin n, s w ≠ c := by
      by_contra hall; apply hnc; intro u v
      have hu : s u = c := by by_contra h; exact hall ⟨u, h⟩
      have hv : s v = c := by by_contra h; exact hall ⟨v, h⟩
      rw [hu, hv]
    let P (L : ℕ) : Prop :=
      ∃ (i : Fin 4) (endv : Fin n) (ws : List (Fin n)),
        ws.length = L ∧ s endv ≠ c ∧ IsWalkFrom Γ (p i) ws endv
    have hexL : ∃ L, P L := by
      rcases hex_diff with ⟨w, hw⟩; rcases hconn (p 0) w with ⟨ws, hws⟩
      exact ⟨ws.length, 0, w, ws, rfl, hw, hws⟩
    rcases exists_min_nat P hexL with ⟨L, ⟨i₀, endv, ws, hlen, hend, hwalk⟩, hmin⟩
    have hact := walk_to_activeWalk_true hwalk
    have hnodup : (p i₀ :: ws).Nodup := by
      apply activeWalk_min_nodup (S := fun x => ∃ i : Fin 4, x = p i) ⟨i₀, rfl⟩ hact
      intro u' ws' ⟨i', hi'⟩ hws'; subst hi'
      by_contra hlt; exact hmin ws'.length (by omega) ⟨i', endv, ws', rfl, hend, activeWalk_to_walk hws'⟩
    have hws_not_p4 : ∀ x ∈ ws, ∀ j : Fin 4, x ≠ p j := by
      intro x hxm j hxj; subst hxj
      rcases activeWalk_split_at_mem hact hxm with ⟨_, ws₂, _, hlt, _, hw₂⟩
      exact hmin ws₂.length (by omega) ⟨j, endv, ws₂, rfl, hend, activeWalk_to_walk hw₂⟩
    have hpre : ∀ x, (x = p i₀ ∨ x ∈ ws) → x ≠ endv → s x = c := by
      intro x hx hxne; rcases hx with rfl | hxm
      · exact hp4_c i₀
      · by_contra hsx
        rcases activeWalk_split_strict hact hxm hxne with ⟨ws₁, hlt, hw₁⟩
        exact hmin ws₁.length (by omega) ⟨i₀, x, ws₁, rfl, hsx, activeWalk_to_walk hw₁⟩
    let es := pullEdges (p i₀) ws
    let s' := applyEdges es s
    have hi0_ne : s' (p i₀) ≠ c := pullEdges_ne_color c s hwalk hnodup hpre hend
    let j₀ : Fin 4 := if i₀.val = 0 then 1 else 0
    have hj0_ne : j₀ ≠ i₀ := by
      dsimp only [j₀]; fin_cases i₀ <;> decide
    have hj0_unch : s' (p j₀) = c := by
      have h1 : applyEdges es s (p j₀) = s (p j₀) := by
        apply applyEdges_outside; intro e hm
        rcases pullEdges_verts (p i₀) ws e hm with ⟨h1, h2⟩
        constructor
        · intro heq; rcases h1 with heq1 | hm1
          · exact hj0_ne (hinj j₀ i₀ (heq.trans heq1))
          · exact hws_not_p4 e.1 hm1 j₀ heq.symm
        · intro heq; rcases h2 with heq2 | hm2
          · exact hj0_ne (hinj j₀ i₀ (heq.trans heq2))
          · exact hws_not_p4 e.2 hm2 j₀ heq.symm
      exact h1.trans (hp4_c j₀)
    exact ⟨s', reachable_of_applyEdges es s (pullEdges_valid hwalk), i₀, j₀, hj0_unch ▸ hi0_ne⟩

def sweepEdges {n : ℕ} : Fin n → List (Fin n) → List (Fin n × Fin n)
  | _, [] => []
  | u, v :: vs => (u, v) :: sweepEdges v vs

def needColor {n : ℕ} (s : Fin n → R3) (tgt : R3) : List (Fin n) → R3
  | [] => tgt
  | v :: vs => s v ◃ needColor s tgt vs

lemma sweepEdges_valid {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {u endv : Fin n} {ws : List (Fin n)} (hw : IsWalkFrom Γ u ws endv) :
    ∀ e ∈ sweepEdges u ws, Γ.Adj e.1 e.2 := by
  induction ws generalizing u with
  | nil => intro e hm; cases hm
  | cons v vs ih =>
    rcases hw with ⟨huv, hrest⟩
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact huv
    · exact ih hrest e hm'

lemma sweepEdges_verts {n : ℕ} (u : Fin n) (ws : List (Fin n)) (e : Fin n × Fin n)
    (hm : e ∈ sweepEdges u ws) :
    (e.1 = u ∨ e.1 ∈ ws) ∧ (e.2 = u ∨ e.2 ∈ ws) := by
  induction ws generalizing u with
  | nil => cases hm
  | cons v vs ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨Or.inl rfl, Or.inr (List.Mem.head _)⟩
    · rcases ih v hm' with ⟨h1, h2⟩
      exact ⟨Or.inr (by rcases h1 with rfl | h1'; exact List.Mem.head _; exact List.Mem.tail _ h1'),
             Or.inr (by rcases h2 with rfl | h2'; exact List.Mem.head _; exact List.Mem.tail _ h2')⟩

lemma needColor_congr {n : ℕ} {s₁ s₂ : Fin n → R3} (tgt : R3) (ws : List (Fin n))
    (h : ∀ x ∈ ws, s₁ x = s₂ x) : needColor s₁ tgt ws = needColor s₂ tgt ws := by
  induction ws with
  | nil => rfl
  | cons v vs ih => simp only [needColor]; rw [h v (List.Mem.head _), ih fun x hm => h x (List.Mem.tail _ hm)]

lemma sweepEdges_sets_end {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (s : Fin n → R3) (tgt : R3) {u endv : Fin n} {ws : List (Fin n)}
    (hwalk : IsWalkFrom Γ u ws endv) (hnodup : (u :: ws).Nodup)
    (hstart : s u = needColor s tgt ws) :
    applyEdges (sweepEdges u ws) s endv = tgt := by
  induction ws generalizing u s with
  | nil => have huv : u = endv := hwalk; subst huv; exact hstart
  | cons v vs ih =>
    rcases hwalk with ⟨huv_adj, hrest⟩
    obtain ⟨hu_not_in, hnodup_v⟩ := List.nodup_cons.mp hnodup
    have hv_not_in : v ∉ vs := (List.nodup_cons.mp hnodup_v).1
    have huv_ne : u ≠ v := Γ.ne_of_adj huv_adj
    let s₁ := edgeStep (u, v) s
    have hs1_v : s₁ v = needColor s₁ tgt vs := by
      have hv_val : s₁ v = s u ◃ s v := by unfold s₁ edgeStep; simp [huv_ne, huv_ne.symm]
      have hnc : needColor s₁ tgt vs = needColor s tgt vs := by
        apply needColor_congr; intro x hxm
        have hxu : x ≠ u := fun hc => hu_not_in (hc ▸ List.Mem.tail _ hxm)
        have hxv : x ≠ v := fun hc => hv_not_in (hc ▸ hxm)
        unfold s₁ edgeStep; simp [huv_ne, hxu, hxv]
      rw [hv_val, hstart, needColor, hnc, exp3_core_symm zmod3_isExp3 (s v), Kei.invol]
    exact ih s₁ hrest hnodup_v hs1_v

lemma freeze_outside_p4 {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (p : Fin 4 → Fin n) (hinj : ∀ i j : Fin 4, p i = p j → i = j)
    (he0 : Γ.Adj (p 0) (p 1)) (he1 : Γ.Adj (p 1) (p 2)) (he2 : Γ.Adj (p 2) (p 3))
    (cstar : R3) :
    ∀ (k : ℕ) (active : Fin n → Bool) (s : Fin n → R3),
      (Finset.univ.filter fun v : Fin n => active v = true).card ≤ k →
      (∀ i : Fin 4, active (p i) = true) →
      (∀ v : Fin n, active v = true → ∃ i : Fin 4, ∃ ws, IsActiveWalk active Γ (p i) ws v) →
      (∀ v : Fin n, active v = false → s v = cstar) →
      (∃ i j : Fin 4, s (p i) ≠ s (p j)) →
      ∃ s', Reachable Γ s s' ∧ (∀ v : Fin n, (∀ i : Fin 4, v ≠ p i) → s' v = cstar) := by
  classical
  intro k; induction k with
  | zero =>
    intro active _ hle hp4 _ _ _
    have hmem : p 0 ∈ Finset.univ.filter (fun v : Fin n => active v = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp4 0⟩
    have hpos := Finset.card_pos.mpr ⟨p 0, hmem⟩
    omega
  | succ k ih =>
    intro active s hle hp4 hconn_act hfrozen hnm
    by_cases hex_out : ∃ w : Fin n, active w = true ∧ ∀ i : Fin 4, w ≠ p i
    · have hdist_ex : ∀ v : Fin n, active v = true →
          ∃ d : ℕ, (∃ i : Fin 4, ∃ ws, ws.length = d ∧ IsActiveWalk active Γ (p i) ws v) ∧
            ∀ d', d' < d → ¬ (∃ i : Fin 4, ∃ ws, ws.length = d' ∧ IsActiveWalk active Γ (p i) ws v) := by
        intro v hv; apply exists_min_nat
        rcases hconn_act v hv with ⟨i, ws, hws⟩; exact ⟨ws.length, i, ws, rfl, hws⟩
      let distFn (v : Fin n) : ℕ :=
        if hv : active v = true then Classical.choose (hdist_ex v hv) else 0
      have hdist_spec : ∀ (v : Fin n) (hv : active v = true),
          (∃ i : Fin 4, ∃ ws, ws.length = distFn v ∧ IsActiveWalk active Γ (p i) ws v) ∧
          ∀ d', d' < distFn v →
            ¬ (∃ i : Fin 4, ∃ ws, ws.length = d' ∧ IsActiveWalk active Γ (p i) ws v) := by
        intro v hv
        have hdef : distFn v = Classical.choose (hdist_ex v hv) := by simp [distFn, hv]
        rw [hdef]; exact Classical.choose_spec (hdist_ex v hv)
      let Out : Finset (Fin n) := Finset.univ.filter fun v : Fin n => active v = true ∧ ∀ i : Fin 4, v ≠ p i
      have hOut_ne : Out.Nonempty := by
        rcases hex_out with ⟨w, hw1, hw2⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, hw2⟩⟩
      obtain ⟨w, hwOut, hw_max⟩ := Finset.exists_max_image Out distFn hOut_ne
      obtain ⟨hw_act, hw_out⟩ := (Finset.mem_filter.mp hwOut).2
      let active' : Fin n → Bool := fun v => if v = w then false else active v
      have hcount_lt : (Finset.univ.filter fun v : Fin n => active' v = true).card <
          (Finset.univ.filter fun v : Fin n => active v = true).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv => ?_, fun heq => ?_⟩
        · have hv' := (Finset.mem_filter.mp hv).2
          by_cases hvw : v = w
          · subst hvw; simp [active'] at hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [active', hvw] using hv'⟩
        · have hwin : w ∈ Finset.univ.filter (fun v : Fin n => active' v = true) := by
            rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_act⟩
          have := (Finset.mem_filter.mp hwin).2; simp [active'] at this
      have hp4' : ∀ i : Fin 4, active' (p i) = true := fun i => by
        have hne : p i ≠ w := fun hc => hw_out i hc.symm
        simp [active', hne, hp4 i]
      have hconn_act' : ∀ v : Fin n, active' v = true →
          ∃ i : Fin 4, ∃ ws, IsActiveWalk active' Γ (p i) ws v := by
        intro v hv'
        have hvw : v ≠ w := by intro hc; subst hc; simp [active'] at hv'
        have hv_act : active v = true := by simpa [active', hvw] using hv'
        by_cases hvp : ∃ i : Fin 4, v = p i
        · rcases hvp with ⟨i, rfl⟩; exact ⟨i, [], hp4' i, rfl⟩
        · have hv_out : ∀ i : Fin 4, v ≠ p i := fun i hc => hvp ⟨i, hc⟩
          have hdv_le : distFn v ≤ distFn w := hw_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_act, hv_out⟩)
          rcases (hdist_spec v hv_act).1 with ⟨i, ws, hlen, hwalk⟩
          have hw_not_in_ws : w ∉ ws := by
            intro hwm
            rcases activeWalk_split_strict hwalk hwm hvw.symm with ⟨ws₁, hlt, hw₁⟩
            exact (hdist_spec w hw_act).2 ws₁.length (by omega) ⟨i, ws₁, rfl, hw₁⟩
          have hlift : ∀ (a : Fin n) (xs : List (Fin n)),
              IsActiveWalk active Γ a xs v → a ≠ w → w ∉ xs → IsActiveWalk active' Γ a xs v := by
            intro a xs hxa haw hwx
            induction xs generalizing a with
            | nil => exact ⟨by simp [active', haw, hxa.1], hxa.2⟩
            | cons b bs ihx =>
              have hbw : b ≠ w := fun hc => hwx (hc ▸ List.Mem.head _)
              have hwb : w ∉ bs := fun hm => hwx (List.Mem.tail _ hm)
              exact ⟨by simp [active', haw, hxa.1], hxa.2.1, ihx b hxa.2.2 hbw hwb⟩
          exact ⟨i, ws, hlift (p i) ws hwalk (fun hc => hw_out i hc.symm) hw_not_in_ws⟩
      rcases (hdist_spec w hw_act).1 with ⟨i₀, ws, hlen_w, hwalk_w⟩
      have hnodup_w : (p i₀ :: ws).Nodup := by
        apply activeWalk_min_nodup (S := fun x => ∃ i : Fin 4, x = p i) ⟨i₀, rfl⟩ hwalk_w
        intro u' ws' ⟨i', hi'⟩ hws'; subst hi'
        by_contra hlt; exact (hdist_spec w hw_act).2 ws'.length (by omega) ⟨i', ws', rfl, hws'⟩
      have hws_not_p4 : ∀ x ∈ ws, ∀ j : Fin 4, x ≠ p j := by
        intro x hxm j hxj; subst hxj
        rcases activeWalk_split_at_mem hwalk_w hxm with ⟨_, ws₂, _, hlt, _, hw₂⟩
        exact (hdist_spec w hw_act).2 ws₂.length (by omega) ⟨j, ws₂, rfl, hw₂⟩
      have hws_act : ∀ x ∈ ws, active x = true := (activeWalk_all_active hwalk_w).2
      let tgt0 : R3 := needColor s cstar ws
      let st0 := readP4 p s
      have hst0_nm : isMono4 st0 = false := by
        apply decide_eq_false
        rintro ⟨h01, h12, h23⟩
        rcases hnm with ⟨a, b, hab⟩
        have hall : ∀ i : Fin 4, r3ToFin3 (s (p i)) = st0.1 := by
          intro i; fin_cases i
          · rfl
          · exact h01.symm
          · exact (h01.trans h12).symm
          · exact ((h01.trans h12).trans h23).symm
        exact hab (by rw [← fin3ToR3_r3ToFin3 (s (p a)), ← fin3ToR3_r3ToFin3 (s (p b)), hall a, hall b])
      let driveSeq := p4Drive st0 i₀ (r3ToFin3 tgt0)
      let s₁ := applyEdges (driveSeq.map (embedP4Edge p)) s
      rcases embedP4_apply p hinj he0 he1 he2 driveSeq s with ⟨hreach1, hread1, hout1⟩
      have hdrive_ok := p4Drive_sound st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 i₀ (r3ToFin3 tgt0) hst0_nm
      have hs1_pi0 : s₁ (p i₀) = tgt0 := by
        have hget : r3ToFin3 (s₁ (p i₀)) = get4 (readP4 p s₁) i₀ := by fin_cases i₀ <;> rfl
        rw [← fin3ToR3_r3ToFin3 (s₁ (p i₀)), ← fin3ToR3_r3ToFin3 tgt0, hget, hread1, hdrive_ok.1]
      have hs1_others : ∃ j₁ j₂ : Fin 4, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ s₁ (p j₁) ≠ s₁ (p j₂) := by
        have ho := hdrive_ok.2; rw [← hread1] at ho
        fin_cases i₀
        · rcases of_decide_eq_true ho with h12 | h23
          · exact ⟨1, 2, by decide, by decide, fun hc => h12 (congrArg r3ToFin3 hc)⟩
          · exact ⟨2, 3, by decide, by decide, fun hc => h23 (congrArg r3ToFin3 hc)⟩
        · rcases of_decide_eq_true ho with h02 | h23
          · exact ⟨0, 2, by decide, by decide, fun hc => h02 (congrArg r3ToFin3 hc)⟩
          · exact ⟨2, 3, by decide, by decide, fun hc => h23 (congrArg r3ToFin3 hc)⟩
        · rcases of_decide_eq_true ho with h01 | h13
          · exact ⟨0, 1, by decide, by decide, fun hc => h01 (congrArg r3ToFin3 hc)⟩
          · exact ⟨1, 3, by decide, by decide, fun hc => h13 (congrArg r3ToFin3 hc)⟩
        · rcases of_decide_eq_true ho with h01 | h12
          · exact ⟨0, 1, by decide, by decide, fun hc => h01 (congrArg r3ToFin3 hc)⟩
          · exact ⟨1, 2, by decide, by decide, fun hc => h12 (congrArg r3ToFin3 hc)⟩
      have hneed_eq : needColor s₁ cstar ws = tgt0 :=
        needColor_congr cstar ws fun x hxm => hout1 x (hws_not_p4 x hxm)
      let swEs := sweepEdges (p i₀) ws
      let s₂ := applyEdges swEs s₁
      have hreach2 : Reachable Γ s₁ s₂ :=
        reachable_of_applyEdges swEs s₁ (sweepEdges_valid (activeWalk_to_walk hwalk_w))
      have hs2_w : s₂ w = cstar :=
        sweepEdges_sets_end s₁ cstar (activeWalk_to_walk hwalk_w) hnodup_w (hs1_pi0.trans hneed_eq.symm)
      have hs2_frozen : ∀ v : Fin n, active' v = false → s₂ v = cstar := by
        intro v hv'
        by_cases hvw : v = w
        · subst hvw; exact hs2_w
        · have hv_false : active v = false := by simpa [active', hvw] using hv'
          have hv_not_p4 : ∀ i : Fin 4, v ≠ p i := fun i heq => by
            subst heq; rw [hp4 i] at hv_false; exact Bool.noConfusion hv_false
          have hv_not_ws : v ∉ ws := fun hm => by
            have := hws_act v hm; rw [hv_false] at this; exact Bool.noConfusion this
          have h2 : applyEdges swEs s₁ v = s₁ v := by
            apply applyEdges_outside; intro e hm
            rcases sweepEdges_verts (p i₀) ws e hm with ⟨h1, h2⟩
            constructor
            · rcases h1 with heq1 | hm1; rw [heq1]; exact hv_not_p4 i₀; intro heq; subst heq; exact hv_not_ws hm1
            · rcases h2 with heq2 | hm2; rw [heq2]; exact hv_not_p4 i₀; intro heq; subst heq; exact hv_not_ws hm2
          exact h2.trans ((hout1 v hv_not_p4).trans (hfrozen v hv_false))
      have hs2_nm : ∃ i j : Fin 4, s₂ (p i) ≠ s₂ (p j) := by
        rcases hs1_others with ⟨j₁, j₂, hj1, hj2, hne12⟩
        have hunch : ∀ j : Fin 4, j ≠ i₀ → s₂ (p j) = s₁ (p j) := by
          intro j hjne; apply applyEdges_outside; intro e hm
          rcases sweepEdges_verts (p i₀) ws e hm with ⟨h1, h2⟩
          constructor
          · rcases h1 with heq1 | hm1; rw [heq1]; intro hc; exact hjne (hinj j i₀ hc); intro hc; exact hws_not_p4 e.1 hm1 j hc.symm
          · rcases h2 with heq2 | hm2; rw [heq2]; intro hc; exact hjne (hinj j i₀ hc); intro hc; exact hws_not_p4 e.2 hm2 j hc.symm
        exact ⟨j₁, j₂, by rw [hunch j₁ hj1, hunch j₂ hj2]; exact hne12⟩
      rcases ih active' s₂ (by omega) hp4' hconn_act' hs2_frozen hs2_nm with ⟨s_fin, hreach3, hfin⟩
      exact ⟨s_fin, hreach1.trans (hreach2.trans hreach3), hfin⟩
    · refine ⟨s, Reachable.refl s, fun v hv_out => hfrozen v ?_⟩
      cases ha : active v
      · rfl
      · exact False.elim (hex_out ⟨v, ha, hv_out⟩)

lemma r3_global_consensus_of_matching_two {n : ℕ} (hndvd : n % 3 ≠ 0)
    {Γ : SimpleGraph (Fin n)} (hconn : IsConnected Γ) (hm2 : HasMatchingTwo Γ)
    (s : Fin n → R3) : ReachesConsensus Γ s := by
  by_cases hcons : IsConsensus s
  · exact ⟨s, Reachable.refl s, hcons⟩
  · rcases connected_matching_two_has_P4 hconn hm2 with ⟨p, hinj, he0, he1, he2⟩
    rcases reach_p4_nonmono hconn p hinj s hcons with ⟨s₁, hreach1, hnm1⟩
    let S : Multiplicative (ZMod 3) := ∏ w : Fin n, (s₁ w).val
    have hroot : ∃ cstar : Multiplicative (ZMod 3), cstar ^ n = S := by
      have hmod : ∀ c : Multiplicative (ZMod 3), c ^ n = c ^ (n % 3) := by
        intro c
        have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
        conv_lhs => rw [hdiv]
        rw [pow_add, pow_mul, zmod3_isExp3 c, one_pow, one_mul]
      rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with h1 | h2
      · exact ⟨S, by rw [hmod, h1, pow_one]⟩
      · exact ⟨S⁻¹, by rw [hmod, h2, pow_two, exp3_sq_eq_inv zmod3_isExp3, inv_inv]⟩
    rcases hroot with ⟨cstarG, hcstar_pow⟩
    let cstar : R3 := Core.mk cstarG
    rcases freeze_outside_p4 p hinj he0 he1 he2 cstar n (fun _ => true) s₁
        (by rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.card_univ, Fintype.card_fin])
        (fun _ => rfl)
        (fun v _ => let ⟨ws, hws⟩ := hconn (p 0) v; ⟨0, ws, walk_to_activeWalk_true hws⟩)
        (fun _ hf => Bool.noConfusion hf) hnm1 with ⟨s₂, hreach2, hfrz⟩
    let solveSeq := p4Solve (readP4 p s₂)
    let s₃ := applyEdges (solveSeq.map (embedP4Edge p)) s₂
    rcases embedP4_apply p hinj he0 he1 he2 solveSeq s₂ with ⟨hreach3, hread3, hout3⟩
    have hmono : isMono4 (p4Apply solveSeq (readP4 p s₂)) = true :=
      p4Solve_sound (r3ToFin3 (s₂ (p 0))) (r3ToFin3 (s₂ (p 1)))
        (r3ToFin3 (s₂ (p 2))) (r3ToFin3 (s₂ (p 3)))
    rw [← hread3] at hmono
    obtain ⟨h01, h12, h23⟩ := of_decide_eq_true hmono
    let z : R3 := s₃ (p 0)
    have hp4_eq : ∀ i : Fin 4, s₃ (p i) = z := by
      intro i; rw [← fin3ToR3_r3ToFin3 (s₃ (p i)), ← fin3ToR3_r3ToFin3 z]
      apply congrArg fin3ToR3
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact ((h01.trans h12).trans h23).symm
    have hout_eq : ∀ w : Fin n, (∀ i : Fin 4, w ≠ p i) → s₃ w = cstar := fun w hw =>
      (hout3 w hw).trans (hfrz w hw)
    -- Product conservation forces `z ^ 4 * cstar ^ (n - 4) = cstar ^ n`, hence `z = cstar`!
    have hprod_eq : (∏ w : Fin n, (s₃ w).val) = cstarG ^ n := by
      have hcons_prod := abel_exp3_reachable_conserved zmod3_isExp3 (MonoidHom.id _) (hreach2.trans hreach3)
      simpa [S, hcstar_pow] using hcons_prod
    let P4set : Finset (Fin n) := {p 0, p 1, p 2, p 3}
    have hP4_card : P4set.card = 4 := by
      have hpne : ∀ i j : Fin 4, i ≠ j → p i ≠ p j := fun i j h e => h (hinj i j e)
      simp [P4set, hpne 0 1 (by decide), hpne 0 2 (by decide), hpne 0 3 (by decide),
        hpne 1 2 (by decide), hpne 1 3 (by decide), hpne 2 3 (by decide)]
    have hprod_split : (∏ w : Fin n, (s₃ w).val) * cstarG ^ 4 = z.val ^ 4 * cstarG ^ n := by
      have h1 : (∏ w : Fin n, (s₃ w).val) =
          (∏ w ∈ P4set, (s₃ w).val) * (∏ w ∈ P4setᶜ, (s₃ w).val) :=
        (Finset.prod_mul_prod_compl P4set fun w => (s₃ w).val).symm
      have hP4_prod : (∏ w ∈ P4set, (s₃ w).val) = z.val ^ 4 := by
        have hcongr : ∀ w ∈ P4set, (s₃ w).val = z.val := by
          intro w hw
          simp only [P4set, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact congrArg Core.val (hp4_eq _)
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hP4_card]
      have hC_prod : (∏ w ∈ P4setᶜ, (s₃ w).val) = cstarG ^ P4setᶜ.card := by
        have hcongr : ∀ w ∈ P4setᶜ, (s₃ w).val = cstarG := by
          intro w hw
          have hnot : ∀ i : Fin 4, w ≠ p i := by
            intro i heq; apply Finset.mem_compl.mp hw
            subst heq; fin_cases i <;> simp [P4set]
          exact congrArg Core.val (hout_eq w hnot)
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      have hcard_add : P4setᶜ.card + 4 = n := by
        have := Finset.card_add_card_compl P4set
        rw [hP4_card, Fintype.card_fin] at this; omega
      rw [h1, hP4_prod, hC_prod, mul_assoc, ← pow_add, hcard_add]
    rw [hprod_eq] at hprod_split
    have hz4 : z.val ^ 4 = cstarG ^ 4 := by
      have hcancel : cstarG ^ 4 * cstarG ^ n = z.val ^ 4 * cstarG ^ n := by
        rw [mul_comm (cstarG ^ 4), hprod_split]
      exact (mul_right_cancel hcancel).symm
    have hz_eq : z = cstar := by
      apply Core.ext
      have hpow4 : ∀ g : Multiplicative (ZMod 3), g ^ 4 = g := fun g => by
        rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, zmod3_isExp3 g, one_mul, pow_one]
      change z.val = cstarG
      rw [← hpow4 z.val, ← hpow4 cstarG, hz4]
    refine ⟨s₃, hreach1.trans (hreach2.trans hreach3), fun u v => ?_⟩
    have hall_c : ∀ w : Fin n, s₃ w = cstar := by
      intro w
      by_cases hw : ∃ i : Fin 4, w = p i
      · rcases hw with ⟨i, rfl⟩; rw [hp4_eq i, hz_eq]
      · exact hout_eq w fun i heq => hw ⟨i, heq⟩
    rw [hall_c u, hall_c v]

/-- Path graph `P_4` (`0 - 1 - 2 - 3`) as a Mathlib `SimpleGraph (Fin 4)`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
             (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h1] at h2; revert h2; decide)⟩

/-- Paw graph on `Fin 4` (`P_4` + edge `0 - 2`). -/
def paw4Graph : SimpleGraph (Fin 4) where
  Adj u v := path4Graph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun u v h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ((path4Graph.adj_comm u v).mp h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact path4Graph.loopless.irrefl u h; (rw [h1] at h2; revert h2; decide); (rw [h1] at h2; revert h2; decide)⟩

/-- Cycle graph `C_4` (`P_4` + edge `0 - 3`). -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := path4Graph.Adj u v ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  symm := ⟨fun u v h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ((path4Graph.adj_comm u v).mp h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact path4Graph.loopless.irrefl u h; (rw [h1] at h2; revert h2; decide); (rw [h1] at h2; revert h2; decide)⟩

/-- Diamond graph on `Fin 4` (`C_4` + edge `0 - 2`). -/
def diamond4Graph : SimpleGraph (Fin 4) where
  Adj u v := cycle4Graph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun u v h => by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl ((cycle4Graph.adj_comm u v).mp h); exact Or.inr (Or.inr ⟨rfl, rfl⟩); exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩; exact cycle4Graph.loopless.irrefl u h; (rw [h1] at h2; revert h2; decide); (rw [h1] at h2; revert h2; decide)⟩

/-- Complete graph `K_4`. -/
def complete4Graph : SimpleGraph (Fin 4) := ⊤

/-- Path graph `P_5` (`0 - 1 - 2 - 3 - 4`). -/
def path5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
             (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [h1] at h2; revert h2; decide)⟩

/-- Complete graph `K_6`. -/
def complete6Graph : SimpleGraph (Fin 6) := ⊤

lemma supergraph_of_path4_global {Γ : SimpleGraph (Fin 4)}
    (hsub : ∀ u v : Fin 4, path4Graph.Adj u v → Γ.Adj u v) :
    ∀ s : Fin 4 → R3, ReachesConsensus Γ s := by
  have hconn : IsConnected Γ := by
    have h01 : Γ.Adj 0 1 := hsub 0 1 (Or.inl ⟨rfl, rfl⟩)
    have h12 : Γ.Adj 1 2 := hsub 1 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h23 : Γ.Adj 2 3 := hsub 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have h10 := (Γ.adj_comm 0 1).mp h01; have h21 := (Γ.adj_comm 1 2).mp h12; have h32 := (Γ.adj_comm 2 3).mp h23
    intro u v; fin_cases u <;> fin_cases v
    · exact ⟨[], rfl⟩
    · exact ⟨[1], h01, rfl⟩
    · exact ⟨[1, 2], h01, h12, rfl⟩
    · exact ⟨[1, 2, 3], h01, h12, h23, rfl⟩
    · exact ⟨[0], h10, rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[2], h12, rfl⟩
    · exact ⟨[2, 3], h12, h23, rfl⟩
    · exact ⟨[1, 0], h21, h10, rfl⟩
    · exact ⟨[1], h21, rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[3], h23, rfl⟩
    · exact ⟨[2, 1, 0], h32, h21, h10, rfl⟩
    · exact ⟨[2, 1], h32, h21, rfl⟩
    · exact ⟨[2], h32, rfl⟩
    · exact ⟨[], rfl⟩
  have hm2 : HasMatchingTwo Γ :=
    ⟨0, 1, 2, 3, hsub 0 1 (Or.inl ⟨rfl, rfl⟩),
      hsub 2 3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
      by decide, by decide, by decide, by decide⟩
  exact r3_global_consensus_of_matching_two (by decide) hconn hm2

open Classical in
/-- **Main Theorem M6 (`r3_matching_two_global_consensus`)**:
Complete constructive resolution of the topological global consensus phase transition on `R_3`:
1. For ALL `n ≥ 4` with `n % 3 ≠ 0`, EVERY connected `SimpleGraph (Fin n)` with `ν(Γ) ≥ 2`
   reaches global consensus from 100% of all `3^n` initial states;
2. Sharp `n = 4` dichotomy: `K_{1,3}` basin has size `21 / 81`, whereas all 5 connected
   `ν ≥ 2` graphs (`P_4`, Paw, `C_4`, Diamond, `K_4`) achieve 100% consensus;
3. Sharp `n = 5` dichotomy: `K_{1,4}` basin has size `27 / 243`, whereas `P_5` achieves 100%;
4. Sharp `n = 6` (`3 ∣ 6`) obstruction: `K_6` basin obeys `3 * |Basin(K_6)| ≤ 3^6` and
   `(0, 0, 0, 0, 0, 1)` NEVER reaches consensus on `K_6`. -/
theorem r3_matching_two_global_consensus :
    (∀ {n : ℕ}, 4 ≤ n → n % 3 ≠ 0 → ∀ {Γ : SimpleGraph (Fin n)},
      IsConnected Γ → HasMatchingTwo Γ → ∀ s : Fin n → R3, ReachesConsensus Γ s) ∧
    (Fintype.card { s : Fin 4 → R3 // ReachesConsensus (starGraph 4) s } = 21 ∧
     (∀ s : Fin 4 → R3, ReachesConsensus path4Graph s) ∧
     (∀ s : Fin 4 → R3, ReachesConsensus paw4Graph s) ∧
     (∀ s : Fin 4 → R3, ReachesConsensus cycle4Graph s) ∧
     (∀ s : Fin 4 → R3, ReachesConsensus diamond4Graph s) ∧
     (∀ s : Fin 4 → R3, ReachesConsensus complete4Graph s)) ∧
    (Fintype.card { s : Fin 5 → R3 // ReachesConsensus (starGraph 5) s } = 27 ∧
     (∀ s : Fin 5 → R3, ReachesConsensus path5Graph s)) ∧
    (3 * Fintype.card { s : Fin 6 → R3 // ReachesConsensus complete6Graph s } ≤ 3 ^ 6 ∧
     ¬ ReachesConsensus complete6Graph (fun i : Fin 6 => fin3ToR3 (if i.val = 5 then 1 else 0))) := by
  classical
  have hstar_card : ∀ (n : ℕ) (hn : 4 ≤ n),
      Fintype.card { s : Fin n → R3 // ReachesConsensus (starGraph n) s } = 3 * (1 + (n - 1) * 2) := by
    intro n hn
    have hiff := fun s => star_graph_one_step_horizon.2.1 zmod3_isExp3 hn s
    have hcard := star_graph_one_step_horizon.2.2 zmod3_isExp3 n hn
    have hcongr : Fintype.card { s : Fin n → R3 // ReachesConsensus (starGraph n) s } =
        Fintype.card { s : Fin n → R3 // IsConsensus s ∨ ∃ j : Fin n, j.val ≠ 0 ∧ s j ≠ s ⟨0, by omega⟩ ∧
          ∀ i : Fin n, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, by omega⟩ } :=
      Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    rw [hcongr, hcard]
    have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    rw [h3]
  refine ⟨fun {_} _ hndvd {_} hconn hm2 s => r3_global_consensus_of_matching_two hndvd hconn hm2 s,
          ⟨hstar_card 4 (by omega),
           supergraph_of_path4_global fun _ _ h => h,
           supergraph_of_path4_global fun _ _ h => Or.inl h,
           supergraph_of_path4_global fun _ _ h => Or.inl h,
           supergraph_of_path4_global fun _ _ h => Or.inl (Or.inl h),
           supergraph_of_path4_global fun _ _ h => path4Graph.ne_of_adj h⟩,
          ⟨hstar_card 5 (by omega), ?_⟩, ?_⟩
  · have hconn5 : IsConnected path5Graph := by
      have h01 : path5Graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
      have h12 : path5Graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h23 : path5Graph.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have h34 : path5Graph.Adj 3 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      have h10 := (path5Graph.adj_comm 0 1).mp h01; have h21 := (path5Graph.adj_comm 1 2).mp h12
      have h32 := (path5Graph.adj_comm 2 3).mp h23; have h43 := (path5Graph.adj_comm 3 4).mp h34
      intro u v; fin_cases u <;> fin_cases v
      · exact ⟨[], rfl⟩
      · exact ⟨[1], h01, rfl⟩
      · exact ⟨[1, 2], h01, h12, rfl⟩
      · exact ⟨[1, 2, 3], h01, h12, h23, rfl⟩
      · exact ⟨[1, 2, 3, 4], h01, h12, h23, h34, rfl⟩
      · exact ⟨[0], h10, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[2], h12, rfl⟩
      · exact ⟨[2, 3], h12, h23, rfl⟩
      · exact ⟨[2, 3, 4], h12, h23, h34, rfl⟩
      · exact ⟨[1, 0], h21, h10, rfl⟩
      · exact ⟨[1], h21, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[3], h23, rfl⟩
      · exact ⟨[3, 4], h23, h34, rfl⟩
      · exact ⟨[2, 1, 0], h32, h21, h10, rfl⟩
      · exact ⟨[2, 1], h32, h21, rfl⟩
      · exact ⟨[2], h32, rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[4], h34, rfl⟩
      · exact ⟨[3, 2, 1, 0], h43, h32, h21, h10, rfl⟩
      · exact ⟨[3, 2, 1], h43, h32, h21, rfl⟩
      · exact ⟨[3, 2], h43, h32, rfl⟩
      · exact ⟨[3], h43, rfl⟩
      · exact ⟨[], rfl⟩
    have hm2_5 : HasMatchingTwo path5Graph :=
      ⟨0, 1, 2, 3, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
       by decide, by decide, by decide, by decide⟩
    exact r3_global_consensus_of_matching_two (by decide) hconn5 hm2_5
  · constructor
    · have hbd := abelianization_mod3_sum_conservation.{0, 0, 0, 0, 0, 0}.2.2 zmod3_isExp3
        (MonoidHom.id (Multiplicative (ZMod 3))) Function.surjective_id
        (by decide : 1 ≤ 6) (by decide : 3 ∣ 6) complete6Graph
      have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
      simp [h3] at hbd ⊢; exact hbd
    · apply abelianization_mod3_sum_conservation.{0, 0, 0, 0, 0, 0}.2.1 zmod3_isExp3
        (MonoidHom.id (Multiplicative (ZMod 3))) (by decide : 3 ∣ 6) complete6Graph
      decide

/-! ## Section 7 (M7–M9): Non-Abelian, Dihedral-Spectrum, and Non-Kei Failure Boundaries -/

/-! ### 7.1 Finite Heisenberg Group `Heis_3(𝔽_3)` Non-Abelian Witness (M7) -/

/-- Finite Heisenberg group `Heis_3(𝔽_3)` of order `27` represented by upper-triangular
coordinates `(a, b, c) ∈ (ZMod 3)³` with `(a, b, c) * (d, e, f) = (a + d, b + e, c + f + a * e)`. -/
@[ext]
structure Heis3 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

def heisMul (x y : Heis3) : Heis3 := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
def heisOne : Heis3 := ⟨0, 0, 0⟩
def heisInv (x : Heis3) : Heis3 := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

instance : Group Heis3 where
  mul := heisMul
  one := heisOne
  inv := heisInv
  mul_assoc x y z := by
    change heisMul (heisMul x y) z = heisMul x (heisMul y z)
    apply Heis3.ext <;> dsimp [heisMul] <;> ring
  one_mul x := by
    change heisMul heisOne x = x
    apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
  mul_one x := by
    change heisMul x heisOne = x
    apply Heis3.ext <;> dsimp [heisMul, heisOne] <;> ring
  inv_mul_cancel x := by
    change heisMul (heisInv x) x = heisOne
    apply Heis3.ext <;> dsimp [heisMul, heisOne, heisInv] <;> ring

lemma heis3_mul_def (x y : Heis3) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

lemma heis3_inv_def (x : Heis3) :
    x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Fintype Heis3 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun x => (x.a, x.b, x.c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma heis3_card : Fintype.card Heis3 = 27 := by
  have heq : Heis3 ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    { toFun := fun x => (x.a, x.b, x.c)
      invFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq]
  simp [Fintype.card_prod, ZMod.card]

/-- Standard non-commuting generators `a, b` and central commutator `z = [a, b]` of `Heis_3(𝔽_3)`. -/
def heisA : Heis3 := ⟨1, 0, 0⟩
def heisB : Heis3 := ⟨0, 1, 0⟩
def heisZ : Heis3 := ⟨0, 0, 1⟩

lemma heis3_isExp3 : IsExp3 Heis3 := by
  intro x; revert x; decide

/-- Surjective abelianization homomorphism `Heis_3(𝔽_3) →* (ZMod 3 × ZMod 3)` (written multiplicatively). -/
def heisAbHom : Heis3 →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma heisAbHom_surjective : Function.Surjective heisAbHom := by
  intro y
  let p := Multiplicative.toAdd y
  exact ⟨⟨p.1, p.2, 0⟩, rfl⟩

open Classical in
/-- **Main Theorem M7 (`heisenberg_f3_nonabelian_witness`)**:
Non-abelian finite 3-group witness `Heis_3(𝔽_3)` (order `27`, exponent `3`):
1. Non-abelian (`heisA * heisB ≠ heisB * heisA`), exponent 3, cardinality `27`;
2. Universal 1-step pairwise collapse on `Core Heis3`;
3. Exact `P_3` and `K_3` consensus basin sizes equal `729 < 2187 = 27³`, and the central
   state `(1, 1, z)` has trivial abelianization sum `1` yet NEVER reaches consensus on `K_3`
   (proving the `M5` abelianization obstruction is strictly necessary, not sufficient);
4. Exact `K_{1,3}` consensus basin size equals `2133 = 27 · 79`, and BOTH the non-commuting
   state `(1, a, b, 1)` and the central state `(1, 1, 1, z)` are trapped on `K_{1,3}` yet reach
   consensus on `P_4` in `3` and `6` explicit edge steps respectively. -/
theorem heisenberg_f3_nonabelian_witness :
    (heisA * heisB ≠ heisB * heisA ∧ IsExp3 Heis3 ∧ Fintype.card Heis3 = 27 ∧
      Function.Surjective heisAbHom) ∧
    (∀ x y : Core Heis3, (psi (x, y)).1 = (psi (x, y)).2) ∧
    (Fintype.card { s : Fin 3 → Core Heis3 // ReachesConsensus path3Graph s } = 729 ∧
     Fintype.card { s : Fin 3 → Core Heis3 // ReachesConsensus complete3Graph s } = 729 ∧
     let s_cen3 : Fin 3 → Core Heis3 := ![⟨1⟩, ⟨1⟩, ⟨heisZ⟩]
     (∏ w : Fin 3, heisAbHom (s_cen3 w).val) = 1 ∧ ¬ ReachesConsensus complete3Graph s_cen3) ∧
    (Fintype.card { s : Fin 4 → Core Heis3 // ReachesConsensus (starGraph 4) s } = 2133 ∧
     let s_nc4 : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨heisA⟩, ⟨heisB⟩, ⟨1⟩]
     let s_cen4 : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨1⟩, ⟨1⟩, ⟨heisZ⟩]
     ¬ ReachesConsensus (starGraph 4) s_nc4 ∧ ReachesConsensus path4Graph s_nc4 ∧
     ¬ ReachesConsensus (starGraph 4) s_cen4 ∧ ReachesConsensus path4Graph s_cen4) := by
  classical
  refine ⟨⟨by decide, heis3_isExp3, heis3_card, heisAbHom_surjective⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y
    change (psiIter 1 (x, y)).1 = (psiIter 1 (x, y)).2
    rw [core_k_step_eq_iff]; simpa using heis3_isExp3 (x.val⁻¹ * y.val)
  · have hiff := fun s => (exp3_three_node_six_cycle_trap.1 heis3_isExp3 s).1
    have hcard := exp3_three_node_six_cycle_trap.2.2 heis3_isExp3
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), hcard, heis3_card]; norm_num
  · have hiff := fun s => (exp3_three_node_six_cycle_trap.1 heis3_isExp3 s).2
    have hcard := exp3_three_node_six_cycle_trap.2.2 heis3_isExp3
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), hcard, heis3_card]; norm_num
  · decide
  · intro hrc
    have hspec := ((exp3_three_node_six_cycle_trap.1 heis3_isExp3
      (![⟨1⟩, ⟨1⟩, ⟨heisZ⟩] : Fin 3 → Core Heis3)).2).mp hrc
    revert hspec; decide
  · have hiff := fun s => star_graph_one_step_horizon.2.1 heis3_isExp3 (by omega : 4 ≤ 4) s
    have hcard := star_graph_one_step_horizon.2.2 heis3_isExp3 4 (by omega)
    have hcongr : Fintype.card { s : Fin 4 → Core Heis3 // ReachesConsensus (starGraph 4) s } =
        Fintype.card { s : Fin 4 → Core Heis3 // IsConsensus s ∨ ∃ j : Fin 4, j.val ≠ 0 ∧ s j ≠ s ⟨0, by omega⟩ ∧
          ∀ i : Fin 4, i.val ≠ 0 → i ≠ j → s i = s j ◃ s ⟨0, by omega⟩ } :=
      Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    rw [hcongr, hcard, heis3_card]
  · intro hrc
    have htrap : StarTrapped (by omega : 1 ≤ 4) (![⟨1⟩, ⟨heisA⟩, ⟨heisB⟩, ⟨1⟩] : Fin 4 → Core Heis3) :=
      ⟨⟨0, 1, by decide⟩, ⟨3, by omega, by decide⟩⟩
    rcases hrc with ⟨t, hr, hcons⟩
    rcases (starTrapped_reachable heis3_isExp3 (by omega) hr htrap).1 with ⟨u, v, huv⟩
    exact huv (hcons u v)
  · let es : List (Fin 4 × Fin 4) := [(1, 2), (0, 1), (2, 3)]
    let s : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨heisA⟩, ⟨heisB⟩, ⟨1⟩]
    refine ⟨applyEdges es s, reachable_of_applyEdges es s ?_, ?_⟩
    · intro e hm
      simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · intro u v
      have hcheck : ∀ a b : Fin 4, applyEdges es s a = applyEdges es s b := by decide
      exact hcheck u v
  · intro hrc
    have htrap : StarTrapped (by omega : 1 ≤ 4) (![⟨1⟩, ⟨1⟩, ⟨1⟩, ⟨heisZ⟩] : Fin 4 → Core Heis3) :=
      ⟨⟨0, 3, by decide⟩, ⟨1, by omega, by decide⟩⟩
    rcases hrc with ⟨t, hr, hcons⟩
    rcases (starTrapped_reachable heis3_isExp3 (by omega) hr htrap).1 with ⟨u, v, huv⟩
    exact huv (hcons u v)
  · let s0 : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨1⟩, ⟨1⟩, ⟨heisZ⟩]
    let z2 : Core Heis3 := ⟨⟨0, 0, 2⟩⟩
    let s1 : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨1⟩, z2, z2]
    let s2 : Fin 4 → Core Heis3 := ![⟨1⟩, ⟨heisZ⟩, ⟨heisZ⟩, z2]
    let s3 : Fin 4 → Core Heis3 := ![z2, z2, ⟨heisZ⟩, z2]
    let s4 : Fin 4 → Core Heis3 := ![z2, ⟨1⟩, ⟨1⟩, z2]
    let s5 : Fin 4 → Core Heis3 := ![⟨heisZ⟩, ⟨heisZ⟩, ⟨1⟩, z2]
    let s6 : Fin 4 → Core Heis3 := ![⟨heisZ⟩, ⟨heisZ⟩, ⟨heisZ⟩, ⟨heisZ⟩]
    have h01 : path4Graph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : path4Graph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h23 : path4Graph.Adj 2 3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have he1 : edgeStep (2, 3) s0 = s1 := by funext i; fin_cases i <;> decide
    have he2 : edgeStep (1, 2) s1 = s2 := by funext i; fin_cases i <;> decide
    have he3 : edgeStep (0, 1) s2 = s3 := by funext i; fin_cases i <;> decide
    have he4 : edgeStep (1, 2) s3 = s4 := by funext i; fin_cases i <;> decide
    have he5 : edgeStep (0, 1) s4 = s5 := by funext i; fin_cases i <;> decide
    have he6 : edgeStep (2, 3) s5 = s6 := by funext i; fin_cases i <;> decide
    refine ⟨s6, ?_, fun u v => by fin_cases u <;> fin_cases v <;> rfl⟩
    exact Reachable.step h23 (by
      rw [he1]; exact Reachable.step h12 (by
        rw [he2]; exact Reachable.step h01 (by
          rw [he3]; exact Reachable.step h12 (by
            rw [he4]; exact Reachable.step h01 (by
              rw [he5]; exact Reachable.step h23 (by
                rw [he6]; exact Reachable.refl s6))))))

/-! ### 7.2 Dihedral Kei Spectrum `R_3, R_9, R_5, R_6` & `R_9 → R_3` Homomorphism Pullback (M8) -/

/-- Canonical helper constructing an element of `Core (Multiplicative (ZMod m))` from `k : ℕ`. -/
def zmodCore {m : ℕ} (k : ℕ) : Core (Multiplicative (ZMod m)) :=
  Core.mk (Multiplicative.ofAdd (k : ZMod m))

/-- The Mathlib `ShelfHom` `coreZModToDihedral m : Core (Multiplicative (ZMod m)) →◃ Quandle.Dihedral m`
is bijective for every `m`, identifying `Core (Multiplicative (ZMod m))` with Mathlib's `Quandle.Dihedral m`. -/
lemma coreZModToDihedral_bijective (m : ℕ) :
    Function.Bijective (coreZModToDihedral m) := by
  constructor
  · intro x y h
    apply Core.ext
    exact Multiplicative.toAdd.injective h
  · intro y
    exact ⟨Core.mk (Multiplicative.ofAdd y), rfl⟩

/-- Canonical `ShelfHom` projection `R_9 = Core(ℤ/9ℤ) →◃ R_3 = Core(ℤ/3ℤ)` reducing modulo 3. -/
def r9ToR3 : Core (Multiplicative (ZMod 9)) →◃ R3 where
  toFun x := Core.mk (Multiplicative.ofAdd (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (Multiplicative.toAdd x.val)))
  map_act' := fun {x y} => by revert x y; decide

/-- **Main Theorem M8 (`dihedral_kei_r3_r5_r9_r6_spectrum`)**:
Complete four-regime dihedral kei spectrum via `Core (Multiplicative (ZMod m)) ≅ Quandle.Dihedral m`:
1. `R_3`: 1-step 100% pairwise collapse;
2. `R_9`: 2-step 100% pairwise collapse, strictly failing 1-step collapse on `(0, 1)`;
3. `R_5`: 3-torsion-free, zero non-diagonal collapse for all `k`, and `Ψ` is bijective;
4. `R_6`: mixed regime — `(0, 2)` collapses in 1 step, `(0, 1)` NEVER collapses for any `k`,
   and the exact 1-step collapse count is `18 / 36`;
5. `R_9 →◃ R_3` pullback: the state `(0, 0, 0, 1)` on `R_9` is TRAPPED on `K_{1,3}` (proved by
   functorial pullback through `r9ToR3`), yet reaches consensus on `P_4` in `8` explicit edge steps. -/
theorem dihedral_kei_r3_r5_r9_r6_spectrum :
    (∀ m : ℕ, Function.Bijective (coreZModToDihedral m)) ∧
    (∀ x y : R3, (psi (x, y)).1 = (psi (x, y)).2) ∧
    ((∀ x y : Core (Multiplicative (ZMod 9)), (psiIter 2 (x, y)).1 = (psiIter 2 (x, y)).2) ∧
     (psiIter 1 (zmodCore (m := 9) 0, zmodCore 1)).1 ≠ (psiIter 1 (zmodCore (m := 9) 0, zmodCore 1)).2) ∧
    ((∀ (k : ℕ) (x y : Core (Multiplicative (ZMod 5))),
        (psiIter k (x, y)).1 = (psiIter k (x, y)).2 → x = y) ∧
     Function.Bijective (psi (Q := Core (Multiplicative (ZMod 5))))) ∧
    ((psiIter 1 (zmodCore (m := 6) 0, zmodCore 2)).1 = (psiIter 1 (zmodCore (m := 6) 0, zmodCore 2)).2 ∧
     (∀ k : ℕ, (psiIter k (zmodCore (m := 6) 0, zmodCore 1)).1 ≠
        (psiIter k (zmodCore (m := 6) 0, zmodCore 1)).2) ∧
     Fintype.card { p : Core (Multiplicative (ZMod 6)) × Core (Multiplicative (ZMod 6)) //
       (psi p).1 = (psi p).2 } = 18) ∧
    (let s9 : Fin 4 → Core (Multiplicative (ZMod 9)) := ![zmodCore 0, zmodCore 0, zmodCore 0, zmodCore 1]
     ¬ ReachesConsensus (starGraph 4) s9 ∧ ReachesConsensus path4Graph s9) := by
  refine ⟨coreZModToDihedral_bijective, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    change (psiIter 1 (x, y)).1 = (psiIter 1 (x, y)).2
    rw [core_k_step_eq_iff]; simpa using zmod3_isExp3 (x.val⁻¹ * y.val)
  · intro x y
    rw [core_k_step_eq_iff]
    have h9 : ∀ g : Multiplicative (ZMod 9), g ^ 9 = 1 := by decide
    exact h9 _
  · decide
  · have htf5 : ∀ g : Multiplicative (ZMod 5), g ^ 3 = 1 → g = 1 := by decide
    exact ((core_group_cubing_and_three_group_dichotomy (G := Multiplicative (ZMod 5))).2.2.2.1).mpr htf5
  · have htf5 : ∀ g : Multiplicative (ZMod 5), g ^ 3 = 1 → g = 1 := by decide
    exact ((core_group_cubing_and_three_group_dichotomy (G := Multiplicative (ZMod 5))).2.2.2.2 mul_comm).mpr htf5
  · -- Explicit inverse of `psi` on `R_5`: `u = 2y - x`, `v = 2x - y` ⇒ `x = 2u + 4v`, `y = 4u + 2v` (mod 5).
    intro ⟨u, v⟩
    refine ⟨(Core.mk (Multiplicative.ofAdd (2 * Multiplicative.toAdd u.val + 4 * Multiplicative.toAdd v.val)),
             Core.mk (Multiplicative.ofAdd (4 * Multiplicative.toAdd u.val + 2 * Multiplicative.toAdd v.val))), ?_⟩
    revert u v; decide
  · decide
  · intro k h
    rw [core_k_step_eq_iff] at h
    have h1 : (zmodCore (m := 6) 0).val⁻¹ * (zmodCore (m := 6) 1).val = Multiplicative.ofAdd (1 : ZMod 6) := by decide
    rw [h1] at h
    have hval : ((3 ^ k : ℕ) : ZMod 6) = 0 := by
      have hpow : (Multiplicative.ofAdd (1 : ZMod 6)) ^ (3 ^ k) =
          Multiplicative.ofAdd ((3 ^ k : ℕ) • (1 : ZMod 6)) := rfl
      rw [hpow] at h
      have h0 : ((3 ^ k : ℕ) • (1 : ZMod 6)) = 0 := Multiplicative.ofAdd.injective h
      simpa [nsmul_eq_mul] using h0
    have hdvd : 6 ∣ 3 ^ k := (ZMod.natCast_eq_zero_iff (3 ^ k) 6).mp hval
    have h2dvd : 2 ∣ 3 ^ k := dvd_trans (by decide : 2 ∣ 6) hdvd
    have hodd : ¬ 2 ∣ 3 ^ k := by
      intro h2
      have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
    exact hodd h2dvd
  · decide
  · dsimp only
    let s9 : Fin 4 → Core (Multiplicative (ZMod 9)) := ![zmodCore 0, zmodCore 0, zmodCore 0, zmodCore 1]
    refine ⟨?_, ?_⟩
    · intro hrc
      have hrc3 := shelfHom_reachesConsensus r9ToR3 hrc
      rcases hrc3 with ⟨t, hr, hcons⟩
      have htrap : StarTrapped (by omega : 1 ≤ 4) (fun w => r9ToR3 (s9 w)) :=
        ⟨⟨0, 3, by simp [r9ToR3, s9, zmodCore]; decide⟩,
         ⟨1, by omega, by simp [r9ToR3, s9, zmodCore]⟩⟩
      rcases (starTrapped_reachable zmod3_isExp3 (by omega) hr htrap).1 with ⟨u, v, huv⟩
      exact huv (hcons u v)
    · let es : List (Fin 4 × Fin 4) := [(2, 3), (1, 2), (2, 3), (1, 2), (0, 1), (0, 1), (2, 3), (2, 3)]
      refine ⟨applyEdges es s9, reachable_of_applyEdges es s9 ?_, ?_⟩
      · intro e hm
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · intro u v
        have hcheck : ∀ a b : Fin 4, applyEdges es s9 a = applyEdges es s9 b := by decide
        exact hcheck u v

/-! ### 7.3 Faithfulness & Involutivity Failure Boundaries (M9a–c) -/

/-- Helper: if `Ψ` never collapses any non-diagonal pair in 1 step, it never collapses in any `k` steps. -/
lemma no_diag_collapse_all_k {Q : Type u} [Quandle Q]
    (h1 : ∀ x y : Q, (psi (x, y)).1 = (psi (x, y)).2 → x = y) :
    ∀ (k : ℕ) (x y : Q), (psiIter k (x, y)).1 = (psiIter k (x, y)).2 → x = y := by
  intro k
  induction k with
  | zero => intro x y h; exact h
  | succ m ih =>
    intro x y h
    rw [psiIter, Function.iterate_succ_apply'] at h
    exact ih x y (h1 _ _ h)

/-- Concrete 8-element conjugation quandle `Conj(S_4, 3-cycles)` (non-involutory, strictly
non-injective `Ψ`, yet zero non-diagonal consensus for all `k`). -/
@[ext]
structure S4ThreeCycle where
  val : Fin 8
deriving DecidableEq

instance : Fintype S4ThreeCycle :=
  Fintype.ofEquiv (Fin 8) ⟨S4ThreeCycle.mk, S4ThreeCycle.val, fun _ => rfl, fun _ => rfl⟩

/-- Right-acting multiplication table of `Conj(S_4, 3-cycles)` (`x ▷ y`). -/
def s4ActNat (x y : ℕ) : ℕ :=
  match x, y with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 7 | 0, 5 => 4 | 0, 6 => 7 | 0, 7 => 3
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 6 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 2 | 1, 6 => 5 | 1, 7 => 6
  | 2, 0 => 6 | 2, 1 => 5 | 2, 2 => 2 | 2, 3 => 5 | 2, 4 => 2 | 2, 5 => 6 | 2, 6 => 1 | 2, 7 => 1
  | 3, 0 => 7 | 3, 1 => 4 | 3, 2 => 7 | 3, 3 => 3 | 3, 4 => 0 | 3, 5 => 0 | 3, 6 => 3 | 3, 7 => 4
  | 4, 0 => 3 | 4, 1 => 7 | 4, 2 => 4 | 4, 3 => 7 | 4, 4 => 4 | 4, 5 => 3 | 4, 6 => 0 | 4, 7 => 0
  | 5, 0 => 2 | 5, 1 => 6 | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 6 | 5, 5 => 5 | 5, 6 => 2 | 5, 7 => 5
  | 6, 0 => 5 | 6, 1 => 2 | 6, 2 => 5 | 6, 3 => 6 | 6, 4 => 1 | 6, 5 => 1 | 6, 6 => 6 | 6, 7 => 2
  | 7, 0 => 4 | 7, 1 => 3 | 7, 2 => 0 | 7, 3 => 0 | 7, 4 => 3 | 7, 5 => 7 | 7, 6 => 4 | 7, 7 => 7
  | _, _ => 0

/-- Inverse multiplication table of `Conj(S_4, 3-cycles)` (`x ◁ y`). -/
def s4ActInvNat (x y : ℕ) : ℕ :=
  match x, y with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 7 | 0, 3 => 7 | 0, 4 => 3 | 0, 5 => 3 | 0, 6 => 4 | 0, 7 => 4
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 5 | 1, 4 => 6 | 1, 5 => 6 | 1, 6 => 2 | 1, 7 => 2
  | 2, 0 => 5 | 2, 1 => 6 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 1 | 2, 6 => 5 | 2, 7 => 6
  | 3, 0 => 4 | 3, 1 => 7 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 7 | 3, 5 => 4 | 3, 6 => 3 | 3, 7 => 0
  | 4, 0 => 7 | 4, 1 => 3 | 4, 2 => 4 | 4, 3 => 0 | 4, 4 => 4 | 4, 5 => 0 | 4, 6 => 7 | 4, 7 => 3
  | 5, 0 => 6 | 5, 1 => 2 | 5, 2 => 6 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 5 | 5, 6 => 1 | 5, 7 => 5
  | 6, 0 => 2 | 6, 1 => 5 | 6, 2 => 1 | 6, 3 => 6 | 6, 4 => 5 | 6, 5 => 2 | 6, 6 => 6 | 6, 7 => 1
  | 7, 0 => 3 | 7, 1 => 4 | 7, 2 => 3 | 7, 3 => 4 | 7, 4 => 0 | 7, 5 => 7 | 7, 6 => 0 | 7, 7 => 7
  | _, _ => 0

/-- Native Mathlib left-acting `Quandle` instance on `S4ThreeCycle` (`y ◃ x = s4ActNat x y`). -/
instance s4ThreeCycleQuandle : Quandle S4ThreeCycle where
  act y x := ⟨⟨s4ActNat x.val.val y.val.val % 8, Nat.mod_lt _ (by omega)⟩⟩
  invAct y x := ⟨⟨s4ActInvNat x.val.val y.val.val % 8, Nat.mod_lt _ (by omega)⟩⟩
  self_distrib := fun {x y z} => by revert x y z; decide
  left_inv := fun {x y} => by revert x y; decide
  right_inv := fun {x y} => by revert x y; decide
  fix := fun {x} => by revert x; decide

/-- **Main Theorem M9a–c (`faithfulness_and_involutivity_failure_boundaries`)**:
Sharp necessity of BOTH faithfulness and involutivity in Theorems `M1`–`M2`:
1. **Faithfulness boundary (`R_4 = Core(ℤ/4ℤ)`)**: `R_4` is a `Kei`, is NOT faithful
   (`Rack.act' 0 = Rack.act' 2` with `0 ≠ 2`), and `(Rack.act' 0 * Rack.act' 2)^1 = 1` yet
   `psi (0, 2) = (0, 2)` is a non-diagonal fixed point;
2. **Involutivity boundary #1 (`Quandle.Conj Heis3`)**: native Mathlib conjugation quandle on the
   3-group `Heis_3(𝔽_3)` is NOT involutory, yet `Ψ` is bijective with explicit inverse
   `(u, v) ↦ (v ◃⁻¹ u, u ◃⁻¹ v)` and ZERO non-diagonal consensus for ALL `k`;
3. **Involutivity boundary #2 (`S4ThreeCycle`, size 8)**: NOT involutory, `Ψ` is strictly
   NON-INJECTIVE (`psi (0, 5) = psi (7, 6)`), yet STILL has ZERO non-diagonal consensus for ALL `k`. -/
theorem faithfulness_and_involutivity_failure_boundaries :
    (¬ IsFaithful (Core (Multiplicative (ZMod 4))) ∧
     (Rack.act' (zmodCore (m := 4) 0) * Rack.act' (zmodCore (m := 4) 2)) ^ 1 = 1 ∧
     psi (zmodCore (m := 4) 0, zmodCore 2) = (zmodCore 0, zmodCore 2) ∧
     zmodCore (m := 4) 0 ≠ zmodCore 2) ∧
    (¬ Rack.IsInvolutory (Quandle.Conj Heis3) ∧
     Function.Bijective (psi (Q := Quandle.Conj Heis3)) ∧
     (∀ (k : ℕ) (x y : Quandle.Conj Heis3), (psiIter k (x, y)).1 = (psiIter k (x, y)).2 → x = y)) ∧
    (¬ Rack.IsInvolutory S4ThreeCycle ∧
     ¬ Function.Injective (psi (Q := S4ThreeCycle)) ∧
     (∀ (k : ℕ) (x y : S4ThreeCycle), (psiIter k (x, y)).1 = (psiIter k (x, y)).2 → x = y)) := by
  refine ⟨⟨?_, ?_, by decide, by decide⟩, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro hfaith
    have hact : Rack.act' (zmodCore (m := 4) 0) = Rack.act' (zmodCore (m := 4) 2) := by
      ext z; revert z; decide
    exact (by decide : zmodCore (m := 4) 0 ≠ zmodCore 2) (hfaith hact)
  · rw [pow_one]; ext z; revert z; decide
  · intro hinv
    have h := hinv heisB heisA
    have hne : (heisB : Quandle.Conj Heis3) ◃ ((heisB : Quandle.Conj Heis3) ◃ heisA) ≠ heisA := by decide
    exact hne h
  · -- Injectivity of `psi` on `Quandle.Conj Heis3` via explicit left inverse `(u, v) ↦ (v ◃⁻¹ u, u ◃⁻¹ v)`.
    have hleft : ∀ x y : Quandle.Conj Heis3, (x ◃ y) ◃⁻¹ (y ◃ x) = x := by
      intro x y
      change (x * y * x⁻¹)⁻¹ * (y * x * y⁻¹) * (x * y * x⁻¹) = x
      ext <;> simp only [heis3_mul_def, heis3_inv_def] <;> ring
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ hpq
    have h1 : x2 ◃ x1 = y2 ◃ y1 := congrArg Prod.fst hpq
    have h2 : x1 ◃ x2 = y1 ◃ y2 := congrArg Prod.snd hpq
    exact Prod.ext
      (by rw [← hleft x1 x2, ← hleft y1 y2, h1, h2])
      (by rw [← hleft x2 x1, ← hleft y2 y1, h1, h2])
  · -- Surjectivity of `psi` on `Quandle.Conj Heis3` via explicit right inverse `(u, v) ↦ (v ◃⁻¹ u, u ◃⁻¹ v)`.
    have hright : ∀ u v : Quandle.Conj Heis3, (u ◃⁻¹ v) ◃ (v ◃⁻¹ u) = u := by
      intro u v
      change (u⁻¹ * v * u) * (v⁻¹ * u * v) * (u⁻¹ * v * u)⁻¹ = u
      ext <;> simp only [heis3_mul_def, heis3_inv_def] <;> ring
    intro ⟨u, v⟩
    exact ⟨(v ◃⁻¹ u, u ◃⁻¹ v), Prod.ext (hright u v) (hright v u)⟩
  · apply no_diag_collapse_all_k
    intro x y h
    change y * x * y⁻¹ = x * y * x⁻¹ at h
    have ha : x.a = y.a := by
      have := congrArg Heis3.a h; simp only [heis3_mul_def, heis3_inv_def] at this; ring_nf at this; exact this
    have hb : x.b = y.b := by
      have := congrArg Heis3.b h; simp only [heis3_mul_def, heis3_inv_def] at this; ring_nf at this; exact this
    have hc : x.c = y.c := by
      have := congrArg Heis3.c h; simp only [heis3_mul_def, heis3_inv_def] at this
      rw [ha, hb] at this
      have hsub : (y.c + y.a * y.b - y.c + y.c + y.a * (-y.b) + y.a * y.b) -
          (y.c + y.a * y.b - y.c + y.c + y.a * (-y.b) + y.a * y.b) = 0 := by ring
      have := congrArg (fun z : ZMod 3 => z - (y.a * y.b + (y.a + y.a) * -y.b + y.a * y.b)) this
      ring_nf at this; exact this
    exact Heis3.ext ha hb hc
  · intro hinv
    have h := hinv (S4ThreeCycle.mk 2) (S4ThreeCycle.mk 0)
    have hne : (S4ThreeCycle.mk 2) ◃ ((S4ThreeCycle.mk 2) ◃ (S4ThreeCycle.mk 0)) ≠ S4ThreeCycle.mk 0 := by decide
    exact hne h
  · intro hinj
    have hcoll : psi (S4ThreeCycle.mk 0, S4ThreeCycle.mk 5) = psi (S4ThreeCycle.mk 7, S4ThreeCycle.mk 6) := by decide
    have heq := hinj hcoll
    exact (by decide : (S4ThreeCycle.mk 0, S4ThreeCycle.mk 5) ≠ (S4ThreeCycle.mk 7, S4ThreeCycle.mk 6)) heq
  · apply no_diag_collapse_all_k
    intro x y h; revert x y h; decide

/-! ### 7.4 Non-Kei 1-Step Alexander Quandle `(ℤ/5ℤ, 3(x + y) mod 5)` Degeneration (M9d) -/

/-- Non-involutory Alexander quandle `Alex5` on `Fin 5` (`≅ ZMod 5`) with symmetric action
`y ◃ x = 3 * (x + y) mod 5`. -/
@[ext]
structure Alex5 where
  val : Fin 5
deriving DecidableEq

instance : Fintype Alex5 :=
  Fintype.ofEquiv (Fin 5) ⟨Alex5.mk, Alex5.val, fun _ => rfl, fun _ => rfl⟩

def alex5Op (x y : Fin 5) : Fin 5 :=
  ⟨(3 * (x.val + y.val)) % 5, Nat.mod_lt _ (by omega)⟩

instance alex5Quandle : Quandle Alex5 where
  act y x := ⟨alex5Op x.val y.val⟩
  invAct y x := ⟨⟨(2 * x.val.val + (5 - y.val.val)) % 5, Nat.mod_lt _ (by omega)⟩⟩
  self_distrib := fun {x y z} => by revert x y z; decide
  left_inv := fun {x y} => by revert x y; decide
  right_inv := fun {x y} => by revert x y; decide
  fix := fun {x} => by revert x; decide

lemma alex5Op_comm (x y : Fin 5) : alex5Op x y = alex5Op y x := by
  revert x y; decide

lemma alex5_act_val (y x : Alex5) : (y ◃ x).val = alex5Op x.val y.val := rfl

/-- Exact `P_3` basin predicate on `Alex5` (`45 / 125` states). -/
def isAlex5P3Basin (s : Fin 3 → Alex5) : Bool :=
  decide ((s 0 = s 1 ∧ s 1 = s 2) ∨ (s 2).val = alex5Op (s 0).val (s 1).val ∨
    (s 0).val = alex5Op (s 1).val (s 2).val)

/-- Affine-normalized trapped orbits on `Alex5` over `P_4` (`7` orbits = `140 / 625` trapped). -/
def isAlex5P4TrappedNorm (b c d : ℕ) : Bool :=
  match b, c, d with
  | 0, 0, 1 => true
  | 0, 1, 1 => true
  | 0, 1, 3 => true
  | 1, 1, 1 => true
  | 1, 1, 2 => true
  | 1, 3, 4 => true
  | 1, 4, 4 => true
  | _, _, _ => false

def invMod5 (k : ℕ) : ℕ :=
  match k % 5 with
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 4
  | _ => 0

def isAlex5P4Trapped4 (a b c d : Fin 5) : Bool :=
  let b1 := (b.val + 5 - a.val) % 5
  let c1 := (c.val + 5 - a.val) % 5
  let d1 := (d.val + 5 - a.val) % 5
  let first := if b1 != 0 then b1 else if c1 != 0 then c1 else d1
  if first == 0 then false
  else
    let s := invMod5 first
    isAlex5P4TrappedNorm ((s * b1) % 5) ((s * c1) % 5) ((s * d1) % 5)

def alex5SolveNorm (b c d : ℕ) : List (Fin 3) :=
  match b, c, d with
  | 0, 1, 0 => [1, 2, 0]
  | 0, 1, 2 => [1, 2, 1, 2, 0]
  | 0, 1, 4 => [2]
  | 1, 0, 0 => [1, 2, 0]
  | 1, 0, 1 => [2, 0]
  | 1, 0, 2 => [1, 2, 1, 2, 0]
  | 1, 0, 3 => [0, 1, 0, 2]
  | 1, 0, 4 => [1, 0, 1, 0, 2]
  | 1, 1, 0 => [2, 0]
  | 1, 1, 3 => [0, 1, 0, 2]
  | 1, 1, 4 => [2, 1, 2, 0]
  | 1, 2, 0 => [1, 2, 0]
  | 1, 2, 1 => [1, 2, 1, 2, 0]
  | 1, 2, 2 => [1, 0, 1, 0, 2]
  | 1, 2, 3 => [2, 1, 2, 0]
  | 1, 2, 4 => [2, 0]
  | 1, 3, 0 => [1, 2, 0]
  | 1, 3, 1 => [1, 0, 1, 0, 2]
  | 1, 3, 2 => [2, 1, 2, 0]
  | 1, 3, 3 => [0]
  | 1, 4, 0 => [1]
  | 1, 4, 1 => [2, 1, 2, 0]
  | 1, 4, 2 => [2, 0]
  | 1, 4, 3 => [0, 1, 0, 2]
  | _, _, _ => []

def alex5P4Solve (a b c d : Fin 5) : List (Fin 3) :=
  let b1 := (b.val + 5 - a.val) % 5
  let c1 := (c.val + 5 - a.val) % 5
  let d1 := (d.val + 5 - a.val) % 5
  let first := if b1 != 0 then b1 else if c1 != 0 then c1 else d1
  if first == 0 then []
  else
    let s := invMod5 first
    alex5SolveNorm ((s * b1) % 5) ((s * c1) % 5) ((s * d1) % 5)

def alex5P4Step (e : Fin 3) (st : Fin 5 × Fin 5 × Fin 5 × Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let (a, b, c, d) := st
  match e with
  | ⟨0, _⟩ => let z := alex5Op a b; (z, z, c, d)
  | ⟨1, _⟩ => let z := alex5Op b c; (a, z, z, d)
  | ⟨2, _⟩ => let z := alex5Op c d; (a, b, z, z)

def alex5P4Apply : List (Fin 3) → (Fin 5 × Fin 5 × Fin 5 × Fin 5) → (Fin 5 × Fin 5 × Fin 5 × Fin 5)
  | [], st => st
  | e :: es, st => alex5P4Apply es (alex5P4Step e st)

def alex5Edge (e : Fin 3) : Fin 4 × Fin 4 :=
  match e with
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 3)

lemma alex5P4_step_inv : ∀ a b c d : Fin 5,
    isAlex5P4Trapped4 a b c d = true →
    isAlex5P4Trapped4 (alex5Op a b) (alex5Op a b) c d = true ∧
    isAlex5P4Trapped4 a (alex5Op b c) (alex5Op b c) d = true ∧
    isAlex5P4Trapped4 a b (alex5Op c d) (alex5Op c d) = true := by
  decide

lemma alex5P4_solve_sound : ∀ a b c d : Fin 5,
    isAlex5P4Trapped4 a b c d = false →
    let res := alex5P4Apply (alex5P4Solve a b c d) (a, b, c, d)
    res.1 = res.2.1 ∧ res.2.1 = res.2.2.1 ∧ res.2.2.1 = res.2.2.2 := by
  decide

lemma alex5P4_trapped_not_mono : ∀ a : Fin 5, isAlex5P4Trapped4 a a a a = false := by
  decide

lemma alex5P4_apply_sound (es : List (Fin 3)) (s : Fin 4 → Alex5) :
    Reachable path4Graph s (applyEdges (es.map alex5Edge) s) ∧
    (let t := applyEdges (es.map alex5Edge) s
     ((t 0).val, (t 1).val, (t 2).val, (t 3).val) =
       alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)) := by
  induction es generalizing s with
  | nil => exact ⟨Reachable.refl s, rfl⟩
  | cons e rest ih =>
    have hadj : path4Graph.Adj (alex5Edge e).1 (alex5Edge e).2 := by
      fin_cases e
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hstep : ((edgeStep (alex5Edge e) s 0).val, (edgeStep (alex5Edge e) s 1).val,
        (edgeStep (alex5Edge e) s 2).val, (edgeStep (alex5Edge e) s 3).val) =
        alex5P4Step e ((s 0).val, (s 1).val, (s 2).val, (s 3).val) := by
      fin_cases e
      · simp [alex5Edge, edgeStep, alex5P4Step, alex5_act_val, alex5Op_comm]
      · simp [alex5Edge, edgeStep, alex5P4Step, alex5_act_val, alex5Op_comm]
      · simp [alex5Edge, edgeStep, alex5P4Step, alex5_act_val, alex5Op_comm]
    rcases ih (edgeStep (alex5Edge e) s) with ⟨hr, hval⟩
    refine ⟨Reachable.step hadj hr, ?_⟩
    simp only [List.map_cons, applyEdges, alex5P4Apply]
    rw [hval, hstep]

lemma alex5P4_trapped_step {s : Fin 4 → Alex5} {u v : Fin 4}
    (hadj : path4Graph.Adj u v)
    (ht : isAlex5P4Trapped4 (s 0).val (s 1).val (s 2).val (s 3).val = true) :
    isAlex5P4Trapped4 (edgeStep (u, v) s 0).val (edgeStep (u, v) s 1).val
      (edgeStep (u, v) s 2).val (edgeStep (u, v) s 3).val = true := by
  have hinv := alex5P4_step_inv (s 0).val (s 1).val (s 2).val (s 3).val ht
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 1).val (s 0).val] using hinv.1
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 1).val (s 0).val] using hinv.1
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 2).val (s 1).val] using hinv.2.1
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 2).val (s 1).val] using hinv.2.1
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 3).val (s 2).val] using hinv.2.2
  · simpa [edgeStep, alex5_act_val, alex5Op_comm (s 3).val (s 2).val] using hinv.2.2

lemma alex5P4_trapped_reachable {s t : Fin 4 → Alex5}
    (hr : Reachable path4Graph s t)
    (ht : isAlex5P4Trapped4 (s 0).val (s 1).val (s 2).val (s 3).val = true) :
    isAlex5P4Trapped4 (t 0).val (t 1).val (t 2).val (t 3).val = true := by
  induction hr with
  | refl _ => exact ht
  | step hadj _ ih => exact ih (alex5P4_trapped_step hadj ht)

lemma alex5P3_basin_iff (s : Fin 3 → Alex5) :
    ReachesConsensus path3Graph s ↔ isAlex5P3Basin s = true := by
  constructor
  · intro ⟨t, hr, hcons⟩
    -- Prove by induction on `hr` that `isAlex5P3Basin = false` is invariant under `path3Graph` steps!
    by_contra hnb
    have hf : isAlex5P3Basin s = false := Bool.eq_false_iff.mpr hnb
    have hstep : ∀ (x : Fin 3 → Alex5) (u v : Fin 3), path3Graph.Adj u v →
        isAlex5P3Basin x = false → isAlex5P3Basin (edgeStep (u, v) x) = false := by
      intro x u v hadj hx
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hc : ∀ a b c : Fin 5,
            isAlex5P3Basin (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5) = false →
            isAlex5P3Basin (edgeStep (0, 1) (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5)) = false := by decide
        have heq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
        rw [heq] at hx ⊢; exact hc (x 0).val (x 1).val (x 2).val hx
      · have hc : ∀ a b c : Fin 5,
            isAlex5P3Basin (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5) = false →
            isAlex5P3Basin (edgeStep (1, 0) (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5)) = false := by decide
        have heq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
        rw [heq] at hx ⊢; exact hc (x 0).val (x 1).val (x 2).val hx
      · have hc : ∀ a b c : Fin 5,
            isAlex5P3Basin (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5) = false →
            isAlex5P3Basin (edgeStep (1, 2) (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5)) = false := by decide
        have heq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
        rw [heq] at hx ⊢; exact hc (x 0).val (x 1).val (x 2).val hx
      · have hc : ∀ a b c : Fin 5,
            isAlex5P3Basin (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5) = false →
            isAlex5P3Basin (edgeStep (2, 1) (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → Alex5)) = false := by decide
        have heq : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
        rw [heq] at hx ⊢; exact hc (x 0).val (x 1).val (x 2).val hx
    have hft : isAlex5P3Basin t = false := by
      clear hnb hcons
      induction hr with
      | refl _ => exact hf
      | step hadj _ ih => exact ih (hstep _ _ _ hadj hf)
    have ht_true : isAlex5P3Basin t = true := by
      simp [isAlex5P3Basin, hcons 0 1, hcons 1 2]
    rw [ht_true] at hft; exact Bool.noConfusion hft
  · intro hb
    simp only [isAlex5P3Basin, decide_eq_true_eq] at hb
    rcases hb with ⟨h01, h12⟩ | h2 | h0
    · exact ⟨s, Reachable.refl s, fun u v => by fin_cases u <;> fin_cases v <;> simp [h01, h12]⟩
    · refine ⟨edgeStep (0, 1) s, Reachable.step (Or.inl ⟨rfl, rfl⟩) (Reachable.refl _), fun u v => ?_⟩
      have h2' : s 2 = ⟨alex5Op (s 0).val (s 1).val⟩ := Alex5.ext h2
      have hcomm : s 0 ◃ s 1 = s 1 ◃ s 0 := Alex5.ext (alex5Op_comm (s 1).val (s 0).val)
      have h2'' : s 2 = s 1 ◃ s 0 := h2'
      fin_cases u <;> fin_cases v <;> simp [edgeStep, h2'', hcomm]
    · refine ⟨edgeStep (1, 2) s, Reachable.step (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Reachable.refl _), fun u v => ?_⟩
      have h0' : s 0 = ⟨alex5Op (s 1).val (s 2).val⟩ := Alex5.ext h0
      have hcomm : s 1 ◃ s 2 = s 2 ◃ s 1 := Alex5.ext (alex5Op_comm (s 2).val (s 1).val)
      have h0'' : s 0 = s 2 ◃ s 1 := h0'
      fin_cases u <;> fin_cases v <;> simp [edgeStep, h0'', hcomm]

lemma alex5P4_basin_iff (s : Fin 4 → Alex5) :
    ReachesConsensus path4Graph s ↔ isAlex5P4Trapped4 (s 0).val (s 1).val (s 2).val (s 3).val = false := by
  constructor
  · intro ⟨t, hr, hcons⟩
    cases ht : isAlex5P4Trapped4 (s 0).val (s 1).val (s 2).val (s 3).val
    · rfl
    · have htr := alex5P4_trapped_reachable hr ht
      rw [hcons 1 0, hcons 2 0, hcons 3 0, alex5P4_trapped_not_mono] at htr
      exact Bool.noConfusion htr
  · intro hf
    let es := alex5P4Solve (s 0).val (s 1).val (s 2).val (s 3).val
    rcases alex5P4_apply_sound es s with ⟨hr, hval⟩
    have hsnd := alex5P4_solve_sound (s 0).val (s 1).val (s 2).val (s 3).val hf
    change (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).1 =
        (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).2.1 ∧
      (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).2.1 =
        (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).2.2.1 ∧
      (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).2.2.1 =
        (alex5P4Apply es ((s 0).val, (s 1).val, (s 2).val, (s 3).val)).2.2.2 at hsnd
    rw [← hval] at hsnd
    obtain ⟨h01, h12, h23⟩ := hsnd
    refine ⟨applyEdges (es.map alex5Edge) s, hr, fun u v => ?_⟩
    have h01' : applyEdges (es.map alex5Edge) s 0 = applyEdges (es.map alex5Edge) s 1 := Alex5.ext h01
    have h12' : applyEdges (es.map alex5Edge) s 1 = applyEdges (es.map alex5Edge) s 2 := Alex5.ext h12
    have h23' : applyEdges (es.map alex5Edge) s 2 = applyEdges (es.map alex5Edge) s 3 := Alex5.ext h23
    fin_cases u <;> fin_cases v <;> simp [h01', h12', h23']

open Classical in
/-- **Main Theorem M9d (`non_kei_alexander_mod5_degeneration`)**:
Sharp degeneration of the `ν(Γ) ≥ 2` global consensus theorem (`M6`) once involutivity is dropped
while keeping 1-step pairwise collapse (`Alex5 = (ℤ/5ℤ, 3(x + y) mod 5)`):
1. `Alex5` is a non-involutory Mathlib `Quandle` (`¬ Rack.IsInvolutory Alex5`) that STILL achieves
   100% 1-step pairwise collapse (`∀ x y, (psi (x, y)).1 = (psi (x, y)).2`);
2. On `P_3`, the exact consensus basin size is `45 / 125` (trapped witness `(0, 0, 1)`);
3. On `P_4` (`ν(P_4) = 2`, `4 % 3 ≠ 0`), global consensus STILL FAILS: the exact consensus basin
   size is `485 / 625` (`140 / 625` trapped states across 7 affine orbits, witness `(0, 0, 0, 1)`). -/
theorem non_kei_alexander_mod5_degeneration :
    (¬ Rack.IsInvolutory Alex5 ∧ ∀ x y : Alex5, (psi (x, y)).1 = (psi (x, y)).2) ∧
    (Fintype.card { s : Fin 3 → Alex5 // ReachesConsensus path3Graph s } = 45 ∧
     ¬ ReachesConsensus path3Graph (![⟨0⟩, ⟨0⟩, ⟨1⟩] : Fin 3 → Alex5)) ∧
    (Fintype.card { s : Fin 4 → Alex5 // ReachesConsensus path4Graph s } = 485 ∧
     ¬ ReachesConsensus path4Graph (![⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩] : Fin 4 → Alex5)) := by
  classical
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hinv
    have h := hinv (Alex5.mk 1) (Alex5.mk 0)
    have hne : (Alex5.mk 1) ◃ ((Alex5.mk 1) ◃ (Alex5.mk 0)) ≠ Alex5.mk 0 := by decide
    exact hne h
  · intro x y; revert x y; decide
  · have hcongr : Fintype.card { s : Fin 3 → Alex5 // ReachesConsensus path3Graph s } =
        Fintype.card { t : Fin 5 × Fin 5 × Fin 5 //
          isAlex5P3Basin (![⟨t.1⟩, ⟨t.2.1⟩, ⟨t.2.2⟩] : Fin 3 → Alex5) = true } := by
      refine Fintype.card_congr
        { toFun := fun ⟨s, hs⟩ => ⟨((s 0).val, (s 1).val, (s 2).val), by
            have heq : (![⟨(s 0).val⟩, ⟨(s 1).val⟩, ⟨(s 2).val⟩] : Fin 3 → Alex5) = s := by
              funext i; fin_cases i <;> rfl
            rw [heq]; exact (alex5P3_basin_iff s).mp hs⟩
          invFun := fun ⟨t, ht⟩ => ⟨![⟨t.1⟩, ⟨t.2.1⟩, ⟨t.2.2⟩], (alex5P3_basin_iff _).mpr ht⟩
          left_inv := fun ⟨s, _⟩ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    rw [hcongr, Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _]
    decide
  · intro hrc
    have hb := (alex5P3_basin_iff (![⟨0⟩, ⟨0⟩, ⟨1⟩] : Fin 3 → Alex5)).mp hrc
    revert hb; decide
  · have hcongr : Fintype.card { s : Fin 4 → Alex5 // ReachesConsensus path4Graph s } =
        Fintype.card { t : Fin 5 × Fin 5 × Fin 5 × Fin 5 //
          isAlex5P4Trapped4 t.1 t.2.1 t.2.2.1 t.2.2.2 = false } := by
      refine Fintype.card_congr
        { toFun := fun ⟨s, hs⟩ => ⟨((s 0).val, (s 1).val, (s 2).val, (s 3).val),
            (alex5P4_basin_iff s).mp hs⟩
          invFun := fun ⟨t, ht⟩ => ⟨![⟨t.1⟩, ⟨t.2.1⟩, ⟨t.2.2.1⟩, ⟨t.2.2.2⟩],
            (alex5P4_basin_iff _).mpr ht⟩
          left_inv := fun ⟨s, _⟩ => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    rw [hcongr, Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _,
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _]
    decide
  · intro hrc
    have hb := (alex5P4_basin_iff (![⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩] : Fin 4 → Alex5)).mp hrc
    revert hb; decide

end KeiGossipConsensus
