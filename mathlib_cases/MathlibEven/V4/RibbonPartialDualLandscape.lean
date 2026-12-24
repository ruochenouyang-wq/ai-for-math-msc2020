module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Partial-Dual Euler-Genus Optimization Landscapes on Ribbon Graphs (`57M15 → 05C10 / 90C27`)

Mathlib-native v4.0 module (`R25`, Case `57-1`; Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
formalizing all 10 core theorems (`M1`–`M10`):
1. (`M1`) 4-flag ribbon-graph model, Chmutov partial-duality involutivity, component invariance,
   complement symmetry `γ(G^{Aᶜ}) = γ(G^A)`, and orientability preservation
   (`partialDual_involutive_and_preserves_orientable`);
2. (`M2`) Constructive Euler formula on finite combinatorial maps: orientable Euler genus is
   nonnegative and even (`eulerGenus_nonneg_and_even_of_orientable`);
3. (`M3`) Single-edge partial-dual trichotomy `Δγ ∈ {-2, 0, +2}` (Chmutov / Ellis-Monaghan–Moffatt)
   and exact strict 1-opt local-minimum characterization `loopless ∧ dual-loopless`
   (`single_flip_delta_trichotomy_and_strict_local_min_iff`);
4. (`M4`) Exact low-edge-count barrier threshold `m ≤ 3` (no non-global weak or strict 1-opt minimum)
   (`no_non_global_min_le_3`);
5. (`M5`) Sharp `r = 1` boundary `C_4 = K_{2,2}`: weak non-global 1-opt trap at `γ = 2`, NOT strict
   (`C4_weak_trap_not_strict`);
6. (`M6`) Minimal strict non-global 1-opt trap `D_6` (`m = 6`, exact layers `k = 1, 2, 3`, `ρ = 3`)
   (`D6_strict_non_global_min_and_layers`);
7. (`M7`) Universal parametric closed-form `(v, f, γ)` & unique planar partial duals of `K_{2, k}`
   for ALL `k ≥ 2` (`K2_2r_unique_planar_duals`);
8. (`M8`) Universal parametric linear escape radius `ρ = 2r = |E|/2` and strict `+2` 1-opt barrier
   on `G_r = (K_{2,2r})^{A_r}` for ALL `r ≥ 2` (`K2_2r_linear_escape_radius`);
9. (`M9`) Vertex 1-sum partial-dual genus additivity and `t`-fold genus amplification `G_r^{\vee t}`
   (`one_sum_genus_additive_and_amplification`);
10. (`M10`) Refutation of Dress–Wenzel valuated `Δ`-matroid / Murota jump M-convexity for BOTH
    `+γ_G` and `-γ_G`, plus non-orientable Möbius parity (`γ = 1`) and single `m = 3`
    5-value jump spectrum `{-2, -1, 0, +1, +2}`
    (`valuated_delta_matroid_failure_and_nonorientable_boundary`).
-/

namespace RibbonPartialDualLandscape

open Finset
open scoped Classical

/-! ============================================================================
    SECTION 1: 4-FLAG RIBBON GRAPHS, PARTIAL DUALITY & ORBIT COUNTING
    ============================================================================ -/

/-- The 4-flag set of an `m`-edge ribbon graph: each edge `e : Fin m` carries 4 flags `(e, q)`. -/
abbrev Flag (m : ℕ) := Fin m × Fin 4

/-- Quarter-flag swap `0 ↔ 1, 2 ↔ 3` (moving along the side of an edge across its endpoints). -/
def qSwap0 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨1, by omega⟩
    | ⟨1, _⟩ => ⟨0, by omega⟩
    | ⟨2, _⟩ => ⟨3, by omega⟩
    | ⟨3, _⟩ => ⟨2, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Quarter-flag swap `0 ↔ 2, 1 ↔ 3` (crossing the width of an edge between its two sides). -/
def qSwap2 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨3, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨1, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by omega⟩
    | ⟨1, _⟩ => ⟨3, by omega⟩
    | ⟨2, _⟩ => ⟨0, by omega⟩
    | ⟨3, _⟩ => ⟨1, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Quarter-flag swap `1 ↔ 2` fixing `0, 3` (conjugating `qSwap0` and `qSwap2` for partial dual). -/
def qSwap12 : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩
  invFun
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨3, by omega⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Canonical edge-length involution `τ₀` on `Flag m`. -/
def tau0 (m : ℕ) : Equiv.Perm (Flag m) :=
  Equiv.prodCongr (Equiv.refl (Fin m)) qSwap0

/-- Canonical edge-width involution `τ₂` on `Flag m`. -/
def tau2 (m : ℕ) : Equiv.Perm (Flag m) :=
  Equiv.prodCongr (Equiv.refl (Fin m)) qSwap2

/-- Partial-duality conjugation involution `swap12 A` on `Flag m`: swaps `1 ↔ 2` on edges `e ∈ A`. -/
def swap12 {m : ℕ} (A : Finset (Fin m)) : Equiv.Perm (Flag m) where
  toFun x := if x.1 ∈ A then (x.1, qSwap12 x.2) else x
  invFun x := if x.1 ∈ A then (x.1, qSwap12 x.2) else x
  left_inv x := by
    rcases x with ⟨e, q⟩
    by_cases h : e ∈ A
    · simp only [h, ite_true]
      apply Prod.ext
      · rfl
      · change qSwap12 (qSwap12 q) = q; fin_cases q <;> rfl
    · simp [h]
  right_inv x := by
    rcases x with ⟨e, q⟩
    by_cases h : e ∈ A
    · simp only [h, ite_true]
      apply Prod.ext
      · rfl
      · change qSwap12 (qSwap12 q) = q; fin_cases q <;> rfl
    · simp [h]

theorem tau0_sq (m : ℕ) : tau0 m * tau0 m = 1 := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · rfl
  · change qSwap0 (qSwap0 q) = q; fin_cases q <;> rfl

theorem tau2_sq (m : ℕ) : tau2 m * tau2 m = 1 := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · rfl
  · change qSwap2 (qSwap2 q) = q; fin_cases q <;> rfl

theorem tau0_comm_tau2 (m : ℕ) : tau0 m * tau2 m = tau2 m * tau0 m := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · rfl
  · change qSwap0 (qSwap2 q) = qSwap2 (qSwap0 q); fin_cases q <;> rfl

theorem swap12_sq {m : ℕ} (A : Finset (Fin m)) : swap12 A * swap12 A = 1 := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, swap12, Equiv.coe_fn_mk]
    by_cases h : e ∈ A <;> simp [h]
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, swap12, Equiv.coe_fn_mk]
    by_cases h : e ∈ A
    · simp only [h, ite_true]; fin_cases q <;> rfl
    · simp [h]

theorem swap12_empty (m : ℕ) : swap12 (∅ : Finset (Fin m)) = 1 := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; simp [swap12]

theorem swap12_mul {m : ℕ} (A B : Finset (Fin m)) :
    swap12 B * swap12 A = swap12 (symmDiff A B) := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · simp only [Equiv.Perm.mul_apply, swap12, Equiv.coe_fn_mk]
    by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB, Finset.mem_symmDiff]
  · simp only [Equiv.Perm.mul_apply, swap12, Equiv.coe_fn_mk]
    by_cases hA : e ∈ A <;> by_cases hB : e ∈ B
    · have hAB : e ∉ symmDiff A B := by simp [Finset.mem_symmDiff, hA, hB]
      simp only [hA, hB, hAB, ite_true, ite_false]
      change qSwap12 (qSwap12 q) = q; fin_cases q <;> rfl
    · have hAB : e ∈ symmDiff A B := by simp [Finset.mem_symmDiff, hA, hB]
      simp [hA, hB, hAB]
    · have hAB : e ∈ symmDiff A B := by simp [Finset.mem_symmDiff, hA, hB]
      simp [hA, hB, hAB]
    · have hAB : e ∉ symmDiff A B := by simp [Finset.mem_symmDiff, hA, hB]
      simp [hA, hB, hAB]

theorem swap12_univ_conj_tau0 (m : ℕ) :
    swap12 (Finset.univ : Finset (Fin m)) * tau0 m * swap12 (Finset.univ : Finset (Fin m)) = tau2 m := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · simp [swap12, tau0, tau2]
  · change (swap12 Finset.univ (tau0 m (swap12 Finset.univ (e, q)))).2 = (tau2 m (e, q)).2
    simp only [swap12, tau0, tau2, Finset.mem_univ, ite_true, Equiv.coe_fn_mk,
      Equiv.prodCongr_apply]
    fin_cases q <;> rfl

theorem swap12_univ_conj_tau2 (m : ℕ) :
    swap12 (Finset.univ : Finset (Fin m)) * tau2 m * swap12 (Finset.univ : Finset (Fin m)) = tau0 m := by
  apply Equiv.Perm.ext; rintro ⟨e, q⟩; apply Prod.ext
  · simp [swap12, tau0, tau2]
  · change (swap12 Finset.univ (tau2 m (swap12 Finset.univ (e, q)))).2 = (tau0 m (e, q)).2
    simp only [swap12, tau0, tau2, Finset.mem_univ, ite_true, Equiv.coe_fn_mk,
      Equiv.prodCongr_apply]
    fin_cases q <;> rfl

/-- A finite `m`-edge ribbon graph in the 4-flag involution model `(τ₀, τ₁, τ₂)`:
    `τ₀` and `τ₂` are canonical on `Flag m := Fin m × Fin 4`, and `τ₁` is an arbitrary
    fixed-point-free involution pairing corners around vertices. -/
@[ext]
structure RibbonGraph (m : ℕ) where
  tau1 : Equiv.Perm (Flag m)
  tau1_sq : tau1 * tau1 = 1
  tau1_fpf : ∀ x : Flag m, tau1 x ≠ x

/-- Chmutov partial dual `G^A` of a ribbon graph `G` with respect to edge subset `A ⊆ Fin m`. -/
def partialDual {m : ℕ} (G : RibbonGraph m) (A : Finset (Fin m)) : RibbonGraph m where
  tau1 := swap12 A * G.tau1 * swap12 A
  tau1_sq := by
    calc (swap12 A * G.tau1 * swap12 A) * (swap12 A * G.tau1 * swap12 A)
        = swap12 A * G.tau1 * (swap12 A * swap12 A) * G.tau1 * swap12 A := by group
      _ = swap12 A * (G.tau1 * G.tau1) * swap12 A := by rw [swap12_sq, mul_one]; group
      _ = swap12 A * swap12 A := by rw [G.tau1_sq, mul_one]
      _ = 1 := swap12_sq A
  tau1_fpf x heq := by
    have h1 : G.tau1 (swap12 A x) = swap12 A x := by
      have := congrArg (swap12 A) heq
      simp only [Equiv.Perm.mul_apply] at this
      have hsq : ∀ y, swap12 A (swap12 A y) = y := fun y => by
        have := Equiv.Perm.ext_iff.mp (swap12_sq A) y
        simpa [Equiv.Perm.mul_apply] using this
      rwa [hsq] at this
    exact G.tau1_fpf (swap12 A x) h1

/-- Simple graph on `α` generated by two involutions `f, g : Equiv.Perm α`. -/
def orbGraph2 {α : Type*} (f g : Equiv.Perm α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (y = f x ∨ y = g x ∨ x = f y ∨ x = g y)
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Simple graph on `α` generated by three involutions `f, g, h : Equiv.Perm α`. -/
def orbGraph3 {α : Type*} (f g h : Equiv.Perm α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (y = f x ∨ y = g x ∨ y = h x ∨ x = f y ∨ x = g y ∨ x = h y)
  symm := ⟨by
    rintro x y ⟨hne, hrel⟩
    refine ⟨hne.symm, ?_⟩
    rcases hrel with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (Or.inl h6))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertex graph on `Flag m`: orbits of `⟨τ₁, τ₂⟩`. -/
def vertexGraph {m : ℕ} (G : RibbonGraph m) : SimpleGraph (Flag m) :=
  orbGraph2 G.tau1 (tau2 m)

/-- Face graph on `Flag m`: orbits of `⟨τ₁, τ₀⟩`. -/
def faceGraph {m : ℕ} (G : RibbonGraph m) : SimpleGraph (Flag m) :=
  orbGraph2 G.tau1 (tau0 m)

/-- Component graph on `Flag m`: orbits of `⟨τ₁, τ₀, τ₂⟩`. -/
def compGraph {m : ℕ} (G : RibbonGraph m) : SimpleGraph (Flag m) :=
  orbGraph3 G.tau1 (tau0 m) (tau2 m)

/-- Number of vertices `v(G)` = number of `⟨τ₁, τ₂⟩`-orbits. -/
noncomputable def numVertices {m : ℕ} (G : RibbonGraph m) : ℕ :=
  Fintype.card (vertexGraph G).ConnectedComponent

/-- Number of faces (boundary components) `f(G)` = number of `⟨τ₁, τ₀⟩`-orbits. -/
noncomputable def numFaces {m : ℕ} (G : RibbonGraph m) : ℕ :=
  Fintype.card (faceGraph G).ConnectedComponent

/-- Number of connected components `c(G)` = number of `⟨τ₁, τ₀, τ₂⟩`-orbits. -/
noncomputable def numComponents {m : ℕ} (G : RibbonGraph m) : ℕ :=
  Fintype.card (compGraph G).ConnectedComponent

/-- Euler genus `γ(G) = 2c(G) - v(G) + m - f(G) ∈ ℤ`. -/
noncomputable def eulerGenus {m : ℕ} (G : RibbonGraph m) : ℤ :=
  2 * (numComponents G : ℤ) - (numVertices G : ℤ) + (m : ℤ) - (numFaces G : ℤ)

/-- Orientability: existence of a flag 2-coloring reversed by all three involutions `τ₀, τ₁, τ₂`. -/
def IsOrientable {m : ℕ} (G : RibbonGraph m) : Prop :=
  ∃ col : Flag m → Bool,
    (∀ x, col (tau0 m x) = !col x) ∧
    (∀ x, col (G.tau1 x) = !col x) ∧
    (∀ x, col (tau2 m x) = !col x)

/-- Helper: if two simple graphs have identical `Reachable` relations up to an equivalence `e`,
    they have the same number of connected components. -/
theorem card_connectedComponent_of_equiv {α β : Type*}
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    [Fintype G₁.ConnectedComponent] [Fintype G₂.ConnectedComponent] (e : α ≃ β)
    (hreach : ∀ x y, G₁.Reachable x y ↔ G₂.Reachable (e x) (e y)) :
    Fintype.card G₁.ConnectedComponent = Fintype.card G₂.ConnectedComponent := by
  refine Fintype.card_congr ?_
  exact
    { toFun := Quot.lift (fun x => G₂.connectedComponentMk (e x))
        (fun x y h => SimpleGraph.ConnectedComponent.eq.mpr ((hreach x y).mp h))
      invFun := Quot.lift (fun y => G₁.connectedComponentMk (e.symm y))
        (fun x y h => SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach (e.symm x) (e.symm y)).mpr (by simpa using h)))
      left_inv := fun c => c.ind (fun x => by
        change G₁.connectedComponentMk (e.symm (e x)) = G₁.connectedComponentMk x
        rw [Equiv.symm_apply_apply])
      right_inv := fun c => c.ind (fun y => by
        change G₂.connectedComponentMk (e (e.symm y)) = G₂.connectedComponentMk y
        rw [Equiv.apply_symm_apply]) }

theorem reachable_orbGraph2_of_apply {α : Type*} (f g : Equiv.Perm α) (x : α) :
    (orbGraph2 f g).Reachable x (f x) ∧ (orbGraph2 f g).Reachable x (g x) := by
  constructor
  · by_cases h : x = f x
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl rfl⟩
  · by_cases h : x = g x
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inr (Or.inl rfl)⟩

theorem reachable_orbGraph3_of_apply {α : Type*} (f g h : Equiv.Perm α) (x : α) :
    (orbGraph3 f g h).Reachable x (f x) ∧
    (orbGraph3 f g h).Reachable x (g x) ∧
    (orbGraph3 f g h).Reachable x (h x) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x = f x
    · rw [← hx]
    · exact SimpleGraph.Adj.reachable ⟨hx, Or.inl rfl⟩
  · by_cases hx : x = g x
    · rw [← hx]
    · exact SimpleGraph.Adj.reachable ⟨hx, Or.inr (Or.inl rfl)⟩
  · by_cases hx : x = h x
    · rw [← hx]
    · exact SimpleGraph.Adj.reachable ⟨hx, Or.inr (Or.inr (Or.inl rfl))⟩

theorem compGraph_reachable_same_edge {m : ℕ} (G : RibbonGraph m) (e : Fin m) (q₁ q₂ : Fin 4) :
    (compGraph G).Reachable (e, q₁) (e, q₂) := by
  have h0 : ∀ q : Fin 4, (compGraph G).Reachable (e, q) (e, qSwap0 q) := fun q =>
    (reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) (e, q)).2.1
  have h2 : ∀ q : Fin 4, (compGraph G).Reachable (e, q) (e, qSwap2 q) := fun q =>
    (reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) (e, q)).2.2
  have h0_to : ∀ q : Fin 4, (compGraph G).Reachable (e, 0) (e, q) := by
    intro q
    fin_cases q
    · exact SimpleGraph.Reachable.refl _
    · exact h0 0
    · exact h2 0
    · exact (h0 0).trans (h2 1)
  exact (h0_to q₁).symm.trans (h0_to q₂)

theorem compGraph_reachable_swap12 {m : ℕ} (G : RibbonGraph m) (A : Finset (Fin m)) (x : Flag m) :
    (compGraph G).Reachable x (swap12 A x) := by
  rcases x with ⟨e, q⟩
  by_cases h : e ∈ A
  · simp only [swap12, Equiv.coe_fn_mk, h, ite_true]
    exact compGraph_reachable_same_edge G e q (qSwap12 q)
  · simp only [swap12, Equiv.coe_fn_mk, h, ite_false]
    exact SimpleGraph.Reachable.refl _

theorem numComponents_partialDual {m : ℕ} (G : RibbonGraph m) (A : Finset (Fin m)) :
    numComponents (partialDual G A) = numComponents G := by
  unfold numComponents
  refine card_connectedComponent_of_equiv (swap12 A) (fun x y => ?_)
  have hsq : ∀ z, swap12 A (swap12 A z) = z := fun z => by
    have := Equiv.Perm.ext_iff.mp (swap12_sq A) z
    simpa [Equiv.Perm.mul_apply] using this
  have hfwd : ∀ (H : RibbonGraph m) (B : Finset (Fin m)) (u v : Flag m),
      (compGraph (partialDual H B)).Reachable u v →
      (compGraph H).Reachable (swap12 B u) (swap12 B v) := by
    intro H B u v hr
    have hsqB : ∀ z, swap12 B (swap12 B z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp (swap12_sq B) z
      simpa [Equiv.Perm.mul_apply] using this
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases hab with ⟨_, h1 | h2 | h3 | h4 | h5 | h6⟩
      · have : swap12 B b = H.tau1 (swap12 B a) := by
          rw [h1]; change swap12 B (swap12 B (H.tau1 (swap12 B a))) = H.tau1 (swap12 B a)
          rw [hsqB]
        rw [this]; exact (reachable_orbGraph3_of_apply H.tau1 (tau0 m) (tau2 m) _).1
      · have hsame : (swap12 B a).1 = (swap12 B b).1 := by
          rw [h2]; dsimp only [swap12, tau0, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply]
          split_ifs <;> rfl
        have hstep := compGraph_reachable_same_edge H (swap12 B a).1 (swap12 B a).2 (swap12 B b).2
        have hb_eq : ((swap12 B a).1, (swap12 B b).2) = swap12 B b := Prod.ext hsame rfl
        exact hb_eq ▸ hstep
      · have hsame : (swap12 B a).1 = (swap12 B b).1 := by
          rw [h3]; dsimp only [swap12, tau2, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply]
          split_ifs <;> rfl
        have hstep := compGraph_reachable_same_edge H (swap12 B a).1 (swap12 B a).2 (swap12 B b).2
        have hb_eq : ((swap12 B a).1, (swap12 B b).2) = swap12 B b := Prod.ext hsame rfl
        exact hb_eq ▸ hstep
      · have : swap12 B a = H.tau1 (swap12 B b) := by
          rw [h4]; change swap12 B (swap12 B (H.tau1 (swap12 B b))) = H.tau1 (swap12 B b)
          rw [hsqB]
        rw [this]; exact ((reachable_orbGraph3_of_apply H.tau1 (tau0 m) (tau2 m) _).1).symm
      · have hsame : (swap12 B a).1 = (swap12 B b).1 := by
          rw [h5]; dsimp only [swap12, tau0, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply]
          split_ifs <;> rfl
        have hstep := compGraph_reachable_same_edge H (swap12 B a).1 (swap12 B a).2 (swap12 B b).2
        have hb_eq : ((swap12 B a).1, (swap12 B b).2) = swap12 B b := Prod.ext hsame rfl
        exact hb_eq ▸ hstep
      · have hsame : (swap12 B a).1 = (swap12 B b).1 := by
          rw [h6]; dsimp only [swap12, tau2, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply]
          split_ifs <;> rfl
        have hstep := compGraph_reachable_same_edge H (swap12 B a).1 (swap12 B a).2 (swap12 B b).2
        have hb_eq : ((swap12 B a).1, (swap12 B b).2) = swap12 B b := Prod.ext hsame rfl
        exact hb_eq ▸ hstep
  constructor
  · exact hfwd G A x y
  · intro hr
    have hpd : partialDual (partialDual G A) A = G := by
      apply RibbonGraph.ext; dsimp only [partialDual]
      calc swap12 A * (swap12 A * G.tau1 * swap12 A) * swap12 A
          = (swap12 A * swap12 A) * G.tau1 * (swap12 A * swap12 A) := by group
        _ = G.tau1 := by rw [swap12_sq, one_mul, mul_one]
    have := hfwd (partialDual G A) A (swap12 A x) (swap12 A y) (by rwa [hpd])
    simpa [hsq] using this

theorem numVertices_fullDual {m : ℕ} (G : RibbonGraph m) :
    numVertices (partialDual G Finset.univ) = numFaces G := by
  unfold numVertices numFaces
  refine card_connectedComponent_of_equiv (swap12 (Finset.univ : Finset (Fin m))) (fun x y => ?_)
  have hsq : ∀ z, swap12 (Finset.univ : Finset (Fin m)) (swap12 Finset.univ z) = z := fun z => by
    have := Equiv.Perm.ext_iff.mp (swap12_sq (Finset.univ : Finset (Fin m))) z
    simpa [Equiv.Perm.mul_apply] using this
  have hconj2 : ∀ z, swap12 Finset.univ (tau2 m z) = tau0 m (swap12 Finset.univ z) := fun z => by
    have := Equiv.Perm.ext_iff.mp (swap12_univ_conj_tau2 m) (swap12 Finset.univ z)
    simpa [Equiv.Perm.mul_apply, hsq] using this
  have hconj0 : ∀ z, swap12 Finset.univ (tau0 m z) = tau2 m (swap12 Finset.univ z) := fun z => by
    have := Equiv.Perm.ext_iff.mp (swap12_univ_conj_tau0 m) (swap12 Finset.univ z)
    simpa [Equiv.Perm.mul_apply, hsq] using this
  constructor
  · intro hr; obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rcases hab with ⟨_, h1 | h2 | h3 | h4⟩
      · have : swap12 Finset.univ b = G.tau1 (swap12 Finset.univ a) := by
          rw [h1]; simp [partialDual, Equiv.Perm.mul_apply, hsq]
        rw [this]; exact (reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).1
      · rw [h2, hconj2]; exact (reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).2
      · have : swap12 Finset.univ a = G.tau1 (swap12 Finset.univ b) := by
          rw [h3]; simp [partialDual, Equiv.Perm.mul_apply, hsq]
        rw [this]; exact ((reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).1).symm
      · rw [h4, hconj2]; exact ((reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).2).symm
  · intro hr
    have hback : ∀ u v, (faceGraph G).Reachable u v →
        (vertexGraph (partialDual G Finset.univ)).Reachable
          (swap12 Finset.univ u) (swap12 Finset.univ v) := by
      intro u v hr'; obtain ⟨w'⟩ := hr'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases hab with ⟨_, h1 | h2 | h3 | h4⟩
        · have : swap12 Finset.univ b = (partialDual G Finset.univ).tau1 (swap12 Finset.univ a) := by
            rw [h1]; change swap12 Finset.univ (G.tau1 a) = swap12 Finset.univ (G.tau1 (swap12 Finset.univ (swap12 Finset.univ a)))
            rw [hsq]
          rw [this]; exact (reachable_orbGraph2_of_apply (partialDual G Finset.univ).tau1 (tau2 m) _).1
        · rw [h2, hconj0]; exact (reachable_orbGraph2_of_apply (partialDual G Finset.univ).tau1 (tau2 m) _).2
        · have : swap12 Finset.univ a = (partialDual G Finset.univ).tau1 (swap12 Finset.univ b) := by
            rw [h3]; change swap12 Finset.univ (G.tau1 b) = swap12 Finset.univ (G.tau1 (swap12 Finset.univ (swap12 Finset.univ b)))
            rw [hsq]
          rw [this]; exact ((reachable_orbGraph2_of_apply (partialDual G Finset.univ).tau1 (tau2 m) _).1).symm
        · rw [h4, hconj0]; exact ((reachable_orbGraph2_of_apply (partialDual G Finset.univ).tau1 (tau2 m) _).2).symm
    simpa [hsq] using hback _ _ hr

theorem numFaces_fullDual {m : ℕ} (G : RibbonGraph m) :
    numFaces (partialDual G Finset.univ) = numVertices G := by
  have hinv : partialDual (partialDual G Finset.univ) Finset.univ = G := by
    apply RibbonGraph.ext; dsimp only [partialDual]
    calc swap12 Finset.univ * (swap12 Finset.univ * G.tau1 * swap12 Finset.univ) * swap12 Finset.univ
        = (swap12 Finset.univ * swap12 Finset.univ) * G.tau1 * (swap12 Finset.univ * swap12 Finset.univ) := by group
      _ = G.tau1 := by rw [swap12_sq, one_mul, mul_one]
  have h := numVertices_fullDual (partialDual G Finset.univ)
  rw [hinv] at h
  exact h.symm

/-- **THEOREM 1 (`partialDual_involutive_and_preserves_orientable`)**:
    1. `partialDual G ∅ = G` and `partialDual (partialDual G A) B = partialDual G (symmDiff A B)`;
    2. Partial duality preserves connected components (`numComponents (partialDual G A) = numComponents G`);
    3. Full dual swaps vertices and faces (`numVertices (G^E) = numFaces G`, `numFaces (G^E) = numVertices G`),
       hence **complement symmetry**: `eulerGenus (partialDual G Aᶜ) = eulerGenus (partialDual G A)`;
    4. Partial duality preserves orientability (`IsOrientable (partialDual G A) ↔ IsOrientable G`). -/
theorem partialDual_involutive_and_preserves_orientable {m : ℕ} (G : RibbonGraph m) :
    (partialDual G ∅ = G) ∧
    (∀ A B : Finset (Fin m), partialDual (partialDual G A) B = partialDual G (symmDiff A B)) ∧
    (∀ A : Finset (Fin m), numComponents (partialDual G A) = numComponents G) ∧
    (numVertices (partialDual G Finset.univ) = numFaces G ∧
      numFaces (partialDual G Finset.univ) = numVertices G) ∧
    (∀ A : Finset (Fin m), eulerGenus (partialDual G Aᶜ) = eulerGenus (partialDual G A)) ∧
    (∀ A : Finset (Fin m), IsOrientable (partialDual G A) ↔ IsOrientable G) := by
  have hempty : partialDual G ∅ = G := by
    apply RibbonGraph.ext; simp [partialDual, swap12_empty]
  have hcomp : ∀ A B : Finset (Fin m),
      partialDual (partialDual G A) B = partialDual G (symmDiff A B) := by
    intro A B; apply RibbonGraph.ext
    dsimp only [partialDual]
    have h1 : swap12 B * (swap12 A * G.tau1 * swap12 A) * swap12 B =
        (swap12 B * swap12 A) * G.tau1 * (swap12 A * swap12 B) := by group
    have h2 : swap12 A * swap12 B = swap12 (symmDiff A B) := by
      rw [swap12_mul, symmDiff_comm]
    have h3 : swap12 B * swap12 A = swap12 (symmDiff A B) := swap12_mul A B
    rw [h1, h2, h3]
  have hcompl : ∀ A : Finset (Fin m), eulerGenus (partialDual G Aᶜ) = eulerGenus (partialDual G A) := by
    intro A
    have hsymm : symmDiff A Finset.univ = Aᶜ := by
      ext e; simp [Finset.mem_symmDiff]
    rw [← hsymm, ← hcomp A Finset.univ]
    unfold eulerGenus
    rw [numComponents_partialDual, numVertices_fullDual, numFaces_fullDual]
    ring
  have horient : ∀ A : Finset (Fin m), IsOrientable (partialDual G A) ↔ IsOrientable G := by
    have hcol_inv : ∀ (col : Flag m → Bool),
        (∀ x, col (tau0 m x) = !col x) → (∀ x, col (tau2 m x) = !col x) →
        ∀ (B : Finset (Fin m)) (x : Flag m), col (swap12 B x) = col x := by
      intro col h0 h2 B ⟨e, q⟩
      by_cases hB : e ∈ B
      · simp only [swap12, Equiv.coe_fn_mk, hB, ite_true]
        have h00 := h0 (e, 0)
        have h20 := h2 (e, 0)
        change col (e, 1) = !col (e, 0) at h00
        change col (e, 2) = !col (e, 0) at h20
        fin_cases q
        · rfl
        · change col (e, 2) = col (e, 1); rw [h00, h20]
        · change col (e, 1) = col (e, 2); rw [h00, h20]
        · rfl
      · simp [swap12, hB]
    intro A
    constructor
    · rintro ⟨col, h0, h1, h2⟩
      refine ⟨col, h0, fun x => ?_, h2⟩
      have hsq : swap12 A (swap12 A x) = x := by
        have := Equiv.Perm.ext_iff.mp (swap12_sq A) x
        simpa [Equiv.Perm.mul_apply] using this
      have h1' := h1 (swap12 A x)
      simp only [partialDual, Equiv.Perm.mul_apply, hsq] at h1'
      rw [hcol_inv col h0 h2 A (G.tau1 x), hcol_inv col h0 h2 A x] at h1'
      exact h1'
    · rintro ⟨col, h0, h1, h2⟩
      refine ⟨col, h0, fun x => ?_, h2⟩
      simp only [partialDual, Equiv.Perm.mul_apply]
      rw [hcol_inv col h0 h2 A, h1, hcol_inv col h0 h2 A]
  exact ⟨hempty, hcomp, numComponents_partialDual G,
    ⟨numVertices_fullDual G, numFaces_fullDual G⟩, hcompl, horient⟩

/-! ============================================================================
    SECTION 2: PERMUTATION CYCLE ALGEBRA (`numCycles_mul_swap`) & EULER FORMULA
    ============================================================================ -/

/-- Number of cycles of a permutation `π : Equiv.Perm α` via Mathlib `Equiv.Perm.SameCycle.setoid`. -/
noncomputable def numCycles {α : Type*} [Fintype α] (π : Equiv.Perm α) : ℕ :=
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid π))

/-- Conjugation preserves cycle count. -/
theorem numCycles_conj {α : Type*} [Fintype α] (π σ : Equiv.Perm α) :
    numCycles (σ * π * σ⁻¹) = numCycles π := by
  unfold numCycles
  refine Fintype.card_congr ?_
  have hsc : ∀ x y : α, (σ * π * σ⁻¹).SameCycle (σ x) (σ y) ↔ π.SameCycle x y := by
    intro x y
    constructor
    · intro h
      have h' := Equiv.Perm.SameCycle.conj (g := σ⁻¹) h
      have hmul : σ⁻¹ * (σ * π * σ⁻¹) * σ⁻¹⁻¹ = π := by group
      have hinv : ∀ z, σ⁻¹ (σ z) = z := Equiv.symm_apply_apply σ
      rw [hmul, hinv x, hinv y] at h'
      exact h'
    · exact Equiv.Perm.SameCycle.conj
  exact
    { toFun := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid π) (σ⁻¹ x))
        (fun x y (h : (σ * π * σ⁻¹).SameCycle x y) =>
          Quotient.sound ((hsc (σ⁻¹ x) (σ⁻¹ y)).mp (by simpa using h)))
      invFun := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid (σ * π * σ⁻¹)) (σ x))
        (fun x y (h : π.SameCycle x y) => Quotient.sound ((hsc x y).mpr h))
      left_inv := fun q => Quotient.inductionOn q (fun x => by simp)
      right_inv := fun q => Quotient.inductionOn q (fun x => by simp) }

/-- Helper: if `π.SameCycle a b` and `a ≠ b`, then multiplying `π` by `swap a b` separates `a` and `b`. -/
theorem not_sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {a b : α} (hab : a ≠ b) (h : π.SameCycle a b) :
    ¬ (π * Equiv.swap a b).SameCycle a b := by
  obtain ⟨k₀, hk₀⟩ := h.exists_nat_pow_eq
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (π ^ k) a = b := by
    cases k₀ with
    | zero => exact absurd (by simpa using hk₀) hab
    | succ k' => exact ⟨k' + 1, Nat.succ_pos _, hk₀⟩
  let k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ (π ^ k) a = b := Nat.find_spec hex
  have hk_min : ∀ j : ℕ, 1 ≤ j → j < k → (π ^ j) a ≠ b := fun j h1 hj heq =>
    Nat.find_min hex hj ⟨h1, heq⟩
  let S : Set α := { x | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ (π ^ j) a = x }
  have ha_not_S : a ∉ S := by
    rintro ⟨j, hj1, hjk, hja⟩
    by_cases hjeq : j = k
    · rw [hjeq, hk_spec.2] at hja; exact hab hja.symm
    · have hlt : k - j < k := by omega
      have hge1 : 1 ≤ k - j := by omega
      have hkj : (π ^ (k - j)) a = b := by
        have hadd : (k - j) + j = k := by omega
        calc (π ^ (k - j)) a = (π ^ (k - j)) ((π ^ j) a) := by rw [hja]
          _ = (π ^ ((k - j) + j)) a := by rw [pow_add]; rfl
          _ = (π ^ k) a := by rw [hadd]
          _ = b := hk_spec.2
      exact hk_min (k - j) hge1 hlt hkj
  have hb_S : b ∈ S := ⟨k, hk_spec.1, le_refl k, hk_spec.2⟩
  let π' := π * Equiv.swap a b
  have hS_inv : ∀ x ∈ S, π' x ∈ S := by
    rintro x ⟨j, hj1, hjk, rfl⟩
    have hxa : (π ^ j) a ≠ a := fun h => ha_not_S ⟨j, hj1, hjk, h⟩
    by_cases hxb : (π ^ j) a = b
    · refine ⟨1, le_refl 1, hk_spec.1, ?_⟩
      change π a = π (Equiv.swap a b ((π ^ j) a))
      rw [hxb, Equiv.swap_apply_right]
    · have hlt : j < k := by
        by_contra hge
        have heq : j = k := by omega
        exact hxb (heq ▸ hk_spec.2)
      refine ⟨j + 1, by omega, by omega, ?_⟩
      change (π ^ (j + 1)) a = π (Equiv.swap a b ((π ^ j) a))
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, pow_succ']; rfl
  have hS_pow : ∀ (n : ℕ) (x : α), x ∈ S → (π' ^ n) x ∈ S := by
    intro n; induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ']
      exact hS_inv _ (ih x hx)
  intro hsc
  obtain ⟨m, hm⟩ := hsc.symm.exists_nat_pow_eq
  have : a ∈ S := hm ▸ hS_pow m b hb_S
  exact ha_not_S this

/-- Helper: merging two distinct cycles of `π` via `Equiv.swap a b` reduces `numCycles` by 1. -/
theorem numCycles_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {a b : α} (hnot : ¬ π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  let π' := π * Equiv.swap a b
  have hab : a ≠ b := fun h => hnot (h ▸ Equiv.Perm.SameCycle.refl π a)
  have hstep_fwd : ∀ x : α,
      π.SameCycle x (π' x) ∨
      ((π.SameCycle x a ∨ π.SameCycle x b) ∧ (π.SameCycle (π' x) a ∨ π.SameCycle (π' x) b)) := by
    intro x
    by_cases hxa : x = a
    · right
      refine ⟨Or.inl (hxa ▸ Equiv.Perm.SameCycle.refl π a), Or.inr ?_⟩
      change π.SameCycle (π (Equiv.swap a b x)) b
      rw [hxa, Equiv.swap_apply_left]
      exact ⟨-1, by simp⟩
    · by_cases hxb : x = b
      · right
        refine ⟨Or.inr (hxb ▸ Equiv.Perm.SameCycle.refl π b), Or.inl ?_⟩
        change π.SameCycle (π (Equiv.swap a b x)) a
        rw [hxb, Equiv.swap_apply_right]
        exact ⟨-1, by simp⟩
      · left
        have : π' x = π x := by
          change π (Equiv.swap a b x) = π x
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [this]
        exact ⟨1, by simp⟩
  have hpow_avoid : ∀ (u v : α), ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → ¬ π.SameCycle u v →
      ∀ (y : α), π.SameCycle u y → ∃ n : ℕ, (π' ^ n) (π u) = y := by
    intro u v hpair huv y hy
    have hpu_u : π.SameCycle (π u) u := ⟨-1, by simp⟩
    have hsc' : π.SameCycle (π u) y := hpu_u.trans hy
    have hex_y : ∃ n : ℕ, (π ^ n) (π u) = y := hsc'.exists_nat_pow_eq
    let n := Nat.find hex_y
    have hn_eq : (π ^ n) (π u) = y := Nat.find_spec hex_y
    have hex_u : ∃ k : ℕ, (π ^ k) (π u) = u := hpu_u.exists_nat_pow_eq
    let ku := Nat.find hex_u
    have hku : (π ^ ku) (π u) = u := Nat.find_spec hex_u
    have hn_le : n ≤ ku := by
      by_contra hgt
      have hper : (π ^ (ku + 1)) (π u) = π u := by
        rw [pow_succ', Equiv.Perm.mul_apply]; exact congrArg π hku
      have hsub : (π ^ (n - (ku + 1))) (π u) = y := by
        have hadd : (n - (ku + 1)) + (ku + 1) = n := by omega
        calc (π ^ (n - (ku + 1))) (π u)
            = (π ^ (n - (ku + 1))) ((π ^ (ku + 1)) (π u)) := by rw [hper]
          _ = ((π ^ (n - (ku + 1))) * (π ^ (ku + 1))) (π u) := rfl
          _ = (π ^ ((n - (ku + 1)) + (ku + 1))) (π u) := by rw [← pow_add]
          _ = (π ^ n) (π u) := by rw [hadd]
          _ = y := hn_eq
      exact Nat.find_min hex_y (by omega : n - (ku + 1) < n) hsub
    have hagree : ∀ j : ℕ, j ≤ ku → (π' ^ j) (π u) = (π ^ j) (π u) := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hlt : j < ku := by omega
        have hne_u : (π ^ j) (π u) ≠ u := Nat.find_min hex_u hlt
        have hne_v : (π ^ j) (π u) ≠ v := by
          intro hv
          apply huv
          have h1 : π.SameCycle u (π u) := ⟨1, by simp⟩
          have h2 : π.SameCycle (π u) ((π ^ j) (π u)) := ⟨(j : ℤ), by simp⟩
          exact h1.trans (hv ▸ h2)
        have hne_ab : (π ^ j) (π u) ≠ a ∧ (π ^ j) (π u) ≠ b := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne_u, hne_v⟩
          · exact ⟨hne_v, hne_u⟩
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
        change π (Equiv.swap a b ((π ^ j) (π u))) = π ((π ^ j) (π u))
        rw [Equiv.swap_apply_of_ne_of_ne hne_ab.1 hne_ab.2]
    exact ⟨n, (hagree n hn_le).trans hn_eq⟩
  have hsc_ab : π'.SameCycle a b := by
    obtain ⟨n, hn⟩ := hpow_avoid a b (Or.inl ⟨rfl, rfl⟩) hnot a (Equiv.Perm.SameCycle.refl π a)
    have hstep_ba : π' b = π a := by
      change π (Equiv.swap a b b) = π a; rw [Equiv.swap_apply_right]
    have h1 : π'.SameCycle b (π a) := hstep_ba ▸ (⟨1, by simp⟩ : π'.SameCycle b (π' b))
    have h2 : π'.SameCycle (π a) a := ⟨(n : ℤ), by simpa using hn⟩
    exact (h1.trans h2).symm
  have hiff : ∀ x y : α, π'.SameCycle x y ↔
      π.SameCycle x y ∨ ((π.SameCycle x a ∨ π.SameCycle x b) ∧ (π.SameCycle y a ∨ π.SameCycle y b)) := by
    intro x y
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      suffices ∀ m : ℕ, π.SameCycle x ((π' ^ m) x) ∨
          ((π.SameCycle x a ∨ π.SameCycle x b) ∧
            (π.SameCycle ((π' ^ m) x) a ∨ π.SameCycle ((π' ^ m) x) b)) by
        simpa [hk] using this k
      intro m; induction m with
      | zero => left; exact Equiv.Perm.SameCycle.refl π x
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h1 | ⟨h1, h2⟩
        · rcases hstep_fwd ((π' ^ m) x) with hs | ⟨hs1, hs2⟩
          · left; exact h1.trans hs
          · right; refine ⟨?_, hs2⟩
            rcases hs1 with hxa | hxb
            · exact Or.inl (h1.trans hxa)
            · exact Or.inr (h1.trans hxb)
        · rcases hstep_fwd ((π' ^ m) x) with hs | ⟨_, hs2⟩
          · right; refine ⟨h1, ?_⟩
            rcases h2 with hma | hmb
            · exact Or.inl (hs.symm.trans hma)
            · exact Or.inr (hs.symm.trans hmb)
          · right; exact ⟨h1, hs2⟩
    · intro h
      have hreach_a : ∀ z : α, π.SameCycle z a → π'.SameCycle a z := by
        intro z hz
        obtain ⟨n, hn⟩ := hpow_avoid a b (Or.inl ⟨rfl, rfl⟩) hnot z hz.symm
        have hstep_ba : π' b = π a := by
          change π (Equiv.swap a b b) = π a; rw [Equiv.swap_apply_right]
        have h1 : π'.SameCycle b (π a) := hstep_ba ▸ (⟨1, by simp⟩ : π'.SameCycle b (π' b))
        have h2 : π'.SameCycle (π a) z := ⟨(n : ℤ), by simpa using hn⟩
        exact hsc_ab.trans (h1.trans h2)
      have hreach_b : ∀ z : α, π.SameCycle z b → π'.SameCycle a z := by
        intro z hz
        obtain ⟨n, hn⟩ := hpow_avoid b a (Or.inr ⟨rfl, rfl⟩) (fun hba => hnot hba.symm) z hz.symm
        have hstep_ab : π' a = π b := by
          change π (Equiv.swap a b a) = π b; rw [Equiv.swap_apply_left]
        have h1 : π'.SameCycle a (π b) := hstep_ab ▸ (⟨1, by simp⟩ : π'.SameCycle a (π' a))
        have h2 : π'.SameCycle (π b) z := ⟨(n : ℤ), by simpa using hn⟩
        exact h1.trans h2
      rcases h with hxy | ⟨hx, hy⟩
      · by_cases hxa : π.SameCycle x a
        · exact (hreach_a x hxa).symm.trans (hreach_a y (hxy.symm.trans hxa))
        · by_cases hxb : π.SameCycle x b
          · exact (hreach_b x hxb).symm.trans (hreach_b y (hxy.symm.trans hxb))
          · obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
            have hpow_eq : ∀ j : ℕ, (π' ^ j) x = (π ^ j) x := by
              intro j; induction j with
              | zero => rfl
              | succ j ih =>
                rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
                have hne_a : (π ^ j) x ≠ a := fun heq => hxa ⟨(j : ℤ), by simpa using heq⟩
                have hne_b : (π ^ j) x ≠ b := fun heq => hxb ⟨(j : ℤ), by simpa using heq⟩
                change π (Equiv.swap a b ((π ^ j) x)) = π ((π ^ j) x)
                rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
            exact ⟨(n : ℤ), by simpa [hpow_eq n] using hn⟩
      · have hxa' : π'.SameCycle a x := by
          rcases hx with h1 | h2
          · exact hreach_a x h1
          · exact hreach_b x h2
        have hya' : π'.SameCycle a y := by
          rcases hy with h1 | h2
          · exact hreach_a y h1
          · exact hreach_b y h2
        exact hxa'.symm.trans hya'
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  let Q' := Quotient (Equiv.Perm.SameCycle.setoid π')
  let qA : Q := Quotient.mk (Equiv.Perm.SameCycle.setoid π) a
  let qB : Q := Quotient.mk (Equiv.Perm.SameCycle.setoid π) b
  have hqAB : qA ≠ qB := fun heq => hnot (Quotient.exact heq)
  let proj : Q → Q' := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid π') x)
    (fun x y h => Quotient.sound ((hiff x y).mpr (Or.inl h)))
  have hproj_bij : Function.Bijective (fun q : { q : Q // q ≠ qB } => proj q.1) := by
    constructor
    · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
      apply Subtype.ext
      refine Quotient.inductionOn₂ q1 q2 (fun x y hx hy hproj => ?_) hq1 hq2 heq
      have hsc' : π'.SameCycle x y := Quotient.exact hproj
      rcases (hiff x y).mp hsc' with hxy | ⟨hx', hy'⟩
      · exact Quotient.sound hxy
      · have hxb : ¬ π.SameCycle x b := fun h => hx (Quotient.sound h)
        have hyb : ¬ π.SameCycle y b := fun h => hy (Quotient.sound h)
        rcases hx' with hxa | hxb'
        · rcases hy' with hya | hyb'
          · exact Quotient.sound (hxa.trans hya.symm)
          · exact absurd hyb' hyb
        · exact absurd hxb' hxb
    · intro q'
      refine Quotient.inductionOn q' (fun x => ?_)
      by_cases hxb : π.SameCycle x b
      · refine ⟨⟨qA, hqAB⟩, Quotient.sound ?_⟩
        exact (hiff a x).mpr (Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl π a), Or.inr hxb⟩)
      · refine ⟨⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x, fun heq => hxb (Quotient.exact heq)⟩, rfl⟩
  have hcard1 : Fintype.card { q : Q // q ≠ qB } = Fintype.card Q' :=
    Fintype.card_of_bijective hproj_bij
  have hcard2 : Fintype.card { q : Q // q ≠ qB } + 1 = Fintype.card Q := by
    have hcomp := Fintype.card_subtype_compl (fun q : Q => q = qB)
    change Fintype.card { q : Q // q ≠ qB } = Fintype.card Q - Fintype.card { q : Q // q = qB } at hcomp
    have h1 : Fintype.card { q : Q // q = qB } = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨qB⟩
    omega
  change Fintype.card Q' + 1 = Fintype.card Q
  omega

/-- **Master Permutation-Transposition Cycle Formula**:
    multiplying any permutation `π` on a finite type by a transposition `Equiv.swap a b` (`a ≠ b`)
    increases `numCycles` by `1` if `π.SameCycle a b`, and decreases `numCycles` by `1` otherwise! -/
theorem numCycles_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    (π.SameCycle a b → numCycles (π * Equiv.swap a b) = numCycles π + 1) ∧
    (¬ π.SameCycle a b → numCycles (π * Equiv.swap a b) + 1 = numCycles π) := by
  refine ⟨fun h => ?_, numCycles_mul_swap_of_not_sameCycle⟩
  have hnot := not_sameCycle_mul_swap_of_sameCycle hab h
  have hback := numCycles_mul_swap_of_not_sameCycle hnot
  have hsq : π * Equiv.swap a b * Equiv.swap a b = π := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hsq] at hback
  exact hback.symm

/-- Left multiplication by a transposition has the identical cycle-count effect (via conjugation). -/
theorem numCycles_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    (π.SameCycle a b → numCycles (Equiv.swap a b * π) = numCycles π + 1) ∧
    (¬ π.SameCycle a b → numCycles (Equiv.swap a b * π) + 1 = numCycles π) := by
  have hconj : Equiv.swap a b * π = Equiv.swap a b * (π * Equiv.swap a b) * (Equiv.swap a b)⁻¹ := by
    rw [Equiv.swap_inv, mul_assoc, mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [hconj, numCycles_conj]
  exact numCycles_mul_swap π hab

/-- Helper: simple graph on `α` generated by a permutation `π` plus a list of swaps `L`. -/
def permSwapGraph {α : Type*} (π : Equiv.Perm α) (L : List (α × α)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (y = π x ∨ x = π y ∨ ∃ p ∈ L, (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1))
  symm := ⟨by
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Product of transpositions from a list of pairs. -/
def listSwapProd {α : Type*} [DecidableEq α] : List (α × α) → Equiv.Perm α
  | [] => 1
  | (a, b) :: rest => Equiv.swap a b * listSwapProd rest

theorem listSwapProd_append_singleton {α : Type*} [DecidableEq α]
    (L : List (α × α)) (p : α × α) :
    listSwapProd (L ++ [p]) = listSwapProd L * Equiv.swap p.1 p.2 := by
  induction L with
  | nil => rcases p with ⟨pa, pb⟩; simp [listSwapProd]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    change Equiv.swap a b * listSwapProd (tl ++ [p]) = (Equiv.swap a b * listSwapProd tl) * Equiv.swap p.1 p.2
    rw [ih, mul_assoc]

/-- **Universal Constructive Euler Formula on Finite Permutations & Transpositions**:
    for ANY `π : Equiv.Perm α` and ANY list `L` of `k` distinct-endpoint transpositions,
    let `c = card (permSwapGraph π L).ConnectedComponent`, `v = numCycles π`,
    and `f = numCycles (π * listSwapProd L)`. Then `2c - v + k - f` is nonnegative AND even! -/
theorem euler_formula_perm_swaps {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (L : List (α × α)) (hne : ∀ p ∈ L, p.1 ≠ p.2) :
    let c := Fintype.card (permSwapGraph π L).ConnectedComponent
    let v := numCycles π
    let f := numCycles (π * listSwapProd L)
    (0 : ℤ) ≤ 2 * (c : ℤ) - (v : ℤ) + (L.length : ℤ) - (f : ℤ) ∧
    Even (2 * (c : ℤ) - (v : ℤ) + (L.length : ℤ) - (f : ℤ)) := by
  induction L using List.reverseRecOn with
  | nil =>
    dsimp only [listSwapProd, mul_one, List.length_nil, Nat.cast_zero, add_zero]
    have hc_eq : Fintype.card (permSwapGraph π []).ConnectedComponent = numCycles π := by
      unfold numCycles
      refine Fintype.card_congr ?_
      have hreach_iff : ∀ x y : α, (permSwapGraph π []).Reachable x y ↔ π.SameCycle x y := by
        intro x y
        constructor
        · intro hr; obtain ⟨w⟩ := hr
          induction w with
          | nil => exact Equiv.Perm.SameCycle.refl π _
          | @cons a b c hab _ ih =>
            rcases hab with ⟨_, h1 | h2 | ⟨p, hp, _⟩⟩
            · have hs : π.SameCycle a (π a) := ⟨1, by simp⟩
              exact (h1 ▸ hs).trans ih
            · have hs : π.SameCycle (π b) b := ⟨-1, by simp⟩
              exact (h2 ▸ hs).trans ih
            · simp at hp
        · intro hsc
          obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
          suffices ∀ n : ℕ, (permSwapGraph π []).Reachable x ((π ^ n) x) by
            simpa [hk] using this k
          intro n; induction n with
          | zero => exact SimpleGraph.Reachable.refl x
          | succ n ih =>
            refine ih.trans ?_
            rw [pow_succ', Equiv.Perm.mul_apply]
            by_cases h : (π ^ n) x = π ((π ^ n) x)
            · rw [← h]
            · exact SimpleGraph.Adj.reachable ⟨h, Or.inl rfl⟩
      exact
        { toFun := Quot.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid π) x)
            (fun x y h => Quotient.sound ((hreach_iff x y).mp h))
          invFun := Quotient.lift (fun x => (permSwapGraph π []).connectedComponentMk x)
            (fun x y h => SimpleGraph.ConnectedComponent.eq.mpr ((hreach_iff x y).mpr h))
          left_inv := fun q => q.ind (fun _ => rfl)
          right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
    rw [hc_eq]
    simp only [mul_one, Nat.cast_zero, add_zero]
    have h0 : 2 * (numCycles π : ℤ) - (numCycles π : ℤ) - (numCycles π : ℤ) = 0 := by ring
    exact ⟨by omega, by rw [h0]; exact ⟨0, rfl⟩⟩
  | append_singleton L p ih =>
    have hneL : ∀ q ∈ L, q.1 ≠ q.2 := fun q hq => hne q (List.mem_append_left _ hq)
    have hp_ne : p.1 ≠ p.2 := hne p (List.mem_append_right _ (List.mem_singleton_self p))
    obtain ⟨hnn, hev⟩ := ih hneL
    have hprod : listSwapProd (L ++ [p]) = listSwapProd L * Equiv.swap p.1 p.2 :=
      listSwapProd_append_singleton L p
    let πL := π * listSwapProd L
    let G0 := permSwapGraph π L
    let G1 := permSwapGraph π (L ++ [p])
    have hG0_sub : ∀ x y, G0.Reachable x y → G1.Reachable x y := by
      intro x y hr; obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ihw =>
        refine SimpleGraph.Adj.reachable ?_ |>.trans ihw
        rcases hab with ⟨hne', h1 | h2 | ⟨q, hq, hq'⟩⟩
        · exact ⟨hne', Or.inl h1⟩
        · exact ⟨hne', Or.inr (Or.inl h2)⟩
        · exact ⟨hne', Or.inr (Or.inr ⟨q, List.mem_append_left _ hq, hq'⟩)⟩
    have hπL_reach : ∀ x : α, G0.Reachable x (πL x) := by
      have hlist_reach : ∀ (M : List (α × α)), (∀ q ∈ M, q ∈ L) → ∀ z : α,
          G0.Reachable z (listSwapProd M z) := by
        intro M hM; induction M with
        | nil => intro z; exact SimpleGraph.Reachable.refl z
        | cons hd tl ihm =>
          intro z
          have h1 := ihm (fun q hq => hM q (List.mem_cons_of_mem _ hq)) z
          refine h1.trans ?_
          change G0.Reachable (listSwapProd tl z) (Equiv.swap hd.1 hd.2 (listSwapProd tl z))
          have hhd : hd ∈ L := hM hd (List.mem_cons_self ..)
          by_cases h1' : listSwapProd tl z = hd.1
          · rw [h1', Equiv.swap_apply_left]
            by_cases he : hd.1 = hd.2
            · rw [he]
            · exact SimpleGraph.Adj.reachable ⟨he, Or.inr (Or.inr ⟨hd, hhd, Or.inl ⟨rfl, rfl⟩⟩)⟩
          · by_cases h2' : listSwapProd tl z = hd.2
            · rw [h2', Equiv.swap_apply_right]
              by_cases he : hd.2 = hd.1
              · rw [he]
              · exact SimpleGraph.Adj.reachable ⟨he, Or.inr (Or.inr ⟨hd, hhd, Or.inr ⟨rfl, rfl⟩⟩)⟩
            · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
      intro x
      have h1 := hlist_reach L (fun _ h => h) x
      refine h1.trans ?_
      change G0.Reachable (listSwapProd L x) (π (listSwapProd L x))
      by_cases he : listSwapProd L x = π (listSwapProd L x)
      · rw [← he]
      · exact SimpleGraph.Adj.reachable ⟨he, Or.inl rfl⟩
    have hsc_imp_reach : ∀ x y : α, πL.SameCycle x y → G0.Reachable x y := by
      intro x y hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      suffices ∀ n : ℕ, G0.Reachable x ((πL ^ n) x) by simpa [hk] using this k
      intro n; induction n with
      | zero => exact SimpleGraph.Reachable.refl x
      | succ n ihn =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ihn.trans (hπL_reach _)
    have hmul_eq : π * listSwapProd (L ++ [p]) = πL * Equiv.swap p.1 p.2 := by
      rw [hprod, mul_assoc]
    have hlen : (L ++ [p]).length = L.length + 1 := by simp
    dsimp only
    rw [hmul_eq, hlen]
    by_cases hreach_p : G0.Reachable p.1 p.2
    · have hc_eq : Fintype.card G1.ConnectedComponent = Fintype.card G0.ConnectedComponent := by
        refine card_connectedComponent_of_equiv (Equiv.refl α) (fun x y => ?_)
        constructor
        · intro hr; obtain ⟨w⟩ := hr
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihw =>
            refine SimpleGraph.Reachable.trans ?_ ihw
            rcases hab with ⟨hne', h1 | h2 | ⟨q, hq, hq'⟩⟩
            · exact SimpleGraph.Adj.reachable ⟨hne', Or.inl h1⟩
            · exact SimpleGraph.Adj.reachable ⟨hne', Or.inr (Or.inl h2)⟩
            · rw [List.mem_append, List.mem_singleton] at hq
              rcases hq with hqL | rfl
              · exact SimpleGraph.Adj.reachable ⟨hne', Or.inr (Or.inr ⟨q, hqL, hq'⟩)⟩
              · rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hreach_p
                · exact hreach_p.symm
        · exact hG0_sub x y
      rw [hc_eq]
      by_cases hsc : πL.SameCycle p.1 p.2
      · have hf := (numCycles_mul_swap πL hp_ne).1 hsc
        rw [hf]
        push_cast
        have hdiff : 2 * (Fintype.card G0.ConnectedComponent : ℤ) - (numCycles π : ℤ) +
            ((L.length : ℤ) + 1) - ((numCycles πL : ℤ) + 1) =
            2 * (Fintype.card G0.ConnectedComponent : ℤ) - (numCycles π : ℤ) + (L.length : ℤ) -
              (numCycles πL : ℤ) := by ring
        rw [hdiff]; exact ⟨hnn, hev⟩
      · have hf := (numCycles_mul_swap πL hp_ne).2 hsc
        have hfZ : (numCycles (πL * Equiv.swap p.1 p.2) : ℤ) = (numCycles πL : ℤ) - 1 := by omega
        rw [hfZ]
        push_cast
        have hdiff : 2 * (Fintype.card G0.ConnectedComponent : ℤ) - (numCycles π : ℤ) +
            ((L.length : ℤ) + 1) - ((numCycles πL : ℤ) - 1) =
            (2 * (Fintype.card G0.ConnectedComponent : ℤ) - (numCycles π : ℤ) + (L.length : ℤ) -
              (numCycles πL : ℤ)) + 2 := by ring
        rw [hdiff]
        exact ⟨by linarith, hev.add (by decide)⟩
    · have hnot_sc : ¬ πL.SameCycle p.1 p.2 := fun hsc => hreach_p (hsc_imp_reach p.1 p.2 hsc)
      have hf := (numCycles_mul_swap πL hp_ne).2 hnot_sc
      have hfZ : (numCycles (πL * Equiv.swap p.1 p.2) : ℤ) = (numCycles πL : ℤ) - 1 := by omega
      have hreach_G1 : ∀ x y : α, G1.Reachable x y ↔
          G0.Reachable x y ∨
          ((G0.Reachable x p.1 ∨ G0.Reachable x p.2) ∧ (G0.Reachable y p.1 ∨ G0.Reachable y p.2)) := by
        intro x y
        constructor
        · intro hr; obtain ⟨w⟩ := hr
          induction w with
          | nil => left; exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ihw =>
            have hstep : G0.Reachable a b ∨
                ((G0.Reachable a p.1 ∨ G0.Reachable a p.2) ∧ (G0.Reachable b p.1 ∨ G0.Reachable b p.2)) := by
              rcases hab with ⟨hne', h1 | h2 | ⟨q, hq, hq'⟩⟩
              · left; exact SimpleGraph.Adj.reachable ⟨hne', Or.inl h1⟩
              · left; exact SimpleGraph.Adj.reachable ⟨hne', Or.inr (Or.inl h2)⟩
              · rw [List.mem_append, List.mem_singleton] at hq
                rcases hq with hqL | rfl
                · left; exact SimpleGraph.Adj.reachable ⟨hne', Or.inr (Or.inr ⟨q, hqL, hq'⟩)⟩
                · right
                  rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr (SimpleGraph.Reachable.refl _)⟩
                  · exact ⟨Or.inr (SimpleGraph.Reachable.refl _), Or.inl (SimpleGraph.Reachable.refl _)⟩
            rcases hstep with hab0 | ⟨ha, hb⟩
            · rcases ihw with hbc0 | ⟨hb', hc'⟩
              · left; exact hab0.trans hbc0
              · right; refine ⟨?_, hc'⟩
                rcases hb' with h1 | h2
                · exact Or.inl (hab0.trans h1)
                · exact Or.inr (hab0.trans h2)
            · rcases ihw with hbc0 | ⟨_, hc'⟩
              · right; refine ⟨ha, ?_⟩
                rcases hb with h1 | h2
                · exact Or.inl (hbc0.symm.trans h1)
                · exact Or.inr (hbc0.symm.trans h2)
              · right; exact ⟨ha, hc'⟩
        · rintro (h0 | ⟨hx, hy⟩)
          · exact hG0_sub x y h0
          · have hp12 : G1.Reachable p.1 p.2 :=
              SimpleGraph.Adj.reachable ⟨hp_ne, Or.inr (Or.inr ⟨p, List.mem_append_right _ (List.mem_singleton_self p), Or.inl ⟨rfl, rfl⟩⟩)⟩
            have hx1 : G1.Reachable x p.1 := by
              rcases hx with h1 | h2
              · exact hG0_sub _ _ h1
              · exact (hG0_sub _ _ h2).trans hp12.symm
            have hy1 : G1.Reachable y p.1 := by
              rcases hy with h1 | h2
              · exact hG0_sub _ _ h1
              · exact (hG0_sub _ _ h2).trans hp12.symm
            exact hx1.trans hy1.symm
      let c1 := G0.connectedComponentMk p.1
      let c2 := G0.connectedComponentMk p.2
      have hc12 : c1 ≠ c2 := fun h => hreach_p (SimpleGraph.ConnectedComponent.eq.mp h)
      let proj : G0.ConnectedComponent → G1.ConnectedComponent :=
        Quot.lift (fun x => G1.connectedComponentMk x)
          (fun x y h => SimpleGraph.ConnectedComponent.eq.mpr (hG0_sub x y h))
      have hbij : Function.Bijective (fun c : { c : G0.ConnectedComponent // c ≠ c2 } => proj c.1) := by
        constructor
        · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ heq
          apply Subtype.ext
          refine SimpleGraph.ConnectedComponent.ind₂ (fun x y hx hy hproj => ?_) q1 q2 hq1 hq2 heq
          have hr1 : G1.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hproj
          rcases (hreach_G1 x y).mp hr1 with hxy | ⟨hx', hy'⟩
          · exact SimpleGraph.ConnectedComponent.eq.mpr hxy
          · have hx2 : ¬ G0.Reachable x p.2 := fun h => hx (SimpleGraph.ConnectedComponent.eq.mpr h)
            have hy2 : ¬ G0.Reachable y p.2 := fun h => hy (SimpleGraph.ConnectedComponent.eq.mpr h)
            rcases hx' with hx1 | hx2'
            · rcases hy' with hy1 | hy2'
              · exact SimpleGraph.ConnectedComponent.eq.mpr (hx1.trans hy1.symm)
              · exact absurd hy2' hy2
            · exact absurd hx2' hx2
        · intro q1
          refine q1.ind (fun x => ?_)
          by_cases hx2 : G0.Reachable x p.2
          · refine ⟨⟨c1, hc12⟩, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
            exact (hreach_G1 p.1 x).mpr (Or.inr ⟨Or.inl (SimpleGraph.Reachable.refl _), Or.inr hx2⟩)
          · refine ⟨⟨G0.connectedComponentMk x, fun h => hx2 (SimpleGraph.ConnectedComponent.eq.mp h)⟩, rfl⟩
      have hcard1 : Fintype.card { c : G0.ConnectedComponent // c ≠ c2 } = Fintype.card G1.ConnectedComponent :=
        Fintype.card_of_bijective hbij
      have hcard2 : Fintype.card { c : G0.ConnectedComponent // c ≠ c2 } + 1 = Fintype.card G0.ConnectedComponent := by
        have hcomp := Fintype.card_subtype_compl (fun c : G0.ConnectedComponent => c = c2)
        change Fintype.card { c : G0.ConnectedComponent // c ≠ c2 } =
          Fintype.card G0.ConnectedComponent - Fintype.card { c : G0.ConnectedComponent // c = c2 } at hcomp
        have h1 : Fintype.card { c : G0.ConnectedComponent // c = c2 } = 1 := Fintype.card_unique
        have hpos : 0 < Fintype.card G0.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨c2⟩
        omega
      have hcZ : (Fintype.card G1.ConnectedComponent : ℤ) = (Fintype.card G0.ConnectedComponent : ℤ) - 1 := by omega
      rw [hcZ, hfZ]
      push_cast
      have hdiff : 2 * ((Fintype.card G0.ConnectedComponent : ℤ) - 1) - (numCycles π : ℤ) +
          ((L.length : ℤ) + 1) - ((numCycles πL : ℤ) - 1) =
          2 * (Fintype.card G0.ConnectedComponent : ℤ) - (numCycles π : ℤ) + (L.length : ℤ) -
            (numCycles πL : ℤ) := by ring
      rw [hdiff]; exact ⟨hnn, hev⟩

/-! ============================================================================
    SECTION 3: ORIENTABLE DART-MAP BRIDGE, EULER GENUS PARITY & SINGLE-FLIP TRICHOTOMY
    ============================================================================ -/

/-- Valid orientable 2-coloring predicate on `G`. -/
def IsOrientCol {m : ℕ} (G : RibbonGraph m) (col : Flag m → Bool) : Prop :=
  (∀ x, col (tau0 m x) = !col x) ∧
  (∀ x, col (G.tau1 x) = !col x) ∧
  (∀ x, col (tau2 m x) = !col x)

/-- The `2m` darts of an orientable ribbon graph `(G, col)`: the flags with `col x = false`. -/
abbrev ColDart {m : ℕ} (col : Flag m → Bool) := { x : Flag m // col x = false }

/-- Vertex rotation permutation `σ = τ₁ ∘ τ₂` restricted to `ColDart col`. -/
def colSigma {m : ℕ} (G : RibbonGraph m) (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    Equiv.Perm (ColDart col) where
  toFun x := ⟨G.tau1 (tau2 m x.1), by rw [hcol.2.1, hcol.2.2, x.2]; rfl⟩
  invFun x := ⟨tau2 m (G.tau1 x.1), by rw [hcol.2.2, hcol.2.1, x.2]; rfl⟩
  left_inv x := by
    apply Subtype.ext
    have h1 : G.tau1 (G.tau1 (tau2 m x.1)) = tau2 m x.1 := by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq (tau2 m x.1)
      simpa [Equiv.Perm.mul_apply] using this
    have h2 : tau2 m (tau2 m x.1) = x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) x.1
      simpa [Equiv.Perm.mul_apply] using this
    change tau2 m (G.tau1 (G.tau1 (tau2 m x.1))) = x.1
    rw [h1, h2]
  right_inv x := by
    apply Subtype.ext
    have h1 : tau2 m (tau2 m (G.tau1 x.1)) = G.tau1 x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) (G.tau1 x.1)
      simpa [Equiv.Perm.mul_apply] using this
    have h2 : G.tau1 (G.tau1 x.1) = x.1 := by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq x.1
      simpa [Equiv.Perm.mul_apply] using this
    change G.tau1 (tau2 m (tau2 m (G.tau1 x.1))) = x.1
    rw [h1, h2]

/-- Face permutation `φ⁻¹ = τ₁ ∘ τ₀` restricted to `ColDart col`. -/
def colPhiInv {m : ℕ} (G : RibbonGraph m) (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    Equiv.Perm (ColDart col) where
  toFun x := ⟨G.tau1 (tau0 m x.1), by rw [hcol.2.1, hcol.1, x.2]; rfl⟩
  invFun x := ⟨tau0 m (G.tau1 x.1), by rw [hcol.1, hcol.2.1, x.2]; rfl⟩
  left_inv x := by
    apply Subtype.ext
    have h1 : G.tau1 (G.tau1 (tau0 m x.1)) = tau0 m x.1 := by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq (tau0 m x.1)
      simpa [Equiv.Perm.mul_apply] using this
    have h2 : tau0 m (tau0 m x.1) = x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau0_sq m) x.1
      simpa [Equiv.Perm.mul_apply] using this
    change tau0 m (G.tau1 (G.tau1 (tau0 m x.1))) = x.1
    rw [h1, h2]
  right_inv x := by
    apply Subtype.ext
    have h1 : tau0 m (tau0 m (G.tau1 x.1)) = G.tau1 x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau0_sq m) (G.tau1 x.1)
      simpa [Equiv.Perm.mul_apply] using this
    have h2 : G.tau1 (G.tau1 x.1) = x.1 := by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq x.1
      simpa [Equiv.Perm.mul_apply] using this
    change G.tau1 (tau0 m (tau0 m (G.tau1 x.1))) = x.1
    rw [h1, h2]

/-- The two `col = false` darts of edge `e : Fin m` under an orientable 2-coloring `col`. -/
def edgeDart0 {m : ℕ} (col : Flag m → Bool) (h0 : ∀ x, col (tau0 m x) = !col x) (e : Fin m) :
    ColDart col :=
  if h : col (e, 0) = false then ⟨(e, 0), h⟩
  else ⟨(e, 1), by
    have h1 : col (e, 1) = !col (e, 0) := h0 (e, 0)
    have ht : col (e, 0) = true := Bool.eq_true_of_not_eq_false h
    rw [h1, ht]; rfl⟩

def edgeDart1 {m : ℕ} (col : Flag m → Bool)
    (h0 : ∀ x, col (tau0 m x) = !col x) (h2 : ∀ x, col (tau2 m x) = !col x) (e : Fin m) :
    ColDart col :=
  if h : col (e, 0) = false then ⟨(e, 3), by
    have h1 : col (e, 1) = !col (e, 0) := h0 (e, 0)
    have h3 : col (e, 3) = !col (e, 1) := h2 (e, 1)
    rw [h3, h1, h]; rfl⟩
  else ⟨(e, 2), by
    have h2' : col (e, 2) = !col (e, 0) := h2 (e, 0)
    have ht : col (e, 0) = true := Bool.eq_true_of_not_eq_false h
    rw [h2', ht]; rfl⟩

theorem edgeDart0_ne_edgeDart1 {m : ℕ} (col : Flag m → Bool)
    (h0 : ∀ x, col (tau0 m x) = !col x) (h2 : ∀ x, col (tau2 m x) = !col x) (e : Fin m) :
    edgeDart0 col h0 e ≠ edgeDart1 col h0 h2 e := by
  unfold edgeDart0 edgeDart1
  split_ifs with h
  · intro heq; have := congrArg (fun d => d.1.2) heq; simp at this
  · intro heq; have := congrArg (fun d => d.1.2) heq; simp at this

/-- Helper: orbits of two involutions `f, g` reversing a 2-coloring `col` match cycles of `f ∘ g` on `col = false`. -/
theorem card_orbGraph2_eq_numCycles {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Equiv.Perm α) (hf : f * f = 1) (hg : g * g = 1)
    (col : α → Bool) (hcf : ∀ x, col (f x) = !col x) (hcg : ∀ x, col (g x) = !col x)
    (π : Equiv.Perm { x : α // col x = false }) (hπ : ∀ x, (π x).1 = f (g x.1)) :
    Fintype.card (orbGraph2 f g).ConnectedComponent = numCycles π := by
  have hff : ∀ x, f (f x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hf x; simpa [Equiv.Perm.mul_apply] using this
  have hgg : ∀ x, g (g x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hg x; simpa [Equiv.Perm.mul_apply] using this
  have hπ_inv : ∀ x, (π⁻¹ x).1 = g (f x.1) := fun x => by
    have h := hπ (π⁻¹ x)
    have hinv : π (π⁻¹ x) = x := Equiv.apply_symm_apply π x
    rw [hinv] at h
    have h1 := congrArg (fun z => g (f z)) h
    rw [hff, hgg] at h1
    exact h1.symm
  let toD : α → { x : α // col x = false } := fun x =>
    if h : col x = false then ⟨x, h⟩
    else ⟨g x, by rw [hcg, Bool.eq_true_of_not_eq_false h]; rfl⟩
  have htoD_reach : ∀ x : α, (orbGraph2 f g).Reachable x (toD x).1 := by
    intro x; dsimp only [toD]
    split_ifs with h
    · exact SimpleGraph.Reachable.refl x
    · exact (reachable_orbGraph2_of_apply f g x).2
  have hsame_iff : ∀ x y : { x : α // col x = false },
      (orbGraph2 f g).Reachable x.1 y.1 ↔ π.SameCycle x y := by
    intro x y
    constructor
    · intro hr; obtain ⟨w⟩ := hr
      suffices ∀ (a b : α), (orbGraph2 f g).Reachable a b → π.SameCycle (toD a) (toD b) by
        have h := this x.1 y.1 ⟨w⟩
        have hx : toD x.1 = x := by simp [toD, x.2]
        have hy : toD y.1 = y := by simp [toD, y.2]
        rwa [hx, hy] at h
      intro a b hab; obtain ⟨w'⟩ := hab
      induction w' with
      | nil => exact Equiv.Perm.SameCycle.refl π _
      | @cons u v _ huv _ ih =>
        refine Equiv.Perm.SameCycle.trans ?_ ih
        have hstep_g : ∀ z : α, toD (g z) = toD z := by
          intro z; apply Subtype.ext; dsimp only [toD]
          by_cases hz : col z = false
          · have hgz : col (g z) ≠ false := by rw [hcg, hz]; decide
            simp [hz, hgz, hgg]
          · have hgz : col (g z) = false := by rw [hcg, Bool.eq_true_of_not_eq_false hz]; rfl
            simp [hz, hgz]
        have hstep_f : ∀ z : α, π.SameCycle (toD z) (toD (f z)) := by
          intro z
          by_cases hz : col z = false
          · have hfz : col (f z) ≠ false := by rw [hcf, hz]; decide
            have h1 : toD z = ⟨z, hz⟩ := by simp [toD, hz]
            have h2 : toD (f z) = π⁻¹ ⟨z, hz⟩ := by
              apply Subtype.ext
              rw [hπ_inv]
              simp [toD, hfz]
            rw [h1, h2]
            exact ⟨-1, by simp⟩
          · have hfz : col (f z) = false := by rw [hcf, Bool.eq_true_of_not_eq_false hz]; rfl
            have h1 : toD z = ⟨g z, by rw [hcg, Bool.eq_true_of_not_eq_false hz]; rfl⟩ := by simp [toD, hz]
            have h2 : toD (f z) = π ⟨g z, by rw [hcg, Bool.eq_true_of_not_eq_false hz]; rfl⟩ := by
              apply Subtype.ext; simp [toD, hfz, hπ, hgg]
            rw [h1, h2]
            exact ⟨1, by simp⟩
        rcases huv with ⟨_, h1 | h2 | h3 | h4⟩
        · rw [h1]; exact hstep_f u
        · rw [h2, hstep_g]
        · rw [h3]; exact (hstep_f v).symm
        · rw [h4, hstep_g]
    · intro hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      suffices ∀ n : ℕ, (orbGraph2 f g).Reachable x.1 ((π ^ n) x).1 by
        simpa [hk] using this k
      intro n; induction n with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ihn =>
        refine ihn.trans ?_
        rw [pow_succ', Equiv.Perm.mul_apply, hπ]
        exact ((reachable_orbGraph2_of_apply f g _).2).trans ((reachable_orbGraph2_of_apply f g _).1)
  unfold numCycles
  refine Fintype.card_congr ?_
  exact
    { toFun := Quot.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid π) (toD x))
        (fun x y h => Quotient.sound ((hsame_iff (toD x) (toD y)).mp
          ((htoD_reach x).symm.trans (h.trans (htoD_reach y)))))
      invFun := Quotient.lift (fun d => (orbGraph2 f g).connectedComponentMk d.1)
        (fun d1 d2 h => SimpleGraph.ConnectedComponent.eq.mpr ((hsame_iff d1 d2).mpr h))
      left_inv := fun c => c.ind (fun x => SimpleGraph.ConnectedComponent.eq.mpr (htoD_reach x).symm)
      right_inv := fun q => Quotient.inductionOn q (fun d => by
        change Quotient.mk (Equiv.Perm.SameCycle.setoid π) (toD d.1) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid π) d
        have hd : toD d.1 = d := by simp [toD, d.2]
        rw [hd]) }

theorem numVertices_eq_numCycles_colSigma {m : ℕ} (G : RibbonGraph m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    numVertices G = numCycles (colSigma G col hcol) :=
  card_orbGraph2_eq_numCycles G.tau1 (tau2 m) G.tau1_sq (tau2_sq m) col hcol.2.1 hcol.2.2
    (colSigma G col hcol) (fun _ => rfl)

theorem numFaces_eq_numCycles_colPhiInv {m : ℕ} (G : RibbonGraph m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    numFaces G = numCycles (colPhiInv G col hcol) :=
  card_orbGraph2_eq_numCycles G.tau1 (tau0 m) G.tau1_sq (tau0_sq m) col hcol.2.1 hcol.1
    (colPhiInv G col hcol) (fun _ => rfl)

/-- Helper: list of all `m` edge dart-pairs `(edgeDart0 e, edgeDart1 e)` for `e ∈ List.finRange m`. -/
def edgeSwapList {m : ℕ} (col : Flag m → Bool)
    (h0 : ∀ x, col (tau0 m x) = !col x) (h2 : ∀ x, col (tau2 m x) = !col x) :
    List (ColDart col × ColDart col) :=
  (List.finRange m).map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))

theorem listSwapProd_edgeSwapList {m : ℕ} (col : Flag m → Bool)
    (h0 : ∀ x, col (tau0 m x) = !col x) (h2 : ∀ x, col (tau2 m x) = !col x) :
    ∀ x : ColDart col, (listSwapProd (edgeSwapList col h0 h2) x).1 = tau0 m (tau2 m x.1) := by
  have hgen : ∀ (L : List (Fin m)), L.Nodup → ∀ x : ColDart col,
      (listSwapProd (L.map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))) x).1 =
        if x.1.1 ∈ L then tau0 m (tau2 m x.1) else x.1 := by
    intro L hnd; induction L with
    | nil => intro x; simp [listSwapProd]
    | cons e tl ih =>
      rw [List.nodup_cons] at hnd
      intro x
      simp only [List.map_cons, listSwapProd, Equiv.Perm.mul_apply]
      have htl := ih hnd.2 x
      by_cases hxtl : x.1.1 ∈ tl
      · have hne_e : x.1.1 ≠ e := fun he => hnd.1 (he ▸ hxtl)
        have htl_edge : (listSwapProd (tl.map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))) x).1.1 = x.1.1 := by
          rw [htl]; simp [hxtl, tau0, tau2]
        have hne0 : listSwapProd (tl.map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))) x ≠
            edgeDart0 col h0 e := fun h => hne_e (by
              have := congrArg (fun d => d.1.1) h
              rw [htl_edge] at this
              unfold edgeDart0 at this; split_ifs at this <;> exact this)
        have hne1 : listSwapProd (tl.map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))) x ≠
            edgeDart1 col h0 h2 e := fun h => hne_e (by
              have := congrArg (fun d => d.1.1) h
              rw [htl_edge] at this
              unfold edgeDart1 at this; split_ifs at this <;> exact this)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, htl]
        simp [hxtl]
      · have htl_eq : listSwapProd (tl.map (fun e => (edgeDart0 col h0 e, edgeDart1 col h0 h2 e))) x = x :=
          Subtype.ext (by rw [htl]; simp [hxtl])
        rw [htl_eq]
        by_cases hxe : x.1.1 = e
        · rcases x with ⟨⟨e', q⟩, hcolx⟩
          dsimp only at hxe; subst hxe
          simp only [List.mem_cons, true_or, ite_true]
          have h00 := h0 (e', 0); have h20 := h2 (e', 0); have h21 := h2 (e', 1)
          change col (e', 1) = !col (e', 0) at h00
          change col (e', 2) = !col (e', 0) at h20
          change col (e', 3) = !col (e', 1) at h21
          by_cases hc0 : col (e', 0) = false
          · have hq : q = 0 ∨ q = 3 := by
              fin_cases q
              · exact Or.inl rfl
              · simp [h00, hc0] at hcolx
              · simp [h20, hc0] at hcolx
              · exact Or.inr rfl
            rcases hq with rfl | rfl
            · have he0 : (⟨(e', 0), hcolx⟩ : ColDart col) = edgeDart0 col h0 e' := by
                apply Subtype.ext; simp [edgeDart0, hc0]
              rw [he0, Equiv.swap_apply_left]; simp [edgeDart1, hc0, tau0, tau2, qSwap0, qSwap2]
            · have he1 : (⟨(e', 3), hcolx⟩ : ColDart col) = edgeDart1 col h0 h2 e' := by
                apply Subtype.ext; simp [edgeDart1, hc0]
              rw [he1, Equiv.swap_apply_right]; simp [edgeDart0, hc0, tau0, tau2, qSwap0, qSwap2]
          · have hc0t : col (e', 0) = true := Bool.eq_true_of_not_eq_false hc0
            have hq : q = 1 ∨ q = 2 := by
              fin_cases q
              · simp [hc0t] at hcolx
              · exact Or.inl rfl
              · exact Or.inr rfl
              · simp [h21, h00, hc0t] at hcolx
            rcases hq with rfl | rfl
            · have he0 : (⟨(e', 1), hcolx⟩ : ColDart col) = edgeDart0 col h0 e' := by
                apply Subtype.ext; simp [edgeDart0, hc0]
              rw [he0, Equiv.swap_apply_left]; simp [edgeDart1, hc0, tau0, tau2, qSwap0, qSwap2]
            · have he1 : (⟨(e', 2), hcolx⟩ : ColDart col) = edgeDart1 col h0 h2 e' := by
                apply Subtype.ext; simp [edgeDart1, hc0]
              rw [he1, Equiv.swap_apply_right]; simp [edgeDart0, hc0, tau0, tau2, qSwap0, qSwap2]
        · have hne0 : x ≠ edgeDart0 col h0 e := fun h => hxe (by
            have := congrArg (fun d => d.1.1) h
            unfold edgeDart0 at this; split_ifs at this <;> exact this)
          have hne1 : x ≠ edgeDart1 col h0 h2 e := fun h => hxe (by
            have := congrArg (fun d => d.1.1) h
            unfold edgeDart1 at this; split_ifs at this <;> exact this)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          simp [hxe, hxtl]
  intro x
  have := hgen (List.finRange m) (List.nodup_finRange m) x
  simpa [edgeSwapList] using this

/-- **THEOREM 2 (`eulerGenus_nonneg_and_even_of_orientable`)**:
    For EVERY finite orientable ribbon graph `G : RibbonGraph m`, its Euler genus
    `eulerGenus G = 2c(G) - v(G) + m - f(G)` is nonnegative and even! -/
theorem eulerGenus_nonneg_and_even_of_orientable {m : ℕ} (G : RibbonGraph m)
    (hor : IsOrientable G) :
    0 ≤ eulerGenus G ∧ Even (eulerGenus G) := by
  obtain ⟨col, h0, h1, h2⟩ := hor
  have hcol : IsOrientCol G col := ⟨h0, h1, h2⟩
  let σ := colSigma G col hcol
  let L := edgeSwapList col h0 h2
  have hL_len : L.length = m := by simp [L, edgeSwapList]
  have hL_ne : ∀ p ∈ L, p.1 ≠ p.2 := by
    intro p hp
    simp only [L, edgeSwapList, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨e, rfl⟩ := hp
    exact edgeDart0_ne_edgeDart1 col h0 h2 e
  have hprod_eq : σ * listSwapProd L = colPhiInv G col hcol := by
    apply Equiv.Perm.ext; intro x; apply Subtype.ext
    change G.tau1 (tau2 m (listSwapProd L x).1) = G.tau1 (tau0 m x.1)
    rw [listSwapProd_edgeSwapList col h0 h2 x]
    have hcomm := Equiv.Perm.ext_iff.mp (tau0_comm_tau2 m) x.1
    simp only [Equiv.Perm.mul_apply] at hcomm
    have h2sq : tau2 m (tau2 m (tau0 m x.1)) = tau0 m x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) (tau0 m x.1)
      simpa [Equiv.Perm.mul_apply] using this
    rw [hcomm, h2sq]
  have hc_eq : numComponents G = Fintype.card (permSwapGraph σ L).ConnectedComponent := by
    let toD : Flag m → ColDart col := fun x =>
      if h : col x = false then ⟨x, h⟩
      else ⟨tau2 m x, by rw [h2, Bool.eq_true_of_not_eq_false h]; rfl⟩
    have htoD_reach : ∀ x : Flag m, (compGraph G).Reachable x (toD x).1 := by
      intro x; dsimp only [toD]
      split_ifs with h
      · exact SimpleGraph.Reachable.refl x
      · exact (reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) x).2.2
    have h2sq : ∀ z, tau2 m (tau2 m z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) z; simpa [Equiv.Perm.mul_apply] using this
    have h1sq : ∀ z, G.tau1 (G.tau1 z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq z; simpa [Equiv.Perm.mul_apply] using this
    have hsame : ∀ d₁ d₂ : ColDart col,
        (compGraph G).Reachable d₁.1 d₂.1 ↔ (permSwapGraph σ L).Reachable d₁ d₂ := by
      intro d₁ d₂
      constructor
      · intro hr
        suffices ∀ a b : Flag m, (compGraph G).Reachable a b →
            (permSwapGraph σ L).Reachable (toD a) (toD b) by
          have := this d₁.1 d₂.1 hr
          have h1' : toD d₁.1 = d₁ := by simp [toD, d₁.2]
          have h2' : toD d₂.1 = d₂ := by simp [toD, d₂.2]
          rwa [h1', h2'] at this
        intro a b hab; obtain ⟨w⟩ := hab
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v _ huv _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          have htoD_t2 : ∀ z : Flag m, toD (tau2 m z) = toD z := by
            intro z; apply Subtype.ext; dsimp only [toD]
            by_cases hz : col z = false
            · have htz : col (tau2 m z) ≠ false := by rw [h2, hz]; decide
              simp [hz, htz, h2sq]
            · have htz : col (tau2 m z) = false := by rw [h2, Bool.eq_true_of_not_eq_false hz]; rfl
              simp [hz, htz]
          have htoD_t1 : ∀ z : Flag m, (permSwapGraph σ L).Reachable (toD z) (toD (G.tau1 z)) := by
            intro z
            by_cases hz : col z = false
            · have htz : col (G.tau1 z) ≠ false := by rw [h1, hz]; decide
              have hB : σ (toD (G.tau1 z)) = toD z := by
                apply Subtype.ext; simp [toD, hz, htz, σ, colSigma, h2sq, h1sq]
              by_cases he : toD z = toD (G.tau1 z)
              · rw [he]
              · exact SimpleGraph.Adj.reachable ⟨he, Or.inr (Or.inl hB.symm)⟩
            · have htz : col (G.tau1 z) = false := by rw [h1, Bool.eq_true_of_not_eq_false hz]; rfl
              have hB : toD (G.tau1 z) = σ (toD z) := by
                apply Subtype.ext; simp [toD, hz, htz, σ, colSigma, h2sq]
              by_cases he : toD z = toD (G.tau1 z)
              · rw [he]
              · exact SimpleGraph.Adj.reachable ⟨he, Or.inl hB⟩
          have htoD_t0 : ∀ z : Flag m, (permSwapGraph σ L).Reachable (toD z) (toD (tau0 m z)) := by
            intro z
            have hsame_e : (toD z).1.1 = z.1 ∧ (toD (tau0 m z)).1.1 = z.1 := by
              constructor <;> (dsimp only [toD]; split_ifs <;> rfl)
            have hne_or : toD z = toD (tau0 m z) ∨
                ((toD z = edgeDart0 col h0 z.1 ∧ toD (tau0 m z) = edgeDart1 col h0 h2 z.1) ∨
                 (toD z = edgeDart1 col h0 h2 z.1 ∧ toD (tau0 m z) = edgeDart0 col h0 z.1)) := by
              have hboth : ∀ d : ColDart col, d.1.1 = z.1 →
                  d = edgeDart0 col h0 z.1 ∨ d = edgeDart1 col h0 h2 z.1 := by
                rintro ⟨⟨e', q⟩, hcd⟩ he'
                dsimp only at he'; subst he'
                have h00 := h0 (z.1, 0); have h20 := h2 (z.1, 0); have h21 := h2 (z.1, 1)
                change col (z.1, 1) = !col (z.1, 0) at h00
                change col (z.1, 2) = !col (z.1, 0) at h20
                change col (z.1, 3) = !col (z.1, 1) at h21
                by_cases hc0 : col (z.1, 0) = false
                · fin_cases q
                  · left; apply Subtype.ext; simp [edgeDart0, hc0]
                  · simp [h00, hc0] at hcd
                  · simp [h20, hc0] at hcd
                  · right; apply Subtype.ext; simp [edgeDart1, hc0]
                · have hc0t := Bool.eq_true_of_not_eq_false hc0
                  fin_cases q
                  · simp [hc0t] at hcd
                  · left; apply Subtype.ext; simp [edgeDart0, hc0]
                  · right; apply Subtype.ext; simp [edgeDart1, hc0]
                  · simp [h21, h00, hc0t] at hcd
              rcases hboth (toD z) hsame_e.1 with hA | hA <;>
              rcases hboth (toD (tau0 m z)) hsame_e.2 with hB | hB
              · exact Or.inl (hA.trans hB.symm)
              · exact Or.inr (Or.inl ⟨hA, hB⟩)
              · exact Or.inr (Or.inr ⟨hA, hB⟩)
              · exact Or.inl (hA.trans hB.symm)
            rcases hne_or with heq | hpair
            · rw [heq]
            · have hmemL : (edgeDart0 col h0 z.1, edgeDart1 col h0 h2 z.1) ∈ L := by
                simp only [L, edgeSwapList, List.mem_map, List.mem_finRange, true_and]
                exact ⟨z.1, rfl⟩
              by_cases he : toD z = toD (tau0 m z)
              · rw [he]
              · exact SimpleGraph.Adj.reachable ⟨he, Or.inr (Or.inr ⟨_, hmemL, hpair⟩)⟩
          rcases huv with ⟨_, h1' | h2' | h3' | h4' | h5' | h6'⟩
          · rw [h1']; exact htoD_t1 u
          · rw [h2']; exact htoD_t0 u
          · rw [h3', htoD_t2]
          · rw [h4']; exact (htoD_t1 v).symm
          · rw [h5']; exact (htoD_t0 v).symm
          · rw [h6', htoD_t2]
      · intro hr; obtain ⟨w⟩ := hr
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          rcases hab with ⟨_, h1' | h2' | ⟨p, hp, hp'⟩⟩
          · rw [h1']; exact ((reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) a.1).2.2).trans
              ((reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) _).1)
          · rw [h2']; exact (((reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) b.1).2.2).trans
              ((reachable_orbGraph3_of_apply G.tau1 (tau0 m) (tau2 m) _).1)).symm
          · simp only [L, edgeSwapList, List.mem_map, List.mem_finRange, true_and] at hp
            obtain ⟨e, rfl⟩ := hp
            have hsame_e : a.1.1 = b.1.1 := by
              rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                (unfold edgeDart0 edgeDart1; split_ifs <;> rfl)
            have hstep := compGraph_reachable_same_edge G a.1.1 a.1.2 b.1.2
            have hb_eq : (a.1.1, b.1.2) = b.1 := Prod.ext hsame_e rfl
            exact hb_eq ▸ hstep
    unfold numComponents
    refine Fintype.card_congr ?_
    exact
      { toFun := Quot.lift (fun x => (permSwapGraph σ L).connectedComponentMk (toD x))
          (fun x y h => SimpleGraph.ConnectedComponent.eq.mpr ((hsame (toD x) (toD y)).mp
            ((htoD_reach x).symm.trans (h.trans (htoD_reach y)))))
        invFun := Quot.lift (fun d => (compGraph G).connectedComponentMk d.1)
          (fun d₁ d₂ h => SimpleGraph.ConnectedComponent.eq.mpr ((hsame d₁ d₂).mpr h))
        left_inv := fun c => c.ind (fun x => SimpleGraph.ConnectedComponent.eq.mpr (htoD_reach x).symm)
        right_inv := fun c => c.ind (fun d => by
          change (permSwapGraph σ L).connectedComponentMk (toD d.1) =
            (permSwapGraph σ L).connectedComponentMk d
          have hd : toD d.1 = d := by simp [toD, d.2]
          rw [hd]) }
  have heul := euler_formula_perm_swaps σ L hL_ne
  dsimp only at heul
  rw [hprod_eq, hL_len] at heul
  unfold eulerGenus
  rw [hc_eq, numVertices_eq_numCycles_colSigma G col hcol,
      numFaces_eq_numCycles_colPhiInv G col hcol]
  exact heul

/-- An edge `e : Fin m` is a **loop** in `G` iff its two endpoints `(e, 0)` and `(e, 1)`
    lie in the same vertex (`vertexGraph G`-reachable). -/
def IsLoop {m : ℕ} (G : RibbonGraph m) (e : Fin m) : Prop :=
  (vertexGraph G).Reachable (e, 0) (e, 1)

/-- An edge `e : Fin m` is a **dual-loop** in `G` iff its two sides `(e, 0)` and `(e, 2)`
    lie in the same face (`faceGraph G`-reachable). -/
def IsDualLoop {m : ℕ} (G : RibbonGraph m) (e : Fin m) : Prop :=
  (faceGraph G).Reachable (e, 0) (e, 2)

/-- Weak 1-opt local minimum of `A ↦ eulerGenus (partialDual G A)` at `A = ∅`. -/
def IsWeakLocalMin {m : ℕ} (G : RibbonGraph m) : Prop :=
  ∀ e : Fin m, eulerGenus G ≤ eulerGenus (partialDual G {e})

/-- Strict 1-opt local minimum of `A ↦ eulerGenus (partialDual G A)` at `A = ∅`. -/
def IsStrictLocalMin {m : ℕ} (G : RibbonGraph m) : Prop :=
  ∀ e : Fin m, eulerGenus G < eulerGenus (partialDual G {e})

/-- Global minimum of `A ↦ eulerGenus (partialDual G A)` at `A = ∅`. -/
def IsGlobalMin {m : ℕ} (G : RibbonGraph m) : Prop :=
  ∀ A : Finset (Fin m), eulerGenus G ≤ eulerGenus (partialDual G A)

/-- Helper: single-edge partial dual changes `colSigma` by a single transposition on `edgeDart0 e, edgeDart1 e`. -/
theorem colSigma_single_flip {m : ℕ} (G : RibbonGraph m) (e : Fin m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    let hcol' : IsOrientCol (partialDual G {e}) col := by
      refine ⟨hcol.1, fun x => ?_, hcol.2.2⟩
      have hcinv : ∀ y : Flag m, col (swap12 ({e} : Finset (Fin m)) y) = col y := by
        rintro ⟨e', q⟩; by_cases he : e' = e
        · subst he; simp only [swap12, Finset.mem_singleton, ite_true, Equiv.coe_fn_mk]
          have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
          change col (e', 1) = !col (e', 0) at h00
          change col (e', 2) = !col (e', 0) at h20
          fin_cases q
          · rfl
          · change col (e', 2) = col (e', 1); rw [h00, h20]
          · change col (e', 1) = col (e', 2); rw [h00, h20]
          · rfl
        · simp [swap12, he]
      simp only [partialDual, Equiv.Perm.mul_apply]
      rw [hcinv, hcol.2.1, hcinv]
    (col (e, 0) = false →
      colSigma (partialDual G {e}) col hcol' =
        colSigma G col hcol * Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)) ∧
    (col (e, 0) ≠ false →
      colSigma (partialDual G {e}) col hcol' =
        Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) * colSigma G col hcol) := by
  intro hcol'
  have hswap_fix_of_col : ∀ (hc : col (e, 0) = false) (d : ColDart col),
      swap12 ({e} : Finset (Fin m)) d.1 = d.1 := by
    intro hc ⟨⟨e', q⟩, hcd⟩
    by_cases he : e' = e
    · subst he
      have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
      change col (e', 1) = !col (e', 0) at h00
      change col (e', 2) = !col (e', 0) at h20
      fin_cases q
      · simp [swap12, qSwap12]
      · simp [h00, hc] at hcd
      · simp [h20, hc] at hcd
      · simp [swap12, qSwap12]
    · simp [swap12, he]
  have hswap_fix_true : ∀ (hc : col (e, 0) ≠ false) (y : Flag m), col y = true →
      swap12 ({e} : Finset (Fin m)) y = y := by
    intro hc ⟨e', q⟩ hcy
    have hct := Bool.eq_true_of_not_eq_false hc
    by_cases he : e' = e
    · subst he
      have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
      change col (e', 1) = !col (e', 0) at h00
      change col (e', 2) = !col (e', 0) at h20
      fin_cases q
      · simp [swap12, qSwap12]
      · simp [h00, hct] at hcy
      · simp [h20, hct] at hcy
      · simp [swap12, qSwap12]
    · simp [swap12, he]
  constructor
  · intro hc0
    apply Equiv.Perm.ext; rintro ⟨⟨e', q⟩, hcd⟩; apply Subtype.ext
    change (swap12 {e} (G.tau1 (swap12 {e} (tau2 m (e', q))))) =
      (colSigma G col hcol (Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)
        ⟨(e', q), hcd⟩)).1
    have hcol_in : col (G.tau1 (swap12 {e} (tau2 m (e', q)))) = false := by
      have hcinv : col (swap12 {e} (tau2 m (e', q))) = col (tau2 m (e', q)) := by
        by_cases he : e' = e
        · subst he; simp only [swap12, tau2, Finset.mem_singleton, Equiv.prodCongr_apply]
          have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
          change col (e', 1) = !col (e', 0) at h00
          change col (e', 2) = !col (e', 0) at h20
          fin_cases q <;> simp [qSwap2, qSwap12, h00, h20]
        · simp [swap12, tau2, he]
      rw [hcol.2.1, hcinv, hcol.2.2, hcd]; rfl
    rw [hswap_fix_of_col hc0 ⟨_, hcol_in⟩]
    by_cases he : e' = e
    · subst he
      have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
      change col (e', 1) = !col (e', 0) at h00
      change col (e', 2) = !col (e', 0) at h20
      fin_cases q
      · have h0' : (⟨(e', (0 : Fin 4)), hcd⟩ : ColDart col) = edgeDart0 col hcol.1 e' := by
          apply Subtype.ext; simp [edgeDart0, hc0]
        change (G.tau1 (swap12 {e'} (tau2 m (e', (0 : Fin 4))))) =
          (colSigma G col hcol (Equiv.swap (edgeDart0 col hcol.1 e') (edgeDart1 col hcol.1 hcol.2.2 e')
            ⟨(e', (0 : Fin 4)), hcd⟩)).1
        rw [h0', Equiv.swap_apply_left]
        simp [colSigma, edgeDart1, hc0, swap12, tau2, qSwap2, qSwap12]
      · simp [h00, hc0] at hcd
      · simp [h20, hc0] at hcd
      · have h3' : (⟨(e', (3 : Fin 4)), hcd⟩ : ColDart col) = edgeDart1 col hcol.1 hcol.2.2 e' := by
          apply Subtype.ext; simp [edgeDart1, hc0]
        change (G.tau1 (swap12 {e'} (tau2 m (e', (3 : Fin 4))))) =
          (colSigma G col hcol (Equiv.swap (edgeDart0 col hcol.1 e') (edgeDart1 col hcol.1 hcol.2.2 e')
            ⟨(e', (3 : Fin 4)), hcd⟩)).1
        rw [h3', Equiv.swap_apply_right]
        simp [colSigma, edgeDart0, hc0, swap12, tau2, qSwap2, qSwap12]
    · have hne0 : (⟨(e', q), hcd⟩ : ColDart col) ≠ edgeDart0 col hcol.1 e := fun h => he (by
        have := congrArg (fun d => d.1.1) h; simp [edgeDart0, hc0] at this; exact this)
      have hne1 : (⟨(e', q), hcd⟩ : ColDart col) ≠ edgeDart1 col hcol.1 hcol.2.2 e := fun h => he (by
        have := congrArg (fun d => d.1.1) h; simp [edgeDart1, hc0] at this; exact this)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      simp [colSigma, swap12, tau2, he]
  · intro hc0
    apply Equiv.Perm.ext; intro d; apply Subtype.ext
    change swap12 {e} (G.tau1 (swap12 {e} (tau2 m d.1))) =
      (Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)
        (colSigma G col hcol d)).1
    have ht2_true : col (tau2 m d.1) = true := by rw [hcol.2.2, d.2]; rfl
    rw [hswap_fix_true hc0 (tau2 m d.1) ht2_true]
    let y : ColDart col := colSigma G col hcol d
    change swap12 {e} y.1 =
      (Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) y).1
    rcases y with ⟨⟨e', q⟩, hcy⟩
    by_cases he : e' = e
    · subst he
      have hct := Bool.eq_true_of_not_eq_false hc0
      have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0); have h21 := hcol.2.2 (e', 1)
      change col (e', 1) = !col (e', 0) at h00
      change col (e', 2) = !col (e', 0) at h20
      change col (e', 3) = !col (e', 1) at h21
      fin_cases q
      · simp [hct] at hcy
      · have h1' : (⟨(e', (1 : Fin 4)), hcy⟩ : ColDart col) = edgeDart0 col hcol.1 e' := by
          apply Subtype.ext; simp [edgeDart0, hc0]
        change swap12 {e'} (e', (1 : Fin 4)) =
          (Equiv.swap (edgeDart0 col hcol.1 e') (edgeDart1 col hcol.1 hcol.2.2 e')
            ⟨(e', (1 : Fin 4)), hcy⟩).1
        rw [h1', Equiv.swap_apply_left]
        simp [edgeDart1, hc0, swap12, qSwap12]
      · have h2' : (⟨(e', (2 : Fin 4)), hcy⟩ : ColDart col) = edgeDart1 col hcol.1 hcol.2.2 e' := by
          apply Subtype.ext; simp [edgeDart1, hc0]
        change swap12 {e'} (e', (2 : Fin 4)) =
          (Equiv.swap (edgeDart0 col hcol.1 e') (edgeDart1 col hcol.1 hcol.2.2 e')
            ⟨(e', (2 : Fin 4)), hcy⟩).1
        rw [h2', Equiv.swap_apply_right]
        simp [edgeDart0, hc0, swap12, qSwap12]
      · simp [h21, h00, hct] at hcy
    · have hne0 : (⟨(e', q), hcy⟩ : ColDart col) ≠ edgeDart0 col hcol.1 e := fun h => he (by
        have := congrArg (fun d => d.1.1) h; simp [edgeDart0, hc0] at this; exact this)
      have hne1 : (⟨(e', q), hcy⟩ : ColDart col) ≠ edgeDart1 col hcol.1 hcol.2.2 e := fun h => he (by
        have := congrArg (fun d => d.1.1) h; simp [edgeDart1, hc0] at this; exact this)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      simp [swap12, he]

/-- Helper: single-edge partial dual changes `colPhiInv` by the exact same transposition! -/
theorem colPhiInv_single_flip {m : ℕ} (G : RibbonGraph m) (e : Fin m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    let hcol' : IsOrientCol (partialDual G {e}) col := by
      refine ⟨hcol.1, fun x => ?_, hcol.2.2⟩
      have hcinv : ∀ y : Flag m, col (swap12 ({e} : Finset (Fin m)) y) = col y := by
        rintro ⟨e', q⟩; by_cases he : e' = e
        · subst he; simp only [swap12, Finset.mem_singleton, ite_true, Equiv.coe_fn_mk]
          have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
          change col (e', 1) = !col (e', 0) at h00
          change col (e', 2) = !col (e', 0) at h20
          fin_cases q
          · rfl
          · change col (e', 2) = col (e', 1); rw [h00, h20]
          · change col (e', 1) = col (e', 2); rw [h00, h20]
          · rfl
        · simp [swap12, he]
      simp only [partialDual, Equiv.Perm.mul_apply]
      rw [hcinv, hcol.2.1, hcinv]
    (col (e, 0) = false →
      colPhiInv (partialDual G {e}) col hcol' =
        colPhiInv G col hcol * Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)) ∧
    (col (e, 0) ≠ false →
      colPhiInv (partialDual G {e}) col hcol' =
        Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) * colPhiInv G col hcol) := by
  intro hcol'
  have hphi_eq : ∀ (H : RibbonGraph m) (hH : IsOrientCol H col),
      colPhiInv H col hH = colSigma H col hH * listSwapProd (edgeSwapList col hcol.1 hcol.2.2) := by
    intro H hH; apply Equiv.Perm.ext; intro x; apply Subtype.ext
    change H.tau1 (tau0 m x.1) = H.tau1 (tau2 m (listSwapProd (edgeSwapList col hcol.1 hcol.2.2) x).1)
    rw [listSwapProd_edgeSwapList col hcol.1 hcol.2.2 x]
    have hcomm := Equiv.Perm.ext_iff.mp (tau0_comm_tau2 m) x.1
    simp only [Equiv.Perm.mul_apply] at hcomm
    have h2sq : tau2 m (tau2 m (tau0 m x.1)) = tau0 m x.1 := by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) (tau0 m x.1)
      simpa [Equiv.Perm.mul_apply] using this
    rw [hcomm, h2sq]
  have hcomm_α : Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) *
      listSwapProd (edgeSwapList col hcol.1 hcol.2.2) =
      listSwapProd (edgeSwapList col hcol.1 hcol.2.2) *
      Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) := by
    let α := listSwapProd (edgeSwapList col hcol.1 hcol.2.2)
    have hα0 : α (edgeDart0 col hcol.1 e) = edgeDart1 col hcol.1 hcol.2.2 e := by
      apply Subtype.ext
      rw [listSwapProd_edgeSwapList]
      unfold edgeDart0 edgeDart1
      split_ifs <;> simp [tau0, tau2, qSwap0, qSwap2]
    have hα1 : α (edgeDart1 col hcol.1 hcol.2.2 e) = edgeDart0 col hcol.1 e := by
      apply Subtype.ext
      rw [listSwapProd_edgeSwapList]
      unfold edgeDart0 edgeDart1
      split_ifs <;> simp [tau0, tau2, qSwap0, qSwap2]
    apply Equiv.Perm.ext; intro x
    change Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) (α x) =
      α (Equiv.swap (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) x)
    by_cases hx0 : x = edgeDart0 col hcol.1 e
    · subst hx0; rw [hα0, Equiv.swap_apply_right, Equiv.swap_apply_left, hα1]
    · by_cases hx1 : x = edgeDart1 col hcol.1 hcol.2.2 e
      · subst hx1; rw [hα1, Equiv.swap_apply_left, Equiv.swap_apply_right, hα0]
      · have hαx0 : α x ≠ edgeDart0 col hcol.1 e := fun h => hx1 (α.injective (h.trans hα1.symm))
        have hαx1 : α x ≠ edgeDart1 col hcol.1 hcol.2.2 e := fun h => hx0 (α.injective (h.trans hα0.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hαx0 hαx1, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
  have hsig := colSigma_single_flip G e col hcol
  constructor
  · intro hc0
    rw [hphi_eq _ hcol', hphi_eq G hcol, hsig.1 hc0, mul_assoc, hcomm_α, ← mul_assoc]
  · intro hc0
    rw [hphi_eq _ hcol', hphi_eq G hcol, hsig.2 hc0, mul_assoc]

/-- Helper: `IsLoop G e ↔ (colSigma G col hcol).SameCycle (edgeDart0 e) (edgeDart1 e)`. -/
theorem isLoop_iff_sameCycle {m : ℕ} (G : RibbonGraph m) (e : Fin m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    IsLoop G e ↔ (colSigma G col hcol).SameCycle (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) := by
  have hiff : ∀ d₁ d₂ : ColDart col,
      (vertexGraph G).Reachable d₁.1 d₂.1 ↔ (colSigma G col hcol).SameCycle d₁ d₂ := by
    intro d₁ d₂
    have h2sq : ∀ z, tau2 m (tau2 m z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp (tau2_sq m) z; simpa [Equiv.Perm.mul_apply] using this
    have h1sq : ∀ z, G.tau1 (G.tau1 z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq z; simpa [Equiv.Perm.mul_apply] using this
    let toD : Flag m → ColDart col := fun x =>
      if h : col x = false then ⟨x, h⟩
      else ⟨tau2 m x, by rw [hcol.2.2, Bool.eq_true_of_not_eq_false h]; rfl⟩
    constructor
    · intro hr
      suffices ∀ a b : Flag m, (vertexGraph G).Reachable a b →
          (colSigma G col hcol).SameCycle (toD a) (toD b) by
        have := this d₁.1 d₂.1 hr
        have h1' : toD d₁.1 = d₁ := by simp [toD, d₁.2]
        have h2' : toD d₂.1 = d₂ := by simp [toD, d₂.2]
        rwa [h1', h2'] at this
      intro a b hab; obtain ⟨w⟩ := hab
      induction w with
      | nil => exact Equiv.Perm.SameCycle.refl _ _
      | @cons u v _ huv _ ih =>
        refine Equiv.Perm.SameCycle.trans ?_ ih
        have hstep_g : ∀ z : Flag m, toD (tau2 m z) = toD z := by
          intro z; apply Subtype.ext; dsimp only [toD]
          by_cases hz : col z = false
          · have hgz : col (tau2 m z) ≠ false := by rw [hcol.2.2, hz]; decide
            simp [hz, hgz, h2sq]
          · have hgz : col (tau2 m z) = false := by rw [hcol.2.2, Bool.eq_true_of_not_eq_false hz]; rfl
            simp [hz, hgz]
        have hstep_f : ∀ z : Flag m, (colSigma G col hcol).SameCycle (toD z) (toD (G.tau1 z)) := by
          intro z
          by_cases hz : col z = false
          · have hfz : col (G.tau1 z) ≠ false := by rw [hcol.2.1, hz]; decide
            have h1' : colSigma G col hcol (toD (G.tau1 z)) = toD z := by
              apply Subtype.ext; simp [toD, hz, hfz, colSigma, h2sq, h1sq]
            rw [← h1']
            exact ⟨-1, by simp⟩
          · have hfz : col (G.tau1 z) = false := by rw [hcol.2.1, Bool.eq_true_of_not_eq_false hz]; rfl
            have h1' : toD (G.tau1 z) = colSigma G col hcol (toD z) := by
              apply Subtype.ext; simp [toD, hz, hfz, colSigma, h2sq]
            rw [h1']
            exact ⟨1, by simp⟩
        rcases huv with ⟨_, h1' | h2' | h3' | h4'⟩
        · rw [h1']; exact hstep_f u
        · rw [h2', hstep_g]
        · rw [h3']; exact (hstep_f v).symm
        · rw [h4', hstep_g]
    · intro hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      suffices ∀ n : ℕ, (vertexGraph G).Reachable d₁.1 (((colSigma G col hcol) ^ n) d₁).1 by
        simpa [hk] using this k
      intro n; induction n with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ihn =>
        refine ihn.trans ?_
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ((reachable_orbGraph2_of_apply G.tau1 (tau2 m) _).2).trans
          ((reachable_orbGraph2_of_apply G.tau1 (tau2 m) _).1)
  rw [← hiff (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)]
  unfold IsLoop edgeDart0 edgeDart1
  have hr02 : (vertexGraph G).Reachable (e, 0) (e, 2) :=
    (reachable_orbGraph2_of_apply G.tau1 (tau2 m) (e, 0)).2
  have hr13 : (vertexGraph G).Reachable (e, 1) (e, 3) :=
    (reachable_orbGraph2_of_apply G.tau1 (tau2 m) (e, 1)).2
  split_ifs with hc0
  · exact ⟨fun h => h.trans hr13, fun h => h.trans hr13.symm⟩
  · exact ⟨fun h => h.symm.trans hr02, fun h => hr02.trans h.symm⟩

/-- Helper: `IsDualLoop G e ↔ (colPhiInv G col hcol).SameCycle (edgeDart0 e) (edgeDart1 e)`. -/
theorem isDualLoop_iff_sameCycle {m : ℕ} (G : RibbonGraph m) (e : Fin m)
    (col : Flag m → Bool) (hcol : IsOrientCol G col) :
    IsDualLoop G e ↔ (colPhiInv G col hcol).SameCycle (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e) := by
  have hiff : ∀ d₁ d₂ : ColDart col,
      (faceGraph G).Reachable d₁.1 d₂.1 ↔ (colPhiInv G col hcol).SameCycle d₁ d₂ := by
    intro d₁ d₂
    have h0sq : ∀ z, tau0 m (tau0 m z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp (tau0_sq m) z; simpa [Equiv.Perm.mul_apply] using this
    have h1sq : ∀ z, G.tau1 (G.tau1 z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp G.tau1_sq z; simpa [Equiv.Perm.mul_apply] using this
    let toD : Flag m → ColDart col := fun x =>
      if h : col x = false then ⟨x, h⟩
      else ⟨tau0 m x, by rw [hcol.1, Bool.eq_true_of_not_eq_false h]; rfl⟩
    constructor
    · intro hr
      suffices ∀ a b : Flag m, (faceGraph G).Reachable a b →
          (colPhiInv G col hcol).SameCycle (toD a) (toD b) by
        have := this d₁.1 d₂.1 hr
        have h1' : toD d₁.1 = d₁ := by simp [toD, d₁.2]
        have h2' : toD d₂.1 = d₂ := by simp [toD, d₂.2]
        rwa [h1', h2'] at this
      intro a b hab; obtain ⟨w⟩ := hab
      induction w with
      | nil => exact Equiv.Perm.SameCycle.refl _ _
      | @cons u v _ huv _ ih =>
        refine Equiv.Perm.SameCycle.trans ?_ ih
        have hstep_g : ∀ z : Flag m, toD (tau0 m z) = toD z := by
          intro z; apply Subtype.ext; dsimp only [toD]
          by_cases hz : col z = false
          · have hgz : col (tau0 m z) ≠ false := by rw [hcol.1, hz]; decide
            simp [hz, hgz, h0sq]
          · have hgz : col (tau0 m z) = false := by rw [hcol.1, Bool.eq_true_of_not_eq_false hz]; rfl
            simp [hz, hgz]
        have hstep_f : ∀ z : Flag m, (colPhiInv G col hcol).SameCycle (toD z) (toD (G.tau1 z)) := by
          intro z
          by_cases hz : col z = false
          · have hfz : col (G.tau1 z) ≠ false := by rw [hcol.2.1, hz]; decide
            have h1' : colPhiInv G col hcol (toD (G.tau1 z)) = toD z := by
              apply Subtype.ext; simp [toD, hz, hfz, colPhiInv, h0sq, h1sq]
            rw [← h1']
            exact ⟨-1, by simp⟩
          · have hfz : col (G.tau1 z) = false := by rw [hcol.2.1, Bool.eq_true_of_not_eq_false hz]; rfl
            have h1' : toD (G.tau1 z) = colPhiInv G col hcol (toD z) := by
              apply Subtype.ext; simp [toD, hz, hfz, colPhiInv, h0sq]
            rw [h1']
            exact ⟨1, by simp⟩
        rcases huv with ⟨_, h1' | h2' | h3' | h4'⟩
        · rw [h1']; exact hstep_f u
        · rw [h2', hstep_g]
        · rw [h3']; exact (hstep_f v).symm
        · rw [h4', hstep_g]
    · intro hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      suffices ∀ n : ℕ, (faceGraph G).Reachable d₁.1 (((colPhiInv G col hcol) ^ n) d₁).1 by
        simpa [hk] using this k
      intro n; induction n with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ n ihn =>
        refine ihn.trans ?_
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ((reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).2).trans
          ((reachable_orbGraph2_of_apply G.tau1 (tau0 m) _).1)
  rw [← hiff (edgeDart0 col hcol.1 e) (edgeDart1 col hcol.1 hcol.2.2 e)]
  unfold IsDualLoop edgeDart0 edgeDart1
  have hr01 : (faceGraph G).Reachable (e, 0) (e, 1) :=
    (reachable_orbGraph2_of_apply G.tau1 (tau0 m) (e, 0)).2
  have hr23 : (faceGraph G).Reachable (e, 2) (e, 3) :=
    (reachable_orbGraph2_of_apply G.tau1 (tau0 m) (e, 2)).2
  split_ifs with hc0
  · exact ⟨fun h => h.trans hr23, fun h => h.trans hr23.symm⟩
  · exact ⟨fun h => hr01.symm.trans h, fun h => hr01.trans h⟩

/-- **THEOREM 3 (`single_flip_delta_trichotomy_and_strict_local_min_iff`)**:
    For EVERY finite orientable ribbon graph `G : RibbonGraph m`:
    1. Exact single-edge Euler-genus jump formula:
       `eulerGenus (partialDual G {e}) - eulerGenus G = (if IsLoop G e then -1 else 1) + (if IsDualLoop G e then -1 else 1)`;
    2. Single-edge trichotomy (Chmutov / Ellis-Monaghan–Moffatt):
       `eulerGenus (partialDual G {e}) - eulerGenus G ∈ {-2, 0, 2}`;
    3. **Exact Strict 1-opt Local-Minimum Characterization**:
       `IsStrictLocalMin G ↔ ∀ e : Fin m, ¬ IsLoop G e ∧ ¬ IsDualLoop G e`;
    4. **Exact Weak 1-opt Local-Minimum Characterization**:
       `IsWeakLocalMin G ↔ ∀ e : Fin m, ¬ (IsLoop G e ∧ IsDualLoop G e)`. -/
theorem single_flip_delta_trichotomy_and_strict_local_min_iff {m : ℕ} (G : RibbonGraph m)
    (hor : IsOrientable G) :
    (∀ e : Fin m,
      eulerGenus (partialDual G {e}) - eulerGenus G =
        (if IsLoop G e then (-1 : ℤ) else 1) + (if IsDualLoop G e then (-1 : ℤ) else 1)) ∧
    (∀ e : Fin m,
      eulerGenus (partialDual G {e}) - eulerGenus G = -2 ∨
      eulerGenus (partialDual G {e}) - eulerGenus G = 0 ∨
      eulerGenus (partialDual G {e}) - eulerGenus G = 2) ∧
    (IsStrictLocalMin G ↔ ∀ e : Fin m, ¬ IsLoop G e ∧ ¬ IsDualLoop G e) ∧
    (IsWeakLocalMin G ↔ ∀ e : Fin m, ¬ (IsLoop G e ∧ IsDualLoop G e)) := by
  obtain ⟨col, h0, h1, h2⟩ := hor
  have hcol : IsOrientCol G col := ⟨h0, h1, h2⟩
  have hformula : ∀ e : Fin m,
      eulerGenus (partialDual G {e}) - eulerGenus G =
        (if IsLoop G e then (-1 : ℤ) else 1) + (if IsDualLoop G e then (-1 : ℤ) else 1) := by
    intro e
    have hcol' : IsOrientCol (partialDual G {e}) col := by
      refine ⟨hcol.1, fun x => ?_, hcol.2.2⟩
      have hcinv : ∀ y : Flag m, col (swap12 ({e} : Finset (Fin m)) y) = col y := by
        rintro ⟨e', q⟩; by_cases he : e' = e
        · subst he; simp only [swap12, Finset.mem_singleton, ite_true, Equiv.coe_fn_mk]
          have h00 := hcol.1 (e', 0); have h20 := hcol.2.2 (e', 0)
          change col (e', 1) = !col (e', 0) at h00
          change col (e', 2) = !col (e', 0) at h20
          fin_cases q
          · rfl
          · change col (e', 2) = col (e', 1); rw [h00, h20]
          · change col (e', 1) = col (e', 2); rw [h00, h20]
          · rfl
        · simp [swap12, he]
      simp only [partialDual, Equiv.Perm.mul_apply]
      rw [hcinv, hcol.2.1, hcinv]
    have hne := edgeDart0_ne_edgeDart1 col h0 h2 e
    have hdv : (numVertices (partialDual G {e}) : ℤ) - (numVertices G : ℤ) =
        if IsLoop G e then 1 else -1 := by
      rw [numVertices_eq_numCycles_colSigma (partialDual G {e}) col hcol',
          numVertices_eq_numCycles_colSigma G col hcol,
          isLoop_iff_sameCycle G e col hcol]
      have hsig := colSigma_single_flip G e col hcol
      by_cases hc0 : col (e, 0) = false
      · rw [hsig.1 hc0]
        by_cases hsc : (colSigma G col hcol).SameCycle (edgeDart0 col h0 e) (edgeDart1 col h0 h2 e)
        · have h := (numCycles_mul_swap (colSigma G col hcol) hne).1 hsc
          simp only [hsc, ite_true]; omega
        · have h := (numCycles_mul_swap (colSigma G col hcol) hne).2 hsc
          simp only [hsc, ite_false]; omega
      · rw [hsig.2 hc0]
        by_cases hsc : (colSigma G col hcol).SameCycle (edgeDart0 col h0 e) (edgeDart1 col h0 h2 e)
        · have h := (numCycles_swap_mul (colSigma G col hcol) hne).1 hsc
          simp only [hsc, ite_true]; omega
        · have h := (numCycles_swap_mul (colSigma G col hcol) hne).2 hsc
          simp only [hsc, ite_false]; omega
    have hdf : (numFaces (partialDual G {e}) : ℤ) - (numFaces G : ℤ) =
        if IsDualLoop G e then 1 else -1 := by
      rw [numFaces_eq_numCycles_colPhiInv (partialDual G {e}) col hcol',
          numFaces_eq_numCycles_colPhiInv G col hcol,
          isDualLoop_iff_sameCycle G e col hcol]
      have hphi := colPhiInv_single_flip G e col hcol
      by_cases hc0 : col (e, 0) = false
      · rw [hphi.1 hc0]
        by_cases hsc : (colPhiInv G col hcol).SameCycle (edgeDart0 col h0 e) (edgeDart1 col h0 h2 e)
        · have h := (numCycles_mul_swap (colPhiInv G col hcol) hne).1 hsc
          simp only [hsc, ite_true]; omega
        · have h := (numCycles_mul_swap (colPhiInv G col hcol) hne).2 hsc
          simp only [hsc, ite_false]; omega
      · rw [hphi.2 hc0]
        by_cases hsc : (colPhiInv G col hcol).SameCycle (edgeDart0 col h0 e) (edgeDart1 col h0 h2 e)
        · have h := (numCycles_swap_mul (colPhiInv G col hcol) hne).1 hsc
          simp only [hsc, ite_true]; omega
        · have h := (numCycles_swap_mul (colPhiInv G col hcol) hne).2 hsc
          simp only [hsc, ite_false]; omega
    unfold eulerGenus
    rw [numComponents_partialDual]
    by_cases hl : IsLoop G e <;> by_cases hdl : IsDualLoop G e <;>
      simp only [hl, hdl, ite_true, ite_false] at hdv hdf ⊢ <;> omega
  refine ⟨hformula, fun e => ?_, ?_, ?_⟩
  · have h := hformula e
    by_cases hl : IsLoop G e <;> by_cases hdl : IsDualLoop G e <;>
      simp only [hl, hdl, ite_true, ite_false] at h <;> omega
  · constructor
    · intro hst e
      have h1' := hst e
      have h2' := hformula e
      by_cases hl : IsLoop G e <;> by_cases hdl : IsDualLoop G e <;>
        simp only [hl, hdl, ite_true, ite_false] at h2'
      · omega
      · omega
      · omega
      · exact ⟨hl, hdl⟩
    · intro hno e
      have ⟨hl, hdl⟩ := hno e
      have h2' := hformula e
      simp only [hl, hdl, ite_false] at h2'
      omega
  · constructor
    · intro hwk e ⟨hl, hdl⟩
      have h1' := hwk e
      have h2' := hformula e
      simp only [hl, hdl, ite_true] at h2'
      omega
    · intro hno e
      have h2' := hformula e
      by_cases hl : IsLoop G e <;> by_cases hdl : IsDualLoop G e
      · exact absurd ⟨hl, hdl⟩ (hno e)
      · simp only [hl, hdl, ite_true, ite_false] at h2'; omega
      · simp only [hl, hdl, ite_true, ite_false] at h2'; omega
      · simp only [hl, hdl, ite_false] at h2'; omega

/-! ============================================================================
    SECTION 4: LOW-EDGE-COUNT EXACT THRESHOLD `m ≤ 3` (ZERO BRUTE FORCE!)
    ============================================================================ -/

/-- **THEOREM 4 (`no_non_global_min_le_3`)**:
    For EVERY ribbon graph `G : RibbonGraph m` with `m ≤ 3` (orientable or non-orientable,
    connected or disconnected!), every weak 1-opt local minimum is ALREADY a global minimum:
    `IsWeakLocalMin G → IsGlobalMin G`! -/
theorem no_non_global_min_le_3 {m : ℕ} (hm : m ≤ 3) (G : RibbonGraph m)
    (hwk : IsWeakLocalMin G) : IsGlobalMin G := by
  intro A
  have hsum : A.card + Aᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hle : A.card ≤ m := by simpa using Finset.card_le_univ A
    omega
  have hcases : A.card = 0 ∨ A.card = 1 ∨ Aᶜ.card = 0 ∨ Aᶜ.card = 1 := by omega
  rcases hcases with h0 | h1 | hc0 | hc1
  · rw [Finset.card_eq_zero.mp h0, (partialDual_involutive_and_preserves_orientable G).1]
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    exact hwk e
  · rw [← (partialDual_involutive_and_preserves_orientable G).2.2.2.2.1 A,
        Finset.card_eq_zero.mp hc0, (partialDual_involutive_and_preserves_orientable G).1]
  · rw [← (partialDual_involutive_and_preserves_orientable G).2.2.2.2.1 A]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc1
    rw [he]
    exact hwk e

/-! ============================================================================
    SECTION 5: ORIENTABLE CONSTRUCTORS & KERNEL-COMPUTABLE CYCLE COUNTING
    ============================================================================ -/

/-- Standard orientable bipartite 2-coloring on `Flag m`: `0, 3 ↦ false`, `1, 2 ↦ true`. -/
def baseCol {m : ℕ} (x : Flag m) : Bool :=
  x.2 == 1 || x.2 == 2

/-- Standard dart type `Dart m := Fin m × Bool` (`false ↔ flag 0`, `true ↔ flag 3`). -/
abbrev Dart (m : ℕ) := Fin m × Bool

/-- Embed a dart `(e, false)/(e, true)` into `Flag m` as `(e, 0)/(e, 3)`. -/
def dartToFlag {m : ℕ} (d : Dart m) : Flag m :=
  (d.1, if d.2 then 3 else 0)

/-- Underlying involution function of `ofDartPerm σ` on `Flag m`. -/
def ofDartPermFun {m : ℕ} (σ : Equiv.Perm (Dart m)) : Flag m → Flag m
  | (e, ⟨0, _⟩) => let d := σ⁻¹ (e, false); (d.1, if d.2 then 1 else 2)
  | (e, ⟨3, _⟩) => let d := σ⁻¹ (e, true); (d.1, if d.2 then 1 else 2)
  | (e, ⟨2, _⟩) => dartToFlag (σ (e, false))
  | (e, ⟨1, _⟩) => dartToFlag (σ (e, true))

theorem ofDartPermFun_invol {m : ℕ} (σ : Equiv.Perm (Dart m)) (x : Flag m) :
    ofDartPermFun σ (ofDartPermFun σ x) = x := by
  rcases x with ⟨e, q⟩
  fin_cases q
  · dsimp only [ofDartPermFun]
    have hback : σ (σ⁻¹ (e, false)) = (e, false) := Equiv.apply_symm_apply σ (e, false)
    rcases h : σ⁻¹ (e, false) with ⟨de, db⟩
    rw [h] at hback
    cases db <;> simp [dartToFlag, hback]
  · dsimp only [ofDartPermFun, dartToFlag]
    have hback : σ⁻¹ (σ (e, true)) = (e, true) := Equiv.symm_apply_apply σ (e, true)
    rcases h : σ (e, true) with ⟨de, db⟩
    rw [h] at hback
    cases db <;> simp [hback]
  · dsimp only [ofDartPermFun, dartToFlag]
    have hback : σ⁻¹ (σ (e, false)) = (e, false) := Equiv.symm_apply_apply σ (e, false)
    rcases h : σ (e, false) with ⟨de, db⟩
    rw [h] at hback
    cases db <;> simp [hback]
  · dsimp only [ofDartPermFun]
    have hback : σ (σ⁻¹ (e, true)) = (e, true) := Equiv.apply_symm_apply σ (e, true)
    rcases h : σ⁻¹ (e, true) with ⟨de, db⟩
    rw [h] at hback
    cases db <;> simp [dartToFlag, hback]

/-- Build a canonical orientable `RibbonGraph m` directly from a vertex dart permutation
    `σ : Equiv.Perm (Dart m)`. -/
def ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) : RibbonGraph m where
  tau1 :=
    { toFun := ofDartPermFun σ
      invFun := ofDartPermFun σ
      left_inv := ofDartPermFun_invol σ
      right_inv := ofDartPermFun_invol σ }
  tau1_sq := by
    apply Equiv.Perm.ext; intro x; exact ofDartPermFun_invol σ x
  tau1_fpf := fun ⟨e, q⟩ heq => by
    have hq := congrArg Prod.snd heq
    fin_cases q <;> (dsimp only [ofDartPermFun, dartToFlag, Equiv.coe_fn_mk] at hq; split_ifs at hq <;> simp at hq)

theorem ofDartPerm_isOrientCol {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    IsOrientCol (ofDartPerm σ) baseCol := by
  refine ⟨fun ⟨e, q⟩ => ?_, fun ⟨e, q⟩ => ?_, fun ⟨e, q⟩ => ?_⟩
  · fin_cases q <;> rfl
  · fin_cases q <;> (dsimp only [ofDartPerm, ofDartPermFun, dartToFlag, baseCol, Equiv.coe_fn_mk]; split_ifs <;> rfl)
  · fin_cases q <;> rfl

theorem ofDartPerm_orientable {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    IsOrientable (ofDartPerm σ) :=
  ⟨baseCol, ofDartPerm_isOrientCol σ⟩

/-- Partial-dual dart involution `alphaA A : Equiv.Perm (Dart m)` flipping `(e, false) ↔ (e, true)`
    for every `e ∈ A`. -/
def alphaA {m : ℕ} (A : Finset (Fin m)) : Equiv.Perm (Dart m) where
  toFun d := if d.1 ∈ A then (d.1, !d.2) else d
  invFun d := if d.1 ∈ A then (d.1, !d.2) else d
  left_inv d := by by_cases h : d.1 ∈ A <;> simp [h]
  right_inv d := by by_cases h : d.1 ∈ A <;> simp [h]

/-- **Exact Dart-Permutation Identity for Partial Duality**:
    `partialDual (ofDartPerm σ) A = ofDartPerm (σ * alphaA A)`! -/
theorem partialDual_ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    partialDual (ofDartPerm σ) A = ofDartPerm (σ * alphaA A) := by
  have hα_inv : (alphaA A)⁻¹ = alphaA A := by
    apply Equiv.Perm.ext; rintro ⟨e, b⟩; rfl
  have hmul_inv : ∀ d : Dart m, (σ * alphaA A)⁻¹ d = alphaA A (σ⁻¹ d) := fun d => by
    rw [mul_inv_rev, hα_inv]; rfl
  apply RibbonGraph.ext; apply Equiv.Perm.ext; rintro ⟨e, q⟩
  change swap12 A (ofDartPermFun σ (swap12 A (e, q))) = ofDartPermFun (σ * alphaA A) (e, q)
  fin_cases q <;> dsimp only
  · have hsw0 : swap12 A (e, ⟨0, by decide⟩) = (e, ⟨0, by decide⟩) := by
      by_cases h : e ∈ A <;> simp [swap12, qSwap12, h]
    rw [hsw0]
    dsimp only [ofDartPermFun]
    rw [hmul_inv]
    rcases h : σ⁻¹ (e, false) with ⟨de, db⟩
    by_cases hmem : de ∈ A <;> cases db <;> simp [swap12, qSwap12, alphaA, hmem]
  · by_cases he : e ∈ A
    · have hsw1 : swap12 A (e, ⟨1, by decide⟩) = (e, ⟨2, by decide⟩) := by simp [swap12, qSwap12, he]
      rw [hsw1]
      dsimp only [ofDartPermFun]
      rw [Equiv.Perm.mul_apply]
      have hα : alphaA A (e, true) = (e, false) := by simp [alphaA, he]
      rw [hα]
      rcases h : σ (e, false) with ⟨de, db⟩
      by_cases hmem : de ∈ A <;> cases db <;> simp [dartToFlag, swap12, qSwap12, hmem]
    · have hsw1 : swap12 A (e, ⟨1, by decide⟩) = (e, ⟨1, by decide⟩) := by simp [swap12, he]
      rw [hsw1]
      dsimp only [ofDartPermFun]
      rw [Equiv.Perm.mul_apply]
      have hα : alphaA A (e, true) = (e, true) := by simp [alphaA, he]
      rw [hα]
      rcases h : σ (e, true) with ⟨de, db⟩
      by_cases hmem : de ∈ A <;> cases db <;> simp [dartToFlag, swap12, qSwap12, hmem]
  · by_cases he : e ∈ A
    · have hsw2 : swap12 A (e, ⟨2, by decide⟩) = (e, ⟨1, by decide⟩) := by simp [swap12, qSwap12, he]
      rw [hsw2]
      dsimp only [ofDartPermFun]
      rw [Equiv.Perm.mul_apply]
      have hα : alphaA A (e, false) = (e, true) := by simp [alphaA, he]
      rw [hα]
      rcases h : σ (e, true) with ⟨de, db⟩
      by_cases hmem : de ∈ A <;> cases db <;> simp [dartToFlag, swap12, qSwap12, hmem]
    · have hsw2 : swap12 A (e, ⟨2, by decide⟩) = (e, ⟨2, by decide⟩) := by simp [swap12, he]
      rw [hsw2]
      dsimp only [ofDartPermFun]
      rw [Equiv.Perm.mul_apply]
      have hα : alphaA A (e, false) = (e, false) := by simp [alphaA, he]
      rw [hα]
      rcases h : σ (e, false) with ⟨de, db⟩
      by_cases hmem : de ∈ A <;> cases db <;> simp [dartToFlag, swap12, qSwap12, hmem]
  · have hsw3 : swap12 A (e, ⟨3, by decide⟩) = (e, ⟨3, by decide⟩) := by
      by_cases h : e ∈ A <;> simp [swap12, qSwap12, h]
    rw [hsw3]
    dsimp only [ofDartPermFun]
    rw [hmul_inv]
    rcases h : σ⁻¹ (e, true) with ⟨de, db⟩
    by_cases hmem : de ∈ A <;> cases db <;> simp [swap12, qSwap12, alphaA, hmem]

/-- Canonical equivalence `Dart m ≃ ColDart baseCol`. -/
def dartEquivBaseCol (m : ℕ) : Dart m ≃ ColDart (m := m) baseCol where
  toFun d := ⟨dartToFlag d, by rcases d with ⟨e, b⟩; cases b <;> rfl⟩
  invFun x := (x.1.1, x.1.2 == 3)
  left_inv d := by rcases d with ⟨e, b⟩; cases b <;> rfl
  right_inv x := by
    rcases x with ⟨⟨e, q⟩, hq⟩
    apply Subtype.ext
    fin_cases q
    · rfl
    · simp [baseCol] at hq
    · simp [baseCol] at hq
    · rfl

/-- Exact vertex count of `ofDartPerm σ` equals `numCycles σ`. -/
theorem numVertices_ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    numVertices (ofDartPerm σ) = numCycles σ := by
  rw [numVertices_eq_numCycles_colSigma (ofDartPerm σ) baseCol (ofDartPerm_isOrientCol σ)]
  unfold numCycles
  let e := dartEquivBaseCol m
  have hconj : ∀ d : Dart m, colSigma (ofDartPerm σ) baseCol (ofDartPerm_isOrientCol σ) (e d) = e (σ d) := by
    intro ⟨edge, b⟩
    apply Subtype.ext
    cases b <;> rfl
  have hsc : ∀ d₁ d₂ : Dart m,
      (colSigma (ofDartPerm σ) baseCol (ofDartPerm_isOrientCol σ)).SameCycle (e d₁) (e d₂) ↔
      σ.SameCycle d₁ d₂ := by
    have hpow : ∀ (n : ℕ) (d : Dart m),
        ((colSigma (ofDartPerm σ) baseCol (ofDartPerm_isOrientCol σ)) ^ n) (e d) = e ((σ ^ n) d) := by
      intro n; induction n with
      | zero => intro d; rfl
      | succ n ih =>
        intro d; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hconj]
    intro d₁ d₂
    constructor
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [hpow n d₁] at hn
      exact ⟨(n : ℤ), by simpa using e.injective hn⟩
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by simp [hpow n d₁, hn]⟩
  refine Fintype.card_congr ?_
  exact
    { toFun := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm x))
        (fun x y (h : (colSigma (ofDartPerm σ) baseCol (ofDartPerm_isOrientCol σ)).SameCycle x y) =>
          Quotient.sound ((hsc (e.symm x) (e.symm y)).mp (by simpa using h)))
      invFun := Quotient.lift (fun d => Quotient.mk (Equiv.Perm.SameCycle.setoid _) (e d))
        (fun d₁ d₂ (h : σ.SameCycle d₁ d₂) => Quotient.sound ((hsc d₁ d₂).mpr h))
      left_inv := fun q => Quotient.inductionOn q (fun x => by simp)
      right_inv := fun q => Quotient.inductionOn q (fun d => by simp) }

/-- Exact face count of `ofDartPerm σ` equals `numCycles (σ * alphaA Finset.univ)`. -/
theorem numFaces_ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    numFaces (ofDartPerm σ) = numCycles (σ * alphaA Finset.univ) := by
  rw [← numVertices_fullDual, partialDual_ofDartPerm, numVertices_ofDartPerm]

/-- Exact vertex and face counts of `partialDual (ofDartPerm σ) A`. -/
theorem numVertices_partialDual_ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    numVertices (partialDual (ofDartPerm σ) A) = numCycles (σ * alphaA A) := by
  rw [partialDual_ofDartPerm, numVertices_ofDartPerm]

theorem numFaces_partialDual_ofDartPerm {m : ℕ} (σ : Equiv.Perm (Dart m)) (A : Finset (Fin m)) :
    numFaces (partialDual (ofDartPerm σ) A) = numCycles (σ * alphaA Aᶜ) := by
  have hmul : alphaA A * alphaA Finset.univ = alphaA Aᶜ := by
    ext ⟨e, b⟩ <;> (by_cases h : e ∈ A <;> simp [alphaA, h])
  rw [partialDual_ofDartPerm, numFaces_ofDartPerm, mul_assoc, hmul]

/-- Exact universal cycle-counting theorem via explicit orbit labeling:
    if `lab : α → β` is surjective and `π.SameCycle x y ↔ lab x = lab y`, then `numCycles π = card β`. -/
theorem numCycles_eq_card_of_labeling {α β : Type*} [Fintype α] [Fintype β]
    (π : Equiv.Perm α) (lab : α → β)
    (hsurj : Function.Surjective lab)
    (hiff : ∀ x y : α, π.SameCycle x y ↔ lab x = lab y) :
    numCycles π = Fintype.card β := by
  unfold numCycles
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.lift lab (fun x y h => (hiff x y).mp h)) ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => Quotient.sound ((hiff x y).mpr h)) heq
  · intro b
    obtain ⟨x, rfl⟩ := hsurj b
    exact ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x, rfl⟩

/-- Kernel-computable cycle count on `Fin N` via unique minimum of each cycle (`∀ k : Fin N, x ≤ (π^k) x`)! -/
def compCycleCount {N : ℕ} (π : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter (fun x : Fin N => ∀ k : Fin N, x ≤ (π ^ k.val) x)).card

theorem numCycles_eq_compCycleCount {N : ℕ} (π : Equiv.Perm (Fin N)) :
    numCycles π = compCycleCount π := by
  have hlt_N : ∀ x y : Fin N, π.SameCycle x y → ∃ k : Fin N, (π ^ k.val) x = y := by
    intro x y hsc
    obtain ⟨k₀, hk₀⟩ := hsc.exists_nat_pow_eq
    let k := Nat.find (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y)
    have hk_eq : (π ^ k) x = y := Nat.find_spec (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y)
    have hk_lt : k < N := by
      by_contra hge
      have hNle : N ≤ k := by omega
      have hnot_inj : ¬ Function.Injective (fun j : Fin (N + 1) => (π ^ j.val) x) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        have := Fin.val_ne_of_ne hij_ne; omega
      have hex_pair : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (π ^ a) x = (π ^ b) x := by
        rcases hlt_or with h | h
        · exact ⟨i.val, j.val, h, by omega, hij_eq⟩
        · exact ⟨j.val, i.val, h, by omega, hij_eq.symm⟩
      obtain ⟨a, b, hab, hbN, heq⟩ := hex_pair
      have hshorter : (π ^ (k - (b - a))) x = y := by
        have hadd : (k - b) + b = k := by omega
        have hadd2 : (k - b) + a = k - (b - a) := by omega
        calc (π ^ (k - (b - a))) x
            = (π ^ ((k - b) + a)) x := by rw [hadd2]
          _ = (π ^ (k - b)) ((π ^ a) x) := by rw [pow_add]; rfl
          _ = (π ^ (k - b)) ((π ^ b) x) := by rw [heq]
          _ = (π ^ ((k - b) + b)) x := by rw [pow_add]; rfl
          _ = (π ^ k) x := by rw [hadd]
          _ = y := hk_eq
      exact Nat.find_min (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y) (by omega : k - (b - a) < k) hshorter
    exact ⟨⟨k, hk_lt⟩, hk_eq⟩
  let S := Finset.univ.filter (fun x : Fin N => ∀ k : Fin N, x ≤ (π ^ k.val) x)
  unfold numCycles compCycleCount
  rw [← Fintype.card_coe]
  symm
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun x : { x : Fin N // x ∈ S } => Quotient.mk (Equiv.Perm.SameCycle.setoid π) x.1) ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    apply Subtype.ext
    have hsc : π.SameCycle x y := Quotient.exact heq
    obtain ⟨kx, hkx⟩ := hlt_N x y hsc
    obtain ⟨ky, hky⟩ := hlt_N y x hsc.symm
    have hx' := (Finset.mem_filter.mp hx).2 kx
    have hy' := (Finset.mem_filter.mp hy).2 ky
    rw [hkx] at hx'; rw [hky] at hy'
    exact le_antisymm hx' hy'
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    let orb := Finset.univ.filter (fun y : Fin N => π.SameCycle x y)
    have horb_ne : orb.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Equiv.Perm.SameCycle.refl π x⟩⟩
    let m0 := orb.min' horb_ne
    have hm0_mem : m0 ∈ orb := Finset.min'_mem orb horb_ne
    have hm0_sc : π.SameCycle x m0 := (Finset.mem_filter.mp hm0_mem).2
    have hm0_S : m0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ m0, fun k => ?_⟩
      have hmem : (π ^ k.val) m0 ∈ orb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0_sc.trans ⟨(k.val : ℤ), by simp⟩⟩
      exact Finset.min'_le orb _ hmem
    exact ⟨⟨m0, hm0_S⟩, Quotient.sound hm0_sc.symm⟩

/-- Equivalence `Dart m ≃ Fin (2 * m)` for fast kernel-computable cycle counting. -/
def dartToFin (m : ℕ) : Dart m ≃ Fin (2 * m) where
  toFun d := ⟨2 * d.1.val + (if d.2 then 1 else 0), by
    rcases d with ⟨⟨e, he⟩, b⟩; cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, i.val % 2 == 1)
  left_inv d := by
    rcases d with ⟨⟨e, he⟩, b⟩
    cases b
    · apply Prod.ext
      · apply Fin.ext; simp
      · simp
    · apply Prod.ext
      · apply Fin.ext; simp; omega
      · simp
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val % 2 = 1
    · simp [h]; omega
    · have h0 : i.val % 2 = 0 := by omega
      simp [h0]; omega

theorem numCycles_dart_eq_comp {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    numCycles σ = compCycleCount ((dartToFin m).permCongr σ) := by
  rw [← numCycles_eq_compCycleCount]
  unfold numCycles
  let e := dartToFin m
  have hpow : ∀ (n : ℕ) (d : Dart m), ((e.permCongr σ) ^ n) (e d) = e ((σ ^ n) d) := by
    intro n; induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
  have hsc : ∀ d₁ d₂ : Dart m, σ.SameCycle d₁ d₂ ↔ (e.permCongr σ).SameCycle (e d₁) (e d₂) := by
    intro d₁ d₂; constructor
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by simp [hpow n d₁, hn]⟩
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [hpow n d₁] at hn
      exact ⟨(n : ℤ), by simpa using e.injective hn⟩
  refine Fintype.card_congr ?_
  exact
    { toFun := Quotient.lift (fun d => Quotient.mk (Equiv.Perm.SameCycle.setoid _) (e d))
        (fun d₁ d₂ (h : σ.SameCycle d₁ d₂) => Quotient.sound ((hsc d₁ d₂).mp h))
      invFun := Quotient.lift (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm i))
        (fun i j (h : (e.permCongr σ).SameCycle i j) =>
          Quotient.sound ((hsc (e.symm i) (e.symm j)).mpr (by simpa using h)))
      left_inv := fun q => Quotient.inductionOn q (fun d => by simp)
      right_inv := fun q => Quotient.inductionOn q (fun i => by simp) }

/-! ============================================================================
    SECTION 6: UNIVERSAL PARAMETRIC `K_{2, k}` CLOSED FORM, UNIQUE PLANAR DUALS,
    SHARP `r = 1` (`C_4`) WEAK TRAP & LINEAR ESCAPE RADIUS `ρ = 2r = |E|/2`
    ============================================================================ -/

/-- Helper: one step along `σ` preserves `compGraph (ofDartPerm σ)` reachability. -/
theorem compGraph_ofDartPerm_step {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Dart m) :
    (compGraph (ofDartPerm σ)).Reachable (dartToFlag d) (dartToFlag (σ d)) := by
  have h1 := (reachable_orbGraph3_of_apply (ofDartPerm σ).tau1 (tau0 m) (tau2 m) (dartToFlag d)).2.2
  have h2 := (reachable_orbGraph3_of_apply (ofDartPerm σ).tau1 (tau0 m) (tau2 m) (tau2 m (dartToFlag d))).1
  have heq : (ofDartPerm σ).tau1 (tau2 m (dartToFlag d)) = dartToFlag (σ d) := by
    rcases d with ⟨e, b⟩; cases b <;> rfl
  rw [heq] at h2
  exact h1.trans h2

/-- Helper: if `0 < m` and every `(e, 0)` is `compGraph`-reachable from `(0, 0)`, then `numComponents G = 1`. -/
theorem numComponents_eq_one_of_all_edges_reachable {m : ℕ} (hm : 0 < m) (G : RibbonGraph m)
    (hreach : ∀ e : Fin m, (compGraph G).Reachable (⟨0, hm⟩, 0) (e, 0)) :
    numComponents G = 1 := by
  have hall : ∀ x : Flag m, (compGraph G).Reachable (⟨0, hm⟩, 0) x := fun ⟨e, q⟩ =>
    (hreach e).trans (compGraph_reachable_same_edge G e 0 q)
  have : Unique (compGraph G).ConnectedComponent :=
    { default := (compGraph G).connectedComponentMk (⟨0, hm⟩, 0)
      uniq := fun c => c.ind (fun x => SimpleGraph.ConnectedComponent.eq.mpr (hall x).symm) }
  exact Fintype.card_unique

/-- Helper: extensionality for `Dart m`. -/
theorem dart_ext {m : ℕ} {a b : Dart m} (h1 : a.1.val = b.1.val) (h2 : a.2 = b.2) : a = b :=
  Prod.ext (Fin.ext h1) h2

/-- Standard planar dart permutation for the complete bipartite graph `K_{2, k}` (`2k` edges):
    path `i ∈ Fin k` has edges `2i` (hub `U` to `w_i`) and `2i + 1` (hub `V` to `w_i`). -/
def k2kFun (k : ℕ) (hk : 2 ≤ k) (d : Dart (2 * k)) : Dart (2 * k) :=
  let i := d.1.val / 2
  if d.2 then
    if d.1.val % 2 = 0 then (⟨2 * i + 1, by have := d.1.isLt; omega⟩, true)
    else (⟨2 * i, by have := d.1.isLt; omega⟩, true)
  else
    if d.1.val % 2 = 0 then
      (⟨2 * ((i + 1) % k), by have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega⟩, false)
    else
      (⟨2 * ((i + k - 1) % k) + 1, by have := Nat.mod_lt (i + k - 1) (by omega : 0 < k); omega⟩, false)

def k2kInvFun (k : ℕ) (hk : 2 ≤ k) (d : Dart (2 * k)) : Dart (2 * k) :=
  let i := d.1.val / 2
  if d.2 then
    if d.1.val % 2 = 0 then (⟨2 * i + 1, by have := d.1.isLt; omega⟩, true)
    else (⟨2 * i, by have := d.1.isLt; omega⟩, true)
  else
    if d.1.val % 2 = 0 then
      (⟨2 * ((i + k - 1) % k), by have := Nat.mod_lt (i + k - 1) (by omega : 0 < k); omega⟩, false)
    else
      (⟨2 * ((i + 1) % k) + 1, by have := Nat.mod_lt (i + 1) (by omega : 0 < k); omega⟩, false)

theorem mod_pred_succ {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    ((i + 1) % k + k - 1) % k = i := by
  by_cases h : i + 1 = k
  · have hlt : k - 1 < k := by omega
    rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt]; omega
  · have hlt : i + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i + 1 + k - 1 = i + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem mod_succ_pred {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    ((i + k - 1) % k + 1) % k = i := by
  by_cases h : i = 0
  · subst h
    have hlt : k - 1 < k := by omega
    rw [Nat.zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hk, Nat.mod_self]
  · have h1 : i + k - 1 = (i - 1) + k := by omega
    have hlt : i - 1 < k := by omega
    have hsub : i - 1 + 1 = i := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, hsub, Nat.mod_eq_of_lt hi]

def k2kPerm (k : ℕ) (hk : 2 ≤ k) : Equiv.Perm (Dart (2 * k)) where
  toFun := k2kFun k hk
  invFun := k2kInvFun k hk
  left_inv d := by
    rcases d with ⟨⟨e, he⟩, b⟩
    unfold k2kFun k2kInvFun
    cases b
    · dsimp only
      by_cases hp : e % 2 = 0
      · simp only [hp, ite_true]
        have hmul_mod : 2 * ((e / 2 + 1) % k) % 2 = 0 := by omega
        have hmul_div : 2 * ((e / 2 + 1) % k) / 2 = (e / 2 + 1) % k := by omega
        simp only [Bool.false_eq_true, ite_false, hmul_mod, ite_true, hmul_div]
        refine dart_ext ?_ rfl
        have h := mod_pred_succ (k := k) (i := e / 2) (by omega) (by omega)
        dsimp only; rw [h]; omega
      · simp only [hp, ite_false]
        have hmul_mod : ¬ (2 * ((e / 2 + k - 1) % k) + 1) % 2 = 0 := by omega
        have hmul_div : (2 * ((e / 2 + k - 1) % k) + 1) / 2 = (e / 2 + k - 1) % k := by omega
        simp only [Bool.false_eq_true, ite_false, hmul_mod, hmul_div]
        refine dart_ext ?_ rfl
        have h := mod_succ_pred (k := k) (i := e / 2) (by omega) (by omega)
        dsimp only; rw [h]; omega
    · dsimp only
      by_cases hp : e % 2 = 0
      · simp only [hp, ite_true]
        have hmul_mod : ¬ (2 * (e / 2) + 1) % 2 = 0 := by omega
        have hmul_div : (2 * (e / 2) + 1) / 2 = e / 2 := by omega
        simp only [hmul_mod, ite_false, hmul_div]
        refine dart_ext ?_ rfl; dsimp only; omega
      · simp only [hp, ite_false]
        have hmul_mod : (2 * (e / 2)) % 2 = 0 := by omega
        have hmul_div : (2 * (e / 2)) / 2 = e / 2 := by omega
        simp only [ite_true, hmul_mod, hmul_div]
        refine dart_ext ?_ rfl; dsimp only; omega
  right_inv d := by
    rcases d with ⟨⟨e, he⟩, b⟩
    unfold k2kFun k2kInvFun
    cases b
    · dsimp only
      by_cases hp : e % 2 = 0
      · simp only [hp, ite_true]
        have hmul_mod : 2 * ((e / 2 + k - 1) % k) % 2 = 0 := by omega
        have hmul_div : 2 * ((e / 2 + k - 1) % k) / 2 = (e / 2 + k - 1) % k := by omega
        simp only [Bool.false_eq_true, ite_false, hmul_mod, ite_true, hmul_div]
        refine dart_ext ?_ rfl
        have h := mod_succ_pred (k := k) (i := e / 2) (by omega) (by omega)
        dsimp only; rw [h]; omega
      · simp only [hp, ite_false]
        have hmul_mod : ¬ (2 * ((e / 2 + 1) % k) + 1) % 2 = 0 := by omega
        have hmul_div : (2 * ((e / 2 + 1) % k) + 1) / 2 = (e / 2 + 1) % k := by omega
        simp only [Bool.false_eq_true, ite_false, hmul_mod, hmul_div]
        refine dart_ext ?_ rfl
        have h := mod_pred_succ (k := k) (i := e / 2) (by omega) (by omega)
        dsimp only; rw [h]; omega
    · dsimp only
      by_cases hp : e % 2 = 0
      · simp only [hp, ite_true]
        have hmul_mod : ¬ (2 * (e / 2) + 1) % 2 = 0 := by omega
        have hmul_div : (2 * (e / 2) + 1) / 2 = e / 2 := by omega
        simp only [hmul_mod, ite_false, hmul_div]
        refine dart_ext ?_ rfl; dsimp only; omega
      · simp only [hp, ite_false]
        have hmul_mod : (2 * (e / 2)) % 2 = 0 := by omega
        have hmul_div : (2 * (e / 2)) / 2 = e / 2 := by omega
        simp only [ite_true, hmul_mod, hmul_div]
        refine dart_ext ?_ rfl; dsimp only; omega

/-- Standard planar ribbon graph `K_{2, k}` (`k ≥ 2`, `2k` edges). -/
def k2kRibbon (k : ℕ) (hk : 2 ≤ k) : RibbonGraph (2 * k) :=
  ofDartPerm (k2kPerm k hk)

theorem k2kRibbon_numComponents (k : ℕ) (hk : 2 ≤ k) :
    numComponents (k2kRibbon k hk) = 1 := by
  apply numComponents_eq_one_of_all_edges_reachable (by omega : 0 < 2 * k)
  have heven : ∀ (i : ℕ) (hi : i < k),
      (compGraph (k2kRibbon k hk)).Reachable (⟨0, by omega⟩, 0) (⟨2 * i, by omega⟩, 0) := by
    intro i; induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hstep := compGraph_ofDartPerm_step (k2kPerm k hk) (⟨2 * i, by omega⟩, false)
      have hcalc : k2kPerm k hk (⟨2 * i, by omega⟩, false) = (⟨2 * (i + 1), by omega⟩, false) := by
        have hmod : (2 * i) % 2 = 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        refine dart_ext ?_ ?_
        · change (k2kFun k hk (⟨2 * i, by omega⟩, false)).1.val = 2 * (i + 1)
          simp only [k2kFun, Bool.false_eq_true, ite_false, hmod, ite_true, hdiv, Nat.mod_eq_of_lt hi]
        · change (k2kFun k hk (⟨2 * i, by omega⟩, false)).2 = false
          simp only [k2kFun, Bool.false_eq_true, ite_false, hmod, ite_true]
      rw [hcalc] at hstep
      exact h1.trans hstep
  intro ⟨e, he⟩
  by_cases hp : e % 2 = 0
  · have h := heven (e / 2) (by omega)
    have h2e : 2 * (e / 2) = e := by omega
    have heq : (⟨2 * (e / 2), by omega⟩ : Fin (2 * k)) = ⟨e, he⟩ := Fin.ext h2e
    rwa [heq] at h
  · have h1 := heven (e / 2) (by omega)
    have h2 := compGraph_reachable_same_edge (k2kRibbon k hk) ⟨2 * (e / 2), by omega⟩ 0 3
    have hstep := compGraph_ofDartPerm_step (k2kPerm k hk) (⟨2 * (e / 2), by omega⟩, true)
    have hcalc : k2kPerm k hk (⟨2 * (e / 2), by omega⟩, true) = (⟨e, he⟩, true) := by
      have hmod : (2 * (e / 2)) % 2 = 0 := by omega
      have hdiv : (2 * (e / 2)) / 2 = e / 2 := by omega
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * (e / 2), by omega⟩, true)).1.val = e
        simp only [k2kFun, ite_true, hmod, hdiv]; omega
      · change (k2kFun k hk (⟨2 * (e / 2), by omega⟩, true)).2 = true
        simp only [k2kFun, ite_true, hmod]
    rw [hcalc] at hstep
    have h3 := compGraph_reachable_same_edge (k2kRibbon k hk) ⟨e, he⟩ 3 0
    exact ((h1.trans h2).trans hstep).trans h3

/-- Path-type predicates for a subset `A ⊆ Fin (2*k)` of `K_{2, k}`:
    `k2kPath00` = neither edge in `A`; `k2kPath11` = both edges in `A`. -/
def k2kPath00 {k : ℕ} (A : Finset (Fin (2 * k))) (i : Fin k) : Prop :=
  ⟨2 * i.val, by omega⟩ ∉ A ∧ ⟨2 * i.val + 1, by omega⟩ ∉ A

def k2kPath11 {k : ℕ} (A : Finset (Fin (2 * k))) (i : Fin k) : Prop :=
  ⟨2 * i.val, by omega⟩ ∈ A ∧ ⟨2 * i.val + 1, by omega⟩ ∈ A

/-- Helper: cyclic next/prev on `Fin k`. -/
def finNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

def finPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩

theorem finPrev_finNext {k : ℕ} (hk : 0 < k) (i : Fin k) : finPrev hk (finNext hk i) = i :=
  Fin.ext (mod_pred_succ hk i.isLt)

theorem finNext_finPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : finNext hk (finPrev hk i) = i :=
  Fin.ext (mod_succ_pred hk i.isLt)

/-- Four canonical dart constructors for path `i : Fin k` in `K_{2, k}`. -/
def k2kU {k : ℕ} (i : Fin k) : Dart (2 * k) := (⟨2 * i.val, by omega⟩, false)
def k2kV {k : ℕ} (i : Fin k) : Dart (2 * k) := (⟨2 * i.val + 1, by omega⟩, false)
def k2kW0 {k : ℕ} (i : Fin k) : Dart (2 * k) := (⟨2 * i.val, by omega⟩, true)
def k2kW1 {k : ℕ} (i : Fin k) : Dart (2 * k) := (⟨2 * i.val + 1, by omega⟩, true)

/-- Exact action of `π = k2kPerm k hk * alphaA A` on all 4 darts of path `i`. -/
theorem k2k_pi_apply {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin (2 * k))) (i : Fin k) :
    let π := k2kPerm k hk * alphaA A
    let e0 : Fin (2 * k) := ⟨2 * i.val, by omega⟩
    let e1 : Fin (2 * k) := ⟨2 * i.val + 1, by omega⟩
    (π (k2kU i) = if e0 ∈ A then k2kW1 i else k2kU (finNext (by omega) i)) ∧
    (π (k2kV i) = if e1 ∈ A then k2kW0 i else k2kV (finPrev (by omega) i)) ∧
    (π (k2kW0 i) = if e0 ∈ A then k2kU (finNext (by omega) i) else k2kW1 i) ∧
    (π (k2kW1 i) = if e1 ∈ A then k2kV (finPrev (by omega) i) else k2kW0 i) := by
  have hk0 : 0 < k := by omega
  have hmod0 : (2 * i.val) % 2 = 0 := by omega
  have hdiv0 : (2 * i.val) / 2 = i.val := by omega
  have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
    · simp only [h, ite_true, Equiv.Perm.mul_apply, k2kU, k2kW1, alphaA, Equiv.coe_fn_mk, Bool.not_false]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, true)).1.val = 2 * i.val + 1
        simp [k2kFun, hmod0, hdiv0]
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, true)).2 = true
        simp [k2kFun, hmod0]
    · simp only [h, ite_false, Equiv.Perm.mul_apply, k2kU, finNext, alphaA, Equiv.coe_fn_mk]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, false)).1.val = 2 * ((i.val + 1) % k)
        simp [k2kFun, hmod0, hdiv0]
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, false)).2 = false
        simp [k2kFun, hmod0]
  · by_cases h : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
    · simp only [h, ite_true, Equiv.Perm.mul_apply, k2kV, k2kW0, alphaA, Equiv.coe_fn_mk, Bool.not_false]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, true)).1.val = 2 * i.val
        simp [k2kFun, hdiv1]
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, true)).2 = true
        simp [k2kFun]
    · simp only [h, ite_false, Equiv.Perm.mul_apply, k2kV, finPrev, alphaA, Equiv.coe_fn_mk]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, false)).1.val = 2 * ((i.val + k - 1) % k) + 1
        simp [k2kFun, hdiv1]
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, false)).2 = false
        simp [k2kFun]
  · by_cases h : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
    · simp only [h, ite_true, Equiv.Perm.mul_apply, k2kW0, k2kU, finNext, alphaA, Equiv.coe_fn_mk, Bool.not_true]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, false)).1.val = 2 * ((i.val + 1) % k)
        simp [k2kFun, hmod0, hdiv0]
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, false)).2 = false
        simp [k2kFun, hmod0]
    · simp only [h, ite_false, Equiv.Perm.mul_apply, k2kW0, k2kW1, alphaA, Equiv.coe_fn_mk]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, true)).1.val = 2 * i.val + 1
        simp [k2kFun, hmod0, hdiv0]
      · change (k2kFun k hk (⟨2 * i.val, by omega⟩, true)).2 = true
        simp [k2kFun, hmod0]
  · by_cases h : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
    · simp only [h, ite_true, Equiv.Perm.mul_apply, k2kW1, k2kV, finPrev, alphaA, Equiv.coe_fn_mk, Bool.not_true]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, false)).1.val = 2 * ((i.val + k - 1) % k) + 1
        simp [k2kFun, hdiv1]
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, false)).2 = false
        simp [k2kFun]
    · simp only [h, ite_false, Equiv.Perm.mul_apply, k2kW1, k2kW0, alphaA, Equiv.coe_fn_mk]
      refine dart_ext ?_ ?_
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, true)).1.val = 2 * i.val
        simp [k2kFun, hdiv1]
      · change (k2kFun k hk (⟨2 * i.val + 1, by omega⟩, true)).2 = true
        simp [k2kFun]

/-- Helper: every dart `d : Dart (2 * k)` is one of `k2kU i, k2kV i, k2kW0 i, k2kW1 i`. -/
theorem dart_cases_k2k {k : ℕ} (d : Dart (2 * k)) :
    let i : Fin k := ⟨d.1.val / 2, by omega⟩
    (d = k2kU i) ∨ (d = k2kV i) ∨ (d = k2kW0 i) ∨ (d = k2kW1 i) := by
  rcases d with ⟨⟨e, he⟩, b⟩
  cases b
  · by_cases hp : e % 2 = 0
    · left; refine dart_ext ?_ rfl; dsimp only [k2kU]; omega
    · right; left; refine dart_ext ?_ rfl; dsimp only [k2kV]; omega
  · by_cases hp : e % 2 = 0
    · right; right; left; refine dart_ext ?_ rfl; dsimp only [k2kW0]; omega
    · right; right; right; refine dart_ext ?_ rfl; dsimp only [k2kW1]; omega

/-- **Exact Closed-Form Vertex Count for ALL Partial Duals of `K_{2, k}` (`k ≥ 2`)**:
    `numVertices ((K_{2,k})^A) = |S00(A)| + (if |S11(A)| = 0 then 2 else |S11(A)|)`! -/
theorem k2k_numVertices_formula {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin (2 * k))) :
    let s00 := (Finset.univ.filter (fun i : Fin k => k2kPath00 A i)).card
    let s11 := (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card
    numVertices (partialDual (k2kRibbon k hk) A) = s00 + if s11 = 0 then 2 else s11 := by
  dsimp only
  rw [k2kRibbon, numVertices_partialDual_ofDartPerm]
  let π := k2kPerm k hk * alphaA A
  have hk0 : 0 < k := by omega
  have hstep_same : ∀ d : Dart (2 * k), π.SameCycle d (π d) := fun _ => ⟨1, by simp⟩
  have hsame_u_next : ∀ i : Fin k, ¬ k2kPath11 A i → π.SameCycle (k2kU i) (k2kU (finNext hk0 i)) := by
    intro i hnot
    obtain ⟨hu, _, hw0, hw1⟩ := k2k_pi_apply hk A i
    by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
    · have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∉ A := fun h1 => hnot ⟨h0, h1⟩
      simp only [h0, ite_true] at hu hw0
      simp only [h1, ite_false] at hw1
      exact ((hu ▸ hstep_same (k2kU i)).trans (hw1 ▸ hstep_same (k2kW1 i))).trans
        (hw0 ▸ hstep_same (k2kW0 i))
    · simp only [h0, ite_false] at hu
      exact hu ▸ hstep_same (k2kU i)
  have hsame_v_prev : ∀ i : Fin k, ¬ k2kPath11 A i → π.SameCycle (k2kV i) (k2kV (finPrev hk0 i)) := by
    intro i hnot
    obtain ⟨_, hv, hw0, hw1⟩ := k2k_pi_apply hk A i
    by_cases h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
    · have h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∉ A := fun h0 => hnot ⟨h0, h1⟩
      simp only [h1, ite_true] at hv hw1
      simp only [h0, ite_false] at hw0
      exact ((hv ▸ hstep_same (k2kV i)).trans (hw0 ▸ hstep_same (k2kW0 i))).trans
        (hw1 ▸ hstep_same (k2kW1 i))
    · simp only [h1, ite_false] at hv
      exact hv ▸ hstep_same (k2kV i)
  by_cases h11_zero : (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card = 0
  · simp only [h11_zero, ite_true]
    have hno11 : ∀ i : Fin k, ¬ k2kPath11 A i := fun i h => by
      have hpos : 0 < (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
      omega
    -- Orbit labels: `Fin 2 ⊕ { i : Fin k // k2kPath00 A i }`
    let lab : Dart (2 * k) → Fin 2 ⊕ { i : Fin k // k2kPath00 A i } := fun d =>
      let i : Fin k := ⟨d.1.val / 2, by omega⟩
      if d.2 then
        if h00 : k2kPath00 A i then Sum.inr ⟨i, h00⟩
        else if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A then Sum.inl 0
        else Sum.inl 1
      else
        if d.1.val % 2 = 0 then Sum.inl 0 else Sum.inl 1
    have hlab_u : ∀ i : Fin k, lab (k2kU i) = Sum.inl 0 := fun i => by
      have hm : (2 * i.val) % 2 = 0 := by omega
      simp [lab, k2kU, hm]
    have hlab_v : ∀ i : Fin k, lab (k2kV i) = Sum.inl 1 := fun i => by
      simp [lab, k2kV]
    have hlab_w : ∀ (i : Fin k) (d : Dart (2 * k)), (d = k2kW0 i ∨ d = k2kW1 i) →
        lab d = if h00 : k2kPath00 A i then Sum.inr ⟨i, h00⟩
          else if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A then Sum.inl 0 else Sum.inl 1 := by
      intro i d hd
      rcases hd with rfl | rfl
      · have hdiv : (2 * i.val) / 2 = i.val := by omega
        dsimp only [lab, k2kW0]
        simp only [ite_true, hdiv]
      · have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
        dsimp only [lab, k2kW1]
        simp only [ite_true, hdiv]
    have hlab_inv : ∀ d : Dart (2 * k), lab (π d) = lab d := by
      intro d
      rcases dart_cases_k2k d with h | h | h | h <;> rw [h] <;>
        (set i : Fin k := ⟨d.1.val / 2, by omega⟩; obtain ⟨hu, hv, hw0, hw1⟩ := k2k_pi_apply hk A i)
      · rw [hu, hlab_u]
        by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.1 h0
          simp only [h0, ite_true, hlab_w i _ (Or.inr rfl), hnot00, dite_false]
        · simp only [h0, ite_false, hlab_u]
      · rw [hv, hlab_v]
        by_cases h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.2 h1
          have hnot0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∉ A := fun h0 => hno11 i ⟨h0, h1⟩
          simp only [h1, ite_true, hlab_w i _ (Or.inl rfl), hnot00, dite_false, hnot0, ite_false]
        · simp only [h1, ite_false, hlab_v]
      · rw [hw0, hlab_w i _ (Or.inl rfl)]
        by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.1 h0
          simp only [h0, ite_true, hlab_u, hnot00, dite_false]
        · simp only [h0, ite_false, hlab_w i _ (Or.inr rfl)]
      · rw [hw1, hlab_w i _ (Or.inr rfl)]
        by_cases h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.2 h1
          have hnot0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∉ A := fun h0 => hno11 i ⟨h0, h1⟩
          simp only [h1, ite_true, hlab_v, hnot00, dite_false, hnot0, ite_false]
        · simp only [h1, ite_false, hlab_w i _ (Or.inl rfl)]
    have hlab_pow : ∀ (n : ℕ) (d : Dart (2 * k)), lab ((π ^ n) d) = lab d := by
      intro n; induction n with
      | zero => intro d; rfl
      | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hlab_inv, ih]
    have hall_u : ∀ i : Fin k, π.SameCycle (k2kU ⟨0, hk0⟩) (k2kU i) := by
      intro ⟨iv, hiv⟩
      induction iv with
      | zero => exact Equiv.Perm.SameCycle.refl π _
      | succ iv ih =>
        have hstep := hsame_u_next ⟨iv, by omega⟩ (hno11 _)
        have hnxt : finNext hk0 ⟨iv, by omega⟩ = ⟨iv + 1, hiv⟩ := Fin.ext (Nat.mod_eq_of_lt hiv)
        rw [hnxt] at hstep
        exact (ih (by omega)).trans hstep
    have hall_v : ∀ i : Fin k, π.SameCycle (k2kV ⟨0, hk0⟩) (k2kV i) := by
      intro ⟨iv, hiv⟩
      induction iv with
      | zero => exact Equiv.Perm.SameCycle.refl π _
      | succ iv ih =>
        have hstep := hsame_v_prev ⟨iv + 1, hiv⟩ (hno11 _)
        have hprv : finPrev hk0 ⟨iv + 1, hiv⟩ = ⟨iv, by omega⟩ := by
          apply Fin.ext; dsimp only [finPrev]
          have h1 : iv + 1 + k - 1 = iv + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hprv] at hstep
        exact (ih (by omega)).trans hstep.symm
    have hdart_rep : ∀ d : Dart (2 * k),
        match lab d with
        | Sum.inl 0 => π.SameCycle (k2kU ⟨0, hk0⟩) d
        | Sum.inl 1 => π.SameCycle (k2kV ⟨0, hk0⟩) d
        | Sum.inr ⟨i, _⟩ => π.SameCycle (k2kW0 i) d := by
      intro d
      rcases dart_cases_k2k d with h | h | h | h <;> rw [h] <;>
        (set i : Fin k := ⟨d.1.val / 2, by omega⟩; obtain ⟨hu, hv, hw0, hw1⟩ := k2k_pi_apply hk A i)
      · rw [hlab_u]; exact hall_u i
      · rw [hlab_v]; exact hall_v i
      · rw [hlab_w i _ (Or.inl rfl)]
        split_ifs with h00 h0
        · exact Equiv.Perm.SameCycle.refl π _
        · simp only [h0, ite_true] at hw0
          exact (hall_u (finNext hk0 i)).trans (hw0 ▸ hstep_same (k2kW0 i)).symm
        · have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A := by
            by_contra hn1; exact h00 ⟨h0, hn1⟩
          simp only [h1, ite_true] at hv
          exact (hall_v i).trans (hv ▸ hstep_same (k2kV i))
      · rw [hlab_w i _ (Or.inr rfl)]
        split_ifs with h00 h0
        · have hnot0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∉ A := h00.1
          simp only [hnot0, ite_false] at hw0
          exact hw0 ▸ hstep_same (k2kW0 i)
        · simp only [h0, ite_true] at hu
          exact (hall_u i).trans (hu ▸ hstep_same (k2kU i))
        · have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A := by
            by_contra hn1; exact h00 ⟨h0, hn1⟩
          simp only [h1, ite_true] at hw1
          exact (hall_v (finPrev hk0 i)).trans (hw1 ▸ hstep_same (k2kW1 i)).symm
    have hiff : ∀ x y : Dart (2 * k), π.SameCycle x y ↔ lab x = lab y := by
      intro x y; constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        rw [← hn, hlab_pow]
      · intro heq
        have hx := hdart_rep x; have hy := hdart_rep y
        rw [heq] at hx
        cases hly : lab y with
        | inl b =>
          fin_cases b
          · simp only [hly] at hx hy; exact hx.symm.trans hy
          · simp only [hly] at hx hy; exact hx.symm.trans hy
        | inr j =>
          simp only [hly] at hx hy; exact hx.symm.trans hy
    have hsurj : Function.Surjective lab := by
      rintro (b | ⟨i, hi⟩)
      · fin_cases b
        · exact ⟨k2kU ⟨0, hk0⟩, hlab_u _⟩
        · exact ⟨k2kV ⟨0, hk0⟩, hlab_v _⟩
      · refine ⟨k2kW0 i, ?_⟩
        rw [hlab_w i _ (Or.inl rfl)]; simp [hi]
    rw [numCycles_eq_card_of_labeling π lab hsurj hiff]
    simp [Fintype.card_subtype, add_comm]
  · -- Case `s11 ≥ 1`: every path in `S11` creates a U-turn, giving `s11` hub cycles + `s00` isolated cycles!
    simp only [h11_zero, ite_false]
    have hex11 : ∃ i : Fin k, k2kPath11 A i := by
      have hpos : 0 < (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    -- Distance counter-clockwise from `j` to the closest `i ∈ S11`
    have hex_dist : ∀ j : Fin k, ∃ d : ℕ, d < k ∧ k2kPath11 A ⟨(j.val + k - d) % k, Nat.mod_lt _ hk0⟩ := by
      intro j
      obtain ⟨i, hi⟩ := hex11
      let d := (j.val + k - i.val) % k
      have hd : d < k := Nat.mod_lt _ hk0
      refine ⟨d, hd, ?_⟩
      have heq : (j.val + k - d) % k = i.val := by
        by_cases hle : i.val ≤ j.val
        · have hd_eq : d = j.val - i.val := by
            dsimp only [d]; have : j.val + k - i.val = (j.val - i.val) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq]; have : j.val + k - (j.val - i.val) = i.val + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hd_eq : d = j.val + k - i.val := by
            dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd_eq]; have : j.val + k - (j.val + k - i.val) = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
      have hfin : (⟨(j.val + k - d) % k, Nat.mod_lt _ hk0⟩ : Fin k) = i := Fin.ext heq
      rwa [hfin]
    let dist11 : Fin k → ℕ := fun j => Nat.find (hex_dist j)
    let prev11 : Fin k → { i : Fin k // k2kPath11 A i } := fun j =>
      ⟨⟨(j.val + k - dist11 j) % k, Nat.mod_lt _ hk0⟩, (Nat.find_spec (hex_dist j)).2⟩
    have hdist_lt : ∀ j : Fin k, dist11 j < k := fun j => (Nat.find_spec (hex_dist j)).1
    have hprev11_of_mem : ∀ (j : Fin k) (hj : k2kPath11 A j), prev11 j = ⟨j, hj⟩ := by
      intro j hj
      have h0 : dist11 j = 0 := by
        have hle := Nat.find_min' (hex_dist j) (m := 0) ⟨hk0, by
          have : (⟨(j.val + k - 0) % k, Nat.mod_lt _ hk0⟩ : Fin k) = j := Fin.ext (by
            dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          rwa [this]⟩
        exact Nat.eq_zero_of_le_zero hle
      apply Subtype.ext; apply Fin.ext
      change (j.val + k - dist11 j) % k = j.val
      rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hstep_back : ∀ (j : Fin k) (d : ℕ), d + 1 < k →
        (finPrev hk0 j).val + k - d ≡ j.val + k - (d + 1) [MOD k] := by
      intro j d hd
      dsimp only [finPrev]
      by_cases hj0 : j.val = 0
      · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        change (k - 1 + k - d) % k = (k - (d + 1)) % k
        have h1 : k - 1 + k - d = (k - (d + 1)) + k := by omega
        rw [h1, Nat.add_mod_right]
      · have h1 : j.val + k - 1 = (j.val - 1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        change (j.val - 1 + k - d) % k = (j.val + k - (d + 1)) % k
        congr 1; omega
    have hprev11_of_not : ∀ (j : Fin k), ¬ k2kPath11 A j → prev11 j = prev11 (finPrev hk0 j) := by
      intro j hnot
      have hpos : 0 < dist11 j := by
        by_contra h0
        have h0' : dist11 j = 0 := by omega
        have hsp := (Nat.find_spec (hex_dist j)).2
        have heq : (⟨(j.val + k - dist11 j) % k, Nat.mod_lt _ hk0⟩ : Fin k) = j := Fin.ext (by
          dsimp only; rw [h0', Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        rw [heq] at hsp; exact hnot hsp
      have hdj_lt : dist11 j < k := hdist_lt j
      have hd_prev : dist11 (finPrev hk0 j) = dist11 j - 1 := by
        apply le_antisymm
        · apply Nat.find_min' (hex_dist (finPrev hk0 j))
          refine ⟨by omega, ?_⟩
          have hmod := hstep_back j (dist11 j - 1) (by omega)
          have hsub : dist11 j - 1 + 1 = dist11 j := by omega
          rw [hsub] at hmod
          have hfin : (⟨((finPrev hk0 j).val + k - (dist11 j - 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
              ⟨(j.val + k - dist11 j) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hmod
          rw [hfin]; exact (Nat.find_spec (hex_dist j)).2
        · by_contra hlt
          have hlt' : dist11 (finPrev hk0 j) + 1 < dist11 j := by omega
          have hmod := hstep_back j (dist11 (finPrev hk0 j)) (by omega)
          have hfin : (⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
              ⟨((finPrev hk0 j).val + k - dist11 (finPrev hk0 j)) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hmod.symm
          have hhit : k2kPath11 A ⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ := by
            rw [hfin]; exact (Nat.find_spec (hex_dist (finPrev hk0 j))).2
          exact Nat.find_min (hex_dist j) hlt' ⟨by omega, hhit⟩
      apply Subtype.ext; apply Fin.ext
      change (j.val + k - dist11 j) % k = ((finPrev hk0 j).val + k - dist11 (finPrev hk0 j)) % k
      rw [hd_prev]
      have hmod := hstep_back j (dist11 j - 1) (by omega)
      have hsub : dist11 j - 1 + 1 = dist11 j := by omega
      rw [hsub] at hmod
      exact hmod.symm
    let lab : Dart (2 * k) → { i : Fin k // k2kPath11 A i } ⊕ { i : Fin k // k2kPath00 A i } := fun d =>
      let i : Fin k := ⟨d.1.val / 2, by omega⟩
      if d.2 then
        if h00 : k2kPath00 A i then Sum.inr ⟨i, h00⟩
        else if h11 : k2kPath11 A i then
          if d.1.val % 2 = 0 then Sum.inl ⟨i, h11⟩ else Sum.inl (prev11 (finPrev hk0 i))
        else if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A then Sum.inl (prev11 (finPrev hk0 i))
        else Sum.inl (prev11 i)
      else
        if d.1.val % 2 = 0 then Sum.inl (prev11 (finPrev hk0 i)) else Sum.inl (prev11 i)
    have hlab_u : ∀ i : Fin k, lab (k2kU i) = Sum.inl (prev11 (finPrev hk0 i)) := fun i => by
      have hm : (2 * i.val) % 2 = 0 := by omega
      simp [lab, k2kU, hm]
    have hlab_v : ∀ i : Fin k, lab (k2kV i) = Sum.inl (prev11 i) := fun i => by
      have hd : (2 * i.val + 1) / 2 = i.val := by omega
      have hi : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin k) = i := Fin.ext hd
      simp [lab, k2kV, hi]
    have hlab_w0 : ∀ i : Fin k, lab (k2kW0 i) =
        if h00 : k2kPath00 A i then Sum.inr ⟨i, h00⟩
        else if h11 : k2kPath11 A i then Sum.inl ⟨i, h11⟩
        else if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A then Sum.inl (prev11 (finPrev hk0 i))
        else Sum.inl (prev11 i) := fun i => by
      have hm : (2 * i.val) % 2 = 0 := by omega
      simp [lab, k2kW0, hm]
    have hlab_w1 : ∀ i : Fin k, lab (k2kW1 i) =
        if h00 : k2kPath00 A i then Sum.inr ⟨i, h00⟩
        else if k2kPath11 A i then Sum.inl (prev11 (finPrev hk0 i))
        else if (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A then Sum.inl (prev11 (finPrev hk0 i))
        else Sum.inl (prev11 i) := fun i => by
      have hd : (2 * i.val + 1) / 2 = i.val := by omega
      dsimp only [lab, k2kW1]
      have hm : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [ite_true, hd, hm, ite_false, dite_eq_ite]
    have hlab_inv : ∀ d : Dart (2 * k), lab (π d) = lab d := by
      intro d
      rcases dart_cases_k2k d with h | h | h | h <;> rw [h] <;>
        (set i : Fin k := ⟨d.1.val / 2, by omega⟩; obtain ⟨hu, hv, hw0, hw1⟩ := k2k_pi_apply hk A i)
      · rw [hu, hlab_u]
        by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.1 h0
          simp only [h0, ite_true, hlab_w1, hnot00, dite_false]
          split_ifs <;> rfl
        · have hnot11 : ¬ k2kPath11 A i := fun h11 => h0 h11.1
          simp only [h0, ite_false, hlab_u, finPrev_finNext]
          exact congrArg Sum.inl (hprev11_of_not i hnot11)
      · rw [hv, hlab_v]
        by_cases h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.2 h1
          simp only [h1, ite_true, hlab_w0, hnot00, dite_false]
          by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
          · have h11 : k2kPath11 A i := ⟨h0, h1⟩
            simp only [h11, dite_true]
            exact congrArg Sum.inl (hprev11_of_mem i h11).symm
          · have hnot11 : ¬ k2kPath11 A i := fun h11 => h0 h11.1
            simp only [hnot11, dite_false, h0, ite_false]
        · have hnot11 : ¬ k2kPath11 A i := fun h11 => h1 h11.2
          simp only [h1, ite_false, hlab_v]
          exact congrArg Sum.inl (hprev11_of_not i hnot11).symm
      · rw [hw0, hlab_w0]
        by_cases h0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.1 h0
          simp only [h0, ite_true, hlab_u, finPrev_finNext, hnot00, dite_false]
          by_cases h11 : k2kPath11 A i
          · simp only [h11, dite_true]; exact congrArg Sum.inl (hprev11_of_mem i h11)
          · simp only [h11, dite_false]; exact congrArg Sum.inl (hprev11_of_not i h11)
        · have hnot11 : ¬ k2kPath11 A i := fun h11 => h0 h11.1
          simp only [h0, ite_false, hlab_w1, hnot11, dite_false]
      · rw [hw1, hlab_w1]
        by_cases h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A
        · have hnot00 : ¬ k2kPath00 A i := fun h00 => h00.2 h1
          simp only [h1, ite_true, hlab_v, hnot00, dite_false]
          by_cases h11 : k2kPath11 A i
          · simp only [h11, ite_true]
          · have hnot0 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∉ A := fun h0 => h11 ⟨h0, h1⟩
            simp only [h11, ite_false, hnot0]
            exact congrArg Sum.inl (hprev11_of_not i h11).symm
        · have hnot11 : ¬ k2kPath11 A i := fun h11 => h1 h11.2
          simp only [h1, ite_false, hlab_w0, hnot11, dite_false]
    have hlab_pow : ∀ (n : ℕ) (d : Dart (2 * k)), lab ((π ^ n) d) = lab d := by
      intro n; induction n with
      | zero => intro d; rfl
      | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hlab_inv, ih]
    -- Every `v_j` is in the same `π`-cycle as `v_(prev11 j)` (by induction on `dist11 j`),
    -- and every `u_(finNext j)` is in the same `π`-cycle as `v_(prev11 j)`!
    have hv_to_prev : ∀ (d : ℕ) (j : Fin k), dist11 j = d → π.SameCycle (k2kV (prev11 j).1) (k2kV j) := by
      intro d; induction d with
      | zero =>
        intro j h0
        have heq : (prev11 j).1 = j := Fin.ext (by
          change (j.val + k - dist11 j) % k = j.val
          rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        rw [heq]
      | succ d ih =>
        intro j hd
        have hnot11 : ¬ k2kPath11 A j := by
          intro h11
          have h0 : dist11 j = 0 := by
            have hle := Nat.find_min' (hex_dist j) (m := 0) ⟨hk0, by
              have : (⟨(j.val + k - 0) % k, Nat.mod_lt _ hk0⟩ : Fin k) = j := Fin.ext (by
                dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
              rwa [this]⟩
            exact Nat.eq_zero_of_le_zero hle
          omega
        have hprev_eq := hprev11_of_not j hnot11
        have hdist_prev : dist11 (finPrev hk0 j) = d := by
          apply le_antisymm
          · apply Nat.find_min' (hex_dist (finPrev hk0 j))
            have hlt_k : d + 1 < k := hd ▸ hdist_lt j
            refine ⟨by omega, ?_⟩
            have hmod := hstep_back j d hlt_k
            have hfin : (⟨((finPrev hk0 j).val + k - d) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨(j.val + k - dist11 j) % k, Nat.mod_lt _ hk0⟩ := Fin.ext (hd ▸ hmod)
            rw [hfin]; exact (Nat.find_spec (hex_dist j)).2
          · by_contra hlt
            have hlt' : dist11 (finPrev hk0 j) + 1 < dist11 j := by omega
            have hmod := hstep_back j (dist11 (finPrev hk0 j)) (by have := hdist_lt j; omega)
            have hfin : (⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨((finPrev hk0 j).val + k - dist11 (finPrev hk0 j)) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hmod.symm
            have hhit : k2kPath11 A ⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ := by
              rw [hfin]; exact (Nat.find_spec (hex_dist (finPrev hk0 j))).2
            exact Nat.find_min (hex_dist j) hlt' ⟨by have := hdist_lt j; omega, hhit⟩
        have h1 := ih (finPrev hk0 j) hdist_prev
        rw [← hprev_eq] at h1
        exact h1.trans (hsame_v_prev j hnot11).symm
    have hu_to_prev : ∀ (d : ℕ) (j : Fin k), dist11 j = d →
        π.SameCycle (k2kV (prev11 j).1) (k2kU (finNext hk0 j)) := by
      intro d; induction d with
      | zero =>
        intro j h0
        have heq : (prev11 j).1 = j := Fin.ext (by
          change (j.val + k - dist11 j) % k = j.val
          rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
        have h11 : k2kPath11 A j := heq ▸ (prev11 j).2
        obtain ⟨_, hv, hw0, _⟩ := k2k_pi_apply hk A j
        simp only [h11.1, h11.2, ite_true] at hv hw0
        rw [heq]
        exact (hv ▸ hstep_same (k2kV j)).trans (hw0 ▸ hstep_same (k2kW0 j))
      | succ d ih =>
        intro j hd
        have hnot11 : ¬ k2kPath11 A j := by
          intro h11
          have h0 : dist11 j = 0 := by
            have hle := Nat.find_min' (hex_dist j) (m := 0) ⟨hk0, by
              have : (⟨(j.val + k - 0) % k, Nat.mod_lt _ hk0⟩ : Fin k) = j := Fin.ext (by
                dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
              rwa [this]⟩
            exact Nat.eq_zero_of_le_zero hle
          omega
        have hprev_eq := hprev11_of_not j hnot11
        have hdist_prev : dist11 (finPrev hk0 j) = d := by
          apply le_antisymm
          · apply Nat.find_min' (hex_dist (finPrev hk0 j))
            have hlt_k : d + 1 < k := hd ▸ hdist_lt j
            refine ⟨by omega, ?_⟩
            have hmod := hstep_back j d hlt_k
            have hfin : (⟨((finPrev hk0 j).val + k - d) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨(j.val + k - dist11 j) % k, Nat.mod_lt _ hk0⟩ := Fin.ext (hd ▸ hmod)
            rw [hfin]; exact (Nat.find_spec (hex_dist j)).2
          · by_contra hlt
            have hlt' : dist11 (finPrev hk0 j) + 1 < dist11 j := by omega
            have hmod := hstep_back j (dist11 (finPrev hk0 j)) (by have := hdist_lt j; omega)
            have hfin : (⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ : Fin k) =
                ⟨((finPrev hk0 j).val + k - dist11 (finPrev hk0 j)) % k, Nat.mod_lt _ hk0⟩ := Fin.ext hmod.symm
            have hhit : k2kPath11 A ⟨(j.val + k - (dist11 (finPrev hk0 j) + 1)) % k, Nat.mod_lt _ hk0⟩ := by
              rw [hfin]; exact (Nat.find_spec (hex_dist (finPrev hk0 j))).2
            exact Nat.find_min (hex_dist j) hlt' ⟨by have := hdist_lt j; omega, hhit⟩
        have h1 := ih (finPrev hk0 j) hdist_prev
        rw [← hprev_eq, finNext_finPrev] at h1
        exact h1.trans (hsame_u_next j hnot11)
    have hdart_rep : ∀ d : Dart (2 * k),
        match lab d with
        | Sum.inl p => π.SameCycle (k2kV p.1) d
        | Sum.inr q => π.SameCycle (k2kW0 q.1) d := by
      intro d
      rcases dart_cases_k2k d with h | h | h | h <;> rw [h] <;>
        (set i : Fin k := ⟨d.1.val / 2, by omega⟩; obtain ⟨hu, hv, hw0, hw1⟩ := k2k_pi_apply hk A i)
      · rw [hlab_u]
        have := hu_to_prev (dist11 (finPrev hk0 i)) (finPrev hk0 i) rfl
        rwa [finNext_finPrev] at this
      · rw [hlab_v]; exact hv_to_prev (dist11 i) i rfl
      · rw [hlab_w0]
        split_ifs with h00 h11 h0
        · exact Equiv.Perm.SameCycle.refl π _
        · simp only [h11.2, ite_true] at hv
          exact hv ▸ hstep_same (k2kV i)
        · simp only [h0, ite_true] at hw0
          have h1 := hu_to_prev (dist11 i) i rfl
          rw [hprev11_of_not i h11] at h1
          exact h1.trans (hw0 ▸ hstep_same (k2kW0 i)).symm
        · have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A := by
            by_contra hn1; exact h00 ⟨h0, hn1⟩
          simp only [h1, ite_true] at hv
          exact (hv_to_prev (dist11 i) i rfl).trans (hv ▸ hstep_same (k2kV i))
      · rw [hlab_w1]
        split_ifs with h00 h11 h0
        · simp only [h00.1, ite_false] at hw0
          exact hw0 ▸ hstep_same (k2kW0 i)
        · simp only [h11.2, ite_true] at hw1
          exact (hv_to_prev (dist11 (finPrev hk0 i)) (finPrev hk0 i) rfl).trans
            (hw1 ▸ hstep_same (k2kW1 i)).symm
        · simp only [h0, ite_true] at hu
          have h1 := hu_to_prev (dist11 (finPrev hk0 i)) (finPrev hk0 i) rfl
          rw [finNext_finPrev] at h1
          exact h1.trans (hu ▸ hstep_same (k2kU i))
        · have h1 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ∈ A := by
            by_contra hn1; exact h00 ⟨h0, hn1⟩
          simp only [h1, ite_true] at hw1
          have h2 := hv_to_prev (dist11 (finPrev hk0 i)) (finPrev hk0 i) rfl
          rw [← hprev11_of_not i h11] at h2
          exact h2.trans (hw1 ▸ hstep_same (k2kW1 i)).symm
    have hiff : ∀ x y : Dart (2 * k), π.SameCycle x y ↔ lab x = lab y := by
      intro x y; constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        rw [← hn, hlab_pow]
      · intro heq
        have hx := hdart_rep x; have hy := hdart_rep y
        rw [heq] at hx
        cases hly : lab y with
        | inl p => simp only [hly] at hx hy; exact hx.symm.trans hy
        | inr q => simp only [hly] at hx hy; exact hx.symm.trans hy
    have hsurj : Function.Surjective lab := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · refine ⟨k2kV i, ?_⟩
        rw [hlab_v, hprev11_of_mem i hi]
      · refine ⟨k2kW0 i, ?_⟩
        rw [hlab_w0]; simp [hi]
    rw [numCycles_eq_card_of_labeling π lab hsurj hiff]
    simp [Fintype.card_subtype, add_comm]

/-- **Exact Closed-Form Face & Euler-Genus Formula for ALL Partial Duals of `K_{2, k}` (`k ≥ 2`)**! -/
theorem k2k_eulerGenus_formula {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin (2 * k))) :
    let s00 := (Finset.univ.filter (fun i : Fin k => k2kPath00 A i)).card
    let s11 := (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card
    numFaces (partialDual (k2kRibbon k hk) A) = s11 + (if s00 = 0 then 2 else s00) ∧
    eulerGenus (partialDual (k2kRibbon k hk) A) =
      2 + 2 * (k : ℤ) - (s00 : ℤ) - (s11 : ℤ) -
      (if s11 = 0 then (2 : ℤ) else (s11 : ℤ)) - (if s00 = 0 then (2 : ℤ) else (s00 : ℤ)) := by
  have hf_eq : numFaces (partialDual (k2kRibbon k hk) A) =
      numVertices (partialDual (k2kRibbon k hk) Aᶜ) := by
    rw [k2kRibbon, numFaces_partialDual_ofDartPerm, numVertices_partialDual_ofDartPerm]
  have hs00_compl : Finset.univ.filter (fun i : Fin k => k2kPath00 Aᶜ i) =
      Finset.univ.filter (fun i : Fin k => k2kPath11 A i) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, k2kPath00, k2kPath11, Finset.mem_compl, not_not]
  have hs11_compl : Finset.univ.filter (fun i : Fin k => k2kPath11 Aᶜ i) =
      Finset.univ.filter (fun i : Fin k => k2kPath00 A i) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, k2kPath00, k2kPath11, Finset.mem_compl]
  have hv := k2k_numVertices_formula hk A
  have hf := k2k_numVertices_formula hk Aᶜ
  rw [← hf_eq, hs00_compl, hs11_compl] at hf
  refine ⟨hf, ?_⟩
  unfold eulerGenus
  rw [numComponents_partialDual, k2kRibbon_numComponents k hk, hv, hf]
  push_cast
  split_ifs <;> ring

/-- **THEOREM 7 (`K2_2r_unique_planar_duals`)**:
    For EVERY `k ≥ 2` (and in particular `k = 2r` for every `r ≥ 2`), the planar complete
    bipartite ribbon graph `K_{2, k}` has ONLY TWO planar partial duals: `∅` and `Finset.univ`! -/
theorem K2_2r_unique_planar_duals {k : ℕ} (hk : 2 ≤ k) (A : Finset (Fin (2 * k))) :
    eulerGenus (partialDual (k2kRibbon k hk) A) = 0 ↔ A = ∅ ∨ A = Finset.univ := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin k => k2kPath00 A i))
      (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)) := by
    rw [Finset.disjoint_filter]
    intro i _ h00 h11; exact h00.1 h11.1
  have hsum_le : (Finset.univ.filter (fun i : Fin k => k2kPath00 A i)).card +
      (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hle := Finset.card_le_univ
      (Finset.univ.filter (fun i : Fin k => k2kPath00 A i) ∪
        Finset.univ.filter (fun i : Fin k => k2kPath11 A i))
    simpa only [Fintype.card_fin] using hle
  have hgam := (k2k_eulerGenus_formula hk A).2
  set s00 := (Finset.univ.filter (fun i : Fin k => k2kPath00 A i)).card
  set s11 := (Finset.univ.filter (fun i : Fin k => k2kPath11 A i)).card
  constructor
  · intro hg0
    rw [hg0] at hgam
    by_cases h0 : s00 = 0 <;> by_cases h1 : s11 = 0
    · simp only [h0, h1, ite_true] at hgam; omega
    · simp only [h0, h1, ite_true, ite_false] at hgam
      have hs11_eq : s11 = k := by omega
      right
      have hall11 : ∀ i : Fin k, k2kPath11 A i := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath11 A i) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hs11_eq)
        intro i
        have := Finset.mem_filter.mp (hfilt.symm ▸ Finset.mem_univ i)
        exact this.2
      ext ⟨e, he⟩
      simp only [Finset.mem_univ, iff_true]
      have h11 := hall11 ⟨e / 2, by omega⟩
      by_cases hp : e % 2 = 0
      · have h2e : 2 * (e / 2) = e := by omega
        have heq : (⟨2 * (e / 2), by omega⟩ : Fin (2 * k)) = ⟨e, he⟩ := Fin.ext h2e
        exact heq ▸ h11.1
      · have h2e : 2 * (e / 2) + 1 = e := by omega
        have heq : (⟨2 * (e / 2) + 1, by omega⟩ : Fin (2 * k)) = ⟨e, he⟩ := Fin.ext h2e
        exact heq ▸ h11.2
    · simp only [h0, h1, ite_true, ite_false] at hgam
      have hs00_eq : s00 = k := by omega
      left
      have hall00 : ∀ i : Fin k, k2kPath00 A i := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath00 A i) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hs00_eq)
        intro i
        have := Finset.mem_filter.mp (hfilt.symm ▸ Finset.mem_univ i)
        exact this.2
      ext ⟨e, he⟩
      simp only [Finset.notMem_empty, iff_false]
      have h00 := hall00 ⟨e / 2, by omega⟩
      by_cases hp : e % 2 = 0
      · have h2e : 2 * (e / 2) = e := by omega
        have heq : (⟨2 * (e / 2), by omega⟩ : Fin (2 * k)) = ⟨e, he⟩ := Fin.ext h2e
        exact heq ▸ h00.1
      · have h2e : 2 * (e / 2) + 1 = e := by omega
        have heq : (⟨2 * (e / 2) + 1, by omega⟩ : Fin (2 * k)) = ⟨e, he⟩ := Fin.ext h2e
        exact heq ▸ h00.2
    · simp only [h0, h1, ite_false] at hgam; omega
  · rintro (rfl | rfl)
    · have hs00 : s00 = k := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath00 (∅ : Finset (Fin (2 * k))) i) = Finset.univ := by
          ext i; simp [k2kPath00]
        change (Finset.univ.filter (fun i : Fin k => k2kPath00 (∅ : Finset (Fin (2 * k))) i)).card = k
        rw [hfilt]; simp
      have hs11 : s11 = 0 := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath11 (∅ : Finset (Fin (2 * k))) i) = ∅ := by
          ext i; simp [k2kPath11]
        change (Finset.univ.filter (fun i : Fin k => k2kPath11 (∅ : Finset (Fin (2 * k))) i)).card = 0
        rw [hfilt]; simp
      have hne0 : s00 ≠ 0 := by omega
      rw [hgam]; simp only [hs11, hne0, ite_true, ite_false]; omega
    · have hs00 : s00 = 0 := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath00 (Finset.univ : Finset (Fin (2 * k))) i) = ∅ := by
          ext i; simp [k2kPath00]
        change (Finset.univ.filter (fun i : Fin k => k2kPath00 (Finset.univ : Finset (Fin (2 * k))) i)).card = 0
        rw [hfilt]; simp
      have hs11 : s11 = k := by
        have hfilt : Finset.univ.filter (fun i : Fin k => k2kPath11 (Finset.univ : Finset (Fin (2 * k))) i) = Finset.univ := by
          ext i; simp [k2kPath11]
        change (Finset.univ.filter (fun i : Fin k => k2kPath11 (Finset.univ : Finset (Fin (2 * k))) i)).card = k
        rw [hfilt]; simp
      have hne1 : s11 ≠ 0 := by omega
      rw [hgam]; simp only [hs00, hne1, ite_true, ite_false]; omega

/-- Trap subset `A_r` for `K_{2, 2r}` (`2r` edges = first `r` 2-paths). -/
def k2rTrapMask (r : ℕ) : Finset (Fin (2 * (2 * r))) :=
  Finset.univ.filter (fun e : Fin (2 * (2 * r)) => e.val < 2 * r)

theorem k2rTrapMask_card (r : ℕ) : (k2rTrapMask r).card = 2 * r := by
  unfold k2rTrapMask
  let f : Fin (2 * r) ↪ Fin (2 * (2 * r)) :=
    ⟨fun i => ⟨i.val, by have := i.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : Finset.univ.filter (fun e : Fin (2 * (2 * r)) => e.val < 2 * r) =
      Finset.univ.map f := by
    ext ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro hlt; exact ⟨⟨e, hlt⟩, Fin.ext rfl⟩
    · rintro ⟨⟨i, hi⟩, heq⟩; cases heq; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The trapped toroidal ribbon graph `G_r := (K_{2, 2r})^{A_r}` (`r ≥ 1`, `4r` edges). -/
def k2rTrapRibbon (r : ℕ) (hr : 1 ≤ r) : RibbonGraph (2 * (2 * r)) :=
  partialDual (k2kRibbon (2 * r) (by omega)) (k2rTrapMask r)

/-- **THEOREM 8 (`K2_2r_linear_escape_radius`)**:
    For EVERY `r ≥ 2`, the toroidal ribbon graph `G_r = (K_{2, 2r})^{A_r}` (`m = 4r` edges) satisfies:
    1. `IsOrientable G_r` and `numComponents G_r = 1`;
    2. `eulerGenus G_r = 2`;
    3. Every one of the `4r` single-edge partial duals has `eulerGenus = 4` (`IsStrictLocalMin G_r`);
    4. Every flip set `B` with `B.card < 2 * r` satisfies `2 ≤ eulerGenus (partialDual G_r B)`;
    5. Escape is achieved at exact Hamming distance `2 * r = m / 2`:
       `∃ B, B.card = 2 * r ∧ eulerGenus (partialDual G_r B) = 0`! -/
theorem K2_2r_linear_escape_radius (r : ℕ) (hr : 2 ≤ r) :
    IsOrientable (k2rTrapRibbon r (by omega)) ∧
    numComponents (k2rTrapRibbon r (by omega)) = 1 ∧
    eulerGenus (k2rTrapRibbon r (by omega)) = 2 ∧
    (∀ e : Fin (2 * (2 * r)), eulerGenus (partialDual (k2rTrapRibbon r (by omega)) {e}) = 4) ∧
    IsStrictLocalMin (k2rTrapRibbon r (by omega)) ∧
    (∀ B : Finset (Fin (2 * (2 * r))), B.card < 2 * r →
      2 ≤ eulerGenus (partialDual (k2rTrapRibbon r (by omega)) B)) ∧
    (∃ B : Finset (Fin (2 * (2 * r))), B.card = 2 * r ∧
      eulerGenus (partialDual (k2rTrapRibbon r (by omega)) B) = 0) := by
  have hk : 2 ≤ 2 * r := by omega
  let G0 := k2kRibbon (2 * r) hk
  let Ar := k2rTrapMask r
  have hor0 : IsOrientable G0 := ofDartPerm_orientable _
  have hor : IsOrientable (k2rTrapRibbon r (by omega)) :=
    (partialDual_involutive_and_preserves_orientable G0).2.2.2.2.2 Ar |>.mpr hor0
  have hcomp : numComponents (k2rTrapRibbon r (by omega)) = 1 := by
    rw [k2rTrapRibbon, numComponents_partialDual, k2kRibbon_numComponents]
  have hs00_Ar : (Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 Ar i)).card = r := by
    have heq : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 Ar i) =
        Finset.univ.filter (fun i : Fin (2 * r) => r ≤ i.val) := by
      ext ⟨i, hi⟩; simp [k2kPath00, Ar, k2rTrapMask]; omega
    rw [heq]
    let f : Fin r ↪ Fin (2 * r) :=
      ⟨fun j => ⟨r + j.val, by have := j.isLt; omega⟩,
        fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hmap : Finset.univ.filter (fun i : Fin (2 * r) => r ≤ i.val) = Finset.univ.map f := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      constructor
      · intro hge; exact ⟨⟨i - r, by omega⟩, Fin.ext (by change r + (i - r) = i; omega)⟩
      · rintro ⟨⟨j, hj⟩, heq'⟩; cases heq'; omega
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hs11_Ar : (Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 Ar i)).card = r := by
    have heq : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 Ar i) =
        Finset.univ.filter (fun i : Fin (2 * r) => i.val < r) := by
      ext ⟨i, hi⟩; simp [k2kPath11, Ar, k2rTrapMask]; omega
    rw [heq]
    let f : Fin r ↪ Fin (2 * r) :=
      ⟨fun j => ⟨j.val, by have := j.isLt; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : Finset.univ.filter (fun i : Fin (2 * r) => i.val < r) = Finset.univ.map f := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      constructor
      · intro hlt; exact ⟨⟨i, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨⟨j, hj⟩, heq'⟩; cases heq'; omega
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hgam_Ar : eulerGenus (k2rTrapRibbon r (by omega)) = 2 := by
    have h := (k2k_eulerGenus_formula hk Ar).2
    rw [hs00_Ar, hs11_Ar] at h
    have hr0 : r ≠ 0 := by omega
    simp only [hr0, ite_false] at h
    change eulerGenus (partialDual G0 Ar) = 2
    change eulerGenus (partialDual G0 Ar) = _ at h
    omega
  have h1nbr : ∀ e : Fin (2 * (2 * r)), eulerGenus (partialDual (k2rTrapRibbon r (by omega)) {e}) = 4 := by
    intro e
    rw [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1]
    let A' := symmDiff Ar {e}
    let idx : Fin (2 * r) := ⟨e.val / 2, by omega⟩
    have hgam' := (k2k_eulerGenus_formula hk A').2
    by_cases hlt : e.val < 2 * r
    · -- Flipping an edge in `Ar` breaks ONE `(1,1)` path `idx` into mixed, leaving `s00 = r, s11 = r - 1 ≥ 1`!
      have hs00' : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 A' i) =
          Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 Ar i) := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, k2kPath00, A', Finset.mem_symmDiff,
          Finset.mem_singleton, Ar, k2rTrapMask, Finset.mem_filter, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun h => h1 (Or.inl ⟨h, fun heq => by omega⟩),
                  fun h => h2 (Or.inl ⟨h, fun heq => by omega⟩)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h1 h
            · omega
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h2 h
            · omega
      have hs11' : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 A' i) =
          (Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 Ar i)).erase idx := by
        ext i; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, k2kPath11, A', Finset.mem_symmDiff,
          Finset.mem_singleton, Ar, k2rTrapMask, Finset.mem_filter, Fin.ext_iff, idx]
        constructor
        · rintro ⟨h1, h2⟩
          have hne_i : i.val ≠ e.val / 2 := by
            intro heq
            by_cases hp : e.val % 2 = 0
            · rcases h1 with ⟨_, hne⟩ | ⟨_, hnot⟩ <;> omega
            · rcases h2 with ⟨_, hne⟩ | ⟨_, hnot⟩ <;> omega
          refine ⟨fun h => hne_i (congrArg Fin.val h), ?_, ?_⟩
          · rcases h1 with ⟨h, _⟩ | ⟨heq, _⟩ <;> omega
          · rcases h2 with ⟨h, _⟩ | ⟨heq, _⟩ <;> omega
        · rintro ⟨hne_i, h1, h2⟩
          have hne_val : i.val ≠ e.val / 2 := fun h => hne_i (Fin.ext h)
          exact ⟨Or.inl ⟨h1, fun heq => by omega⟩, Or.inl ⟨h2, fun heq => by omega⟩⟩
      have hidx_mem : idx ∈ Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 Ar i) := by
        simp [k2kPath11, Ar, k2rTrapMask, idx]; omega
      rw [hs00', hs11', Finset.card_erase_of_mem hidx_mem, hs00_Ar, hs11_Ar] at hgam'
      have hr0 : r ≠ 0 := by omega
      have hrm1 : r - 1 ≠ 0 := by omega
      simp only [hr0, hrm1, ite_false] at hgam'
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hgam'
      change eulerGenus (partialDual G0 (symmDiff (k2rTrapMask r) {e})) = _ at hgam'
      rw [hgam']; ring
    · -- Flipping an edge outside `Ar` breaks ONE `(0,0)` path `idx` into mixed, leaving `s00 = r - 1 ≥ 1, s11 = r`!
      have hs11' : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 A' i) =
          Finset.univ.filter (fun i : Fin (2 * r) => k2kPath11 Ar i) := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, k2kPath11, A', Finset.mem_symmDiff,
          Finset.mem_singleton, Ar, k2rTrapMask, Finset.mem_filter, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rcases h1 with ⟨h, _⟩ | ⟨heq, _⟩
            · exact h
            · rcases h2 with ⟨h, _⟩ | ⟨heq2, _⟩ <;> omega
          · rcases h2 with ⟨h, _⟩ | ⟨heq, _⟩
            · exact h
            · rcases h1 with ⟨h, _⟩ | ⟨heq2, _⟩ <;> omega
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inl ⟨h1, fun heq => by omega⟩, Or.inl ⟨h2, fun heq => by omega⟩⟩
      have hs00' : Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 A' i) =
          (Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 Ar i)).erase idx := by
        ext i; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, k2kPath00, A', Finset.mem_symmDiff,
          Finset.mem_singleton, Ar, k2rTrapMask, Finset.mem_filter, Fin.ext_iff, idx]
        constructor
        · rintro ⟨h1, h2⟩
          have hne_i : i.val ≠ e.val / 2 := by
            intro heq
            by_cases hp : e.val % 2 = 0
            · exact h1 (Or.inr ⟨by omega, by omega⟩)
            · exact h2 (Or.inr ⟨by omega, by omega⟩)
          refine ⟨fun h => hne_i (congrArg Fin.val h), fun h => h1 (Or.inl ⟨h, fun heq => by omega⟩),
                  fun h => h2 (Or.inl ⟨h, fun heq => by omega⟩)⟩
        · rintro ⟨hne_i, h1, h2⟩
          have hne_val : i.val ≠ e.val / 2 := fun h => hne_i (Fin.ext h)
          refine ⟨?_, ?_⟩
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h1 h
            · omega
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h2 h
            · omega
      have hidx_mem : idx ∈ Finset.univ.filter (fun i : Fin (2 * r) => k2kPath00 Ar i) := by
        simp [k2kPath00, Ar, k2rTrapMask, idx]; omega
      rw [hs00', hs11', Finset.card_erase_of_mem hidx_mem, hs00_Ar, hs11_Ar] at hgam'
      have hr0 : r ≠ 0 := by omega
      have hrm1 : r - 1 ≠ 0 := by omega
      simp only [hr0, hrm1, ite_false] at hgam'
      push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hgam'
      change eulerGenus (partialDual G0 (symmDiff (k2rTrapMask r) {e})) = _ at hgam'
      rw [hgam']; ring
  have hesc_lb : ∀ B : Finset (Fin (2 * (2 * r))), B.card < 2 * r →
      2 ≤ eulerGenus (partialDual (k2rTrapRibbon r (by omega)) B) := by
    intro B hBlt
    have horB : IsOrientable (partialDual (k2rTrapRibbon r (by omega)) B) :=
      (partialDual_involutive_and_preserves_orientable _).2.2.2.2.2 B |>.mpr hor
    obtain ⟨hnn, hev⟩ := eulerGenus_nonneg_and_even_of_orientable _ horB
    have hne0 : eulerGenus (partialDual (k2rTrapRibbon r (by omega)) B) ≠ 0 := by
      rw [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1,
          show G0 = k2kRibbon (2 * r) hk from rfl, ne_eq, K2_2r_unique_planar_duals hk]
      rintro (hem | hun)
      · have hBA : B = Ar := symmDiff_eq_bot.mp hem |> Eq.symm
        rw [hBA, k2rTrapMask_card] at hBlt; omega
      · have hBA : B = Arᶜ := by
          ext e; have := Finset.ext_iff.mp hun e
          simp only [Finset.mem_symmDiff, Finset.mem_univ, iff_true] at this
          simp only [Finset.mem_compl]
          tauto
        have hcard_c : Arᶜ.card = 2 * r := by
          rw [Finset.card_compl, Fintype.card_fin, k2rTrapMask_card]; omega
        rw [hBA, hcard_c] at hBlt; omega
    obtain ⟨t, ht⟩ := hev
    omega
  have hesc_ub : ∃ B : Finset (Fin (2 * (2 * r))), B.card = 2 * r ∧
      eulerGenus (partialDual (k2rTrapRibbon r (by omega)) B) = 0 := by
    refine ⟨Ar, k2rTrapMask_card r, ?_⟩
    rw [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1, symmDiff_self,
        show G0 = k2kRibbon (2 * r) hk from rfl, K2_2r_unique_planar_duals hk]
    exact Or.inl rfl
  refine ⟨hor, hcomp, hgam_Ar, h1nbr, fun e => by rw [hgam_Ar, h1nbr e]; omega, hesc_lb, hesc_ub⟩

/-- **THEOREM 5 (`C4_weak_trap_not_strict`)**:
    Sharp parameter boundary at `r = 1` (`K_{2, 2} = C_4`, `m = 4` edges):
    `G₁ = (K_{2,2})^{A₁}` is orientable and connected with `eulerGenus G₁ = 2`,
    all 4 single-edge partial duals have `eulerGenus = 2` (weak local min, NOT strict!),
    while global min is `0` (attained at `A₁`, `|A₁| = 2`). -/
theorem C4_weak_trap_not_strict :
    let G1 := k2rTrapRibbon 1 (le_refl 1)
    IsOrientable G1 ∧ numComponents G1 = 1 ∧
    eulerGenus G1 = 2 ∧
    (∀ e : Fin 4, eulerGenus (partialDual G1 {e}) = 2) ∧
    IsWeakLocalMin G1 ∧ ¬ IsStrictLocalMin G1 ∧ ¬ IsGlobalMin G1 := by
  have hk : 2 ≤ 2 * 1 := by omega
  let G0 := k2kRibbon (2 * 1) hk
  let A1 := k2rTrapMask 1
  have hor0 : IsOrientable G0 := ofDartPerm_orientable _
  have hor : IsOrientable (k2rTrapRibbon 1 (le_refl 1)) :=
    (partialDual_involutive_and_preserves_orientable G0).2.2.2.2.2 A1 |>.mpr hor0
  have hcomp : numComponents (k2rTrapRibbon 1 (le_refl 1)) = 1 := by
    rw [k2rTrapRibbon, numComponents_partialDual, k2kRibbon_numComponents]
  have hcard_fin2 : ∀ (p : Fin 2 → Prop),
      (Finset.univ.filter p).card = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := by
    intro p
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.filter_insert, Finset.filter_singleton]
    by_cases h0 : p 0 <;> by_cases h1 : p 1 <;> simp [h0, h1]
  have hgam : eulerGenus (k2rTrapRibbon 1 (le_refl 1)) = 2 := by
    have h := (k2k_eulerGenus_formula hk A1).2
    rw [hcard_fin2, hcard_fin2] at h
    have h00_0 : ¬ k2kPath00 A1 0 := by simp [k2kPath00, A1, k2rTrapMask]
    have h00_1 : k2kPath00 A1 1 := by simp [k2kPath00, A1, k2rTrapMask]
    have h11_0 : k2kPath11 A1 0 := by simp [k2kPath11, A1, k2rTrapMask]
    have h11_1 : ¬ k2kPath11 A1 1 := by simp [k2kPath11, A1, k2rTrapMask]
    simp only [h00_0, h00_1, h11_0, h11_1, ite_true, ite_false] at h
    exact h
  have h1nbr : ∀ e : Fin 4, eulerGenus (partialDual (k2rTrapRibbon 1 (le_refl 1)) {e}) = 2 := by
    intro e
    rw [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1]
    have h := (k2k_eulerGenus_formula hk (symmDiff A1 {e})).2
    rw [hcard_fin2, hcard_fin2] at h
    fin_cases e
    · have h00_0 : ¬ k2kPath00 (symmDiff A1 {⟨0, by decide⟩}) 0 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h00_1 : k2kPath00 (symmDiff A1 {⟨0, by decide⟩}) 1 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_0 : ¬ k2kPath11 (symmDiff A1 {⟨0, by decide⟩}) 0 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_1 : ¬ k2kPath11 (symmDiff A1 {⟨0, by decide⟩}) 1 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      simp only [h00_0, h00_1, h11_0, h11_1, ite_true, ite_false] at h
      exact h
    · have h00_0 : ¬ k2kPath00 (symmDiff A1 {⟨1, by decide⟩}) 0 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h00_1 : k2kPath00 (symmDiff A1 {⟨1, by decide⟩}) 1 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_0 : ¬ k2kPath11 (symmDiff A1 {⟨1, by decide⟩}) 0 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_1 : ¬ k2kPath11 (symmDiff A1 {⟨1, by decide⟩}) 1 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      simp only [h00_0, h00_1, h11_0, h11_1, ite_true, ite_false] at h
      exact h
    · have h00_0 : ¬ k2kPath00 (symmDiff A1 {⟨2, by decide⟩}) 0 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h00_1 : ¬ k2kPath00 (symmDiff A1 {⟨2, by decide⟩}) 1 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_0 : k2kPath11 (symmDiff A1 {⟨2, by decide⟩}) 0 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_1 : ¬ k2kPath11 (symmDiff A1 {⟨2, by decide⟩}) 1 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      simp only [h00_0, h00_1, h11_0, h11_1, ite_true, ite_false] at h
      exact h
    · have h00_0 : ¬ k2kPath00 (symmDiff A1 {⟨3, by decide⟩}) 0 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h00_1 : ¬ k2kPath00 (symmDiff A1 {⟨3, by decide⟩}) 1 := by
        simp [k2kPath00, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_0 : k2kPath11 (symmDiff A1 {⟨3, by decide⟩}) 0 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      have h11_1 : ¬ k2kPath11 (symmDiff A1 {⟨3, by decide⟩}) 1 := by
        simp [k2kPath11, A1, k2rTrapMask, Finset.mem_symmDiff]
      simp only [h00_0, h00_1, h11_0, h11_1, ite_true, ite_false] at h
      exact h
  have hnot_strict : ¬ IsStrictLocalMin (k2rTrapRibbon 1 (le_refl 1)) := by
    intro hst; have := hst 0; rw [hgam, h1nbr 0] at this; omega
  have hnot_glob : ¬ IsGlobalMin (k2rTrapRibbon 1 (le_refl 1)) := by
    intro hgl
    have h0 := hgl A1
    have hzero : eulerGenus (partialDual (k2rTrapRibbon 1 (le_refl 1)) A1) = 0 := by
      rw [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1, symmDiff_self,
          show G0 = k2kRibbon (2 * 1) hk from rfl, K2_2r_unique_planar_duals hk]
      exact Or.inl rfl
    rw [hgam, hzero] at h0; omega
  exact ⟨hor, hcomp, hgam, h1nbr, fun e => by rw [hgam, h1nbr e], hnot_strict, hnot_glob⟩

/-! ============================================================================
    SECTION 7: FAST KERNEL-COMPUTABLE CYCLE EVALUATOR & THEOREM 6 (`D_6` STRICT
    NON-GLOBAL 1-OPT MINIMUM WITH EXACT LAYER DISTRIBUTION `k = 1, 2, 3`)
    ============================================================================ -/

/-- Purely computable tail-recursive iteration of `f : α → α`. -/
def iterN {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

theorem iterN_eq_perm_pow {α : Type*} (π : Equiv.Perm α) (f : α → α)
    (hf : ∀ x, π x = f x) : ∀ (n : ℕ) (x : α), iterN f n x = (π ^ n) x
  | 0, _ => rfl
  | n + 1, x => by
    rw [iterN, iterN_eq_perm_pow π f hf n (f x), ← hf x, pow_succ, Equiv.Perm.mul_apply]

/-- Purely computable Boolean check that `x : Fin N` is the minimum element of its `f`-cycle. -/
def isCycleMinNat {N : ℕ} (f : Fin N → Fin N) (x : Fin N) : Bool :=
  (List.finRange N).all (fun k => decide (x.val ≤ (iterN f k.val x).val))

/-- Purely computable cycle counter on `Fin N` (zero `Classical`, fast under kernel `decide`). -/
def fastCycleCount {N : ℕ} (f : Fin N → Fin N) : ℕ :=
  ((List.finRange N).filter (fun x => isCycleMinNat f x)).length

theorem numCycles_eq_fastCycleCount {N : ℕ} (π : Equiv.Perm (Fin N)) (f : Fin N → Fin N)
    (hf : ∀ x, π x = f x) : numCycles π = fastCycleCount f := by
  rw [numCycles_eq_compCycleCount, compCycleCount, fastCycleCount]
  have hiff : ∀ x : Fin N, (isCycleMinNat f x = true) ↔ (∀ k : Fin N, x ≤ (π ^ k.val) x) := by
    intro x
    simp only [isCycleMinNat, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
      iterN_eq_perm_pow π f hf, Fin.le_def]
  have hnd : ((List.finRange N).filter (fun x => isCycleMinNat f x)).Nodup :=
    (List.nodup_finRange N).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter,
    List.mem_finRange, hiff]

/-- Recursive little-endian bitmask of a Boolean predicate on `Fin m`. -/
def predToMask : (m : ℕ) → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, p => 2 * predToMask m (fun i => p i.succ) + if p 0 then 1 else 0

theorem predToMask_lt : ∀ (m : ℕ) (p : Fin m → Bool), predToMask m p < 2 ^ m
  | 0, _ => by simp [predToMask]
  | m + 1, p => by
    have ih := predToMask_lt m (fun i => p i.succ)
    unfold predToMask
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    cases p 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem predToMask_not : ∀ (m : ℕ) (p : Fin m → Bool),
    predToMask m (fun i => !p i) = 2 ^ m - 1 - predToMask m p
  | 0, _ => by simp [predToMask]
  | m + 1, p => by
    have ih := predToMask_not m (fun i => p i.succ)
    have hlt := predToMask_lt m (fun i => p i.succ)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    change 2 * predToMask m (fun i => !p i.succ) + (if !p 0 then 1 else 0) =
      2 ^ (m + 1) - 1 - (2 * predToMask m (fun i => p i.succ) + if p 0 then 1 else 0)
    rw [ih]
    cases p 0 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem testBit_predToMask : ∀ (m : ℕ) (p : Fin m → Bool) (e : Fin m),
    (predToMask m p).testBit e.val = p e
  | 0, _, e => Fin.elim0 e
  | m + 1, p, e => by
    refine Fin.cases ?_ ?_ e
    · simp only [Fin.val_zero, predToMask, Nat.testBit_zero]
      cases p 0 <;> simp
    · intro i
      simp only [Fin.val_succ, predToMask, Nat.testBit_succ]
      have hdiv : (2 * predToMask m (fun j => p j.succ) + if p 0 then 1 else 0) / 2 =
          predToMask m (fun j => p j.succ) := by
        cases p 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      rw [hdiv]
      exact testBit_predToMask m (fun j => p j.succ) i

/-- `Finset`-to-bitmask encoding (`< 2^m`). -/
def finsetToMask {m : ℕ} (A : Finset (Fin m)) : ℕ :=
  predToMask m (fun e => decide (e ∈ A))

theorem finsetToMask_lt {m : ℕ} (A : Finset (Fin m)) : finsetToMask A < 2 ^ m :=
  predToMask_lt m _

theorem testBit_finsetToMask {m : ℕ} (A : Finset (Fin m)) (e : Fin m) :
    (finsetToMask A).testBit e.val = decide (e ∈ A) :=
  testBit_predToMask m _ e

theorem finsetToMask_compl {m : ℕ} (A : Finset (Fin m)) :
    finsetToMask Aᶜ = 2 ^ m - 1 - finsetToMask A := by
  unfold finsetToMask
  have heq : (fun e : Fin m => decide (e ∈ Aᶜ)) = (fun e : Fin m => !decide (e ∈ A)) := by
    funext e; by_cases h : e ∈ A <;> simp [h]
  rw [heq, predToMask_not]

/-- Computable popcount of a bitmask over `Fin m`. -/
def maskPopcount (m : ℕ) (mask : ℕ) : ℕ :=
  ((List.finRange m).filter (fun e => mask.testBit e.val)).length

theorem card_eq_maskPopcount {m : ℕ} (A : Finset (Fin m)) :
    A.card = maskPopcount m (finsetToMask A) := by
  unfold maskPopcount
  have hnd : ((List.finRange m).filter (fun e => (finsetToMask A).testBit e.val)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, testBit_finsetToMask,
    decide_eq_true_eq]

/-- Computable `alphaA` action on `Fin (2 * m)` for bitmask `mask`. -/
def flipByMask {m : ℕ} (mask : ℕ) (i : Fin (2 * m)) : Fin (2 * m) :=
  if mask.testBit (i.val / 2) then
    if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  else i

theorem dartToFin_alphaA_eq_flipByMask {m : ℕ} (A : Finset (Fin m)) (i : Fin (2 * m)) :
    dartToFin m (alphaA A ((dartToFin m).symm i)) = flipByMask (finsetToMask A) i := by
  have he_lt : i.val / 2 < m := by omega
  let e : Fin m := ⟨i.val / 2, he_lt⟩
  have hbit : (finsetToMask A).testBit (i.val / 2) = decide (e ∈ A) := testBit_finsetToMask A e
  unfold flipByMask
  rw [hbit]
  apply Fin.ext
  by_cases hmem : e ∈ A
  · simp only [hmem, decide_true, ite_true]
    by_cases hp : i.val % 2 = 0
    · simp only [hp, dite_true, dartToFin, alphaA, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      have hmem' : (⟨i.val / 2, he_lt⟩ : Fin m) ∈ A := hmem
      simp [hmem']; omega
    · have hp1 : i.val % 2 = 1 := by omega
      simp only [dartToFin, alphaA, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hp1]
      have hmem' : (⟨i.val / 2, he_lt⟩ : Fin m) ∈ A := hmem
      simp [hmem']; omega
  · simp only [hmem, decide_false, Bool.false_eq_true, ite_false, dartToFin, alphaA,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hnot : (⟨i.val / 2, he_lt⟩ : Fin m) ∉ A := hmem
    simp only [hnot, ite_false]
    by_cases hp : i.val % 2 = 0
    · have hmod1 : (i.val % 2 == 1) = false := by simp [hp]
      simp only [hmod1, Bool.false_eq_true, ite_false]; omega
    · have hmod1 : (i.val % 2 == 1) = true := by
        have : i.val % 2 = 1 := by omega
        simp [this]
      simp only [hmod1, ite_true]; omega

/-- Computable Euler-genus evaluator for a connected orientable ribbon graph induced by `f : Fin (2*m) → Fin (2*m)`. -/
def fastOrientEulerGenus (m : ℕ) (f : Fin (2 * m) → Fin (2 * m)) (mask : ℕ) : ℤ :=
  2 - (fastCycleCount (fun i => f (flipByMask mask i)) : ℤ) + (m : ℤ) -
    (fastCycleCount (fun i => f (flipByMask (2 ^ m - 1 - mask) i)) : ℤ)

theorem eulerGenus_partialDual_ofFinPerm {m : ℕ} (σ : Equiv.Perm (Dart m))
    (f : Fin (2 * m) → Fin (2 * m))
    (hf : ∀ i : Fin (2 * m), dartToFin m (σ ((dartToFin m).symm i)) = f i)
    (hconn : numComponents (ofDartPerm σ) = 1) (A : Finset (Fin m)) :
    eulerGenus (partialDual (ofDartPerm σ) A) = fastOrientEulerGenus m f (finsetToMask A) := by
  have hv : numVertices (partialDual (ofDartPerm σ) A) =
      fastCycleCount (fun i => f (flipByMask (finsetToMask A) i)) := by
    rw [numVertices_partialDual_ofDartPerm, numCycles_dart_eq_comp, ← numCycles_eq_compCycleCount]
    apply numCycles_eq_fastCycleCount
    intro i
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    rw [← dartToFin_alphaA_eq_flipByMask A i, ← hf, Equiv.symm_apply_apply]
  have hfc : numFaces (partialDual (ofDartPerm σ) A) =
      fastCycleCount (fun i => f (flipByMask (2 ^ m - 1 - finsetToMask A) i)) := by
    rw [numFaces_partialDual_ofDartPerm, numCycles_dart_eq_comp, ← numCycles_eq_compCycleCount,
      ← finsetToMask_compl]
    apply numCycles_eq_fastCycleCount
    intro i
    simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    rw [← dartToFin_alphaA_eq_flipByMask Aᶜ i, ← hf, Equiv.symm_apply_apply]
  unfold eulerGenus fastOrientEulerGenus
  rw [numComponents_partialDual, hconn, hv, hfc]
  omega

/-- The 6-edge minimal strict non-global 1-opt trap `D_6` (2-vertex dipole):
    vertex `u` cyclic order `(0,1,2,3,4,5)` on `false`, vertex `v` cyclic order `(0,1,4,5,2,3)` on `true`. -/
def d6FinFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨9, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨0, by decide⟩
  | ⟨11, _⟩ => ⟨5, by decide⟩

def d6FinInv : Fin 12 → Fin 12
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩ => ⟨4, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨10, _⟩ => ⟨8, by decide⟩
  | ⟨11, _⟩ => ⟨9, by decide⟩
  | ⟨0, _⟩ => ⟨10, by decide⟩
  | ⟨5, _⟩ => ⟨11, by decide⟩

def d6FinPerm : Equiv.Perm (Fin 12) where
  toFun := d6FinFun
  invFun := d6FinInv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def d6Perm : Equiv.Perm (Dart 6) := (dartToFin 6).symm.permCongr d6FinPerm

def d6Ribbon : RibbonGraph 6 := ofDartPerm d6Perm

theorem d6Ribbon_numComponents : numComponents d6Ribbon = 1 := by
  apply numComponents_eq_one_of_all_edges_reachable (by decide : 0 < 6)
  have hstep : ∀ (a b : Fin 6), d6Perm (a, false) = (b, false) →
      (compGraph d6Ribbon).Reachable (a, 0) (b, 0) := by
    intro a b hab
    have h := compGraph_ofDartPerm_step d6Perm (a, false)
    rw [hab] at h
    exact h
  have h01 : (compGraph d6Ribbon).Reachable (0, 0) (1, 0) := hstep 0 1 (by decide)
  have h12 : (compGraph d6Ribbon).Reachable (1, 0) (2, 0) := hstep 1 2 (by decide)
  have h23 : (compGraph d6Ribbon).Reachable (2, 0) (3, 0) := hstep 2 3 (by decide)
  have h34 : (compGraph d6Ribbon).Reachable (3, 0) (4, 0) := hstep 3 4 (by decide)
  have h45 : (compGraph d6Ribbon).Reachable (4, 0) (5, 0) := hstep 4 5 (by decide)
  intro e; fin_cases e
  · exact SimpleGraph.Reachable.refl _
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact ((h01.trans h12).trans h23).trans h34
  · exact (((h01.trans h12).trans h23).trans h34).trans h45

theorem d6_eulerGenus_eq (A : Finset (Fin 6)) :
    eulerGenus (partialDual d6Ribbon A) = fastOrientEulerGenus 6 d6FinFun (finsetToMask A) := by
  apply eulerGenus_partialDual_ofFinPerm d6Perm d6FinFun
  · intro i; simp [d6Perm, d6FinPerm]
  · exact d6Ribbon_numComponents

/-- **THEOREM 6 (`D6_strict_non_global_min_and_layers`)**:
    The connected orientable 6-edge dipole `D_6` (`d6Ribbon`) is a strict non-global 1-opt
    local minimum with exact layer structure:
    1. `IsOrientable d6Ribbon` and `numComponents d6Ribbon = 1`;
    2. `eulerGenus d6Ribbon = 4`;
    3. Layer `k = 1`: EVERY single-edge partial dual has `eulerGenus = 6` (`IsStrictLocalMin d6Ribbon`);
    4. Layer `k = 2`: EVERY 2-edge partial dual has `eulerGenus = 4` (2-opt cannot escape!);
    5. Layer `k = 3`: Escape occurs at a 3-edge subset (`∃ A, A.card = 3 ∧ eulerGenus (partialDual d6Ribbon A) = 2`, exact escape radius `ρ = 3`);
    6. Global minimum is `2` (`∀ A, 2 ≤ eulerGenus (partialDual d6Ribbon A)`), and `¬ IsGlobalMin d6Ribbon`. -/
theorem D6_strict_non_global_min_and_layers :
    IsOrientable d6Ribbon ∧
    numComponents d6Ribbon = 1 ∧
    eulerGenus d6Ribbon = 4 ∧
    (∀ e : Fin 6, eulerGenus (partialDual d6Ribbon {e}) = 6) ∧
    IsStrictLocalMin d6Ribbon ∧
    (∀ A : Finset (Fin 6), A.card = 2 → eulerGenus (partialDual d6Ribbon A) = 4) ∧
    (∃ A : Finset (Fin 6), A.card = 3 ∧ eulerGenus (partialDual d6Ribbon A) = 2) ∧
    (∀ A : Finset (Fin 6), 2 ≤ eulerGenus (partialDual d6Ribbon A)) ∧
    ¬ IsGlobalMin d6Ribbon := by
  have hor : IsOrientable d6Ribbon := ofDartPerm_orientable d6Perm
  have hcomp : numComponents d6Ribbon = 1 := d6Ribbon_numComponents
  have hgam0 : eulerGenus d6Ribbon = 4 := by
    have h := d6_eulerGenus_eq ∅
    rw [(partialDual_involutive_and_preserves_orientable d6Ribbon).1] at h
    rw [h]
    have hm : finsetToMask (∅ : Finset (Fin 6)) = 0 := by
      simp [finsetToMask, predToMask]
    rw [hm]; decide
  have hall_layers :
      (List.finRange 64).all (fun m =>
        let g := fastOrientEulerGenus 6 d6FinFun m.val
        let c := maskPopcount 6 m.val
        decide (2 ≤ g) &&
        (if c == 1 then decide (g = 6) else true) &&
        (if c == 2 then decide (g = 4) else true)) = true := by decide
  have hmask_prop : ∀ A : Finset (Fin 6),
      2 ≤ eulerGenus (partialDual d6Ribbon A) ∧
      (A.card = 1 → eulerGenus (partialDual d6Ribbon A) = 6) ∧
      (A.card = 2 → eulerGenus (partialDual d6Ribbon A) = 4) := by
    intro A
    rw [d6_eulerGenus_eq A, card_eq_maskPopcount A]
    have hlt : finsetToMask A < 64 := by simpa using finsetToMask_lt A
    have hspec := List.all_eq_true.mp hall_layers ⟨finsetToMask A, hlt⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    refine ⟨hspec.1.1, fun h1 => ?_, fun h2 => ?_⟩
    · have h := hspec.1.2; simp only [h1, beq_self_eq_true, ite_true, decide_eq_true_eq] at h; exact h
    · have h := hspec.2; simp only [h2, beq_self_eq_true, ite_true, decide_eq_true_eq] at h; exact h
  have h1nbr : ∀ e : Fin 6, eulerGenus (partialDual d6Ribbon {e}) = 6 := fun e =>
    (hmask_prop {e}).2.1 (Finset.card_singleton e)
  have h2layer : ∀ A : Finset (Fin 6), A.card = 2 → eulerGenus (partialDual d6Ribbon A) = 4 :=
    fun A hA => (hmask_prop A).2.2 hA
  have hlb : ∀ A : Finset (Fin 6), 2 ≤ eulerGenus (partialDual d6Ribbon A) :=
    fun A => (hmask_prop A).1
  have h3wit : ∃ A : Finset (Fin 6), A.card = 3 ∧ eulerGenus (partialDual d6Ribbon A) = 2 := by
    refine ⟨{0, 2, 4}, by decide, ?_⟩
    rw [d6_eulerGenus_eq]
    have hm : finsetToMask ({0, 2, 4} : Finset (Fin 6)) = 21 := by
      simp [finsetToMask, predToMask]
    rw [hm]; decide
  have hnot_glob : ¬ IsGlobalMin d6Ribbon := by
    intro hgl
    obtain ⟨A, _, hA2⟩ := h3wit
    have := hgl A
    rw [hgam0, hA2] at this; omega
  exact ⟨hor, hcomp, hgam0, h1nbr, fun e => by rw [hgam0, h1nbr e]; omega,
    h2layer, h3wit, hlb, hnot_glob⟩

/-! ============================================================================
    SECTION 8: VERTEX 1-SUM PARTIAL-DUAL GENUS ADDITIVITY & `t`-FOLD GENUS
    AMPLIFICATION (THEOREM 9)
    ============================================================================ -/

/-- Natural disjoint-union equivalence `Dart m₁ ⊕ Dart m₂ ≃ Dart (m₁ + m₂)`. -/
def dartSumEquiv (m₁ m₂ : ℕ) : Dart m₁ ⊕ Dart m₂ ≃ Dart (m₁ + m₂) where
  toFun
    | Sum.inl (e, b) => (Fin.castAdd m₂ e, b)
    | Sum.inr (e, b) => (Fin.natAdd m₁ e, b)
  invFun d :=
    if h : d.1.val < m₁ then Sum.inl (⟨d.1.val, h⟩, d.2)
    else Sum.inr (⟨d.1.val - m₁, by have := d.1.isLt; omega⟩, d.2)
  left_inv x := by
    rcases x with ⟨⟨e, he⟩, b⟩ | ⟨⟨e, he⟩, b⟩
    · simp [Fin.castAdd, he]
    · have hnot : ¬ m₁ + e < m₁ := by omega
      simp only [Fin.natAdd, hnot, dite_false]
      congr 1; exact dart_ext (by dsimp only; omega) rfl
  right_inv d := by
    rcases d with ⟨⟨e, he⟩, b⟩
    by_cases h : e < m₁
    · simp only [h, dite_true]; exact dart_ext rfl rfl
    · simp only [h, dite_false]; exact dart_ext (by change m₁ + (e - m₁) = e; omega) rfl

/-- Left/right restrictions of an edge subset `A ⊆ Fin (m₁ + m₂)`. -/
def splitMaskL {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) : Finset (Fin m₁) :=
  Finset.univ.filter (fun e : Fin m₁ => Fin.castAdd m₂ e ∈ A)

def splitMaskR {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) : Finset (Fin m₂) :=
  Finset.univ.filter (fun e : Fin m₂ => Fin.natAdd m₁ e ∈ A)

/-- Disjoint-union lift of `(A₁, A₂)` to `Fin (m₁ + m₂)`. -/
def joinMask {m₁ m₂ : ℕ} (A₁ : Finset (Fin m₁)) (A₂ : Finset (Fin m₂)) : Finset (Fin (m₁ + m₂)) :=
  A₁.map (Fin.castAddEmb m₂) ∪ A₂.map (Fin.natAddEmb m₁)

theorem splitMaskL_joinMask {m₁ m₂ : ℕ} (A₁ : Finset (Fin m₁)) (A₂ : Finset (Fin m₂)) :
    splitMaskL (joinMask A₁ A₂) = A₁ := by
  ext e
  simp only [splitMaskL, joinMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨a, ha, heq⟩ | ⟨b, _, heq⟩)
    · have := Fin.castAdd_injective m₁ m₂ heq; subst this; exact ha
    · exfalso; have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := e.isLt; omega
  · intro he; exact Or.inl ⟨e, he, rfl⟩

theorem splitMaskR_joinMask {m₁ m₂ : ℕ} (A₁ : Finset (Fin m₁)) (A₂ : Finset (Fin m₂)) :
    splitMaskR (joinMask A₁ A₂) = A₂ := by
  ext e
  simp only [splitMaskR, joinMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨a, _, heq⟩ | ⟨b, hb, heq⟩)
    · exfalso; have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := a.isLt; omega
    · have := Fin.natAdd_injective m₂ m₁ heq; subst this; exact hb
  · intro he; exact Or.inr ⟨e, he, rfl⟩

theorem card_joinMask {m₁ m₂ : ℕ} (A₁ : Finset (Fin m₁)) (A₂ : Finset (Fin m₂)) :
    (joinMask A₁ A₂).card = A₁.card + A₂.card := by
  unfold joinMask
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply] at hx1 hx2
  rcases hx1 with ⟨a, _, rfl⟩
  rcases hx2 with ⟨b, _, heq⟩
  have := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := a.isLt; omega

theorem card_eq_splitMaskL_add_splitMaskR {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) :
    A.card = (splitMaskL A).card + (splitMaskR A).card := by
  have heq : A = joinMask (splitMaskL A) (splitMaskR A) := by
    ext ⟨e, he⟩
    simp only [joinMask, splitMaskL, splitMaskR, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    constructor
    · intro hmem
      by_cases hlt : e < m₁
      · left; exact ⟨⟨e, hlt⟩, hmem, Fin.ext rfl⟩
      · right; refine ⟨⟨e - m₁, by omega⟩, ?_, Fin.ext (by change m₁ + (e - m₁) = e; omega)⟩
        have hfin : Fin.natAdd m₁ (⟨e - m₁, by omega⟩ : Fin m₂) = ⟨e, he⟩ :=
          Fin.ext (by change m₁ + (e - m₁) = e; omega)
        rwa [hfin]
    · rintro (⟨a, ha, heq⟩ | ⟨b, hb, heq⟩) <;> rwa [← heq]
  conv_lhs => rw [heq]
  exact card_joinMask _ _

theorem splitMaskL_compl {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) :
    splitMaskL Aᶜ = (splitMaskL A)ᶜ := by
  ext e; simp [splitMaskL]

theorem splitMaskR_compl {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) :
    splitMaskR Aᶜ = (splitMaskR A)ᶜ := by
  ext e; simp [splitMaskR]

theorem splitMaskL_empty {m₁ m₂ : ℕ} : splitMaskL (∅ : Finset (Fin (m₁ + m₂))) = ∅ := by
  ext e; simp [splitMaskL]

theorem splitMaskR_empty {m₁ m₂ : ℕ} : splitMaskR (∅ : Finset (Fin (m₁ + m₂))) = ∅ := by
  ext e; simp [splitMaskR]

/-- Vertex 1-sum dart permutation: splices the vertex cycles of `d₁` and `d₂` via a single swap. -/
def oneSumPerm {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂) : Equiv.Perm (Dart (m₁ + m₂)) :=
  (dartSumEquiv m₁ m₂).permCongr
    (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂))

/-- Vertex 1-sum ribbon graph `G₁ ∨ G₂` of two orientable ribbon graphs. -/
def oneSumRibbon {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂) : RibbonGraph (m₁ + m₂) :=
  ofDartPerm (oneSumPerm σ₁ σ₂ d₁ d₂)

theorem numCycles_sumCongr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) :
    numCycles (Equiv.Perm.sumCongr π₁ π₂) = numCycles π₁ + numCycles π₂ := by
  have hpow_l : ∀ (n : ℕ) (x : α), ((Equiv.Perm.sumCongr π₁ π₂) ^ n) (Sum.inl x) = Sum.inl ((π₁ ^ n) x) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl
  have hpow_r : ∀ (n : ℕ) (y : β), ((Equiv.Perm.sumCongr π₁ π₂) ^ n) (Sum.inr y) = Sum.inr ((π₂ ^ n) y) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro y; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl
  let lab : α ⊕ β → Quotient (Equiv.Perm.SameCycle.setoid π₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid π₂)
    | Sum.inl x => Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid π₁) x)
    | Sum.inr y => Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid π₂) y)
  have hsurj : Function.Surjective lab := by
    rintro (q | q)
    · refine Quotient.inductionOn q (fun x => ⟨Sum.inl x, rfl⟩)
    · refine Quotient.inductionOn q (fun y => ⟨Sum.inr y, rfl⟩)
  have hiff : ∀ u v : α ⊕ β, (Equiv.Perm.sumCongr π₁ π₂).SameCycle u v ↔ lab u = lab v := by
    intro u v
    rcases u with x | y <;> rcases v with x' | y'
    · constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        rw [hpow_l] at hn
        exact congrArg Sum.inl (Quotient.sound ⟨(n : ℤ), by simpa using Sum.inl.inj hn⟩)
      · intro h; have hsc : π₁.SameCycle x x' := Quotient.exact (Sum.inl.inj h)
        obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
        exact ⟨(n : ℤ), by simp [hpow_l, hn]⟩
    · constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq; rw [hpow_l] at hn; cases hn
      · intro h; cases h
    · constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq; rw [hpow_r] at hn; cases hn
      · intro h; cases h
    · constructor
      · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        rw [hpow_r] at hn
        exact congrArg Sum.inr (Quotient.sound ⟨(n : ℤ), by simpa using Sum.inr.inj hn⟩)
      · intro h; have hsc : π₂.SameCycle y y' := Quotient.exact (Sum.inr.inj h)
        obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
        exact ⟨(n : ℤ), by simp [hpow_r, hn]⟩
  rw [numCycles_eq_card_of_labeling _ lab hsurj hiff, Fintype.card_sum]
  rfl

theorem not_sameCycle_sumCongr_inl_inr {α β : Type*} [Fintype α] [Fintype β]
    (π₁ : Equiv.Perm α) (π₂ : Equiv.Perm β) (x : α) (y : β) :
    ¬ (Equiv.Perm.sumCongr π₁ π₂).SameCycle (Sum.inl x) (Sum.inr y) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hpow : ∀ k : ℕ, ((Equiv.Perm.sumCongr π₁ π₂) ^ k) (Sum.inl x) = Sum.inl ((π₁ ^ k) x) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl
  rw [hpow n] at hn
  cases hn

theorem numCycles_pos_of_nonempty {α : Type*} [Fintype α] [Nonempty α] (π : Equiv.Perm α) :
    1 ≤ numCycles π := by
  unfold numCycles
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid π)) :=
    ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  exact Fintype.card_pos

theorem dartSumEquiv_symm_permCongr_alphaA {m₁ m₂ : ℕ} (A : Finset (Fin (m₁ + m₂))) :
    (dartSumEquiv m₁ m₂).symm.permCongr (alphaA A) =
      Equiv.Perm.sumCongr (alphaA (splitMaskL A)) (alphaA (splitMaskR A)) := by
  apply Equiv.Perm.ext
  rintro (⟨e, b⟩ | ⟨e, b⟩)
  · simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.sumCongr_apply, Sum.map_inl]
    change (dartSumEquiv m₁ m₂).symm (alphaA A (Fin.castAdd m₂ e, b)) = Sum.inl (alphaA (splitMaskL A) (e, b))
    by_cases h : Fin.castAdd m₂ e ∈ A
    · have hL : e ∈ splitMaskL A := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩
      simp only [alphaA, Equiv.coe_fn_mk, h, hL, ite_true]
      exact (dartSumEquiv m₁ m₂).symm_apply_apply (Sum.inl (e, !b))
    · have hL : e ∉ splitMaskL A := fun hL => h (Finset.mem_filter.mp hL).2
      simp only [alphaA, Equiv.coe_fn_mk, h, hL, ite_false]
      exact (dartSumEquiv m₁ m₂).symm_apply_apply (Sum.inl (e, b))
  · simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.sumCongr_apply, Sum.map_inr]
    change (dartSumEquiv m₁ m₂).symm (alphaA A (Fin.natAdd m₁ e, b)) = Sum.inr (alphaA (splitMaskR A) (e, b))
    by_cases h : Fin.natAdd m₁ e ∈ A
    · have hR : e ∈ splitMaskR A := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩
      simp only [alphaA, Equiv.coe_fn_mk, h, hR, ite_true]
      exact (dartSumEquiv m₁ m₂).symm_apply_apply (Sum.inr (e, !b))
    · have hR : e ∉ splitMaskR A := fun hR => h (Finset.mem_filter.mp hR).2
      simp only [alphaA, Equiv.coe_fn_mk, h, hR, ite_false]
      exact (dartSumEquiv m₁ m₂).symm_apply_apply (Sum.inr (e, b))

theorem numCycles_permCongr_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (π : Equiv.Perm α) :
    numCycles (e.permCongr π) = numCycles π := by
  have hpow : ∀ (n : ℕ) (x : α), ((e.permCongr π) ^ n) (e x) = e ((π ^ n) x) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
  have hiff : ∀ x y : β, (e.permCongr π).SameCycle x y ↔
      Quotient.mk (Equiv.Perm.SameCycle.setoid π) (e.symm x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid π) (e.symm y) := by
    intro x y; constructor
    · intro h; obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      rw [hx, hpow n (e.symm x)] at hn
      exact Quotient.sound ⟨(n : ℤ), by simpa using congrArg e.symm hn⟩
    · intro h; have hsc : π.SameCycle (e.symm x) (e.symm y) := Quotient.exact h
      obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
      have hz : ((e.permCongr π) ^ (n : ℤ)) x = e ((π ^ n) (e.symm x)) := by
        rw [zpow_natCast]; conv_lhs => rw [hx]
        exact hpow n (e.symm x)
      rw [hz, hn, ← hy]
  have hsurj : Function.Surjective (fun x : β => Quotient.mk (Equiv.Perm.SameCycle.setoid π) (e.symm x)) := by
    intro q; refine Quotient.inductionOn q (fun a => ⟨e a, by simp⟩)
  exact numCycles_eq_card_of_labeling (e.permCongr π) _ hsurj hiff

theorem numVertices_partialDual_oneSum {m₁ m₂ : ℕ}
    (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂) (A : Finset (Fin (m₁ + m₂))) :
    numVertices (partialDual (oneSumRibbon σ₁ σ₂ d₁ d₂) A) =
      numVertices (partialDual (ofDartPerm σ₁) (splitMaskL A)) +
      numVertices (partialDual (ofDartPerm σ₂) (splitMaskR A)) - 1 := by
  rw [oneSumRibbon, numVertices_partialDual_ofDartPerm,
    numVertices_partialDual_ofDartPerm, numVertices_partialDual_ofDartPerm]
  let e := dartSumEquiv m₁ m₂
  let αL := alphaA (splitMaskL A)
  let αR := alphaA (splitMaskR A)
  let α := Equiv.Perm.sumCongr αL αR
  have hαA : ∀ {n : ℕ} (S : Finset (Fin n)) (z : Dart n), alphaA S (alphaA S z) = z := by
    intro n S ⟨a, b⟩; by_cases h : a ∈ S <;> simp [alphaA, h]
  have hα_inv : α * α = 1 := by
    apply Equiv.Perm.ext; rintro (x | y)
    · simp only [α, αL, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply]
      congr 1; exact hαA (splitMaskL A) x
    · simp only [α, αR, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply]
      congr 1; exact hαA (splitMaskR A) y
  have hcomm : Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * α =
      α * Equiv.swap (Sum.inl (αL d₁)) (Sum.inr (αR d₂)) := by
    apply Equiv.Perm.ext
    intro x
    have hαα : ∀ z, α (α z) = z := fun z => by
      have := Equiv.Perm.ext_iff.mp hα_inv z; simpa [Equiv.Perm.mul_apply] using this
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : x = Sum.inl (αL d₁)
    · subst h1
      have hαx : α (Sum.inl (αL d₁)) = Sum.inl d₁ := by
        change Sum.inl (αL (αL d₁)) = Sum.inl d₁; rw [hαA]
      rw [hαx, Equiv.swap_apply_left, Equiv.swap_apply_left]; simp [α]; exact (hαA _ _).symm
    · by_cases h2 : x = Sum.inr (αR d₂)
      · subst h2
        have hαx : α (Sum.inr (αR d₂)) = Sum.inr d₂ := by
          change Sum.inr (αR (αR d₂)) = Sum.inr d₂; rw [hαA]
        rw [hαx, Equiv.swap_apply_right, Equiv.swap_apply_right]; simp [α]; exact (hαA _ _).symm
      · have hα1 : α x ≠ Sum.inl d₁ := fun heq => h1 (by
          have := congrArg α heq; rw [hαα] at this; exact this)
        have hα2 : α x ≠ Sum.inr d₂ := fun heq => h2 (by
          have := congrArg α heq; rw [hαα] at this; exact this)
        rw [Equiv.swap_apply_of_ne_of_ne hα1 hα2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hconj : e.symm.permCongr (oneSumPerm σ₁ σ₂ d₁ d₂ * alphaA A) =
      Equiv.Perm.sumCongr (σ₁ * αL) (σ₂ * αR) * Equiv.swap (Sum.inl (αL d₁)) (Sum.inr (αR d₂)) := by
    have hmul : e.symm.permCongr (oneSumPerm σ₁ σ₂ d₁ d₂ * alphaA A) =
        e.symm.permCongr (oneSumPerm σ₁ σ₂ d₁ d₂) * e.symm.permCongr (alphaA A) :=
      Equiv.permCongr_mul e.symm _ _
    have hcancel : e.symm.permCongr (oneSumPerm σ₁ σ₂ d₁ d₂) =
        Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂) := by
      apply Equiv.Perm.ext; intro z; simp [oneSumPerm, e, Equiv.permCongr_apply]
    rw [hmul, hcancel, dartSumEquiv_symm_permCongr_alphaA A]
    change (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) * α = _
    rw [mul_assoc, hcomm, ← mul_assoc]
    congr 1
    apply Equiv.Perm.ext; rintro (x | y) <;> simp [α]
  rw [← numCycles_permCongr_equiv e.symm, hconj]
  have hnot := not_sameCycle_sumCongr_inl_inr (σ₁ * αL) (σ₂ * αR) (αL d₁) (αR d₂)
  have hsw := numCycles_mul_swap_of_not_sameCycle hnot
  rw [numCycles_sumCongr] at hsw
  change _ = numCycles (σ₁ * αL) + numCycles (σ₂ * αR) - 1
  omega

theorem numFaces_partialDual_oneSum {m₁ m₂ : ℕ}
    (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂) (A : Finset (Fin (m₁ + m₂))) :
    numFaces (partialDual (oneSumRibbon σ₁ σ₂ d₁ d₂) A) =
      numFaces (partialDual (ofDartPerm σ₁) (splitMaskL A)) +
      numFaces (partialDual (ofDartPerm σ₂) (splitMaskR A)) - 1 := by
  have hf : ∀ {n : ℕ} (σ : Equiv.Perm (Dart n)) (S : Finset (Fin n)),
      numFaces (partialDual (ofDartPerm σ) S) = numVertices (partialDual (ofDartPerm σ) Sᶜ) := by
    intro n σ S; rw [numFaces_partialDual_ofDartPerm, numVertices_partialDual_ofDartPerm]
  rw [oneSumRibbon, hf, hf, hf, ← splitMaskL_compl, ← splitMaskR_compl]
  exact numVertices_partialDual_oneSum σ₁ σ₂ d₁ d₂ Aᶜ

theorem numComponents_oneSum_eq_one {m₁ m₂ : ℕ}
    (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂)
    (h1 : numComponents (ofDartPerm σ₁) = 1)
    (h2 : numComponents (ofDartPerm σ₂) = 1) :
    numComponents (oneSumRibbon σ₁ σ₂ d₁ d₂) = 1 := by
  let e := dartSumEquiv m₁ m₂
  let π := oneSumPerm σ₁ σ₂ d₁ d₂
  let G := oneSumRibbon σ₁ σ₂ d₁ d₂
  have hstep_base : ∀ u : Dart m₁ ⊕ Dart m₂,
      (compGraph G).Reachable (dartToFlag (e u)) (dartToFlag (e ((Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) u))) := by
    intro u
    have h := compGraph_ofDartPerm_step π (e u)
    have heq : π (e u) = e ((Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) u) := by
      simp [π, oneSumPerm, e, Equiv.permCongr_apply]
    rwa [heq] at h
  -- Walking along `σ₂` from `σ₂ d₂` back to `d₂` without hitting `d₂` prematurely
  have hcyc2 : ∃ k : ℕ, 0 < k ∧ (σ₂ ^ k) d₂ = d₂ := by
    have hfin : ∃ k : ℕ, 0 < k ∧ (σ₂ ^ k) = 1 :=
      ⟨orderOf σ₂, orderOf_pos σ₂, pow_orderOf_eq_one σ₂⟩
    obtain ⟨k, hk, hpow⟩ := hfin
    exact ⟨k, hk, by rw [hpow]; rfl⟩
  let k₂ := Nat.find hcyc2
  have hk₂_pos : 0 < k₂ := (Nat.find_spec hcyc2).1
  have hk₂_eq : (σ₂ ^ k₂) d₂ = d₂ := (Nat.find_spec hcyc2).2
  have hwalk2 : ∀ j : ℕ, 1 ≤ j → j ≤ k₂ →
      (compGraph G).Reachable (dartToFlag (e (Sum.inl d₁))) (dartToFlag (e (Sum.inr ((σ₂ ^ j) d₂)))) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjle
      by_cases hj0 : j = 0
      · subst hj0
        have h := hstep_base (Sum.inl d₁)
        simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h
      · have hprev := ih (by omega) (by omega)
        have hne : (σ₂ ^ j) d₂ ≠ d₂ := fun heq =>
          Nat.find_min hcyc2 (by omega : j < k₂) ⟨by omega, heq⟩
        have hst := hstep_base (Sum.inr ((σ₂ ^ j) d₂))
        have hcalc : (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inr ((σ₂ ^ j) d₂)) =
            Sum.inr ((σ₂ ^ (j + 1)) d₂) := by
          simp only [Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hne (Sum.inr.inj h))]
          simp [pow_succ']
        rw [hcalc] at hst
        exact hprev.trans hst
  have hinl_d1_to_inr_d2 : (compGraph G).Reachable (dartToFlag (e (Sum.inl d₁))) (dartToFlag (e (Sum.inr d₂))) := by
    have h := hwalk2 k₂ (by omega) (le_refl k₂)
    rwa [hk₂_eq] at h
  have hstep1 : ∀ x : Dart m₁,
      (compGraph G).Reachable (dartToFlag (e (Sum.inl x))) (dartToFlag (e (Sum.inl (σ₁ x)))) := by
    intro x
    by_cases hx : x = d₁
    · rw [hx]
      have hst := hstep_base (Sum.inr d₂)
      have hcalc : (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inr d₂) =
          Sum.inl (σ₁ d₁) := by
        simp [Equiv.Perm.mul_apply]
      rw [hcalc] at hst
      exact hinl_d1_to_inr_d2.trans hst
    · have hst := hstep_base (Sum.inl x)
      have hcalc : (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inl x) =
          Sum.inl (σ₁ x) := by
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (Sum.inl.inj h)) Sum.inl_ne_inr]
        rfl
      rwa [hcalc] at hst
  have hstep2 : ∀ y : Dart m₂,
      (compGraph G).Reachable (dartToFlag (e (Sum.inr y))) (dartToFlag (e (Sum.inr (σ₂ y)))) := by
    intro y
    by_cases hy : y = d₂
    · rw [hy]
      have hst := hstep_base (Sum.inl d₁)
      have hcalc : (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inl d₁) =
          Sum.inr (σ₂ d₂) := by
        simp [Equiv.Perm.mul_apply]
      rw [hcalc] at hst
      exact hinl_d1_to_inr_d2.symm.trans hst
    · have hst := hstep_base (Sum.inr y)
      have hcalc : (Equiv.Perm.sumCongr σ₁ σ₂ * Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inr y) =
          Sum.inr (σ₂ y) := by
        simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (fun h => hy (Sum.inr.inj h))]
        rfl
      rwa [hcalc] at hst
  -- Embed `Flag m₁ → Flag (m₁ + m₂)` and `Flag m₂ → Flag (m₁ + m₂)` preserving `compGraph` reachability!
  let emb1 : Flag m₁ → Flag (m₁ + m₂) := fun ⟨a, q⟩ => (Fin.castAdd m₂ a, q)
  let emb2 : Flag m₂ → Flag (m₁ + m₂) := fun ⟨b, q⟩ => (Fin.natAdd m₁ b, q)
  have hemb1_adj : ∀ u v : Flag m₁, (compGraph (ofDartPerm σ₁)).Adj u v →
      (compGraph G).Reachable (emb1 u) (emb1 v) := by
    intro u v huv
    have hconn_same : ∀ (a : Fin m₁) (q₁ q₂ : Fin 4),
        (compGraph G).Reachable (emb1 (a, q₁)) (emb1 (a, q₂)) := fun a q₁ q₂ =>
      compGraph_reachable_same_edge G (Fin.castAdd m₂ a) q₁ q₂
    have htau1 : ∀ x : Flag m₁, (compGraph G).Reachable (emb1 x) (emb1 ((ofDartPerm σ₁).tau1 x)) := by
      rintro ⟨a, q⟩
      fin_cases q
      · have h := (hstep1 (σ₁⁻¹ (a, false))).symm
        have hinv : σ₁ (σ₁⁻¹ (a, false)) = (a, false) := Equiv.apply_symm_apply σ₁ _
        rw [hinv] at h
        change (compGraph G).Reachable (dartToFlag (e (Sum.inl (a, false))))
          (emb1 (let d := σ₁⁻¹ (a, false); (d.1, if d.2 then 1 else 2)))
        refine h.trans ?_
        rcases σ₁⁻¹ (a, false) with ⟨a', b'⟩
        cases b' <;> exact hconn_same a' _ _
      · have h := hstep1 (a, true)
        change (compGraph G).Reachable (emb1 (a, 1)) (emb1 (dartToFlag (σ₁ (a, true))))
        refine (hconn_same a 1 3).trans (h.trans ?_)
        rcases σ₁ (a, true) with ⟨a', b'⟩
        cases b' <;> exact SimpleGraph.Reachable.refl _
      · have h := hstep1 (a, false)
        change (compGraph G).Reachable (emb1 (a, 2)) (emb1 (dartToFlag (σ₁ (a, false))))
        refine (hconn_same a 2 0).trans (h.trans ?_)
        rcases σ₁ (a, false) with ⟨a', b'⟩
        cases b' <;> exact SimpleGraph.Reachable.refl _
      · have h := (hstep1 (σ₁⁻¹ (a, true))).symm
        have hinv : σ₁ (σ₁⁻¹ (a, true)) = (a, true) := Equiv.apply_symm_apply σ₁ _
        rw [hinv] at h
        change (compGraph G).Reachable (dartToFlag (e (Sum.inl (a, true))))
          (emb1 (let d := σ₁⁻¹ (a, true); (d.1, if d.2 then 1 else 2)))
        refine h.trans ?_
        rcases σ₁⁻¹ (a, true) with ⟨a', b'⟩
        cases b' <;> exact hconn_same a' _ _
    rcases huv with ⟨_, h | h | h | h | h | h⟩
    · rw [h]; exact htau1 u
    · rw [h]; exact hconn_same u.1 _ _
    · rw [h]; exact hconn_same u.1 _ _
    · rw [h]; exact (htau1 v).symm
    · rw [h]; exact hconn_same v.1 _ _
    · rw [h]; exact hconn_same v.1 _ _
  have hemb2_adj : ∀ u v : Flag m₂, (compGraph (ofDartPerm σ₂)).Adj u v →
      (compGraph G).Reachable (emb2 u) (emb2 v) := by
    intro u v huv
    have hconn_same : ∀ (b : Fin m₂) (q₁ q₂ : Fin 4),
        (compGraph G).Reachable (emb2 (b, q₁)) (emb2 (b, q₂)) := fun b q₁ q₂ =>
      compGraph_reachable_same_edge G (Fin.natAdd m₁ b) q₁ q₂
    have htau1 : ∀ x : Flag m₂, (compGraph G).Reachable (emb2 x) (emb2 ((ofDartPerm σ₂).tau1 x)) := by
      rintro ⟨b, q⟩
      fin_cases q
      · have h := (hstep2 (σ₂⁻¹ (b, false))).symm
        have hinv : σ₂ (σ₂⁻¹ (b, false)) = (b, false) := Equiv.apply_symm_apply σ₂ _
        rw [hinv] at h
        change (compGraph G).Reachable (dartToFlag (e (Sum.inr (b, false))))
          (emb2 (let d := σ₂⁻¹ (b, false); (d.1, if d.2 then 1 else 2)))
        refine h.trans ?_
        rcases σ₂⁻¹ (b, false) with ⟨b', c'⟩
        cases c' <;> exact hconn_same b' _ _
      · have h := hstep2 (b, true)
        change (compGraph G).Reachable (emb2 (b, 1)) (emb2 (dartToFlag (σ₂ (b, true))))
        refine (hconn_same b 1 3).trans (h.trans ?_)
        rcases σ₂ (b, true) with ⟨b', c'⟩
        cases c' <;> exact SimpleGraph.Reachable.refl _
      · have h := hstep2 (b, false)
        change (compGraph G).Reachable (emb2 (b, 2)) (emb2 (dartToFlag (σ₂ (b, false))))
        refine (hconn_same b 2 0).trans (h.trans ?_)
        rcases σ₂ (b, false) with ⟨b', c'⟩
        cases c' <;> exact SimpleGraph.Reachable.refl _
      · have h := (hstep2 (σ₂⁻¹ (b, true))).symm
        have hinv : σ₂ (σ₂⁻¹ (b, true)) = (b, true) := Equiv.apply_symm_apply σ₂ _
        rw [hinv] at h
        change (compGraph G).Reachable (dartToFlag (e (Sum.inr (b, true))))
          (emb2 (let d := σ₂⁻¹ (b, true); (d.1, if d.2 then 1 else 2)))
        refine h.trans ?_
        rcases σ₂⁻¹ (b, true) with ⟨b', c'⟩
        cases c' <;> exact hconn_same b' _ _
    rcases huv with ⟨_, h | h | h | h | h | h⟩
    · rw [h]; exact htau1 u
    · rw [h]; exact hconn_same u.1 _ _
    · rw [h]; exact hconn_same u.1 _ _
    · rw [h]; exact (htau1 v).symm
    · rw [h]; exact hconn_same v.1 _ _
    · rw [h]; exact hconn_same v.1 _ _
  have hemb1_reach : ∀ u v : Flag m₁, (compGraph (ofDartPerm σ₁)).Reachable u v →
      (compGraph G).Reachable (emb1 u) (emb1 v) := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons huv _ ih => exact (hemb1_adj _ _ huv).trans ih
  have hemb2_reach : ∀ u v : Flag m₂, (compGraph (ofDartPerm σ₂)).Reachable u v →
      (compGraph G).Reachable (emb2 u) (emb2 v) := by
    intro u v ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons huv _ ih => exact (hemb2_adj _ _ huv).trans ih
  have hconn1 : ∀ u v : Flag m₁, (compGraph (ofDartPerm σ₁)).Reachable u v := by
    intro u v
    have hsub : Subsingleton (compGraph (ofDartPerm σ₁)).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by unfold numComponents at h1; omega)
    exact SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)
  have hconn2 : ∀ u v : Flag m₂, (compGraph (ofDartPerm σ₂)).Reachable u v := by
    intro u v
    have hsub : Subsingleton (compGraph (ofDartPerm σ₂)).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by unfold numComponents at h2; omega)
    exact SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)
  have hall : ∀ x : Flag (m₁ + m₂), (compGraph G).Reachable (dartToFlag (e (Sum.inl d₁))) x := by
    rintro ⟨⟨a, ha⟩, q⟩
    by_cases hlt : a < m₁
    · have hx : ((⟨a, ha⟩, q) : Flag (m₁ + m₂)) = emb1 (⟨a, hlt⟩, q) :=
        Prod.ext (Fin.ext rfl) rfl
      have hd1 : dartToFlag (e (Sum.inl d₁)) = emb1 (dartToFlag d₁) := by
        rcases d₁ with ⟨e1, b1⟩; cases b1 <;> rfl
      rw [hx, hd1]
      exact hemb1_reach (dartToFlag d₁) (⟨a, hlt⟩, q) (hconn1 _ _)
    · have hx : ((⟨a, ha⟩, q) : Flag (m₁ + m₂)) = emb2 (⟨a - m₁, by omega⟩, q) :=
        Prod.ext (Fin.ext (by change a = m₁ + (a - m₁); omega)) rfl
      have hd2 : dartToFlag (e (Sum.inr d₂)) = emb2 (dartToFlag d₂) := by
        rcases d₂ with ⟨e2, b2⟩; cases b2 <;> rfl
      rw [hx]
      exact hinl_d1_to_inr_d2.trans (hd2 ▸ hemb2_reach (dartToFlag d₂) (⟨a - m₁, by omega⟩, q) (hconn2 _ _))
  have : Unique (compGraph G).ConnectedComponent :=
    { default := (compGraph G).connectedComponentMk (dartToFlag (e (Sum.inl d₁)))
      uniq := fun c => c.ind (fun x => SimpleGraph.ConnectedComponent.eq.mpr (hall x).symm) }
  exact Fintype.card_unique

/-- Exact partial-dual Euler-genus additivity of arbitrary connected orientable vertex 1-sums. -/
theorem eulerGenus_partialDual_oneSum {m₁ m₂ : ℕ}
    (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
    (d₁ : Dart m₁) (d₂ : Dart m₂)
    (h1 : numComponents (ofDartPerm σ₁) = 1)
    (h2 : numComponents (ofDartPerm σ₂) = 1)
    (A : Finset (Fin (m₁ + m₂))) :
    eulerGenus (partialDual (oneSumRibbon σ₁ σ₂ d₁ d₂) A) =
      eulerGenus (partialDual (ofDartPerm σ₁) (splitMaskL A)) +
      eulerGenus (partialDual (ofDartPerm σ₂) (splitMaskR A)) := by
  have : Nonempty (Dart m₁) := ⟨d₁⟩
  have : Nonempty (Dart m₂) := ⟨d₂⟩
  have hc12 : numComponents (oneSumRibbon σ₁ σ₂ d₁ d₂) = 1 :=
    numComponents_oneSum_eq_one σ₁ σ₂ d₁ d₂ h1 h2
  have hv12 := numVertices_partialDual_oneSum σ₁ σ₂ d₁ d₂ A
  have hf12 := numFaces_partialDual_oneSum σ₁ σ₂ d₁ d₂ A
  have hv1 : 1 ≤ numVertices (partialDual (ofDartPerm σ₁) (splitMaskL A)) := by
    rw [numVertices_partialDual_ofDartPerm]; exact numCycles_pos_of_nonempty _
  have hv2 : 1 ≤ numVertices (partialDual (ofDartPerm σ₂) (splitMaskR A)) := by
    rw [numVertices_partialDual_ofDartPerm]; exact numCycles_pos_of_nonempty _
  have hf1 : 1 ≤ numFaces (partialDual (ofDartPerm σ₁) (splitMaskL A)) := by
    rw [numFaces_partialDual_ofDartPerm]; exact numCycles_pos_of_nonempty _
  have hf2 : 1 ≤ numFaces (partialDual (ofDartPerm σ₂) (splitMaskR A)) := by
    rw [numFaces_partialDual_ofDartPerm]; exact numCycles_pos_of_nonempty _
  unfold eulerGenus
  rw [numComponents_partialDual, numComponents_partialDual, numComponents_partialDual,
    hc12, h1, h2, hv12, hf12]
  omega

/-- Edge count of the `(n + 1)`-fold vertex 1-sum of an `m`-edge ribbon graph. -/
abbrev iterEdges (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n + 1 => iterEdges m n + m

theorem iterEdges_eq (m n : ℕ) : iterEdges m n = (n + 1) * m := by
  induction n with
  | zero => simp [iterEdges]
  | succ n ih => simp [iterEdges, ih]; ring

theorem iterEdges_pos {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 < iterEdges m n := by
  rw [iterEdges_eq]; exact Nat.mul_pos (Nat.succ_pos n) hm

/-- Dart permutation of the trapped toroidal ribbon graph `G_r = (K_{2, 2r})^{A_r}`. -/
def k2rTrapPerm (r : ℕ) (hr : 1 ≤ r) : Equiv.Perm (Dart (2 * (2 * r))) :=
  k2kPerm (2 * r) (by omega) * alphaA (k2rTrapMask r)

theorem ofDartPerm_k2rTrapPerm (r : ℕ) (hr : 1 ≤ r) :
    ofDartPerm (k2rTrapPerm r hr) = k2rTrapRibbon r hr := by
  rw [k2rTrapPerm, ← partialDual_ofDartPerm]; rfl

/-- `(n + 1)`-fold iterated vertex 1-sum `G_r^{\vee (n + 1)}` (`r ≥ 2`, `t = n + 1 ≥ 1`). -/
def iterTrapPerm (r : ℕ) (hr : 2 ≤ r) : (n : ℕ) → Equiv.Perm (Dart (iterEdges (2 * (2 * r)) n))
  | 0 => k2rTrapPerm r (by omega)
  | n + 1 => oneSumPerm (iterTrapPerm r hr n) (k2rTrapPerm r (by omega))
      (⟨0, iterEdges_pos (by omega) n⟩, false) (⟨0, by omega⟩, false)

def iterTrapRibbon (r : ℕ) (hr : 2 ≤ r) (n : ℕ) : RibbonGraph (iterEdges (2 * (2 * r)) n) :=
  ofDartPerm (iterTrapPerm r hr n)

/-- **THEOREM 9 (`one_sum_genus_additive_and_amplification`)**:
    1. **Exact partial-dual genus additivity**: for ANY two connected orientable ribbon graphs
       `ofDartPerm σ₁, ofDartPerm σ₂` (`d₁, d₂` base darts) and ANY subset `A ⊆ Fin (m₁ + m₂)`,
       their vertex 1-sum `oneSumRibbon σ₁ σ₂ d₁ d₂` is connected and satisfies
       `γ((G₁ ∨ G₂)^A) = γ(G₁^{A₁}) + γ(G₂^{A₂})`.
    2. **Parametric `t`-fold genus amplification (`G_r^{\vee t}`, `t = n + 1 ≥ 1`, `r ≥ 2`)**:
       for EVERY `r ≥ 2` and `n : ℕ`, `G_{r,t} = iterTrapRibbon r hr n` (`4r(n+1)` edges) satisfies:
       - `IsOrientable G_{r,t}` and `numComponents G_{r,t} = 1`;
       - `eulerGenus G_{r,t} = 2 * (n + 1)` (unbounded trap genus!);
       - Every single-edge partial dual has `eulerGenus = 2 * (n + 1) + 2` (`IsStrictLocalMin`);
       - Every flip set `B` with `B.card < 2 * r` satisfies `2 * (n + 1) ≤ eulerGenus (partialDual G_{r,t} B)`;
       - Escape occurs at exact Hamming distance `2 * r`: `∃ B, B.card = 2 * r ∧ eulerGenus = 2 * (n + 1) - 2`;
       - Global minimum is `0`: `∃ B, eulerGenus (partialDual G_{r,t} B) = 0`! -/
theorem one_sum_genus_additive_and_amplification :
    (∀ {m₁ m₂ : ℕ} (σ₁ : Equiv.Perm (Dart m₁)) (σ₂ : Equiv.Perm (Dart m₂))
        (d₁ : Dart m₁) (d₂ : Dart m₂),
        numComponents (ofDartPerm σ₁) = 1 → numComponents (ofDartPerm σ₂) = 1 →
        ∀ A : Finset (Fin (m₁ + m₂)),
          numComponents (oneSumRibbon σ₁ σ₂ d₁ d₂) = 1 ∧
          eulerGenus (partialDual (oneSumRibbon σ₁ σ₂ d₁ d₂) A) =
            eulerGenus (partialDual (ofDartPerm σ₁) (splitMaskL A)) +
            eulerGenus (partialDual (ofDartPerm σ₂) (splitMaskR A))) ∧
    (∀ (r : ℕ) (hr : 2 ≤ r) (n : ℕ),
        let G := iterTrapRibbon r hr n
        IsOrientable G ∧
        numComponents G = 1 ∧
        eulerGenus G = 2 * ((n : ℤ) + 1) ∧
        (∀ e, eulerGenus (partialDual G {e}) = 2 * ((n : ℤ) + 1) + 2) ∧
        IsStrictLocalMin G ∧
        (∀ B, B.card < 2 * r → 2 * ((n : ℤ) + 1) ≤ eulerGenus (partialDual G B)) ∧
        (∃ B, B.card = 2 * r ∧ eulerGenus (partialDual G B) = 2 * ((n : ℤ) + 1) - 2) ∧
        (∃ B, eulerGenus (partialDual G B) = 0)) := by
  refine ⟨fun σ₁ σ₂ d₁ d₂ h1 h2 A =>
      ⟨numComponents_oneSum_eq_one σ₁ σ₂ d₁ d₂ h1 h2,
       eulerGenus_partialDual_oneSum σ₁ σ₂ d₁ d₂ h1 h2 A⟩, ?_⟩
  intro r hr n
  have hbase := K2_2r_linear_escape_radius r hr
  obtain ⟨_, hbase_c, hbase_g, hbase_1, _, hbase_lb, hbase_ub⟩ := hbase
  have hbase_c' : numComponents (ofDartPerm (k2rTrapPerm r (by omega))) = 1 := by
    rwa [ofDartPerm_k2rTrapPerm]
  induction n with
  | zero =>
    have hG_eq : iterTrapRibbon r hr 0 = k2rTrapRibbon r (by omega) := ofDartPerm_k2rTrapPerm r (by omega)
    dsimp only
    rw [hG_eq]
    refine ⟨ofDartPerm_orientable _ |> fun h => by rwa [ofDartPerm_k2rTrapPerm] at h,
      hbase_c, by simpa using hbase_g, fun e => by simpa using hbase_1 e,
      fun e => by rw [hbase_g, hbase_1 e]; omega,
      fun B hB => by simpa using hbase_lb B hB, ?_, ?_⟩
    · obtain ⟨B, hBc, hBg⟩ := hbase_ub; exact ⟨B, hBc, by simpa using hBg⟩
    · obtain ⟨B, _, hBg⟩ := hbase_ub; exact ⟨B, hBg⟩
  | succ n ih =>
    obtain ⟨_, ih_c, ih_g, ih_1, _, ih_lb, ih_esc, ih_zero⟩ := ih
    let Gprev := iterTrapRibbon r hr n
    let Gcur := iterTrapRibbon r hr (n + 1)
    have hcur_eq : Gcur = oneSumRibbon (iterTrapPerm r hr n) (k2rTrapPerm r (by omega))
        (⟨0, iterEdges_pos (by omega) n⟩, false) (⟨0, by omega⟩, false) := rfl
    have hor : IsOrientable Gcur := ofDartPerm_orientable _
    have hc : numComponents Gcur = 1 := by
      rw [hcur_eq]; exact numComponents_oneSum_eq_one _ _ _ _ ih_c hbase_c'
    have hadd : ∀ A : Finset (Fin (iterEdges (2 * (2 * r)) (n + 1))),
        eulerGenus (partialDual Gcur A) =
          eulerGenus (partialDual Gprev (splitMaskL A)) +
          eulerGenus (partialDual (k2rTrapRibbon r (by omega)) (splitMaskR A)) := by
      intro A
      rw [hcur_eq, eulerGenus_partialDual_oneSum _ _ _ _ ih_c hbase_c' A, ofDartPerm_k2rTrapPerm]
      rfl
    have hgam : eulerGenus Gcur = 2 * (((n + 1 : ℕ) : ℤ) + 1) := by
      have h := hadd ∅
      rw [(partialDual_involutive_and_preserves_orientable Gcur).1,
        splitMaskL_empty, splitMaskR_empty,
        (partialDual_involutive_and_preserves_orientable Gprev).1,
        (partialDual_involutive_and_preserves_orientable _).1, ih_g, hbase_g] at h
      push_cast; omega
    have h1nbr : ∀ e : Fin (iterEdges (2 * (2 * r)) (n + 1)),
        eulerGenus (partialDual Gcur {e}) = 2 * (((n + 1 : ℕ) : ℤ) + 1) + 2 := by
      intro ⟨e, he⟩
      rw [hadd]
      by_cases hlt : e < iterEdges (2 * (2 * r)) n
      · have hL : splitMaskL ({⟨e, he⟩} : Finset (Fin (iterEdges (2 * (2 * r)) n + 2 * (2 * r)))) =
            {⟨e, hlt⟩} := by
          ext a; simp only [splitMaskL, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff, Fin.val_castAdd]
        have hR : splitMaskR ({⟨e, he⟩} : Finset (Fin (iterEdges (2 * (2 * r)) n + 2 * (2 * r)))) = ∅ := by
          ext b; simp only [splitMaskR, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Finset.notMem_empty, iff_false, Fin.ext_iff, Fin.val_natAdd]
          omega
        rw [hL, hR, (partialDual_involutive_and_preserves_orientable _).1, ih_1 _, hbase_g]
        push_cast; omega
      · have hL : splitMaskL ({⟨e, he⟩} : Finset (Fin (iterEdges (2 * (2 * r)) n + 2 * (2 * r)))) = ∅ := by
          ext a; simp only [splitMaskL, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Finset.notMem_empty, iff_false, Fin.ext_iff, Fin.val_castAdd]
          have := a.isLt; omega
        have hR : splitMaskR ({⟨e, he⟩} : Finset (Fin (iterEdges (2 * (2 * r)) n + 2 * (2 * r)))) =
            {⟨e - iterEdges (2 * (2 * r)) n, by have he' : e < iterEdges (2 * (2 * r)) n + 2 * (2 * r) := he; omega⟩} := by
          ext b; simp only [splitMaskR, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff, Fin.val_natAdd]
          omega
        rw [hL, hR, (partialDual_involutive_and_preserves_orientable Gprev).1, ih_g, hbase_1 _]
        push_cast; omega
    have hlb : ∀ B, B.card < 2 * r → 2 * (((n + 1 : ℕ) : ℤ) + 1) ≤ eulerGenus (partialDual Gcur B) := by
      intro B hBlt
      have hcard := card_eq_splitMaskL_add_splitMaskR B
      have hL : 2 * ((n : ℤ) + 1) ≤ eulerGenus (partialDual Gprev (splitMaskL B)) :=
        ih_lb (splitMaskL B) (by omega)
      have hR := hbase_lb (splitMaskR B) (by omega)
      rw [hadd B]
      push_cast; omega
    have hesc : ∃ B, B.card = 2 * r ∧ eulerGenus (partialDual Gcur B) = 2 * (((n + 1 : ℕ) : ℤ) + 1) - 2 := by
      obtain ⟨B2, hB2c, hB2g⟩ := hbase_ub
      refine ⟨joinMask ∅ B2, by rw [card_joinMask, Finset.card_empty, Nat.zero_add]; exact hB2c, ?_⟩
      rw [hadd, splitMaskL_joinMask, splitMaskR_joinMask,
        (partialDual_involutive_and_preserves_orientable Gprev).1, ih_g, hB2g]
      push_cast; omega
    have hzero : ∃ B, eulerGenus (partialDual Gcur B) = 0 := by
      obtain ⟨B1, hB1g⟩ := ih_zero
      obtain ⟨B2, _, hB2g⟩ := hbase_ub
      refine ⟨joinMask B1 B2, ?_⟩
      rw [hadd, splitMaskL_joinMask, splitMaskR_joinMask, hB1g, hB2g]; ring
    exact ⟨hor, hc, hgam, h1nbr, fun e => by rw [hgam, h1nbr e]; omega, hlb, hesc, hzero⟩

/-! ============================================================================
    SECTION 9: REFUTATION OF VALUATED Δ-MATROID / JUMP M-CONVEXITY FOR BOTH
    `+γ` AND `-γ`, PLUS NON-ORIENTABLE BOUNDARY WITNESSES (THEOREM 10)
    ============================================================================ -/

/-- Murota (2006) jump M-convexity on the constant-parity jump system `2^E` (`Finset (Fin m)`):
    for all `X, Y` and `u ∈ X ∆ Y`, either a 1-step exchange at `u` or a 2-step exchange
    at `{u, v}` (`v ∈ X ∆ Y, v ≠ u`) does not increase `f(X) + f(Y)`. -/
def IsJumpMConvex {m : ℕ} (f : Finset (Fin m) → ℤ) : Prop :=
  ∀ X Y : Finset (Fin m), ∀ u ∈ symmDiff X Y,
    (f (symmDiff X {u}) + f (symmDiff Y {u}) ≤ f X + f Y) ∨
    (∃ v ∈ symmDiff X Y, v ≠ u ∧
      f (symmDiff X {u, v}) + f (symmDiff Y {u, v}) ≤ f X + f Y)

/-- Jump M-concavity (= Dress–Wenzel 1991/1992 valuated Δ-matroid axiom in max-plus form). -/
def IsJumpMConcave {m : ℕ} (f : Finset (Fin m) → ℤ) : Prop :=
  IsJumpMConvex (fun A => - f A)

/-- Dress–Wenzel (1991/1992) valuated Δ-matroid axiom (max-plus exchange). -/
def IsValuatedDeltaMatroid {m : ℕ} (f : Finset (Fin m) → ℤ) : Prop :=
  IsJumpMConcave f

/-- Connected orientable 5-edge witness `G_neg5` refuting `-γ` jump M-convexity
    (= `+γ` jump M-concavity / Dress–Wenzel valuated Δ-matroid axiom). -/
def gNeg5FinFun : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨8, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩ => ⟨4, by decide⟩
  | ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨8, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩ => ⟨7, by decide⟩

def gNeg5FinInv : Fin 10 → Fin 10
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨9, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩
  | ⟨8, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨6, by decide⟩
  | ⟨0, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨9, by decide⟩

def gNeg5FinPerm : Equiv.Perm (Fin 10) where
  toFun := gNeg5FinFun
  invFun := gNeg5FinInv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def gNeg5Perm : Equiv.Perm (Dart 5) := (dartToFin 5).symm.permCongr gNeg5FinPerm

def gNeg5Ribbon : RibbonGraph 5 := ofDartPerm gNeg5Perm

theorem gNeg5Ribbon_numComponents : numComponents gNeg5Ribbon = 1 := by
  apply numComponents_eq_one_of_all_edges_reachable (by decide : 0 < 5)
  have hstep : ∀ (a b : Fin 5), gNeg5Perm (a, false) = (b, false) →
      (compGraph gNeg5Ribbon).Reachable (a, 0) (b, 0) := by
    intro a b hab
    have h := compGraph_ofDartPerm_step gNeg5Perm (a, false)
    rw [hab] at h; exact h
  have h03 : (compGraph gNeg5Ribbon).Reachable (0, 0) (3, 0) := hstep 0 3 (by decide)
  have h32 : (compGraph gNeg5Ribbon).Reachable (3, 0) (2, 0) := hstep 3 2 (by decide)
  have h24 : (compGraph gNeg5Ribbon).Reachable (2, 0) (4, 0) := hstep 2 4 (by decide)
  have h41 : (compGraph gNeg5Ribbon).Reachable (4, 0) (1, 0) := hstep 4 1 (by decide)
  intro e; fin_cases e
  · exact SimpleGraph.Reachable.refl _
  · exact ((h03.trans h32).trans h24).trans h41
  · exact h03.trans h32
  · exact h03
  · exact (h03.trans h32).trans h24

theorem gNeg5_eulerGenus_eq (A : Finset (Fin 5)) :
    eulerGenus (partialDual gNeg5Ribbon A) = fastOrientEulerGenus 5 gNeg5FinFun (finsetToMask A) := by
  apply eulerGenus_partialDual_ofFinPerm gNeg5Perm gNeg5FinFun
  · intro i; simp [gNeg5Perm, gNeg5FinPerm]
  · exact gNeg5Ribbon_numComponents

/-- Purely computable orbit counter for a 2-involution graph `orbGraph2 σ τ` on `Fin N`
    (works for ALL ribbon graphs, including non-orientable ones!). -/
def isOrb2Min {N : ℕ} (f g : Fin N → Fin N) (x : Fin N) : Bool :=
  (List.finRange N).all (fun k =>
    let y := iterN (fun z => f (g z)) k.val x
    decide (x.val ≤ y.val) && decide (x.val ≤ (g y).val))

def fastOrb2Count {N : ℕ} (f g : Fin N → Fin N) : ℕ :=
  ((List.finRange N).filter (fun x => isOrb2Min f g x)).length

theorem card_orbGraph2_eq_fastOrb2Count {N : ℕ} (σ τ : Equiv.Perm (Fin N))
    (hσ : σ * σ = 1) (hτ : τ * τ = 1)
    (f g : Fin N → Fin N) (hf : ∀ x, σ x = f x) (hg : ∀ x, τ x = g x) :
    Fintype.card (orbGraph2 σ τ).ConnectedComponent = fastOrb2Count f g := by
  let π : Equiv.Perm (Fin N) := σ * τ
  have hfg : ∀ x, π x = f (g x) := fun x => by simp [π, Equiv.Perm.mul_apply, hf, hg]
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hσ x; simpa [Equiv.Perm.mul_apply] using this
  have hτ_inv : ∀ x, τ (τ x) = x := fun x => by
    have := Equiv.Perm.ext_iff.mp hτ x; simpa [Equiv.Perm.mul_apply] using this
  have hlt_N : ∀ (x y : Fin N) (k₀ : ℕ), (π ^ k₀) x = y → ∃ k : Fin N, (π ^ k.val) x = y := by
    intro x y k₀ hk₀
    let k := Nat.find (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y)
    have hk_eq : (π ^ k) x = y := Nat.find_spec (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y)
    have hk_lt : k < N := by
      by_contra hge
      have hnot_inj : ¬ Function.Injective (fun j : Fin (N + 1) => (π ^ j.val) x) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
      have hlt_or : i.val < j.val ∨ j.val < i.val := by
        have := Fin.val_ne_of_ne hij_ne; omega
      have hex_pair : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (π ^ a) x = (π ^ b) x := by
        rcases hlt_or with h | h
        · exact ⟨i.val, j.val, h, by omega, hij_eq⟩
        · exact ⟨j.val, i.val, h, by omega, hij_eq.symm⟩
      obtain ⟨a, b, hab, hbN, heq⟩ := hex_pair
      have hshorter : (π ^ (k - (b - a))) x = y := by
        have hadd : (k - b) + b = k := by omega
        have hadd2 : (k - b) + a = k - (b - a) := by omega
        calc (π ^ (k - (b - a))) x
            = (π ^ ((k - b) + a)) x := by rw [hadd2]
          _ = (π ^ (k - b)) ((π ^ a) x) := by rw [pow_add]; rfl
          _ = (π ^ (k - b)) ((π ^ b) x) := by rw [heq]
          _ = (π ^ ((k - b) + b)) x := by rw [pow_add]; rfl
          _ = (π ^ k) x := by rw [hadd]
          _ = y := hk_eq
      exact Nat.find_min (⟨k₀, hk₀⟩ : ∃ n : ℕ, (π ^ n) x = y) (by omega : k - (b - a) < k) hshorter
    exact ⟨⟨k, hk_lt⟩, hk_eq⟩
  have hreach_iff : ∀ x y : Fin N,
      (orbGraph2 σ τ).Reachable x y ↔
      ∃ k : Fin N, (π ^ k.val) x = y ∨ τ ((π ^ k.val) x) = y := by
    intro x y; constructor
    · intro ⟨w⟩
      have hclosed_τ : ∀ z, (∃ k : ℕ, (π ^ k) x = z ∨ τ ((π ^ k) x) = z) →
          ∃ k : ℕ, (π ^ k) x = τ z ∨ τ ((π ^ k) x) = τ z := by
        rintro z ⟨k, rfl | rfl⟩
        · exact ⟨k, Or.inr rfl⟩
        · exact ⟨k, Or.inl (hτ_inv _).symm⟩
      have hclosed_σ : ∀ z, (∃ k : ℕ, (π ^ k) x = z ∨ τ ((π ^ k) x) = z) →
          ∃ k : ℕ, (π ^ k) x = σ z ∨ τ ((π ^ k) x) = σ z := by
        rintro z ⟨k, rfl | rfl⟩
        · have hp_pos : 0 < orderOf π := orderOf_pos π
          have hp_eq : (π ^ (k + orderOf π)) x = (π ^ k) x := by
            rw [pow_add, pow_orderOf_eq_one, mul_one]
          have hsub : k + orderOf π = (k + orderOf π - 1) + 1 := by omega
          refine ⟨k + orderOf π - 1, Or.inr ?_⟩
          have hstep : (π ^ k) x = σ (τ ((π ^ (k + orderOf π - 1)) x)) := by
            rw [← hp_eq, hsub, pow_succ', Equiv.Perm.mul_apply]; rfl
          rw [hstep, hσ_inv]
        · exact ⟨k + 1, Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]; rfl)⟩
      have hmem : ∀ {u v : Fin N}, (orbGraph2 σ τ).Walk u v →
          (∃ k : ℕ, (π ^ k) x = u ∨ τ ((π ^ k) x) = u) →
          ∃ k : ℕ, (π ^ k) x = v ∨ τ ((π ^ k) x) = v := by
        intro u v w'
        induction w' with
        | nil => intro h; exact h
        | @cons u v w'' huv _ ih =>
          intro hu
          apply ih
          rcases huv with ⟨_, rfl | rfl | h | h⟩
          · exact hclosed_σ u hu
          · exact hclosed_τ u hu
          · have hv : v = σ u := by rw [h, hσ_inv]
            rw [hv]; exact hclosed_σ u hu
          · have hv : v = τ u := by rw [h, hτ_inv]
            rw [hv]; exact hclosed_τ u hu
      obtain ⟨k₀, hk₀ | hk₀⟩ := hmem w ⟨0, Or.inl rfl⟩
      · obtain ⟨k, hk⟩ := hlt_N x y k₀ hk₀
        exact ⟨k, Or.inl hk⟩
      · obtain ⟨k, hk⟩ := hlt_N x (τ y) k₀ (by rw [← hk₀, hτ_inv])
        exact ⟨k, Or.inr (by rw [hk, hτ_inv])⟩
    · rintro ⟨k, rfl | rfl⟩
      · have hpow_r : ∀ n : ℕ, (orbGraph2 σ τ).Reachable x ((π ^ n) x) := by
          intro n; induction n with
          | zero => exact SimpleGraph.Reachable.refl x
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have h1 := (reachable_orbGraph2_of_apply σ τ ((π ^ n) x)).2
            have h2 := (reachable_orbGraph2_of_apply σ τ (τ ((π ^ n) x))).1
            exact (ih.trans h1).trans h2
        exact hpow_r k.val
      · have hpow_r : ∀ n : ℕ, (orbGraph2 σ τ).Reachable x ((π ^ n) x) := by
          intro n; induction n with
          | zero => exact SimpleGraph.Reachable.refl x
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have h1 := (reachable_orbGraph2_of_apply σ τ ((π ^ n) x)).2
            have h2 := (reachable_orbGraph2_of_apply σ τ (τ ((π ^ n) x))).1
            exact (ih.trans h1).trans h2
        exact (hpow_r k.val).trans (reachable_orbGraph2_of_apply σ τ _).2
  have hmin_iff : ∀ x : Fin N,
      isOrb2Min f g x = true ↔ ∀ y : Fin N, (orbGraph2 σ τ).Reachable x y → x ≤ y := by
    intro x
    simp only [isOrb2Min, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
      decide_eq_true_eq, iterN_eq_perm_pow π (fun z => f (g z)) hfg]
    simp only [← hg]
    constructor
    · intro hall y hr
      obtain ⟨k, rfl | rfl⟩ := (hreach_iff x y).mp hr
      · exact Fin.le_def.mpr (hall k).1
      · exact Fin.le_def.mpr (hall k).2
    · intro hall k
      exact ⟨Fin.le_def.mp (hall _ ((hreach_iff x _).mpr ⟨k, Or.inl rfl⟩)),
             Fin.le_def.mp (hall _ ((hreach_iff x _).mpr ⟨k, Or.inr rfl⟩))⟩
  let S := Finset.univ.filter (fun x : Fin N => isOrb2Min f g x = true)
  have hcard_S : S.card = fastOrb2Count f g := by
    unfold fastOrb2Count
    have hnd : ((List.finRange N).filter (fun x => isOrb2Min f g x)).Nodup :=
      (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext x
    simp [S]
  rw [← hcard_S, ← Fintype.card_coe]
  symm
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun x : { x : Fin N // x ∈ S } => (orbGraph2 σ τ).connectedComponentMk x.1) ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    apply Subtype.ext
    have hr : (orbGraph2 σ τ).Reachable x y := SimpleGraph.ConnectedComponent.eq.mp heq
    have hx' := (hmin_iff x).mp (Finset.mem_filter.mp hx).2 y hr
    have hy' := (hmin_iff y).mp (Finset.mem_filter.mp hy).2 x hr.symm
    exact le_antisymm hx' hy'
  · intro c
    refine c.ind (fun x => ?_)
    let orb := Finset.univ.filter (fun y : Fin N => (orbGraph2 σ τ).Reachable x y)
    have horb_ne : orb.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩⟩
    let m0 := orb.min' horb_ne
    have hm0_r : (orbGraph2 σ τ).Reachable x m0 := (Finset.mem_filter.mp (Finset.min'_mem orb horb_ne)).2
    have hm0_S : m0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ m0, (hmin_iff m0).mpr (fun y hy => ?_)⟩
      exact Finset.min'_le orb y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hm0_r.trans hy⟩)
    exact ⟨⟨m0, hm0_S⟩, SimpleGraph.ConnectedComponent.eq.mpr hm0_r.symm⟩

/-- Equivalence `Flag m ≃ Fin (4 * m)` for computable vertex/face counting on arbitrary ribbon graphs. -/
def flagToFin (m : ℕ) : Flag m ≃ Fin (4 * m) where
  toFun x := ⟨4 * x.1.val + x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩
  invFun i := (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨e, he⟩, ⟨q, hq⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv i := by apply Fin.ext; dsimp only; omega

def tau0FinFun (m : ℕ) (i : Fin (4 * m)) : Fin (4 * m) :=
  ⟨4 * (i.val / 4) +
    (if i.val % 4 = 0 then 1 else if i.val % 4 = 1 then 0 else if i.val % 4 = 2 then 3 else 2),
    by have := i.isLt; split_ifs <;> omega⟩

def tau2FinFun (m : ℕ) (i : Fin (4 * m)) : Fin (4 * m) :=
  ⟨4 * (i.val / 4) +
    (if i.val % 4 = 0 then 2 else if i.val % 4 = 1 then 3 else if i.val % 4 = 2 then 0 else 1),
    by have := i.isLt; split_ifs <;> omega⟩

def swap12FinFun (m : ℕ) (mask : ℕ) (i : Fin (4 * m)) : Fin (4 * m) :=
  if mask.testBit (i.val / 4) then
    ⟨4 * (i.val / 4) + (if i.val % 4 = 1 then 2 else if i.val % 4 = 2 then 1 else i.val % 4),
      by have := i.isLt; split_ifs <;> omega⟩
  else i

theorem flagToFin_swap12 {m : ℕ} (A : Finset (Fin m)) (i : Fin (4 * m)) :
    flagToFin m (swap12 A ((flagToFin m).symm i)) = swap12FinFun m (finsetToMask A) i := by
  have he_lt : i.val / 4 < m := by omega
  have hbit := testBit_finsetToMask A ⟨i.val / 4, he_lt⟩
  unfold swap12FinFun
  rw [hbit]
  apply Fin.ext
  by_cases hmem : (⟨i.val / 4, he_lt⟩ : Fin m) ∈ A
  · simp only [hmem, decide_true, ite_true, flagToFin, swap12, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hq : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hq with hq | hq | hq | hq <;> simp [qSwap12, hq]
  · simp only [hmem, decide_false, Bool.false_eq_true, ite_false, flagToFin, swap12,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    omega

theorem card_orbGraph2_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f g : Equiv.Perm α)
    [Fintype (orbGraph2 f g).ConnectedComponent]
    [Fintype (orbGraph2 (e.permCongr f) (e.permCongr g)).ConnectedComponent] :
    Fintype.card (orbGraph2 f g).ConnectedComponent =
      Fintype.card (orbGraph2 (e.permCongr f) (e.permCongr g)).ConnectedComponent := by
  let iso : orbGraph2 f g ≃g orbGraph2 (e.permCongr f) (e.permCongr g) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [orbGraph2, Equiv.permCongr_apply, Equiv.symm_apply_apply, ne_eq, e.injective.eq_iff] }
  refine card_connectedComponent_of_equiv e (fun x y => ?_)
  constructor
  · rintro ⟨w⟩; exact ⟨w.map iso.toHom⟩
  · rintro ⟨w⟩
    exact ⟨(w.map iso.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

theorem numVertices_partialDual_eq_fastOrb2 {m : ℕ} (G : RibbonGraph m)
    (t1 : Fin (4 * m) → Fin (4 * m))
    (ht1 : ∀ i : Fin (4 * m), flagToFin m (G.tau1 ((flagToFin m).symm i)) = t1 i)
    (A : Finset (Fin m)) :
    numVertices (partialDual G A) =
      fastOrb2Count
        (fun i => swap12FinFun m (finsetToMask A) (t1 (swap12FinFun m (finsetToMask A) i)))
        (tau2FinFun m) := by
  let e := flagToFin m
  unfold numVertices vertexGraph
  rw [card_orbGraph2_permCongr e]
  have hσ_sq : e.permCongr (partialDual G A).tau1 * e.permCongr (partialDual G A).tau1 = 1 := by
    rw [← Equiv.permCongr_mul, (partialDual G A).tau1_sq]
    apply Equiv.Perm.ext; intro z; simp [Equiv.permCongr_apply]
  have hτ_sq : e.permCongr (tau2 m) * e.permCongr (tau2 m) = 1 := by
    rw [← Equiv.permCongr_mul, tau2_sq]
    apply Equiv.Perm.ext; intro z; simp [Equiv.permCongr_apply]
  apply card_orbGraph2_eq_fastOrb2Count _ _ hσ_sq hτ_sq
  · intro i
    simp only [e, Equiv.permCongr_apply, partialDual, Equiv.Perm.mul_apply]
    have h1 : swap12 A ((flagToFin m).symm i) = (flagToFin m).symm (swap12FinFun m (finsetToMask A) i) := by
      rw [← flagToFin_swap12 A i, Equiv.symm_apply_apply]
    have h2 : G.tau1 ((flagToFin m).symm (swap12FinFun m (finsetToMask A) i)) =
        (flagToFin m).symm (t1 (swap12FinFun m (finsetToMask A) i)) := by
      rw [← ht1, Equiv.symm_apply_apply]
    rw [h1, h2, flagToFin_swap12]
  · intro i
    apply Fin.ext
    simp only [e, Equiv.permCongr_apply, flagToFin, tau2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      tau2FinFun]
    have hq : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hq with hq | hq | hq | hq <;> simp [qSwap2, hq]

theorem numFaces_partialDual_eq_fastOrb2 {m : ℕ} (G : RibbonGraph m)
    (t1 : Fin (4 * m) → Fin (4 * m))
    (ht1 : ∀ i : Fin (4 * m), flagToFin m (G.tau1 ((flagToFin m).symm i)) = t1 i)
    (A : Finset (Fin m)) :
    numFaces (partialDual G A) =
      fastOrb2Count
        (fun i => swap12FinFun m (finsetToMask A) (t1 (swap12FinFun m (finsetToMask A) i)))
        (tau0FinFun m) := by
  let e := flagToFin m
  unfold numFaces faceGraph
  rw [card_orbGraph2_permCongr e]
  have hσ_sq : e.permCongr (partialDual G A).tau1 * e.permCongr (partialDual G A).tau1 = 1 := by
    rw [← Equiv.permCongr_mul, (partialDual G A).tau1_sq]
    apply Equiv.Perm.ext; intro z; simp [Equiv.permCongr_apply]
  have hτ_sq : e.permCongr (tau0 m) * e.permCongr (tau0 m) = 1 := by
    rw [← Equiv.permCongr_mul, tau0_sq]
    apply Equiv.Perm.ext; intro z; simp [Equiv.permCongr_apply]
  apply card_orbGraph2_eq_fastOrb2Count _ _ hσ_sq hτ_sq
  · intro i
    simp only [e, Equiv.permCongr_apply, partialDual, Equiv.Perm.mul_apply]
    have h1 : swap12 A ((flagToFin m).symm i) = (flagToFin m).symm (swap12FinFun m (finsetToMask A) i) := by
      rw [← flagToFin_swap12 A i, Equiv.symm_apply_apply]
    have h2 : G.tau1 ((flagToFin m).symm (swap12FinFun m (finsetToMask A) i)) =
        (flagToFin m).symm (t1 (swap12FinFun m (finsetToMask A) i)) := by
      rw [← ht1, Equiv.symm_apply_apply]
    rw [h1, h2, flagToFin_swap12]
  · intro i
    apply Fin.ext
    simp only [e, Equiv.permCongr_apply, flagToFin, tau0, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      tau0FinFun]
    have hq : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    rcases hq with hq | hq | hq | hq <;> simp [qSwap0, hq]

/-- Non-orientable 1-edge Möbius loop (`mobius1`): `tau1` swaps `(0,0)↔(0,3)` and `(0,1)↔(0,2)`. -/
def mobius1FinFun : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩

def mobius1FinPerm : Equiv.Perm (Fin 4) where
  toFun := mobius1FinFun
  invFun := mobius1FinFun
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def mobius1 : RibbonGraph 1 where
  tau1 := (flagToFin 1).symm.permCongr mobius1FinPerm
  tau1_sq := by
    apply Equiv.Perm.ext; rintro ⟨e, q⟩; fin_cases e; fin_cases q <;> decide
  tau1_fpf := by
    rintro ⟨e, q⟩; fin_cases e; fin_cases q <;> decide

/-- Non-orientable connected 3-edge ribbon graph `nonOrient3` whose single-edge partial-dual
    jumps attain ALL FIVE values `{-2, -1, 0, +1, +2}`! -/
def nonOrient3FinFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨7, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨11, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨8, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩ => ⟨10, by decide⟩
  | ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨8, _⟩ => ⟨4, by decide⟩
  | ⟨9, _⟩ => ⟨1, by decide⟩
  | ⟨10, _⟩ => ⟨6, by decide⟩
  | ⟨11, _⟩ => ⟨2, by decide⟩

def nonOrient3FinPerm : Equiv.Perm (Fin 12) where
  toFun := nonOrient3FinFun
  invFun := nonOrient3FinFun
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def nonOrient3 : RibbonGraph 3 where
  tau1 := (flagToFin 3).symm.permCongr nonOrient3FinPerm
  tau1_sq := by
    apply Equiv.Perm.ext; rintro ⟨e, q⟩; fin_cases e <;> fin_cases q <;> decide
  tau1_fpf := by
    rintro ⟨e, q⟩; fin_cases e <;> fin_cases q <;> decide

/-- **THEOREM 10 (`valuated_delta_matroid_failure_and_nonorientable_boundary`)**:
    1. **Parametric refutation of `+γ_G` jump M-convexity (= `-γ_G` valuated Δ-matroid)**:
       for EVERY `r ≥ 2`, the Euler-genus landscape `A ↦ γ((K_{2, 2r})^A)` is NOT jump M-convex
       (and its negation is NOT jump M-concave / NOT a Dress–Wenzel valuated Δ-matroid).
    2. **Refutation of `-γ_G` jump M-convexity (= `+γ_G` valuated Δ-matroid / jump M-concavity)**:
       for the connected orientable 5-edge ribbon graph `gNeg5Ribbon`, `A ↦ γ(G^A)` is NOT
       jump M-concave / NOT a valuated Δ-matroid (and `-γ_G` is NOT jump M-convex).
    3. **Non-orientable odd-genus boundary**: `mobius1` is connected and non-orientable with
       odd Euler genus `eulerGenus mobius1 = 1`.
    4. **Non-orientable 5-value single-edge jump spectrum**: `nonOrient3` is connected and
       non-orientable (`numComponents = 1`), and its single-edge partial-dual genus jumps attain
       ALL FIVE values `-2, -1, 0, +1, +2`! -/
theorem valuated_delta_matroid_failure_and_nonorientable_boundary :
    (∀ (r : ℕ) (hr : 2 ≤ r),
        ¬ IsJumpMConvex (fun A : Finset (Fin (2 * (2 * r))) =>
            eulerGenus (partialDual (k2kRibbon (2 * r) (by omega)) A))) ∧
    (IsOrientable gNeg5Ribbon ∧ numComponents gNeg5Ribbon = 1 ∧
        ¬ IsValuatedDeltaMatroid (fun A : Finset (Fin 5) =>
            eulerGenus (partialDual gNeg5Ribbon A)) ∧
        ¬ IsJumpMConvex (fun A : Finset (Fin 5) =>
            - eulerGenus (partialDual gNeg5Ribbon A))) ∧
    (¬ IsOrientable mobius1 ∧ numComponents mobius1 = 1 ∧ eulerGenus mobius1 = 1) ∧
    (¬ IsOrientable nonOrient3 ∧ numComponents nonOrient3 = 1 ∧
        ∀ Δ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
          ∃ (A : Finset (Fin 3)) (e : Fin 3),
            eulerGenus (partialDual (partialDual nonOrient3 A) {e}) -
              eulerGenus (partialDual nonOrient3 A) = Δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `+γ` jump M-convexity fails for ALL `K_{2, 2r}` (`r ≥ 2`)!
    intro r hr hmc
    have hk : 2 ≤ 2 * r := by omega
    let G0 := k2kRibbon (2 * r) hk
    let f : Finset (Fin (2 * (2 * r))) → ℤ := fun A => eulerGenus (partialDual G0 A)
    let X := k2rTrapMask r
    let Y : Finset (Fin (2 * (2 * r))) := ∅
    let u : Fin (2 * (2 * r)) := ⟨0, by omega⟩
    have hu_X : u ∈ X := by simp [X, k2rTrapMask, u]; omega
    have hu_sd : u ∈ symmDiff X Y := by simp [Y, Finset.mem_symmDiff, hu_X]
    have hT8 := K2_2r_linear_escape_radius r hr
    obtain ⟨_, _, hgam_X, h1nbr_Gr, _, hesc_Gr, _⟩ := hT8
    have hfX : f X = 2 := hgam_X
    have hfY : f Y = 0 := (K2_2r_unique_planar_duals hk ∅).mpr (Or.inl rfl)
    have hf_ge2_of_ne : ∀ S : Finset (Fin (2 * (2 * r))), S ≠ ∅ → S ≠ Finset.univ → 2 ≤ f S := by
      intro S hne0 hneu
      have horS : IsOrientable (partialDual G0 S) :=
        (partialDual_involutive_and_preserves_orientable G0).2.2.2.2.2 S |>.mpr (ofDartPerm_orientable _)
      obtain ⟨hnn, t, ht⟩ := eulerGenus_nonneg_and_even_of_orientable _ horS
      have hne : f S ≠ 0 := by
        intro h0
        rcases (K2_2r_unique_planar_duals hk S).mp h0 with rfl | rfl
        · exact hne0 rfl
        · exact hneu rfl
      change 2 ≤ eulerGenus (partialDual G0 S)
      change eulerGenus (partialDual G0 S) ≠ 0 at hne
      omega
    rcases hmc X Y u hu_sd with h1 | ⟨v, hv_sd, hvu, h2⟩
    · have hX_u : f (symmDiff X {u}) = 4 := by
        have h := h1nbr_Gr u
        rwa [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1] at h
      have hY_u : 2 ≤ f (symmDiff Y {u}) := by
        have hsd : symmDiff Y {u} = {u} := by simp [Y]
        rw [hsd]
        apply hf_ge2_of_ne {u} (Finset.singleton_nonempty u).ne_empty
        intro huniv
        have hc := congrArg Finset.card huniv
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
        omega
      change f (symmDiff X {u}) + f (symmDiff Y {u}) ≤ f X + f Y at h1
      omega
    · have hcard_uv : ({u, v} : Finset (Fin (2 * (2 * r)))).card = 2 := Finset.card_pair hvu.symm
      have hX_uv : 2 ≤ f (symmDiff X {u, v}) := by
        have h := hesc_Gr {u, v} (by omega)
        rwa [k2rTrapRibbon, (partialDual_involutive_and_preserves_orientable G0).2.1] at h
      have hY_uv : 2 ≤ f (symmDiff Y {u, v}) := by
        have hsd : symmDiff Y {u, v} = {u, v} := by simp [Y]
        rw [hsd]
        apply hf_ge2_of_ne {u, v}
        · intro hem; have := congrArg Finset.card hem; simp [hcard_uv] at this
        · intro huniv
          have hc := congrArg Finset.card huniv
          simp only [hcard_uv, Finset.card_univ, Fintype.card_fin] at hc
          omega
      change f (symmDiff X {u, v}) + f (symmDiff Y {u, v}) ≤ f X + f Y at h2
      omega
  · -- Part 2: `-γ` jump M-convexity (= `+γ` valuated Δ-matroid) fails on `gNeg5Ribbon`!
    have hnot : ¬ IsJumpMConvex (fun A : Finset (Fin 5) => - eulerGenus (partialDual gNeg5Ribbon A)) := by
      intro hmc
      have hu : (0 : Fin 5) ∈ symmDiff (∅ : Finset (Fin 5)) {0, 1, 4} := by decide
      have heval : ∀ (A : Finset (Fin 5)) (m : ℕ) (g : ℤ),
          finsetToMask A = m → fastOrientEulerGenus 5 gNeg5FinFun m = g →
          eulerGenus (partialDual gNeg5Ribbon A) = g := by
        intro A m g hm hg; rw [gNeg5_eulerGenus_eq A, hm, hg]
      have hX : eulerGenus (partialDual gNeg5Ribbon ∅) = 4 :=
        heval ∅ 0 4 (by simp [finsetToMask, predToMask]) (by decide)
      have hY : eulerGenus (partialDual gNeg5Ribbon {0, 1, 4}) = 4 :=
        heval {0, 1, 4} 19 4 (by simp [finsetToMask, predToMask]) (by decide)
      rcases hmc ∅ {0, 1, 4} 0 hu with h1 | ⟨v, hv_sd, hvu, h2⟩
      · dsimp only at h1
        have hsdX : symmDiff (∅ : Finset (Fin 5)) {0} = {0} := by decide
        have hsdY : symmDiff ({0, 1, 4} : Finset (Fin 5)) {0} = {1, 4} := by decide
        rw [hsdX, hsdY, hX, hY] at h1
        have h1a : eulerGenus (partialDual gNeg5Ribbon {0}) = 2 :=
          heval {0} 1 2 (by simp [finsetToMask, predToMask]) (by decide)
        have h1b : eulerGenus (partialDual gNeg5Ribbon {1, 4}) = 4 :=
          heval {1, 4} 18 4 (by simp [finsetToMask, predToMask]) (by decide)
        rw [h1a, h1b] at h1; omega
      · dsimp only at h2
        have hv_mem : v ∈ ({0, 1, 4} : Finset (Fin 5)) := by
          have hsd : symmDiff (∅ : Finset (Fin 5)) {0, 1, 4} = {0, 1, 4} := by decide
          rwa [hsd] at hv_sd
        have hv_cases : v = 1 ∨ v = 4 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with rfl | rfl | rfl
          · exact absurd rfl hvu
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hv_cases with rfl | rfl
        · have hsdX : symmDiff (∅ : Finset (Fin 5)) {0, 1} = {0, 1} := by decide
          have hsdY : symmDiff ({0, 1, 4} : Finset (Fin 5)) {0, 1} = {4} := by decide
          rw [hsdX, hsdY, hX, hY] at h2
          have h2a : eulerGenus (partialDual gNeg5Ribbon {0, 1}) = 2 :=
            heval {0, 1} 3 2 (by simp [finsetToMask, predToMask]) (by decide)
          have h2b : eulerGenus (partialDual gNeg5Ribbon {4}) = 2 :=
            heval {4} 16 2 (by simp [finsetToMask, predToMask]) (by decide)
          rw [h2a, h2b] at h2; omega
        · have hsdX : symmDiff (∅ : Finset (Fin 5)) {0, 4} = {0, 4} := by decide
          have hsdY : symmDiff ({0, 1, 4} : Finset (Fin 5)) {0, 4} = {1} := by decide
          rw [hsdX, hsdY, hX, hY] at h2
          have h2a : eulerGenus (partialDual gNeg5Ribbon {0, 4}) = 2 :=
            heval {0, 4} 17 2 (by simp [finsetToMask, predToMask]) (by decide)
          have h2b : eulerGenus (partialDual gNeg5Ribbon {1}) = 4 :=
            heval {1} 2 4 (by simp [finsetToMask, predToMask]) (by decide)
          rw [h2a, h2b] at h2; omega
    exact ⟨ofDartPerm_orientable gNeg5Perm, gNeg5Ribbon_numComponents, hnot, hnot⟩
  · -- Part 3: Non-orientable `mobius1` has odd Euler genus `1`!
    have hnot_or : ¬ IsOrientable mobius1 := by
      rintro ⟨c, hc0, hc1, hc2⟩
      have h01 : c (0, 1) = !c (0, 0) := hc0 (0, 0)
      have h13 : c (0, 3) = !c (0, 1) := hc2 (0, 1)
      have h03 : c (0, 3) = !c (0, 0) := by
        have h := hc1 (0, 0)
        have ht : mobius1.tau1 (0, 0) = (0, 3) := by decide
        rwa [ht] at h
      cases h : c (0, 0) <;> simp_all
    have hcomp : numComponents mobius1 = 1 := by
      apply numComponents_eq_one_of_all_edges_reachable (by decide : 0 < 1)
      intro e; fin_cases e; exact SimpleGraph.Reachable.refl _
    have hgam : eulerGenus mobius1 = 1 := by
      have hv : numVertices mobius1 = 1 := by
        have h := numVertices_partialDual_eq_fastOrb2 mobius1 mobius1FinFun
          (fun i => by simp [mobius1, mobius1FinPerm]) ∅
        rw [(partialDual_involutive_and_preserves_orientable mobius1).1] at h
        have hm : finsetToMask (∅ : Finset (Fin 1)) = 0 := by simp [finsetToMask, predToMask]
        rw [hm] at h; rw [h]; decide
      have hf : numFaces mobius1 = 1 := by
        have h := numFaces_partialDual_eq_fastOrb2 mobius1 mobius1FinFun
          (fun i => by simp [mobius1, mobius1FinPerm]) ∅
        rw [(partialDual_involutive_and_preserves_orientable mobius1).1] at h
        have hm : finsetToMask (∅ : Finset (Fin 1)) = 0 := by simp [finsetToMask, predToMask]
        rw [hm] at h; rw [h]; decide
      unfold eulerGenus; rw [hcomp, hv, hf]; decide
    exact ⟨hnot_or, hcomp, hgam⟩
  · -- Part 4: Non-orientable connected `nonOrient3` attains ALL FIVE jumps `{-2, -1, 0, +1, +2}`!
    have hnot_or : ¬ IsOrientable nonOrient3 := by
      rintro ⟨c, hc0, hc1, hc2⟩
      have h10 : c (0, 0) = !c (0, 1) := hc0 (0, 1)
      have h02 : c (0, 2) = !c (0, 0) := hc2 (0, 0)
      have h1_21 : c (2, 1) = !c (0, 1) := by
        have h := hc1 (0, 1)
        have ht : nonOrient3.tau1 (0, 1) = (2, 1) := by decide
        rwa [ht] at h
      have h21_23 : c (2, 3) = !c (2, 1) := hc2 (2, 1)
      have h23_02 : c (0, 2) = !c (2, 3) := by
        have h := hc1 (2, 3)
        have ht : nonOrient3.tau1 (2, 3) = (0, 2) := by decide
        rwa [ht] at h
      cases h : c (0, 1) <;> simp_all
    have hcomp : numComponents nonOrient3 = 1 := by
      apply numComponents_eq_one_of_all_edges_reachable (by decide : 0 < 3)
      have h01 : (compGraph nonOrient3).Reachable (0, 0) (1, 0) := by
        have h1 := (reachable_orbGraph3_of_apply nonOrient3.tau1 (tau0 3) (tau2 3) (0, 0)).1
        have ht : nonOrient3.tau1 (0, 0) = (1, 3) := by decide
        rw [ht] at h1
        exact h1.trans (compGraph_reachable_same_edge nonOrient3 1 3 0)
      have h02 : (compGraph nonOrient3).Reachable (0, 0) (2, 0) := by
        have h1 := compGraph_reachable_same_edge nonOrient3 0 0 1
        have h2 := (reachable_orbGraph3_of_apply nonOrient3.tau1 (tau0 3) (tau2 3) (0, 1)).1
        have ht : nonOrient3.tau1 (0, 1) = (2, 1) := by decide
        rw [ht] at h2
        exact (h1.trans h2).trans (compGraph_reachable_same_edge nonOrient3 2 1 0)
      intro e; fin_cases e
      · exact SimpleGraph.Reachable.refl _
      · exact h01
      · exact h02
    have heval : ∀ (A : Finset (Fin 3)) (m : ℕ) (v fc : ℕ),
        finsetToMask A = m →
        fastOrb2Count (fun i => swap12FinFun 3 m (nonOrient3FinFun (swap12FinFun 3 m i))) (tau2FinFun 3) = v →
        fastOrb2Count (fun i => swap12FinFun 3 m (nonOrient3FinFun (swap12FinFun 3 m i))) (tau0FinFun 3) = fc →
        eulerGenus (partialDual nonOrient3 A) = 2 - (v : ℤ) + 3 - (fc : ℤ) := by
      intro A m v fc hm hv hfc
      have hv' := numVertices_partialDual_eq_fastOrb2 nonOrient3 nonOrient3FinFun
        (fun i => by simp [nonOrient3, nonOrient3FinPerm]) A
      have hf' := numFaces_partialDual_eq_fastOrb2 nonOrient3 nonOrient3FinFun
        (fun i => by simp [nonOrient3, nonOrient3FinPerm]) A
      rw [hm, hv] at hv'; rw [hm, hfc] at hf'
      unfold eulerGenus; rw [numComponents_partialDual, hcomp, hv', hf']; omega
    have hg0 : eulerGenus (partialDual nonOrient3 ∅) = 2 := by
      have h := heval ∅ 0 2 1 (by simp [finsetToMask, predToMask]) (by decide) (by decide)
      omega
    have hg1 : eulerGenus (partialDual nonOrient3 {0}) = 1 := by
      have h := heval {0} 1 2 2 (by simp [finsetToMask, predToMask]) (by decide) (by decide)
      omega
    have hg2 : eulerGenus (partialDual nonOrient3 {1}) = 3 := by
      have h := heval {1} 2 1 1 (by simp [finsetToMask, predToMask]) (by decide) (by decide)
      omega
    have hg3 : eulerGenus (partialDual nonOrient3 {0, 1}) = 3 := by
      have h := heval {0, 1} 3 1 1 (by simp [finsetToMask, predToMask]) (by decide) (by decide)
      omega
    have hg6 : eulerGenus (partialDual nonOrient3 {1, 2}) = 1 := by
      have h := heval {1, 2} 6 2 2 (by simp [finsetToMask, predToMask]) (by decide) (by decide)
      omega
    refine ⟨hnot_or, hcomp, fun Δ hΔ => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl | rfl | rfl
    · -- Δ = -2: from `{1}` flip `2` -> `{1, 2}` (3 -> 1)
      refine ⟨{1}, 2, ?_⟩
      rw [(partialDual_involutive_and_preserves_orientable nonOrient3).2.1]
      have hsd : symmDiff ({1} : Finset (Fin 3)) {2} = {1, 2} := by decide
      rw [hsd, hg6, hg2]; decide
    · -- Δ = -1: from `∅` flip `0` -> `{0}` (2 -> 1)
      refine ⟨∅, 0, ?_⟩
      rw [(partialDual_involutive_and_preserves_orientable nonOrient3).2.1]
      have hsd : symmDiff (∅ : Finset (Fin 3)) {0} = {0} := by decide
      rw [hsd, hg1, hg0]; decide
    · -- Δ = 0: from `{1}` flip `0` -> `{0, 1}` (3 -> 3)
      refine ⟨{1}, 0, ?_⟩
      rw [(partialDual_involutive_and_preserves_orientable nonOrient3).2.1]
      have hsd : symmDiff ({1} : Finset (Fin 3)) {0} = {0, 1} := by decide
      rw [hsd, hg3, hg2]; decide
    · -- Δ = +1: from `∅` flip `1` -> `{1}` (2 -> 3)
      refine ⟨∅, 1, ?_⟩
      rw [(partialDual_involutive_and_preserves_orientable nonOrient3).2.1]
      have hsd : symmDiff (∅ : Finset (Fin 3)) {1} = {1} := by decide
      rw [hsd, hg2, hg0]; decide
    · -- Δ = +2: from `{0}` flip `1` -> `{0, 1}` (1 -> 3)
      refine ⟨{0}, 1, ?_⟩
      rw [(partialDual_involutive_and_preserves_orientable nonOrient3).2.1]
      have hsd : symmDiff ({0} : Finset (Fin 3)) {1} = {0, 1} := by decide
      rw [hsd, hg3, hg1]; decide

end RibbonPartialDualLandscape

end