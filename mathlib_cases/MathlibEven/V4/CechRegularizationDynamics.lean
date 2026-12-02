module

public import Mathlib.Order.Closure
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FinCases

/-!
# Case 54-1 (v4.0): Dynamical Phase Transitions, DAG Depth Stabilization Law, and Period-2 Uniqueness for Asymmetric Čech Pretopological Regularization Operators `R = i ∘ c`

MSC2020 Cross-Domain Bridge: `54A05 → 37B15` (Čech closure / pretopological spaces → discrete
monotone dynamical systems; linked with `05C20` directed graphs).

Natively built on Mathlib `Set α`, `Monotone`, `Function.iterate` (`f^[t]`), `GaloisConnection`,
`ClosureOperator (Set α)`, `Equiv`, `Equiv.Perm`, and `Fintype.card`:
1. `cech_monotone_and_complement_duality` (`M1`): Monotonicity of `c`, `i`, `R = i ∘ c`, `R* = c ∘ i`,
   preservation of `∅` / `Set.univ`, and exact all-iterate complement conjugacy
   `(cechRegDual G)^[t] A = ((cechReg G)^[t] Aᶜ)ᶜ`.
2. `expansion_contraction_exact_char` & `transitive_or_symmetric_implies_idempotent` &
   `symmetricCechClosureOperator` (`M2`): Exact expansiveness ↔ symmetry, contractiveness ↔
   discreteness, `R = id` ↔ discreteness, transitivity/symmetry ⇒ `R² = R`, and native Mathlib
   `GaloisConnection` + `ClosureOperator (Set α)` packaging of symmetric `R = i ∘ c`.
3. `monotone_periodic_orbit_antichain` (`M3`): Monotone periodic-orbit antichain theorem and
   period-2 two-hole obstruction on arbitrary reflexive spaces.
4. `dag_depth_stabilization_and_path_tightness` (`M4`): Bounded-depth (possibly infinite) reflexive
   DAG stabilization law (`trans(R) ≤ H`) and exact directed-path tightness `trans(R) = n - 1`.
5. `hub_cycle_family_superpolynomial_phase_transition` (`M5`): Superpolynomial phase transition at
   `idx(c) = 1 → 2` for hub-cycle families `(⊔ C_{k_j}) + h` (`k_j ≥ 3`), exact diameter `2`,
   `c³ = c² ≠ c`, exact minimal period `listLcm ks`, instantiated at `[3, 4]` (`n = 8, p = 12`)
   and `[3, 4, 5]` (`n = 13, p = 60`).
6. `n3_full_census_and_period2_impossibility` (`M6`): Conceptual `n ≤ 3` period-2 impossibility,
   complete kernel-verified 64-graph `n = 3` census, and explicit asymmetric non-transitive
   idempotent witness `mask = 21`.
7. `n4_period2_exact_threshold_and_uniqueness` (`M7`): `n = 4` period-2 threshold (`circulant4`),
   conceptual algebraic uniqueness via Mathlib `Equiv` (`Fin 4 ≃ Fin 4`), and exact automorphism
   count `Fintype.card (Aut circulant4) = 4` (`6` labeled copies).
8. `n5_dag_transient_exceeds_closure_index_and_n4_subidempotent_separation` (`M8`): `n = 5` DAG
   with `idx(c) = 2` yet `trans(R) = 3 > 2`, and `n = 4` sub-idempotent (`R² ⊆ R`) non-idempotent
   separation.
9. `hub_c2_absorption_failure_boundary` (`M9`): Sharp `C_2` absorption boundary for `HubCycle (2 :: ks)`
   collapsing period to `listLcm ks` (`C_2 ⊔ C_4 + h ↦ 4`, `C_2 ⊔ C_3 + h ↦ 3 < 6`).
-/

@[expose] public section

namespace CechRegularizationDynamics

open Set

universe u

/-! ## Section 1 (M1): Core Definitions, Monotonicity & All-Iterate Complement Duality -/

/-- Reflexivity predicate on a binary relation `G : α → α → Prop`. -/
def IsRefl {α : Type u} (G : α → α → Prop) : Prop :=
  ∀ x, G x x

/-- Symmetry predicate on a binary relation `G : α → α → Prop`. -/
def IsSym {α : Type u} (G : α → α → Prop) : Prop :=
  ∀ x y, G x y → G y x

/-- Transitivity predicate on a binary relation `G : α → α → Prop`. -/
def IsTrans {α : Type u} (G : α → α → Prop) : Prop :=
  ∀ x y z, G x y → G y z → G x z

/-- Discreteness predicate on a binary relation `G : α → α → Prop` (`G x y → x = y`). -/
def IsDiscrete {α : Type u} (G : α → α → Prop) : Prop :=
  ∀ x y, G x y → x = y

/-- Čech closure (upper rough approximation) operator `c_G(A) = {y | ∃ x ∈ A, G x y}`. -/
def cechClos {α : Type u} (G : α → α → Prop) (A : Set α) : Set α :=
  {y | ∃ x ∈ A, G x y}

/-- Complement-dual Čech interior (lower rough approximation) operator
`i_G(A) = {v | ∀ x, G x v → x ∈ A} = (c_G(Aᶜ))ᶜ`. -/
def cechInt {α : Type u} (G : α → α → Prop) (A : Set α) : Set α :=
  {v | ∀ x, G x v → x ∈ A}

/-- Čech regularization operator `R_G(A) = i_G(c_G(A))`. -/
def cechReg {α : Type u} (G : α → α → Prop) (A : Set α) : Set α :=
  cechInt G (cechClos G A)

/-- Dual regular-closed operator `R*_G(A) = c_G(i_G(A))`. -/
def cechRegDual {α : Type u} (G : α → α → Prop) (A : Set α) : Set α :=
  cechClos G (cechInt G A)

lemma cechClos_mono {α : Type u} (G : α → α → Prop) : Monotone (cechClos G) := by
  intro A B hAB y ⟨x, hx, hxy⟩
  exact ⟨x, hAB hx, hxy⟩

lemma cechInt_mono {α : Type u} (G : α → α → Prop) : Monotone (cechInt G) := by
  intro A B hAB v hv x hxv
  exact hAB (hv x hxv)

lemma cechReg_mono {α : Type u} (G : α → α → Prop) : Monotone (cechReg G) :=
  (cechInt_mono G).comp (cechClos_mono G)

lemma cechRegDual_mono {α : Type u} (G : α → α → Prop) : Monotone (cechRegDual G) :=
  (cechClos_mono G).comp (cechInt_mono G)

lemma cechInt_eq_compl_clos_compl {α : Type u} (G : α → α → Prop) (A : Set α) :
    cechInt G A = (cechClos G Aᶜ)ᶜ := by
  ext v
  simp only [cechInt, cechClos, mem_ofPred_eq, mem_compl_iff, not_exists, not_and]
  exact ⟨fun hv x hna hxv => hna (hv x hxv), fun h x hxv => Classical.byContradiction (fun hna => h x hna hxv)⟩

lemma cechClos_eq_compl_int_compl {α : Type u} (G : α → α → Prop) (A : Set α) :
    cechClos G A = (cechInt G Aᶜ)ᶜ := by
  ext y
  simp only [cechClos, cechInt, mem_ofPred_eq, mem_compl_iff, not_forall, not_not]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hxy, hx⟩, fun ⟨x, hxy, hx⟩ => ⟨x, hx, hxy⟩⟩

/-- **Main Theorem M1 (`cech_monotone_and_complement_duality`)**:
On ANY type `α` and ANY reflexive relation `G : α → α → Prop`:
1. `c`, `i`, `R = i ∘ c`, and `R* = c ∘ i` are all `Monotone`;
2. `c` is extensive (`A ⊆ c A`), `i` is contractive (`i A ⊆ A`), and `R` preserves `∅` and `Set.univ`;
3. **Exact all-iterate complement conjugacy**: for EVERY `t : ℕ` and EVERY `A : Set α`,
   `(cechRegDual G)^[t] A = ((cechReg G)^[t] Aᶜ)ᶜ`. -/
theorem cech_monotone_and_complement_duality {α : Type u} (G : α → α → Prop) (hrefl : IsRefl G) :
    (Monotone (cechClos G) ∧ Monotone (cechInt G) ∧
      Monotone (cechReg G) ∧ Monotone (cechRegDual G)) ∧
    ((∀ A, A ⊆ cechClos G A) ∧ (∀ A, cechInt G A ⊆ A) ∧
      cechReg G ∅ = ∅ ∧ cechReg G Set.univ = Set.univ) ∧
    (∀ A, cechRegDual G A = (cechReg G Aᶜ)ᶜ) ∧
    (∀ t A, (cechRegDual G)^[t] A = ((cechReg G)^[t] Aᶜ)ᶜ) := by
  have hconj1 : ∀ A, cechRegDual G A = (cechReg G Aᶜ)ᶜ := by
    intro A
    dsimp [cechRegDual, cechReg]
    rw [cechInt_eq_compl_clos_compl G A, cechClos_eq_compl_int_compl G (cechClos G Aᶜ)ᶜ, compl_compl]
  have hconj_iter : ∀ t A, (cechRegDual G)^[t] A = ((cechReg G)^[t] Aᶜ)ᶜ := by
    intro t
    induction t with
    | zero => intro A; simp
    | succ k ih =>
      intro A
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih A, hconj1, compl_compl]
  refine ⟨⟨cechClos_mono G, cechInt_mono G, cechReg_mono G, cechRegDual_mono G⟩,
          ⟨fun A x hx => ⟨x, hx, hrefl x⟩,
           fun A v hv => hv v (hrefl v),
           ?_, ?_⟩,
          hconj1, hconj_iter⟩
  · ext v
    simp only [cechReg, cechInt, cechClos, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hv; rcases hv v (hrefl v) with ⟨_, hf, _⟩; exact hf
  · ext v
    simp only [cechReg, cechInt, cechClos, mem_ofPred_eq, mem_univ, iff_true]
    intro x _; exact ⟨x, trivial, hrefl x⟩

/-! ## Section 2 (M2): Expansion/Contraction, Idempotence Collapse & Mathlib `ClosureOperator` -/

/-- **Main Theorem M2a (`expansion_contraction_exact_char`)**:
On ANY (possibly infinite) type `α` and ANY reflexive relation `G : α → α → Prop`:
1. `R_G` is extensive (`∀ A, A ⊆ R_G A`) ↔ `G` is symmetric (`IsSym G`);
2. `R_G` is contractive (`∀ A, R_G A ⊆ A`) ↔ `G` is discrete (`IsDiscrete G`);
3. `R_G = id` (`∀ A, R_G A = A`) ↔ `G` is discrete (`IsDiscrete G`). -/
theorem expansion_contraction_exact_char {α : Type u} (G : α → α → Prop) (hrefl : IsRefl G) :
    ((∀ A, A ⊆ cechReg G A) ↔ IsSym G) ∧
    ((∀ A, cechReg G A ⊆ A) ↔ IsDiscrete G) ∧
    ((∀ A, cechReg G A = A) ↔ IsDiscrete G) := by
  have hexp : (∀ A, A ⊆ cechReg G A) ↔ IsSym G := by
    constructor
    · intro hexp u v huv
      rcases hexp {v} rfl u huv with ⟨w, rfl, hwu⟩
      exact hwu
    · intro hsym A u hu x hxu
      exact ⟨u, hu, hsym x u hxu⟩
  have hcon : (∀ A, cechReg G A ⊆ A) ↔ IsDiscrete G := by
    constructor
    · intro hcon x y hxy
      exact Classical.byContradiction fun hne => by
        let A : Set α := {w | w ≠ y}
        have hy_in_R : y ∈ cechReg G A := by
          intro v _
          by_cases hvy : v = y
          · subst hvy; exact ⟨x, hne, hxy⟩
          · exact ⟨v, hvy, hrefl v⟩
        exact hcon A hy_in_R rfl
    · intro hdisc A v hv
      rcases hv v (hrefl v) with ⟨w, hw, hwv⟩
      rwa [← hdisc w v hwv]
  refine ⟨hexp, hcon, ?_⟩
  constructor
  · intro hid
    exact hcon.mp (fun A x hx => by rw [hid A] at hx; exact hx)
  · intro hdisc A
    have hsym : IsSym G := fun x y hxy => by rw [hdisc x y hxy]; exact hrefl y
    exact Subset.antisymm (hcon.mpr hdisc A) (hexp.mpr hsym A)

/-- For any symmetric relation `G`, `(cechClos G, cechInt G)` forms a native Mathlib
`GaloisConnection` on `Set α`. -/
lemma symmetricCechGaloisConnection {α : Type u} (G : α → α → Prop) (hsym : IsSym G) :
    GaloisConnection (cechClos G) (cechInt G) := by
  intro A B
  constructor
  · intro h a ha x hxa
    exact h ⟨a, ha, hsym x a hxa⟩
  · intro h y ⟨x, hx, hxy⟩
    exact h hx y (hsym x y hxy)

/-- **Main Theorem M2b (`transitive_or_symmetric_implies_idempotent`)**:
On ANY (possibly infinite) type `α` and ANY reflexive relation `G : α → α → Prop`:
1. If `G` is **transitive** (Kuratowski / Alexandrov topology), then `c² = c` and `R² = R`;
2. If `G` is **symmetric** (tolerance / Galois adjunction space), then `A ⊆ R A` and `R² = R`. -/
theorem transitive_or_symmetric_implies_idempotent {α : Type u} (G : α → α → Prop) (hrefl : IsRefl G) :
    (IsTrans G → (∀ A, cechClos G (cechClos G A) = cechClos G A) ∧
      (∀ A, cechReg G (cechReg G A) = cechReg G A)) ∧
    (IsSym G → (∀ A, A ⊆ cechReg G A) ∧ (∀ A, cechReg G (cechReg G A) = cechReg G A)) := by
  constructor
  · intro htrans
    have hc2 : ∀ A, cechClos G (cechClos G A) = cechClos G A := by
      intro A
      apply Subset.antisymm
      · rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
        exact ⟨x, hx, htrans x y z hxy hyz⟩
      · intro y hy; exact ⟨y, hy, hrefl y⟩
    have hr2 : ∀ A, cechReg G (cechReg G A) = cechReg G A := by
      intro A
      apply Subset.antisymm
      · have h1 : cechReg G (cechReg G A) ⊆ cechInt G (cechClos G (cechClos G A)) :=
          cechInt_mono G (cechClos_mono G (fun v hv => hv v (hrefl v)))
        rwa [hc2 A] at h1
      · intro v hv x hxv
        have hxR : x ∈ cechReg G A := fun w hwx => hv w (htrans w x v hwx hxv)
        exact ⟨x, hxR, hrefl x⟩
    exact ⟨hc2, hr2⟩
  · intro hsym
    have hgc := symmetricCechGaloisConnection G hsym
    have hexp : ∀ A, A ⊆ cechReg G A := hgc.le_u_l
    refine ⟨hexp, fun A => Subset.antisymm ?_ (hexp (cechReg G A))⟩
    intro v hv x hxv
    rcases hv x hxv with ⟨y, hyR, hyx⟩
    exact hyR x (hsym y x hyx)

/-- Native Mathlib `ClosureOperator (Set α)` packaging of `R_G = i_G ∘ c_G` for any reflexive
symmetric relation `G` (equivalently `GaloisConnection.closureOperator`). -/
def symmetricCechClosureOperator {α : Type u} (G : α → α → Prop)
    (hrefl : IsRefl G) (hsym : IsSym G) : ClosureOperator (Set α) where
  toFun := cechReg G
  monotone' := cechReg_mono G
  le_closure' := ((transitive_or_symmetric_implies_idempotent G hrefl).2 hsym).1
  idempotent' := ((transitive_or_symmetric_implies_idempotent G hrefl).2 hsym).2

lemma symmetricCechClosureOperator_apply {α : Type u} (G : α → α → Prop)
    (hrefl : IsRefl G) (hsym : IsSym G) (A : Set α) :
    symmetricCechClosureOperator G hrefl hsym A = cechReg G A := rfl

/-! ## Section 3 (M3): Monotone Periodic-Orbit Antichain & Period-2 Two-Hole Obstruction -/

lemma iterate_mul_period {β : Type u} (F : β → β) (A : β) (p : ℕ) (hper : F^[p] A = A) :
    ∀ k : ℕ, F^[k * p] A = A := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]

/-- **Main Theorem M3 (`monotone_periodic_orbit_antichain`)**:
1. **Universal Monotone Periodic-Orbit Antichain**: For ANY type `α`, ANY `Monotone` operator
   `F : Set α → Set α`, and ANY periodic point `F^[p] A = A` (`0 < p`), no two distinct elements
   of the orbit are comparable (`F^[s] A ⊆ F^[t] A → F^[s] A = F^[t] A`);
2. **Universal Period-2 Two-Hole Obstruction**: On ANY reflexive Čech space `(α, G)`, any period-2
   orbit `R A = B`, `R B = A`, `A ≠ B` satisfies `A ∪ B ⊆ c A ∩ c B`, `c A ≠ c B`, both `c A` and
   `c B` are proper subsets, and `A ∪ B` omits at least TWO distinct vertices. -/
theorem monotone_periodic_orbit_antichain {α : Type u} :
    (∀ (F : Set α → Set α), Monotone F →
      ∀ (A : Set α) (p : ℕ), 0 < p → F^[p] A = A →
      ∀ s t : ℕ, F^[s] A ⊆ F^[t] A → F^[s] A = F^[t] A) ∧
    (∀ (G : α → α → Prop), IsRefl G →
      ∀ A B : Set α, cechReg G A = B → cechReg G B = A → A ≠ B →
      (A ∪ B ⊆ cechClos G A ∩ cechClos G B) ∧
      cechClos G A ≠ cechClos G B ∧
      (∃ x : α, x ∉ cechClos G A ∧ x ∉ A ∧ x ∉ B) ∧
      (∃ y : α, y ∉ cechClos G B ∧ y ∉ A ∧ y ∉ B) ∧
      (∃ x y : α, x ≠ y ∧ x ∉ A ∧ x ∉ B ∧ y ∉ A ∧ y ∉ B)) := by
  have hantichain : ∀ (F : Set α → Set α), Monotone F →
      ∀ (A : Set α) (p : ℕ), 0 < p → F^[p] A = A →
      ∀ s t : ℕ, F^[s] A ⊆ F^[t] A → F^[s] A = F^[t] A := by
    intro F hmono A p hp hper s t hsub
    have hXper : F^[p] (F^[s] A) = F^[s] A := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
    have hshift : ∃ Δ : ℕ, F^[t] A = F^[Δ] (F^[s] A) := by
      refine ⟨t + s * p - s, ?_⟩
      have hge : s ≤ t + s * p := by
        have h1 : 1 * s ≤ p * s := Nat.mul_le_mul_right s hp
        rw [Nat.one_mul, Nat.mul_comm] at h1; omega
      have hadd : (t + s * p - s) + s = t + s * p := Nat.sub_add_cancel hge
      rw [← Function.iterate_add_apply, hadd, Function.iterate_add_apply, iterate_mul_period F A p hper s]
    rcases hshift with ⟨Δ, hΔ⟩
    rw [hΔ] at hsub ⊢
    let X := F^[s] A
    have hchain : ∀ k : ℕ, F^[Δ] X ⊆ F^[(k + 1) * Δ] X := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have h2 : F^[(m + 1) * Δ] X ⊆ F^[(m + 1) * Δ] (F^[Δ] X) :=
          (hmono.iterate ((m + 1) * Δ)) hsub
        have h3 : F^[Δ] X ⊆ F^[(m + 1) * Δ + Δ] X := by
          have hcomp := Subset.trans ih h2
          rwa [← Function.iterate_add_apply F ((m + 1) * Δ) Δ X] at hcomp
        have heq : (m + 1) * Δ + Δ = (m + 1 + 1) * Δ :=
          (Nat.succ_mul (m + 1) Δ).symm
        rwa [heq] at h3
    have hback : F^[Δ] X ⊆ X := by
      have h1 := hchain (p - 1)
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
      rwa [hp1, Nat.mul_comm, iterate_mul_period F X p hXper Δ] at h1
    exact Subset.antisymm hsub hback
  refine ⟨hantichain, ?_⟩
  intro G hrefl A B hRA hRB hne
  have hper2 : (cechReg G)^[2] A = A := by simp [hRA, hRB]
  have hnotAB : ¬ (A ⊆ B) := fun h => by
    have h01 := hantichain (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 0 1 (by simpa [hRA] using h)
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h01
    exact hne h01
  have hnotBA : ¬ (B ⊆ A) := fun h => by
    have h10 := hantichain (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 1 0 (by simpa [hRA] using h)
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h10
    exact hne h10.symm
  have hunion : A ∪ B ⊆ cechClos G A ∩ cechClos G B := by
    rintro x (hAx | hBx)
    · refine ⟨⟨x, hAx, hrefl x⟩, ?_⟩
      rw [← hRB] at hAx; exact hAx x (hrefl x)
    · refine ⟨?_, ⟨x, hBx, hrefl x⟩⟩
      rw [← hRA] at hBx; exact hBx x (hrefl x)
  have hcne : cechClos G A ≠ cechClos G B := fun heq => by
    have hBA : B = A := by
      calc B = cechInt G (cechClos G A) := hRA.symm
        _ = cechInt G (cechClos G B) := by rw [heq]
        _ = A := hRB
    exact hne hBA.symm
  have hmissA : ∃ x : α, x ∉ cechClos G A :=
    Classical.byContradiction fun hnone =>
      hnotAB (fun u _ => by
        rw [← hRA]; intro v _
        exact Classical.byContradiction fun hnv => hnone ⟨v, hnv⟩)
  have hmissB : ∃ y : α, y ∉ cechClos G B :=
    Classical.byContradiction fun hnone =>
      hnotBA (fun u _ => by
        rw [← hRB]; intro v _
        exact Classical.byContradiction fun hnv => hnone ⟨v, hnv⟩)
  rcases hmissA with ⟨x₀, hx₀⟩
  rcases hmissB with ⟨y₀, hy₀⟩
  have hx₀_out : x₀ ∉ A ∧ x₀ ∉ B := ⟨fun h => hx₀ (hunion (Or.inl h)).1, fun h => hx₀ (hunion (Or.inr h)).1⟩
  have hy₀_out : y₀ ∉ A ∧ y₀ ∉ B := ⟨fun h => hy₀ (hunion (Or.inl h)).2, fun h => hy₀ (hunion (Or.inr h)).2⟩
  have htwo : ∃ x y : α, x ≠ y ∧ x ∉ A ∧ x ∉ B ∧ y ∉ A ∧ y ∉ B := by
    by_cases hxy : x₀ = y₀
    · have hsep : ∃ z : α, (z ∈ cechClos G A ∧ z ∉ cechClos G B) ∨ (z ∉ cechClos G A ∧ z ∈ cechClos G B) :=
        Classical.byContradiction fun hno => hcne (by
          ext z; constructor
          · intro hAz; exact Classical.byContradiction fun hBz => hno ⟨z, Or.inl ⟨hAz, hBz⟩⟩
          · intro hBz; exact Classical.byContradiction fun hAz => hno ⟨z, Or.inr ⟨hAz, hBz⟩⟩)
      rcases hsep with ⟨z, ⟨hAz, hBz⟩ | ⟨hAz, hBz⟩⟩
      · have hne_xz : x₀ ≠ z := fun heq => by subst heq; exact hx₀ hAz
        have hz_out : z ∉ A ∧ z ∉ B := ⟨fun h => hBz (hunion (Or.inl h)).2, fun h => hBz (hunion (Or.inr h)).2⟩
        exact ⟨x₀, z, hne_xz, hx₀_out.1, hx₀_out.2, hz_out.1, hz_out.2⟩
      · have hne_yz : y₀ ≠ z := fun heq => by subst heq; exact hy₀ hBz
        have hz_out : z ∉ A ∧ z ∉ B := ⟨fun h => hAz (hunion (Or.inl h)).1, fun h => hAz (hunion (Or.inr h)).1⟩
        exact ⟨y₀, z, hne_yz, hy₀_out.1, hy₀_out.2, hz_out.1, hz_out.2⟩
    · exact ⟨x₀, y₀, hxy, hx₀_out.1, hx₀_out.2, hy₀_out.1, hy₀_out.2⟩
  exact ⟨hunion, hcne, ⟨x₀, hx₀, hx₀_out.1, hx₀_out.2⟩, ⟨y₀, hy₀, hy₀_out.1, hy₀_out.2⟩, htwo⟩

/-! ## Section 4 (M4): DAG Depth Stabilization Law & Directed-Path Tightness -/

/-- Reflexive directed path `P_n` on `Fin n`: `u → v ↔ v = u ∨ v = u + 1`. -/
def pathGraph (n : ℕ) (u v : Fin n) : Prop :=
  v.val = u.val ∨ v.val = u.val + 1

/-- Core inductive DAG vertex-stabilization lemma (universe-polymorphic, works on infinite DAGs). -/
lemma dag_depth_stabilize {α : Type u} (G : α → α → Prop) (hrefl : IsRefl G) (depth : α → ℕ)
    (hinc : ∀ u v, G u v → u ≠ v → depth u < depth v) (A : Set α) :
    ∀ (d : ℕ) (v : α), depth v ≤ d →
      ∀ t : ℕ, d ≤ t → (v ∈ (cechReg G)^[t] A ↔ v ∈ (cechReg G)^[d] A) := by
  intro d
  induction d with
  | zero =>
    intro v hdv t _
    have hv0 : depth v = 0 := Nat.eq_zero_of_le_zero hdv
    have hsrc : ∀ B : Set α, v ∈ cechReg G B ↔ v ∈ B := by
      intro B
      constructor
      · intro hR
        rcases hR v (hrefl v) with ⟨w, hwB, hwv⟩
        by_cases hEq : w = v
        · rwa [← hEq]
        · have := hinc w v hwv hEq; omega
      · intro hvB u huv
        by_cases hEq : u = v
        · subst hEq; exact ⟨u, hvB, hrefl u⟩
        · have := hinc u v huv hEq; omega
    induction t with
    | zero => exact Iff.rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact (hsrc _).trans (ihk (Nat.zero_le k))
  | succ m ih =>
    intro v hdv t ht
    by_cases hlt : depth v ≤ m
    · exact (ih v hlt t (by omega)).trans (ih v hlt (m + 1) (by omega)).symm
    · have hveq : depth v = m + 1 := by omega
      have hclos_const : ∀ u : α, G u v → u ≠ v → ∀ k : ℕ, m ≤ k →
          (u ∈ cechClos G ((cechReg G)^[k] A) ↔ u ∈ cechClos G ((cechReg G)^[m] A)) := by
        intro u huv hne k hk
        have hdu : depth u ≤ m := by have := hinc u v huv hne; omega
        constructor
        · rintro ⟨w, hwk, hwu⟩
          have hdw : depth w ≤ m := by
            by_cases hwEq : w = u
            · rwa [hwEq]
            · have := hinc w u hwu hwEq; omega
          exact ⟨w, (ih w hdw k hk).mp hwk, hwu⟩
        · rintro ⟨w, hwm, hwu⟩
          have hdw : depth w ≤ m := by
            by_cases hwEq : w = u
            · rwa [hwEq]
            · have := hinc w u hwu hwEq; omega
          exact ⟨w, (ih w hdw k hk).mpr hwm, hwu⟩
      have hstrict_in_const : ∀ k : ℕ, m ≤ k →
          ((∃ w, w ≠ v ∧ G w v ∧ w ∈ (cechReg G)^[k] A) ↔
           (∃ w, w ≠ v ∧ G w v ∧ w ∈ (cechReg G)^[m] A)) := by
        intro k hk
        constructor
        · rintro ⟨w, hne, hwv, hwk⟩
          have hdw : depth w ≤ m := by have := hinc w v hwv hne; omega
          exact ⟨w, hne, hwv, (ih w hdw k hk).mp hwk⟩
        · rintro ⟨w, hne, hwv, hwm⟩
          have hdw : depth w ≤ m := by have := hinc w v hwv hne; omega
          exact ⟨w, hne, hwv, (ih w hdw k hk).mpr hwm⟩
      let P : Prop := ∀ u, G u v → u ≠ v → u ∈ cechClos G ((cechReg G)^[m] A)
      let Q : Prop := ∃ w, w ≠ v ∧ G w v ∧ w ∈ (cechReg G)^[m] A
      have hrec : ∀ k : ℕ, m ≤ k →
          (v ∈ (cechReg G)^[k + 1] A ↔ P ∧ (Q ∨ v ∈ (cechReg G)^[k] A)) := by
        intro k hk
        rw [Function.iterate_succ_apply']
        constructor
        · intro hR
          refine ⟨fun u huv hne => (hclos_const u huv hne k hk).mp (hR u huv), ?_⟩
          rcases hR v (hrefl v) with ⟨w, hwk, hwv⟩
          by_cases hEq : w = v
          · right; rwa [← hEq]
          · left; exact (hstrict_in_const k hk).mp ⟨w, hEq, hwv, hwk⟩
        · rintro ⟨hP, hQv⟩ u huv
          by_cases hEq : u = v
          · subst hEq
            rcases hQv with hQ | hv_in
            · rcases (hstrict_in_const k hk).mpr hQ with ⟨w, _, hwv, hwk⟩
              exact ⟨w, hwk, hwv⟩
            · exact ⟨u, hv_in, hrefl u⟩
          · exact (hclos_const u huv hEq k hk).mpr (hP u huv hEq)
      have hstab : ∀ r : ℕ, v ∈ (cechReg G)^[m + 1 + r] A ↔ v ∈ (cechReg G)^[m + 1] A := by
        intro r
        induction r with
        | zero => exact Iff.rfl
        | succ s ihs =>
          have hstep : m + 1 + (s + 1) = (m + 1 + s) + 1 := by omega
          rw [hstep, hrec (m + 1 + s) (by omega), ihs]
          by_cases hP : P
          · by_cases hQ : Q
            · rw [hrec m (le_refl m)]; exact ⟨fun _ => ⟨hP, Or.inl hQ⟩, fun _ => ⟨hP, Or.inl hQ⟩⟩
            · exact ⟨fun h => h.2.resolve_left hQ, fun h => ⟨hP, Or.inr h⟩⟩
          · rw [hrec m (le_refl m)]; exact ⟨fun h => False.elim (hP h.1), fun h => False.elim (hP h.1)⟩
      have ht_eq : t = m + 1 + (t - (m + 1)) := by omega
      rw [ht_eq]
      exact hstab (t - (m + 1))

/-- **Main Theorem M4 (`dag_depth_stabilization_and_path_tightness`)**:
1. For ANY (possibly infinite) type `α : Type u`, ANY reflexive relation `G`, and ANY depth map
   `depth : α → ℕ` strictly increasing along non-loop edges (`G u v → u ≠ v → depth u < depth v`),
   every vertex `v` stabilizes under `R_G` by step `depth v`:
   `∀ A v t, depth v ≤ t → (v ∈ (cechReg G)^[t] A ↔ v ∈ (cechReg G)^[depth v] A)`;
2. If `∀ v, depth v ≤ H`, then `∀ A, (cechReg G)^[H + 1] A = (cechReg G)^[H] A` (`trans(R) ≤ H`);
3. **Exact tightness for EVERY `n ≥ 1`**: on `pathGraph n`, `A_0 = {0}` satisfies
   `x ∈ (cechReg (pathGraph n))^[t] {0} ↔ x.val ≤ t`, giving `R^[n] A = R^[n - 1] A` for all `A`
   and `R^[n - 1] {0} ≠ R^[n - 2] {0}` for all `n ≥ 2` (`trans(R) = n - 1`). -/
theorem dag_depth_stabilization_and_path_tightness :
    (∀ {α : Type u} (G : α → α → Prop), IsRefl G → ∀ (depth : α → ℕ),
      (∀ u v, G u v → u ≠ v → depth u < depth v) →
      (∀ (A : Set α) (v : α) (t : ℕ),
        depth v ≤ t → (v ∈ (cechReg G)^[t] A ↔ v ∈ (cechReg G)^[depth v] A)) ∧
      (∀ H : ℕ, (∀ v, depth v ≤ H) →
        ∀ A : Set α, (cechReg G)^[H + 1] A = (cechReg G)^[H] A)) ∧
    (∀ (n : ℕ), 0 < n →
      IsRefl (pathGraph n) ∧
      (∀ (t : ℕ) (x : Fin n),
        x ∈ (cechReg (pathGraph n))^[t] ({y | y.val = 0}) ↔ x.val ≤ t) ∧
      (∀ A : Set (Fin n),
        (cechReg (pathGraph n))^[n] A = (cechReg (pathGraph n))^[n - 1] A) ∧
      (2 ≤ n →
        (cechReg (pathGraph n))^[n - 1] ({y | y.val = 0}) ≠
        (cechReg (pathGraph n))^[n - 2] ({y | y.val = 0}))) := by
  constructor
  · intro α G hrefl depth hinc
    refine ⟨fun A v t ht => dag_depth_stabilize G hrefl depth hinc A (depth v) v (le_refl _) t ht, ?_⟩
    intro H hH A
    ext v
    exact dag_depth_stabilize G hrefl depth hinc A H v (hH v) (H + 1) (Nat.le_succ H)
  · intro n hn
    have hrefl : IsRefl (pathGraph n) := fun _ => Or.inl rfl
    have hdepth : ∀ u v : Fin n, pathGraph n u v → u ≠ v → u.val < v.val := by
      intro u v huv hne
      rcases huv with h0 | h1
      · exact False.elim (hne (Fin.ext h0.symm))
      · omega
    have horbit : ∀ (t : ℕ) (x : Fin n),
        x ∈ (cechReg (pathGraph n))^[t] ({y | y.val = 0}) ↔ x.val ≤ t := by
      intro t
      induction t with
      | zero =>
        intro x; simp only [Function.iterate_zero, id_eq, mem_ofPred_eq]
        exact ⟨fun h => by omega, fun h => by omega⟩
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply']
        constructor
        · intro hR
          rcases hR x (Or.inl rfl) with ⟨w, hw, hwx⟩
          have hwle := (ih w).mp hw
          rcases hwx with h0 | h1 <;> omega
        · intro hxle u hux
          by_cases hu0 : u.val = 0
          · exact ⟨u, (ih u).mpr (by omega), Or.inl rfl⟩
          · let w : Fin n := ⟨u.val - 1, by omega⟩
            have hwu : pathGraph n w u := Or.inr (by dsimp [w]; omega)
            have hwle : w.val ≤ k := by dsimp [w]; rcases hux with h0 | h1 <;> omega
            exact ⟨w, (ih w).mpr hwle, hwu⟩
    refine ⟨hrefl, horbit, ?_, ?_⟩
    · intro A
      have hH : ∀ v : Fin n, v.val ≤ n - 1 := fun v => by have := v.isLt; omega
      ext v
      exact dag_depth_stabilize (pathGraph n) hrefl Fin.val hdepth A (n - 1) v (hH v) n (by omega)
    · intro hn2 heq
      let last : Fin n := ⟨n - 1, by omega⟩
      have h1 : last ∈ (cechReg (pathGraph n))^[n - 1] ({y | y.val = 0}) :=
        (horbit (n - 1) last).mpr (le_refl _)
      rw [heq] at h1
      have h2 := (horbit (n - 2) last).mp h1
      dsimp [last] at h2; omega

/-! ## Section 5 (M5): Hub-Cycle Superpolynomial Phase Transition at `idx(c) = 1 → 2` -/

/-- Exact LCM of a list of natural numbers (`List.foldr Nat.lcm 1`). -/
def listLcm (ks : List ℕ) : ℕ :=
  ks.foldr Nat.lcm 1

lemma listLcm_dvd_iff {ks : List ℕ} {t : ℕ} :
    listLcm ks ∣ t ↔ ∀ k ∈ ks, k ∣ t := by
  induction ks with
  | nil => simp [listLcm]
  | cons a rest ih =>
    simp only [listLcm, List.foldr_cons, Nat.lcm_dvd_iff]
    rw [show rest.foldr Nat.lcm 1 = listLcm rest from rfl, ih]
    constructor
    · rintro ⟨ha, hrest⟩ k hk
      rcases List.mem_cons.mp hk with rfl | hr
      · exact ha
      · exact hrest k hr
    · intro hall
      exact ⟨hall a List.mem_cons_self, fun k hk => hall k (List.mem_cons_of_mem a hk)⟩

lemma mod_add_left_mod (a b k : ℕ) : (a % k + b) % k = (a + b) % k := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma mod_add_two_ne (t k : ℕ) (hk : 3 ≤ k) :
    (t + 2) % k ≠ t % k ∧ (t + 2) % k ≠ (t + 1) % k := by
  have h1 : (t + 1) % k = (t % k + 1) % k := (mod_add_left_mod t 1 k).symm
  have h2 : (t + 2) % k = (t % k + 2) % k := (mod_add_left_mod t 2 k).symm
  have hr := Nat.mod_lt t (by omega : 0 < k)
  rw [h1, h2]
  have ha : (t % k + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      have heq : t % k + 1 = k := by omega
      rw [heq, Nat.mod_self]
  have hb : (t % k + 2) % k = if t % k + 2 < k then t % k + 2 else t % k + 2 - k := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      have heq : t % k + 2 = (t % k + 2 - k) + k := by omega
      calc (t % k + 2) % k = ((t % k + 2 - k) + k) % k := by rw [← heq]
        _ = (t % k + 2 - k) % k := Nat.add_mod_right _ _
        _ = t % k + 2 - k := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb]; split <;> split <;> constructor <;> omega

lemma mod_pred_succ (y k : ℕ) (hy : y < k) (hk : 1 ≤ k) :
    ((y + k - 1) % k + 1) % k = y := by
  by_cases hy0 : y = 0
  · subst hy0; simp only [Nat.zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2, Nat.mod_self]
  · have h1 : y + k - 1 = (y - 1) + k := by omega
    have h2 : (y - 1) % k = y - 1 := Nat.mod_eq_of_lt (by omega)
    have h3 : y - 1 + 1 = y := by omega
    calc ((y + k - 1) % k + 1) % k = (((y - 1) + k) % k + 1) % k := by rw [h1]
      _ = ((y - 1) % k + 1) % k := by rw [Nat.add_mod_right]
      _ = (y - 1 + 1) % k := by rw [h2]
      _ = y % k := by rw [h3]
      _ = y := Nat.mod_eq_of_lt hy

lemma mod_pred_ne_curr_next (t k : ℕ) (hk : 3 ≤ k) :
    (t % k + k - 1) % k ≠ t % k ∧ (t % k + k - 1) % k ≠ (t + 1) % k := by
  have hr := Nat.mod_lt t (by omega : 0 < k)
  have h1 : (t + 1) % k = (t % k + 1) % k := (mod_add_left_mod t 1 k).symm
  rw [h1]
  have hp : (t % k + k - 1) % k = if t % k = 0 then k - 1 else t % k - 1 := by
    split
    · next h => rw [h, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · next h =>
      have heq : t % k + k - 1 = (t % k - 1) + k := by omega
      calc (t % k + k - 1) % k = ((t % k - 1) + k) % k := by rw [← heq]
        _ = (t % k - 1) % k := Nat.add_mod_right _ _
        _ = t % k - 1 := Nat.mod_eq_of_lt (by omega)
  have hn : (t % k + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      have heq : t % k + 1 = k := by omega
      rw [heq, Nat.mod_self]
  rw [hp, hn]; split <;> split <;> constructor <;> omega

lemma mod_succ_inj (a t k : ℕ) (ha : a < k) (hk : 1 ≤ k) (h : (a + 1) % k = (t + 1) % k) :
    a = t % k := by
  have hr := Nat.mod_lt t (by omega : 0 < k)
  rw [← mod_add_left_mod t 1 k] at h
  have h1 : (a + 1) % k = if a + 1 < k then a + 1 else 0 := by
    split
    · next hlt => exact Nat.mod_eq_of_lt hlt
    · next hge =>
      have heq : a + 1 = k := by omega
      rw [heq, Nat.mod_self]
  have h2 : (t % k + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
    split
    · next hlt => exact Nat.mod_eq_of_lt hlt
    · next hge =>
      have heq : t % k + 1 = k := by omega
      rw [heq, Nat.mod_self]
  rw [h1, h2] at h; split at h <;> split at h <;> omega

/-- Vertex type of the hub-cycle space `(⊔ C_{k_j}) + h`:
`none` is the bidirectional universal hub; `some ⟨i, x⟩` is vertex `x` on cycle `i`. -/
abbrev HubVert (ks : List ℕ) := Option (Σ i : Fin ks.length, Fin (ks.get i))

/-- Reflexive hub-cycle relation `hubGraph ks`. -/
def hubGraph (ks : List ℕ) (u v : HubVert ks) : Prop :=
  u = v ∨ u = none ∨ v = none ∨
  ∃ (i : Fin ks.length) (x y : Fin (ks.get i)),
    u = some ⟨i, x⟩ ∧ v = some ⟨i, y⟩ ∧ y.val = (x.val + 1) % ks.get i

/-- Time-`t` shifted state on `HubCycle ks`: vertex `t % k_i` on each cycle `i`, hub excluded. -/
def hubState (ks : List ℕ) (t : ℕ) : Set (HubVert ks) :=
  {v | match v with | none => False | some ⟨i, x⟩ => x.val = t % ks.get i}

/-- **Main Theorem M5 (`hub_cycle_family_superpolynomial_phase_transition`)**:
For EVERY nonempty `ks : List ℕ` with `∀ k ∈ ks, 3 ≤ k`:
1. `hubGraph ks` is reflexive, strongly connected of **exact diameter 2**;
2. **Exact closure index 2**: `∀ A, c³ A = c² A` while `∃ A, c² A ≠ c A`;
3. **Exact `lcm` periodic orbit**: `(cechReg G)^[t] A0 = hubState ks t` for all `t`, hence
   `(cechReg G)^[t] A0 = A0 ↔ listLcm ks ∣ t` (minimal period EXACTLY `listLcm ks`);
4. **Super-vertex-count instantiations**:
   - `ks = [3, 4]`: `Fintype.card (HubVert [3, 4]) = 8`, exact minimal period `12 > 8`;
   - `ks = [3, 4, 5]`: `Fintype.card (HubVert [3, 4, 5]) = 13`, exact minimal period `60 > 13`. -/
theorem hub_cycle_family_superpolynomial_phase_transition :
    (∀ (ks : List ℕ), ks ≠ [] → (∀ k ∈ ks, 3 ≤ k) →
      let G := hubGraph ks
      let A0 := hubState ks 0
      IsRefl G ∧
      (∀ u v, ∃ w, G u w ∧ G w v) ∧
      (∃ u v, ¬ G u v) ∧
      (∀ A, cechClos G (cechClos G (cechClos G A)) = cechClos G (cechClos G A)) ∧
      (∃ A, cechClos G (cechClos G A) ≠ cechClos G A) ∧
      (∀ t, (cechReg G)^[t] A0 = hubState ks t) ∧
      (∀ t, (cechReg G)^[t] A0 = A0 ↔ listLcm ks ∣ t) ∧
      ((cechReg G)^[listLcm ks] A0 = A0 ∧
        ∀ t, 0 < t → t < listLcm ks → (cechReg G)^[t] A0 ≠ A0)) ∧
    (Fintype.card (HubVert [3, 4]) = 8 ∧ listLcm [3, 4] = 12 ∧
     Fintype.card (HubVert [3, 4, 5]) = 13 ∧ listLcm [3, 4, 5] = 60) := by
  refine ⟨?_, by decide⟩
  intro ks hne hge3
  let G := hubGraph ks
  let A0 := hubState ks 0
  have hlen_pos : 0 < ks.length := by
    cases ks with | nil => exact False.elim (hne rfl) | cons _ _ => exact Nat.zero_lt_succ _
  have hi0 : Fin ks.length := ⟨0, hlen_pos⟩
  have hki_ge3 : ∀ i : Fin ks.length, 3 ≤ ks.get i := fun i => hge3 (ks.get i) (List.get_mem ks i)
  have hrefl : IsRefl G := fun _ => Or.inl rfl
  have hdiam_le2 : ∀ u v : HubVert ks, ∃ w, G u w ∧ G w v := fun _ _ =>
    ⟨none, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
  let u0 : HubVert ks := some ⟨hi0, ⟨0, by have := hki_ge3 hi0; omega⟩⟩
  let u2 : HubVert ks := some ⟨hi0, ⟨2, by have := hki_ge3 hi0; omega⟩⟩
  have hno_edge : ¬ G u0 u2 := by
    rintro (h1 | h2 | h3 | ⟨i, x, y, hu, hv, hstep⟩)
    · injection h1 with hsig
      have hv02 : (0 : ℕ) = 2 := congrArg (fun p : Σ i : Fin ks.length, Fin (ks.get i) => p.2.val) hsig
      omega
    · dsimp [u0] at h2; cases h2
    · dsimp [u2] at h3; cases h3
    · injection hu with hsu; injection hv with hsv
      have hx0 : x.val = 0 := (congrArg (fun p : Σ i : Fin ks.length, Fin (ks.get i) => p.2.val) hsu).symm
      have hy2 : y.val = 2 := (congrArg (fun p : Σ i : Fin ks.length, Fin (ks.get i) => p.2.val) hsv).symm
      have hk3 := hki_ge3 i
      rw [hx0, hy2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hstep; omega
  have hc3_eq_c2 : ∀ A : Set (HubVert ks),
      cechClos G (cechClos G (cechClos G A)) = cechClos G (cechClos G A) := by
    intro A
    by_cases hex : ∃ a, a ∈ A
    · rcases hex with ⟨a, ha⟩
      have hnone : none ∈ cechClos G A := ⟨a, ha, Or.inr (Or.inr (Or.inl rfl))⟩
      have hc2_top : ∀ v, v ∈ cechClos G (cechClos G A) := fun _ => ⟨none, hnone, Or.inr (Or.inl rfl)⟩
      ext v; exact ⟨fun _ => hc2_top v, fun _ => ⟨v, hc2_top v, hrefl v⟩⟩
    · have hc_empty : ∀ v, v ∉ cechClos G A := fun _ ⟨a, ha, _⟩ => hex ⟨a, ha⟩
      have hc2_empty : ∀ v, v ∉ cechClos G (cechClos G A) := fun _ ⟨b, hb, _⟩ => hc_empty b hb
      ext v; exact ⟨fun ⟨c, hc, _⟩ => False.elim (hc2_empty c hc), fun h => False.elim (hc2_empty v h)⟩
  have hc2_ne_c1 : ∃ A : Set (HubVert ks), cechClos G (cechClos G A) ≠ cechClos G A := by
    refine ⟨{u0}, fun heq => ?_⟩
    have h2 : u2 ∈ cechClos G (cechClos G {u0}) :=
      ⟨none, ⟨u0, rfl, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inr (Or.inl rfl)⟩
    rw [heq] at h2
    rcases h2 with ⟨w, rfl, hw⟩
    exact hno_edge hw
  have hstep_R : ∀ t : ℕ, cechReg G (hubState ks t) = hubState ks (t + 1) := by
    intro t
    have hclos_none : none ∈ cechClos G (hubState ks t) := by
      have hk0 : 0 < ks.get hi0 := by have := hki_ge3 hi0; omega
      exact ⟨some ⟨hi0, ⟨t % ks.get hi0, Nat.mod_lt t hk0⟩⟩, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    have hclos_some : ∀ (i : Fin ks.length) (y : Fin (ks.get i)),
        some ⟨i, y⟩ ∈ cechClos G (hubState ks t) ↔
          y.val = t % ks.get i ∨ y.val = (t + 1) % ks.get i := by
      intro i y
      have hki := hki_ge3 i
      constructor
      · rintro ⟨w, hw, hwy⟩
        cases w with
        | none => exact False.elim hw
        | some p =>
          rcases p with ⟨i', x⟩
          have hw' : x.val = t % ks.get i' := hw
          rcases hwy with heq | hwn | hyn | ⟨j, a, b, h1, h2, hmod⟩
          · injection heq with hsig
            have hi_eq : i' = i := congrArg Sigma.fst hsig
            subst hi_eq
            have hyx : y.val = x.val := (congrArg (fun q : Σ i : Fin ks.length, Fin (ks.get i) => q.2.val) hsig).symm
            left; omega
          · cases hwn
          · cases hyn
          · injection h1 with hs1; injection h2 with hs2
            have hi_eq : i' = j := congrArg Sigma.fst hs1
            have hi2_eq : i = j := congrArg Sigma.fst hs2
            subst hi_eq hi2_eq
            have hax : a.val = x.val := (congrArg (fun q : Σ i : Fin ks.length, Fin (ks.get i) => q.2.val) hs1).symm
            have hby : b.val = y.val := (congrArg (fun q : Σ i : Fin ks.length, Fin (ks.get i) => q.2.val) hs2).symm
            right; rw [← hby, hmod, hax, hw', mod_add_left_mod]
      · intro hor
        let x0 : Fin (ks.get i) := ⟨t % ks.get i, Nat.mod_lt t (by omega)⟩
        rcases hor with hy0 | hy1
        · have hyx : y = x0 := Fin.ext hy0
          rw [hyx]; exact ⟨some ⟨i, x0⟩, rfl, Or.inl rfl⟩
        · refine ⟨some ⟨i, x0⟩, rfl, Or.inr (Or.inr (Or.inr ⟨i, x0, y, rfl, rfl, ?_⟩))⟩
          dsimp [x0]; rw [mod_add_left_mod, hy1]; rfl
    ext v
    cases v with
    | none =>
      simp only [hubState, mem_ofPred_eq]
      refine ⟨fun hR => ?_, False.elim⟩
      have hk0 := hki_ge3 hi0
      let z : Fin (ks.get hi0) := ⟨(t + 2) % ks.get hi0, Nat.mod_lt _ (by omega)⟩
      have hz_in : some ⟨hi0, z⟩ ∈ cechClos G (hubState ks t) :=
        hR (some ⟨hi0, z⟩) (Or.inr (Or.inr (Or.inl rfl)))
      have hne2 := mod_add_two_ne t (ks.get hi0) hk0
      rcases (hclos_some hi0 z).mp hz_in with h0 | h1
      · exact hne2.1 h0
      · exact hne2.2 h1
    | some p =>
      rcases p with ⟨i, y⟩
      have hki := hki_ge3 i
      simp only [hubState, mem_ofPred_eq]
      let yPrev : Fin (ks.get i) := ⟨(y.val + ks.get i - 1) % ks.get i, Nat.mod_lt _ (by omega)⟩
      have hpred_edge : G (some ⟨i, yPrev⟩) (some ⟨i, y⟩) := by
        refine Or.inr (Or.inr (Or.inr ⟨i, yPrev, y, rfl, rfl, ?_⟩))
        dsimp [yPrev]; exact (mod_pred_succ y.val (ks.get i) y.isLt (by omega)).symm
      constructor
      · intro hR
        have hy_c := (hclos_some i y).mp (hR (some ⟨i, y⟩) (Or.inl rfl))
        have hp_c := (hclos_some i yPrev).mp (hR (some ⟨i, yPrev⟩) hpred_edge)
        rcases hy_c with hy0 | hy1
        · exfalso
          dsimp [yPrev] at hp_c
          rw [hy0] at hp_c
          have hneP := mod_pred_ne_curr_next t (ks.get i) hki
          rcases hp_c with h0 | h1
          · exact hneP.1 h0
          · exact hneP.2 h1
        · exact hy1
      · intro hy1 u huy
        rcases huy with heq | hne_u | hne_y | ⟨j, a, b, h1, h2, hmod⟩
        · subst heq; exact (hclos_some i y).mpr (Or.inr hy1)
        · subst hne_u; exact hclos_none
        · cases hne_y
        · injection h2 with hs2
          have hj_eq : i = j := congrArg Sigma.fst hs2
          subst hj_eq
          have hby : b.val = y.val := (congrArg (fun q : Σ i : Fin ks.length, Fin (ks.get i) => q.2.val) hs2).symm
          rw [h1]; apply (hclos_some i a).mpr; left
          rw [hby, hy1] at hmod
          exact mod_succ_inj a.val t (ks.get i) a.isLt (by omega) hmod.symm
  have horbit : ∀ t : ℕ, (cechReg G)^[t] A0 = hubState ks t := by
    intro t
    induction t with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hstep_R]
  have hper_iff : ∀ t : ℕ, (cechReg G)^[t] A0 = A0 ↔ listLcm ks ∣ t := by
    intro t
    rw [horbit t, listLcm_dvd_iff]
    constructor
    · intro heq k hk
      rcases List.mem_iff_get.mp hk with ⟨i, rfl⟩
      have hki := hki_ge3 i
      have hpt : (some ⟨i, ⟨0, by omega⟩⟩ : HubVert ks) ∈ hubState ks t ↔
          (some ⟨i, ⟨0, by omega⟩⟩ : HubVert ks) ∈ A0 := by rw [heq]
      dsimp [hubState, A0] at hpt
      have h0 : 0 = t % ks.get i := hpt.mpr rfl
      exact Nat.dvd_of_mod_eq_zero h0.symm
    · intro hdvd
      ext v
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨i, x⟩
        dsimp [hubState, A0]
        have hmod0 : t % ks.get i = 0 := Nat.mod_eq_zero_of_dvd (hdvd _ (List.get_mem ks i))
        change (x.val = t % ks.get i) ↔ (x.val = 0 % ks.get i)
        rw [hmod0, Nat.zero_mod]
  refine ⟨hrefl, hdiam_le2, ⟨u0, u2, hno_edge⟩, hc3_eq_c2, hc2_ne_c1, horbit, hper_iff,
          (hper_iff (listLcm ks)).mpr (dvd_refl _), ?_⟩
  intro t ht0 htlt heq
  have hdvd := (hper_iff t).mp heq
  have hle := Nat.le_of_dvd ht0 hdvd
  omega

/-! ## Section 6 (M6): Exact `n = 3` Full Census & Conceptual `n ≤ 3` Period-2 Impossibility -/

/-- Bitmask representation of a reflexive digraph on `Fin 3` (`mask : Fin 64`, 6 off-diagonal bits). -/
def maskGraph3 (mask : Fin 64) (u v : Fin 3) : Bool :=
  if u = v then true
  else
    let bit :=
      match u, v with
      | ⟨0,_⟩, ⟨1,_⟩ => 0 | ⟨0,_⟩, ⟨2,_⟩ => 1 | ⟨1,_⟩, ⟨0,_⟩ => 2
      | ⟨1,_⟩, ⟨2,_⟩ => 3 | ⟨2,_⟩, ⟨0,_⟩ => 4 | ⟨2,_⟩, ⟨1,_⟩ => 5
      | _, _ => 0
    ((mask.val >>> bit) &&& 1) == 1

def cechClos3 (mask : Fin 64) (A : ℕ) : ℕ :=
  let has (x : Fin 3) : Bool := ((A >>> x.val) &&& 1) == 1
  let inC (y : Fin 3) : Bool :=
    (has 0 && maskGraph3 mask 0 y) || (has 1 && maskGraph3 mask 1 y) || (has 2 && maskGraph3 mask 2 y)
  (if inC 0 then 1 else 0) + (if inC 1 then 2 else 0) + (if inC 2 then 4 else 0)

def cechReg3 (mask : Fin 64) (A : ℕ) : ℕ :=
  let cA := cechClos3 mask A
  let inC (x : Fin 3) : Bool := ((cA >>> x.val) &&& 1) == 1
  let inR (v : Fin 3) : Bool :=
    (!maskGraph3 mask 0 v || inC 0) && (!maskGraph3 mask 1 v || inC 1) && (!maskGraph3 mask 2 v || inC 2)
  (if inR 0 then 1 else 0) + (if inR 1 then 2 else 0) + (if inR 2 then 4 else 0)

def isSym3 (mask : Fin 64) : Bool :=
  let e := maskGraph3 mask
  (e 0 1 == e 1 0) && (e 0 2 == e 2 0) && (e 1 2 == e 2 1)

def isTrans3 (mask : Fin 64) : Bool :=
  let e := maskGraph3 mask
  ([0, 1, 2] : List (Fin 3)).all fun u =>
    ([0, 1, 2] : List (Fin 3)).all fun v =>
      ([0, 1, 2] : List (Fin 3)).all fun w =>
        !(e u v && e v w) || e u w

def isIdem3 (mask : Fin 64) : Bool :=
  (List.range 8).all fun A => cechReg3 mask (cechReg3 mask A) == cechReg3 mask A

def isSubIdem3 (mask : Fin 64) : Bool :=
  (List.range 8).all fun A =>
    let r1 := cechReg3 mask A
    let r2 := cechReg3 mask r1
    (r2 &&& r1) == r2

def hasPeriod2On3 (mask : Fin 64) : Bool :=
  (List.range 8).any fun A =>
    let r1 := cechReg3 mask A
    let r2 := cechReg3 mask r1
    (r2 == A) && (r1 != A)

def findRepeat3 (seq : List ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, j =>
    let x := seq.getD j 0
    match (List.range j).find? (fun i => seq.getD i 0 == x) with
    | some i => (j - i, i)
    | none => findRepeat3 seq fuel (j + 1)

def orbitStats3 (mask : Fin 64) (A : ℕ) : ℕ × ℕ :=
  let r0 := A
  let r1 := cechReg3 mask r0
  let r2 := cechReg3 mask r1
  let r3 := cechReg3 mask r2
  let r4 := cechReg3 mask r3
  let r5 := cechReg3 mask r4
  let r6 := cechReg3 mask r5
  let r7 := cechReg3 mask r6
  let r8 := cechReg3 mask r7
  findRepeat3 [r0, r1, r2, r3, r4, r5, r6, r7, r8] 8 1

def maxStats3 (mask : Fin 64) : ℕ × ℕ :=
  (List.range 8).foldl (fun (mp, mt) A =>
    let (p, t) := orbitStats3 mask A
    (max mp p, max mt t)) (1, 0)

def allMasks64 : List (Fin 64) :=
  (List.range 64).attach.map (fun ⟨k, hk⟩ => ⟨k, List.mem_range.mp hk⟩)

/-- **Main Theorem M6 (`n3_full_census_and_period2_impossibility`)**:
1. **Conceptual Theorem (no brute force)**: For ANY `n ≤ 3` and ANY reflexive relation `G` on `Fin n`,
   no period-2 orbit exists (`¬ ∃ A B : Set (Fin n), R A = B ∧ R B = A ∧ A ≠ B`);
2. **Complete kernel-verified 64-graph census on `Fin 3`** (kernel-checked via `decide`):
   `8` symmetric, `29` transitive, `44` idempotent (`12` asymmetric non-transitive),
   `(max_per, max_trans)` counts `(1,0): 1`, `(1,1): 43`, `(1,2): 18`, `(3,1): 2`,
   `0` period-2 graphs, and `sub-idempotent ↔ idempotent` across all 64 graphs;
3. **Explicit minimal witness (`mask = 21`)**: neither symmetric nor transitive, yet `R² = R`. -/
theorem n3_full_census_and_period2_impossibility :
    (∀ (n : ℕ), n ≤ 3 → ∀ (G : Fin n → Fin n → Prop), IsRefl G →
      ¬ ∃ A B : Set (Fin n), cechReg G A = B ∧ cechReg G B = A ∧ A ≠ B) ∧
    ((allMasks64.filter isSym3).length = 8 ∧
      (allMasks64.filter isTrans3).length = 29 ∧
      (allMasks64.filter isIdem3).length = 44 ∧
      (allMasks64.filter (fun m => isIdem3 m && !isSym3 m && !isTrans3 m)).length = 12 ∧
      (allMasks64.filter (fun m => maxStats3 m == (1, 0))).length = 1 ∧
      (allMasks64.filter (fun m => maxStats3 m == (1, 1))).length = 43 ∧
      (allMasks64.filter (fun m => maxStats3 m == (1, 2))).length = 18 ∧
      (allMasks64.filter (fun m => maxStats3 m == (3, 1))).length = 2 ∧
      (allMasks64.filter hasPeriod2On3).length = 0 ∧
      allMasks64.all (fun m => isSubIdem3 m == isIdem3 m) = true) ∧
    (let G21 : Fin 3 → Fin 3 → Prop := fun u v => maskGraph3 ⟨21, by decide⟩ u v = true;
      IsRefl G21 ∧ ¬ IsSym G21 ∧ ¬ IsTrans G21 ∧ ∀ A : Set (Fin 3), cechReg G21 (cechReg G21 A) = cechReg G21 A) := by
  have himp : ∀ (n : ℕ), n ≤ 3 → ∀ (G : Fin n → Fin n → Prop), IsRefl G →
      ¬ ∃ A B : Set (Fin n), cechReg G A = B ∧ cechReg G B = A ∧ A ≠ B := by
    intro n hn G hrefl ⟨A, B, hRA, hRB, hne⟩
    have hobs := monotone_periodic_orbit_antichain.2 G hrefl A B hRA hRB hne
    have hper2 : (cechReg G)^[2] A = A := by simp [hRA, hRB]
    have hnotAB : ¬ (A ⊆ B) := fun h => by
      have h01 := monotone_periodic_orbit_antichain.1 (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 0 1
        (by simpa [hRA] using h)
      simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h01; exact hne h01
    have hnotBA : ¬ (B ⊆ A) := fun h => by
      have h10 := monotone_periodic_orbit_antichain.1 (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 1 0
        (by simpa [hRA] using h)
      simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h10; exact hne h10.symm
    have ha_ex : ∃ a : Fin n, a ∈ A ∧ a ∉ B :=
      Classical.byContradiction fun hno => hnotAB (fun u hu => Classical.byContradiction fun hnb => hno ⟨u, hu, hnb⟩)
    have hb_ex : ∃ b : Fin n, b ∈ B ∧ b ∉ A :=
      Classical.byContradiction fun hno => hnotBA (fun u hu => Classical.byContradiction fun hna => hno ⟨u, hu, hna⟩)
    rcases ha_ex with ⟨a, haA, haB⟩
    rcases hb_ex with ⟨b, hbB, hbA⟩
    rcases hobs.2.2.2.2 with ⟨x, y, hxy, hxA, hxB, hyA, hyB⟩
    have hab : a ≠ b := fun h => by subst h; exact hbA haA
    have hax : a ≠ x := fun h => by subst h; exact hxA haA
    have hay : a ≠ y := fun h => by subst h; exact hyA haA
    have hbx : b ≠ x := fun h => by subst h; exact hxB hbB
    have hby : b ≠ y := fun h => by subst h; exact hyB hbB
    have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have h2 : a.val ≠ x.val := fun h => hax (Fin.ext h)
    have h3 : a.val ≠ y.val := fun h => hay (Fin.ext h)
    have h4 : b.val ≠ x.val := fun h => hbx (Fin.ext h)
    have h5 : b.val ≠ y.val := fun h => hby (Fin.ext h)
    have h6 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have ha_lt := a.isLt; have hb_lt := b.isLt; have hx_lt := x.isLt; have hy_lt := y.isLt
    omega
  refine ⟨himp, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
                by decide, by decide, by decide⟩, ?_⟩
  let G21 : Fin 3 → Fin 3 → Prop := fun u v => maskGraph3 ⟨21, by decide⟩ u v = true
  refine ⟨by intro x; revert x; decide, ?_, ?_, ?_⟩
  · intro hsym; have h := hsym 2 0 (by decide); revert h; decide
  · intro htrans; have h := htrans 2 0 1 (by decide) (by decide); revert h; decide
  · intro A
    have hchar : ∀ (B : Set (Fin 3)),
        ((0 : Fin 3) ∈ cechReg G21 B ↔ ((0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B) ∧ (2 : Fin 3) ∈ B) ∧
        ((1 : Fin 3) ∈ cechReg G21 B ↔ (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B) ∧
        ((2 : Fin 3) ∈ cechReg G21 B ↔ (2 : Fin 3) ∈ B) := by
      intro B
      have hc0 : (0 : Fin 3) ∈ cechClos G21 B ↔ (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B ∨ (2 : Fin 3) ∈ B := by
        constructor
        · rintro ⟨x, hx, _⟩
          fin_cases x; left; exact hx; right; left; exact hx; right; right; exact hx
        · rintro (h | h | h)
          · exact ⟨0, h, by decide⟩
          · exact ⟨1, h, by decide⟩
          · exact ⟨2, h, by decide⟩
      have hc1 : (1 : Fin 3) ∈ cechClos G21 B ↔ (0 : Fin 3) ∈ B ∨ (1 : Fin 3) ∈ B := by
        constructor
        · rintro ⟨x, hx, h1⟩
          fin_cases x; left; exact hx; right; exact hx; simp [G21, maskGraph3] at h1
        · rintro (h | h)
          · exact ⟨0, h, by decide⟩
          · exact ⟨1, h, by decide⟩
      have hc2 : (2 : Fin 3) ∈ cechClos G21 B ↔ (2 : Fin 3) ∈ B := by
        constructor
        · rintro ⟨x, hx, h2⟩
          fin_cases x; simp [G21, maskGraph3] at h2; simp [G21, maskGraph3] at h2; exact hx
        · intro h; exact ⟨2, h, by decide⟩
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hR; exact ⟨hc1.mp (hR 1 (by decide)), hc2.mp (hR 2 (by decide))⟩
        · rintro ⟨h01, h2⟩ x hx
          fin_cases x
          · exact hc0.mpr (Or.inr (Or.inr h2))
          · exact hc1.mpr h01
          · exact hc2.mpr h2
      · constructor
        · intro hR; exact hc1.mp (hR 1 (by decide))
        · intro h01 x hx
          fin_cases x
          · exact hc0.mpr (h01.elim Or.inl (Or.inr ∘ Or.inl))
          · exact hc1.mpr h01
          · simp [G21, maskGraph3] at hx
      · constructor
        · intro hR; exact hc2.mp (hR 2 (by decide))
        · intro h2 x hx
          fin_cases x
          · simp [G21, maskGraph3] at hx
          · simp [G21, maskGraph3] at hx
          · exact hc2.mpr h2
    ext v
    have h1 := hchar A
    have h2 := hchar (cechReg G21 A)
    fin_cases v
    · change (0 : Fin 3) ∈ cechReg G21 (cechReg G21 A) ↔ (0 : Fin 3) ∈ cechReg G21 A
      rw [h2.1, h1.1, h1.2.1, h1.2.2]
      exact ⟨fun ⟨h, h2'⟩ => ⟨h.elim And.left id, h2'⟩, fun ⟨h01, h2'⟩ => ⟨Or.inr h01, h2'⟩⟩
    · change (1 : Fin 3) ∈ cechReg G21 (cechReg G21 A) ↔ (1 : Fin 3) ∈ cechReg G21 A
      rw [h2.2.1, h1.1, h1.2.1]
      exact ⟨fun h => h.elim And.left id, Or.inr⟩
    · change (2 : Fin 3) ∈ cechReg G21 (cechReg G21 A) ↔ (2 : Fin 3) ∈ cechReg G21 A
      rw [h2.2.2, h1.2.2]

/-! ## Section 7 (M7): `n = 4` Period-2 Threshold, Conceptual `Equiv` Uniqueness & `|Aut| = 4` -/

/-- Canonical 2-step circulant digraph on `Fin 4`: `u → u, u + 1, u + 2 (mod 4)`. -/
def circulant4 (u v : Fin 4) : Prop :=
  v.val = u.val ∨ v.val = (u.val + 1) % 4 ∨ v.val = (u.val + 2) % 4

/-- Cyclic shift permutation `x ↦ x + k (mod 4)` on `Fin 4` as a Mathlib `Equiv.Perm (Fin 4)`. -/
def shift4 (k : Fin 4) : Equiv.Perm (Fin 4) where
  toFun x := ⟨(x.val + k.val) % 4, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + (4 - k.val)) % 4, Nat.mod_lt _ (by omega)⟩
  left_inv x := by ext; dsimp; omega
  right_inv x := by ext; dsimp; omega

open Classical in
/-- **Main Theorem M7 (`n4_period2_exact_threshold_and_uniqueness`)**:
1. **Existence at `n = 4`**: `circulant4` is reflexive, has exact closure index `2` (`c³ = c² ≠ c`),
   and `{0}` has exact period-2 orbit `R {0} = {2}` and `R {2} = {0}`;
2. **Conceptual Algebraic Uniqueness (via Mathlib `Equiv`)**: For EVERY reflexive relation `G` on
   `Fin 4`, if `G` admits ANY period-2 orbit (`∃ A B, R A = B ∧ R B = A ∧ A ≠ B`), then there exists
   an EXPLICIT graph isomorphism `φ : Fin 4 ≃ Fin 4` with `∀ u v, G (φ u) (φ v) ↔ circulant4 u v`;
3. **Exact Automorphism Count (via Mathlib `Equiv.Perm` & `Fintype.card`)**:
   `Fintype.card (Equiv.Perm (Fin 4)) = 24` and
   `Fintype.card { φ : Equiv.Perm (Fin 4) // ∀ u v, circulant4 (φ u) (φ v) ↔ circulant4 u v } = 4`
   (yielding `24 / 4 = 6` labeled isomorphic copies on `Fin 4`). -/
theorem n4_period2_exact_threshold_and_uniqueness :
    (IsRefl circulant4 ∧
      (∀ A, cechClos circulant4 (cechClos circulant4 (cechClos circulant4 A)) =
            cechClos circulant4 (cechClos circulant4 A)) ∧
      (∃ A, cechClos circulant4 (cechClos circulant4 A) ≠ cechClos circulant4 A) ∧
      cechReg circulant4 {(0 : Fin 4)} = {(2 : Fin 4)} ∧
      cechReg circulant4 {(2 : Fin 4)} = {(0 : Fin 4)}) ∧
    (∀ (G : Fin 4 → Fin 4 → Prop), IsRefl G →
      (∃ A B : Set (Fin 4), cechReg G A = B ∧ cechReg G B = A ∧ A ≠ B) →
      ∃ φ : Fin 4 ≃ Fin 4, ∀ u v : Fin 4, G (φ u) (φ v) ↔ circulant4 u v) ∧
    (Fintype.card (Equiv.Perm (Fin 4)) = 24 ∧
     Fintype.card { φ : Equiv.Perm (Fin 4) //
       ∀ u v : Fin 4, circulant4 (φ u) (φ v) ↔ circulant4 u v } = 4) := by
  classical
  have hcirc_refl : IsRefl circulant4 := fun _ => Or.inl rfl
  have hcirc_diam2 : ∀ u v : Fin 4, ∃ w : Fin 4, circulant4 u w ∧ circulant4 w v := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact ⟨0, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨1, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨2, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨1, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨2, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨1, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨2, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨3, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨0, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨3, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨2, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨3, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨0, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨1, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨0, by simp [circulant4], by simp [circulant4]⟩
    · exact ⟨3, by simp [circulant4], by simp [circulant4]⟩
  have hcirc_c3 : ∀ A, cechClos circulant4 (cechClos circulant4 (cechClos circulant4 A)) =
      cechClos circulant4 (cechClos circulant4 A) := by
    intro A
    by_cases hex : ∃ a, a ∈ A
    · rcases hex with ⟨a, ha⟩
      have htop : ∀ v, v ∈ cechClos circulant4 (cechClos circulant4 A) := fun v => by
        rcases hcirc_diam2 a v with ⟨w, haw, hwv⟩
        exact ⟨w, ⟨a, ha, haw⟩, hwv⟩
      ext v; exact ⟨fun _ => htop v, fun _ => ⟨v, htop v, hcirc_refl v⟩⟩
    · have h0 : ∀ v, v ∉ cechClos circulant4 A := fun _ ⟨a, ha, _⟩ => hex ⟨a, ha⟩
      have h1 : ∀ v, v ∉ cechClos circulant4 (cechClos circulant4 A) := fun _ ⟨b, hb, _⟩ => h0 b hb
      ext v; exact ⟨fun ⟨c, hc, _⟩ => False.elim (h1 c hc), fun h => False.elim (h1 v h)⟩
  have hcirc_c2ne : ∃ A, cechClos circulant4 (cechClos circulant4 A) ≠ cechClos circulant4 A := by
    refine ⟨{(0 : Fin 4)}, fun heq => ?_⟩
    have h3 : (3 : Fin 4) ∈ cechClos circulant4 (cechClos circulant4 {(0 : Fin 4)}) :=
      ⟨1, ⟨0, rfl, by simp [circulant4]⟩, by simp [circulant4]⟩
    rw [heq] at h3
    rcases h3 with ⟨w, rfl, hw⟩
    simp [circulant4] at hw
  have hcirc_r0 : cechReg circulant4 {(0 : Fin 4)} = {(2 : Fin 4)} := by
    ext v
    have hc0 : ∀ x : Fin 4, x ∈ cechClos circulant4 {(0 : Fin 4)} ↔ x ≠ 3 := by
      intro x; constructor
      · rintro ⟨w, rfl, hwx⟩ h3; subst h3; simp [circulant4] at hwx
      · intro hne
        fin_cases x
        · exact ⟨0, rfl, by simp [circulant4]⟩
        · exact ⟨0, rfl, by simp [circulant4]⟩
        · exact ⟨0, rfl, by simp [circulant4]⟩
        · exact False.elim (hne rfl)
    constructor
    · intro hR
      fin_cases v
      · exfalso; exact (hc0 3).mp (hR 3 (by simp [circulant4])) rfl
      · exfalso; exact (hc0 3).mp (hR 3 (by simp [circulant4])) rfl
      · rfl
      · exfalso; exact (hc0 3).mp (hR 3 (by simp [circulant4])) rfl
    · intro hv; rw [mem_singleton_iff] at hv; subst hv
      intro x hx
      apply (hc0 x).mpr
      intro h3; subst h3; simp [circulant4] at hx
  have hcirc_r2 : cechReg circulant4 {(2 : Fin 4)} = {(0 : Fin 4)} := by
    ext v
    have hc2 : ∀ x : Fin 4, x ∈ cechClos circulant4 {(2 : Fin 4)} ↔ x ≠ 1 := by
      intro x; constructor
      · rintro ⟨w, rfl, hwx⟩ h1; subst h1; simp [circulant4] at hwx
      · intro hne
        fin_cases x
        · exact ⟨2, rfl, by simp [circulant4]⟩
        · exact False.elim (hne rfl)
        · exact ⟨2, rfl, by simp [circulant4]⟩
        · exact ⟨2, rfl, by simp [circulant4]⟩
    constructor
    · intro hR
      fin_cases v
      · rfl
      · exfalso; exact (hc2 1).mp (hR 1 (by simp [circulant4])) rfl
      · exfalso; exact (hc2 1).mp (hR 1 (by simp [circulant4])) rfl
      · exfalso; exact (hc2 1).mp (hR 1 (by simp [circulant4])) rfl
    · intro hv; rw [mem_singleton_iff] at hv; subst hv
      intro x hx
      apply (hc2 x).mpr
      intro h1; subst h1; simp [circulant4] at hx
  have huniq : ∀ (G : Fin 4 → Fin 4 → Prop), IsRefl G →
      (∃ A B : Set (Fin 4), cechReg G A = B ∧ cechReg G B = A ∧ A ≠ B) →
      ∃ φ : Fin 4 ≃ Fin 4, ∀ u v : Fin 4, G (φ u) (φ v) ↔ circulant4 u v := by
    intro G hrefl ⟨A, B, hRA, hRB, hne⟩
    have hobs := monotone_periodic_orbit_antichain.2 G hrefl A B hRA hRB hne
    have hper2 : (cechReg G)^[2] A = A := by simp [hRA, hRB]
    have hnotAB : ¬ (A ⊆ B) := fun h => by
      have h01 := monotone_periodic_orbit_antichain.1 (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 0 1
        (by simpa [hRA] using h)
      simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h01; exact hne h01
    have hnotBA : ¬ (B ⊆ A) := fun h => by
      have h10 := monotone_periodic_orbit_antichain.1 (cechReg G) (cechReg_mono G) A 2 (by omega) hper2 1 0
        (by simpa [hRA] using h)
      simp only [Function.iterate_zero, id_eq, Function.iterate_one, hRA] at h10; exact hne h10.symm
    have ha_ex : ∃ a : Fin 4, a ∈ A ∧ a ∉ B :=
      Classical.byContradiction fun hno => hnotAB (fun u hu => Classical.byContradiction fun hnb => hno ⟨u, hu, hnb⟩)
    have hb_ex : ∃ b : Fin 4, b ∈ B ∧ b ∉ A :=
      Classical.byContradiction fun hno => hnotBA (fun u hu => Classical.byContradiction fun hna => hno ⟨u, hu, hna⟩)
    rcases ha_ex with ⟨a, haA, haB⟩
    rcases hb_ex with ⟨b, hbB, hbA⟩
    rcases hobs.2.2.2.2 with ⟨x, y, hxy, hxA, hxB, hyA, hyB⟩
    have hab : a ≠ b := fun h => by subst h; exact hbA haA
    have hax : a ≠ x := fun h => by subst h; exact hxA haA
    have hay : a ≠ y := fun h => by subst h; exact hyA haA
    have hbx : b ≠ x := fun h => by subst h; exact hxB hbB
    have hby : b ≠ y := fun h => by subst h; exact hyB hbB
    have hexh : ∀ v : Fin 4, v = a ∨ v = b ∨ v = x ∨ v = y := by
      intro v
      have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have h2 : a.val ≠ x.val := fun h => hax (Fin.ext h)
      have h3 : a.val ≠ y.val := fun h => hay (Fin.ext h)
      have h4 : b.val ≠ x.val := fun h => hbx (Fin.ext h)
      have h5 : b.val ≠ y.val := fun h => hby (Fin.ext h)
      have h6 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hx_lt := x.isLt; have hy_lt := y.isLt; have hv_lt := v.isLt
      by_cases hva : v.val = a.val
      · left; exact Fin.ext hva
      · by_cases hvb : v.val = b.val
        · right; left; exact Fin.ext hvb
        · by_cases hvx : v.val = x.val
          · right; right; left; exact Fin.ext hvx
          · right; right; right; apply Fin.ext; omega
    have hA_eq : ∀ v, v ∈ A ↔ v = a := fun v =>
      ⟨fun hv => by rcases hexh v with rfl | rfl | rfl | rfl; rfl; exact False.elim (hbA hv); exact False.elim (hxA hv); exact False.elim (hyA hv),
       fun h => by subst h; exact haA⟩
    have hB_eq : ∀ v, v ∈ B ↔ v = b := fun v =>
      ⟨fun hv => by rcases hexh v with rfl | rfl | rfl | rfl; exact False.elim (haB hv); rfl; exact False.elim (hxB hv); exact False.elim (hyB hv),
       fun h => by subst h; exact hbB⟩
    have hcA_iff : ∀ v, v ∈ cechClos G A ↔ G a v := fun v =>
      ⟨fun ⟨w, hw, hwv⟩ => by rw [(hA_eq w).mp hw] at hwv; exact hwv, fun h => ⟨a, haA, h⟩⟩
    have hcB_iff : ∀ v, v ∈ cechClos G B ↔ G b v := fun v =>
      ⟨fun ⟨w, hw, hwv⟩ => by rw [(hB_eq w).mp hw] at hwv; exact hwv, fun h => ⟨b, hbB, h⟩⟩
    have hGa_a : G a a := hrefl a
    have hGa_b : G a b := (hcA_iff b).mp (hobs.1 (Or.inr hbB)).1
    have hGb_a : G b a := (hcB_iff a).mp (hobs.1 (Or.inl haA)).2
    have hGb_b : G b b := hrefl b
    have hbuild : ∀ (c d : Fin 4), c ≠ d →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        (∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d) →
        G a c → ¬ G a d → ¬ G b c → G b d →
        ∃ φ : Fin 4 ≃ Fin 4, ∀ u v : Fin 4, G (φ u) (φ v) ↔ circulant4 u v := by
      intro c d hcd hac had hbc hbd hexh' hGac hGad hGbc hGbd
      have hGd_iff : ∀ v : Fin 4, G d v ↔ v ≠ b := by
        intro v
        have hRv : v ∈ cechReg G A ↔ v = b := by rw [hRA]; exact hB_eq v
        constructor
        · intro hGdv hvb; subst hvb; exact hGad ((hcA_iff d).mp (hRv.mpr rfl d hGdv))
        · intro hne_b
          exact Classical.byContradiction fun hndv => hne_b (hRv.mp fun w hwv => by
            apply (hcA_iff w).mpr
            rcases hexh' w with rfl | rfl | rfl | rfl
            · exact hGa_a
            · exact hGa_b
            · exact hGac
            · exact False.elim (hndv hwv))
      have hGc_iff : ∀ v : Fin 4, G c v ↔ v ≠ a := by
        intro v
        have hRv : v ∈ cechReg G B ↔ v = a := by rw [hRB]; exact hA_eq v
        constructor
        · intro hGcv hva; subst hva; exact hGbc ((hcB_iff c).mp (hRv.mpr rfl c hGcv))
        · intro hne_a
          exact Classical.byContradiction fun hncv => hne_a (hRv.mp fun w hwv => by
            apply (hcB_iff w).mpr
            rcases hexh' w with rfl | rfl | rfl | rfl
            · exact hGb_a
            · exact hGb_b
            · exact False.elim (hncv hwv)
            · exact hGbd)
      let f : Fin 4 → Fin 4
        | ⟨0,_⟩ => a | ⟨1,_⟩ => c | ⟨2,_⟩ => b | ⟨3,_⟩ => d
      have hf_inj : Function.Injective f := by
        intro u v h
        fin_cases u <;> fin_cases v <;> simp [f] at h ⊢
        · exact absurd h hac
        · exact absurd h hab
        · exact absurd h had
        · exact absurd h.symm hac
        · exact absurd h.symm hbc
        · exact absurd h hcd
        · exact absurd h.symm hab
        · exact absurd h hbc
        · exact absurd h hbd
        · exact absurd h.symm had
        · exact absurd h.symm hcd
        · exact absurd h.symm hbd
      have hf_surj : Function.Surjective f := fun v => by
        rcases hexh' v with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
      refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun u v => ?_⟩
      change G (f u) (f v) ↔ circulant4 u v
      fin_cases u <;> fin_cases v
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGa_a⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGac⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGa_b⟩
      · exact ⟨fun h => False.elim (hGad h), fun h => by simp [circulant4] at h⟩
      · exact ⟨fun h => False.elim (((hGc_iff a).mp h) rfl), fun h => by simp [circulant4] at h⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGc_iff c).mpr hac.symm⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGc_iff b).mpr hab.symm⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGc_iff d).mpr had.symm⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGb_a⟩
      · exact ⟨fun h => False.elim (hGbc h), fun h => by simp [circulant4] at h⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGb_b⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => hGbd⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGd_iff a).mpr hab⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGd_iff c).mpr hbc.symm⟩
      · exact ⟨fun h => False.elim (((hGd_iff b).mp h) rfl), fun h => by simp [circulant4] at h⟩
      · exact ⟨fun _ => by simp [circulant4], fun _ => (hGd_iff d).mpr hbd.symm⟩
    have hnot_sub_cAB : ¬ (cechClos G A ⊆ cechClos G B) := fun h => by
      have h1 : cechReg G A ⊆ cechReg G B := cechInt_mono G h
      rw [hRA, hRB] at h1; exact hnotBA h1
    have hnot_sub_cBA : ¬ (cechClos G B ⊆ cechClos G A) := fun h => by
      have h1 : cechReg G B ⊆ cechReg G A := cechInt_mono G h
      rw [hRA, hRB] at h1; exact hnotAB h1
    have hex1 : ∃ w, w ∈ cechClos G A ∧ w ∉ cechClos G B :=
      Classical.byContradiction fun hno => hnot_sub_cAB (fun u hu => Classical.byContradiction fun hnb => hno ⟨u, hu, hnb⟩)
    have hex2 : ∃ w, w ∈ cechClos G B ∧ w ∉ cechClos G A :=
      Classical.byContradiction fun hno => hnot_sub_cBA (fun u hu => Classical.byContradiction fun hna => hno ⟨u, hu, hna⟩)
    rcases hex1 with ⟨w1, hw1A, hw1B⟩
    rcases hex2 with ⟨w2, hw2B, hw2A⟩
    have hw1_xy : w1 = x ∨ w1 = y := by
      rcases hexh w1 with hwa | hwb | hwx | hwy
      · rw [hwa] at hw1B; exact False.elim (hw1B ((hcB_iff a).mpr hGb_a))
      · rw [hwb] at hw1B; exact False.elim (hw1B ((hcB_iff b).mpr hGb_b))
      · exact Or.inl hwx
      · exact Or.inr hwy
    have hw2_xy : w2 = x ∨ w2 = y := by
      rcases hexh w2 with hwa | hwb | hwx | hwy
      · rw [hwa] at hw2A; exact False.elim (hw2A ((hcA_iff a).mpr hGa_a))
      · rw [hwb] at hw2A; exact False.elim (hw2A ((hcA_iff b).mpr hGa_b))
      · exact Or.inl hwx
      · exact Or.inr hwy
    rcases hw1_xy with h1 | h1 <;> rcases hw2_xy with h2 | h2
    · subst h1; subst h2; exact False.elim (hw2A hw1A)
    · subst h1; subst h2
      exact hbuild w1 w2 hxy hax hay hbx hby hexh
        ((hcA_iff w1).mp hw1A) (fun h => hw2A ((hcA_iff w2).mpr h))
        (fun h => hw1B ((hcB_iff w1).mpr h)) ((hcB_iff w2).mp hw2B)
    · subst h1; subst h2
      exact hbuild w1 w2 hxy.symm hay hax hby hbx
        (fun v => by rcases hexh v with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)); exact Or.inr (Or.inr (Or.inl h)))
        ((hcA_iff w1).mp hw1A) (fun h => hw2A ((hcA_iff w2).mpr h))
        (fun h => hw1B ((hcB_iff w1).mpr h)) ((hcB_iff w2).mp hw2B)
    · subst h1; subst h2; exact False.elim (hw2A hw1A)
  -- Conceptual exact automorphism count via `Aut(circulant4) ≃ Fin 4` (`φ ↦ φ 0`)!
  have haut_card : Fintype.card { φ : Equiv.Perm (Fin 4) //
      ∀ u v : Fin 4, circulant4 (φ u) (φ v) ↔ circulant4 u v } = 4 := by
    have hnonedge : ∀ u v : Fin 4, ¬ circulant4 u v ↔ v.val = (u.val + 3) % 4 := by
      intro u v; simp only [circulant4]; omega
    have hshift_aut : ∀ (k u v : Fin 4), circulant4 (shift4 k u) (shift4 k v) ↔ circulant4 u v := by
      intro k u v; simp only [circulant4, shift4, Equiv.coe_fn_mk]; omega
    have haut_eq_shift : ∀ (φ : Equiv.Perm (Fin 4)),
        (∀ u v : Fin 4, circulant4 (φ u) (φ v) ↔ circulant4 u v) → φ = shift4 (φ 0) := by
      intro φ hφ
      have hstep3 : ∀ u : Fin 4, (φ ⟨(u.val + 3) % 4, Nat.mod_lt _ (by omega)⟩).val = ((φ u).val + 3) % 4 := by
        intro u
        have h1 : ¬ circulant4 u ⟨(u.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ :=
          (hnonedge u _).mpr rfl
        have h2 : ¬ circulant4 (φ u) (φ ⟨(u.val + 3) % 4, Nat.mod_lt _ (by omega)⟩) :=
          fun h => h1 ((hφ u _).mp h)
        exact (hnonedge (φ u) _).mp h2
      have h3 : (φ 3).val = ((φ 0).val + 3) % 4 := hstep3 0
      have h2 : (φ 2).val = ((φ 3).val + 3) % 4 := hstep3 3
      have h1 : (φ 1).val = ((φ 2).val + 3) % 4 := hstep3 2
      ext x; fin_cases x <;> (dsimp [shift4]; omega)
    let e : { φ : Equiv.Perm (Fin 4) // ∀ u v : Fin 4, circulant4 (φ u) (φ v) ↔ circulant4 u v } ≃ Fin 4 :=
      { toFun := fun ⟨φ, _⟩ => φ 0
        invFun := fun k => ⟨shift4 k, hshift_aut k⟩
        left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (haut_eq_shift φ hφ).symm
        right_inv := fun k => by ext; dsimp [shift4]; omega }
    rw [Fintype.card_congr e, Fintype.card_fin]
  refine ⟨⟨hcirc_refl, hcirc_c3, hcirc_c2ne, hcirc_r0, hcirc_r2⟩, huniq, ?_, haut_card⟩
  rw [Fintype.card_perm, Fintype.card_fin]; decide

/-! ## Section 8 (M8): `n = 5` DAG `trans(R) > idx(c)` & `n = 4` Sub-Idempotent Separation -/

/-- `n = 5` reflexive DAG with `idx(c) = 2` yet `trans(R) = 3 > 2`. -/
def dag5Graph (u v : Fin 5) : Bool :=
  decide (u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
          (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4))

def dag5Clos (A : Fin 5 → Bool) (y : Fin 5) : Bool :=
  ([0,1,2,3,4] : List (Fin 5)).any fun x => A x && dag5Graph x y

def dag5Reg (A : Fin 5 → Bool) (v : Fin 5) : Bool :=
  let cA := dag5Clos A
  ([0,1,2,3,4] : List (Fin 5)).all fun x => !dag5Graph x v || cA x

/-- `n = 4` reflexive digraph with global `R² ⊆ R` yet `R² ≠ R`. -/
def subIdem4Graph (u v : Fin 4) : Bool :=
  decide (u = v ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0))

def subIdem4Clos (A : Fin 4 → Bool) (y : Fin 4) : Bool :=
  ([0,1,2,3] : List (Fin 4)).any fun x => A x && subIdem4Graph x y

def subIdem4Reg (A : Fin 4 → Bool) (v : Fin 4) : Bool :=
  let cA := subIdem4Clos A
  ([0,1,2,3] : List (Fin 4)).all fun x => !subIdem4Graph x v || cA x

lemma dag5Clos_iff (A : Set (Fin 5)) (f : Fin 5 → Bool) (hf : ∀ x, x ∈ A ↔ f x = true) (y : Fin 5) :
    y ∈ cechClos (fun u v => dag5Graph u v = true) A ↔ dag5Clos f y = true := by
  simp only [cechClos, dag5Clos, mem_ofPred_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, by fin_cases x <;> simp, (hf x).mp hx, hxy⟩
  · rintro ⟨x, _, hfx, hxy⟩
    exact ⟨x, (hf x).mpr hfx, hxy⟩

lemma dag5Reg_iff (A : Set (Fin 5)) (f : Fin 5 → Bool) (hf : ∀ x, x ∈ A ↔ f x = true) (v : Fin 5) :
    v ∈ cechReg (fun u v => dag5Graph u v = true) A ↔ dag5Reg f v = true := by
  simp only [cechReg, cechInt, dag5Reg, mem_ofPred_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hR x _
    by_cases hxv : dag5Graph x v = true
    · right; exact (dag5Clos_iff A f hf x).mp (hR x hxv)
    · left; exact Bool.eq_false_iff.mpr hxv
  · intro hall x hxv
    have hx := hall x (by fin_cases x <;> simp)
    rcases hx with hf' | hc
    · rw [hf'] at hxv; exact Bool.noConfusion hxv
    · exact (dag5Clos_iff A f hf x).mpr hc

lemma subIdem4Clos_iff (A : Set (Fin 4)) (f : Fin 4 → Bool) (hf : ∀ x, x ∈ A ↔ f x = true) (y : Fin 4) :
    y ∈ cechClos (fun u v => subIdem4Graph u v = true) A ↔ subIdem4Clos f y = true := by
  simp only [cechClos, subIdem4Clos, mem_ofPred_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, by fin_cases x <;> simp, (hf x).mp hx, hxy⟩
  · rintro ⟨x, _, hfx, hxy⟩
    exact ⟨x, (hf x).mpr hfx, hxy⟩

lemma subIdem4Reg_iff (A : Set (Fin 4)) (f : Fin 4 → Bool) (hf : ∀ x, x ∈ A ↔ f x = true) (v : Fin 4) :
    v ∈ cechReg (fun u v => subIdem4Graph u v = true) A ↔ subIdem4Reg f v = true := by
  simp only [cechReg, cechInt, subIdem4Reg, mem_ofPred_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hR x _
    by_cases hxv : subIdem4Graph x v = true
    · right; exact (subIdem4Clos_iff A f hf x).mp (hR x hxv)
    · left; exact Bool.eq_false_iff.mpr hxv
  · intro hall x hxv
    have hx := hall x (by fin_cases x <;> simp)
    rcases hx with hf' | hc
    · rw [hf'] at hxv; exact Bool.noConfusion hxv
    · exact (subIdem4Clos_iff A f hf x).mpr hc

/-- **Main Theorem M8 (`n5_dag_transient_exceeds_closure_index_and_n4_subidempotent_separation`)**:
1. **Closure-index upper bound failure (`n = 5` DAG)**: `G5` is a reflexive DAG with `idx(c) = 2`
   (`c³ = c² ≠ c`), yet `(cechReg G5)^[3] {0} ≠ (cechReg G5)^[2] {0}` (`trans(R) = 3 > 2`) and
   `∀ A, (cechReg G5)^[4] A = (cechReg G5)^[3] A`;
2. **Sub-idempotence vs idempotence separation (`n = 4`)**: `Gsub` is reflexive and satisfies
   `∀ A, R (R A) ⊆ R A`, yet `∃ A, R (R A) ≠ R A` (witnessed by `A = {0, 1}`). -/
theorem n5_dag_transient_exceeds_closure_index_and_n4_subidempotent_separation :
    (let G5 : Fin 5 → Fin 5 → Prop := fun u v => dag5Graph u v = true;
      IsRefl G5 ∧
      (∀ u v : Fin 5, G5 u v → u ≠ v → u.val < v.val) ∧
      (∀ A : Set (Fin 5), cechClos G5 (cechClos G5 (cechClos G5 A)) = cechClos G5 (cechClos G5 A)) ∧
      (∃ A : Set (Fin 5), cechClos G5 (cechClos G5 A) ≠ cechClos G5 A) ∧
      ((cechReg G5)^[3] {(0 : Fin 5)} ≠ (cechReg G5)^[2] {(0 : Fin 5)}) ∧
      (∀ A : Set (Fin 5), (cechReg G5)^[4] A = (cechReg G5)^[3] A)) ∧
    (let Gsub : Fin 4 → Fin 4 → Prop := fun u v => subIdem4Graph u v = true;
      IsRefl Gsub ∧
      (∀ A : Set (Fin 4), cechReg Gsub (cechReg Gsub A) ⊆ cechReg Gsub A) ∧
      (∃ A : Set (Fin 4), cechReg Gsub (cechReg Gsub A) ≠ cechReg Gsub A)) := by
  let G5 : Fin 5 → Fin 5 → Prop := fun u v => dag5Graph u v = true
  let Gsub : Fin 4 → Fin 4 → Prop := fun u v => subIdem4Graph u v = true
  have hbool5 : ∀ (A : Set (Fin 5)), ∃ f : Fin 5 → Bool, ∀ x, x ∈ A ↔ f x = true := fun A =>
    ⟨fun x => (Classical.propDecidable (x ∈ A)).decide,
     fun x => ⟨fun h => decide_eq_true (inst := Classical.propDecidable _) h,
               fun h => of_decide_eq_true (inst := Classical.propDecidable _) h⟩⟩
  have hbool4 : ∀ (A : Set (Fin 4)), ∃ f : Fin 4 → Bool, ∀ x, x ∈ A ↔ f x = true := fun A =>
    ⟨fun x => (Classical.propDecidable (x ∈ A)).decide,
     fun x => ⟨fun h => decide_eq_true (inst := Classical.propDecidable _) h,
               fun h => of_decide_eq_true (inst := Classical.propDecidable _) h⟩⟩
  let mask5 (m : Fin 32) : Fin 5 → Bool := fun x => ((m.val >>> x.val) &&& 1) == 1
  have hmask5_repr : ∀ f : Fin 5 → Bool, ∃ m : Fin 32, ∀ x : Fin 5, mask5 m x = f x := by
    intro f
    let v := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
             (if f 3 then 8 else 0) + (if f 4 then 16 else 0)
    have hv : v < 32 := by
      dsimp [v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> decide
    refine ⟨⟨v, hv⟩, fun x => ?_⟩
    fin_cases x <;> (dsimp [mask5, v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> rfl)
  have hc3_all : ∀ m : Fin 32, ∀ x : Fin 5,
      dag5Clos (dag5Clos (dag5Clos (mask5 m))) x = dag5Clos (dag5Clos (mask5 m)) x := by decide
  have hr4_all : ∀ m : Fin 32, ∀ x : Fin 5,
      dag5Reg (dag5Reg (dag5Reg (dag5Reg (mask5 m)))) x = dag5Reg (dag5Reg (dag5Reg (mask5 m))) x := by decide
  let mask4 (m : Fin 16) : Fin 4 → Bool := fun x => ((m.val >>> x.val) &&& 1) == 1
  have hmask4_repr : ∀ f : Fin 4 → Bool, ∃ m : Fin 16, ∀ x : Fin 4, mask4 m x = f x := by
    intro f
    let v := (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) + (if f 3 then 8 else 0)
    have hv : v < 16 := by dsimp [v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide
    refine ⟨⟨v, hv⟩, fun x => ?_⟩
    fin_cases x <;> (dsimp [mask4, v]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> rfl)
  have hsub4_all : ∀ m : Fin 16, ∀ x : Fin 4,
      subIdem4Reg (subIdem4Reg (mask4 m)) x = true → subIdem4Reg (mask4 m) x = true := by decide
  refine ⟨⟨by intro x; revert x; decide, by decide, ?_, ?_, ?_, ?_⟩, ⟨by intro x; revert x; decide, ?_, ?_⟩⟩
  · intro A
    rcases hbool5 A with ⟨f, hf⟩
    rcases hmask5_repr f with ⟨m, hm⟩
    have hf' : ∀ x, x ∈ A ↔ mask5 m x = true := fun x => (hf x).trans (by rw [hm x])
    ext x
    rw [dag5Clos_iff _ _ (dag5Clos_iff _ _ (dag5Clos_iff A _ hf')),
        dag5Clos_iff _ _ (dag5Clos_iff A _ hf'), hc3_all m x]
  · refine ⟨{(0 : Fin 5)}, fun heq => ?_⟩
    have h4 : (4 : Fin 5) ∈ cechClos G5 (cechClos G5 {(0 : Fin 5)}) :=
      ⟨3, ⟨0, rfl, by decide⟩, by decide⟩
    rw [heq] at h4
    rcases h4 with ⟨w, rfl, hw⟩
    revert hw; decide
  · intro heq
    have hf0 : ∀ x : Fin 5, x ∈ ({(0 : Fin 5)} : Set (Fin 5)) ↔ decide (x = 0) = true :=
      fun x => ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
    have h4_3 : (4 : Fin 5) ∈ (cechReg G5)^[3] {(0 : Fin 5)} := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [dag5Reg_iff _ _ (dag5Reg_iff _ _ (dag5Reg_iff _ _ hf0))]
      decide
    rw [heq] at h4_3
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h4_3
    rw [dag5Reg_iff _ _ (dag5Reg_iff _ _ hf0)] at h4_3
    revert h4_3; decide
  · intro A
    rcases hbool5 A with ⟨f, hf⟩
    rcases hmask5_repr f with ⟨m, hm⟩
    have hf' : ∀ x, x ∈ A ↔ mask5 m x = true := fun x => (hf x).trans (by rw [hm x])
    ext x
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [dag5Reg_iff _ _ (dag5Reg_iff _ _ (dag5Reg_iff _ _ (dag5Reg_iff A _ hf'))),
        dag5Reg_iff _ _ (dag5Reg_iff _ _ (dag5Reg_iff A _ hf')), hr4_all m x]
  · intro A x hx
    rcases hbool4 A with ⟨f, hf⟩
    rcases hmask4_repr f with ⟨m, hm⟩
    have hf' : ∀ y, y ∈ A ↔ mask4 m y = true := fun y => (hf y).trans (by rw [hm y])
    rw [subIdem4Reg_iff _ _ (subIdem4Reg_iff A _ hf')] at hx
    rw [subIdem4Reg_iff A _ hf']
    exact hsub4_all m x hx
  · refine ⟨{(0 : Fin 4), (1 : Fin 4)}, fun heq => ?_⟩
    have hf01 : ∀ x : Fin 4, x ∈ ({(0 : Fin 4), (1 : Fin 4)} : Set (Fin 4)) ↔
        decide (x = 0 ∨ x = 1) = true := fun x => by
      simp [mem_insert_iff, mem_singleton_iff]
    have h3_1 : (3 : Fin 4) ∈ cechReg Gsub {(0 : Fin 4), (1 : Fin 4)} := by
      rw [subIdem4Reg_iff _ _ hf01]; decide
    rw [← heq] at h3_1
    rw [subIdem4Reg_iff _ _ (subIdem4Reg_iff _ _ hf01)] at h3_1
    revert h3_1; decide

/-! ## Section 9 (M9): Sharp `C_2` Absorption Failure Boundary for Hub-Cycle Families -/

/-- State after `t ≥ 1` steps on `HubCycle (2 :: ks)`:
cycle `0` (`C_2`) is absorbed to `{0, 1}` permanently, while every cycle `j + 1` (`k_j ≥ 3`)
shifts rigidly to `t % k_j`, and hub `none` remains excluded. -/
def hubC2AbsorbedState (ks : List ℕ) (t : ℕ) : Set (HubVert (2 :: ks)) :=
  {v | match v with
       | none => False
       | some ⟨⟨0, _⟩, _⟩ => True
       | some ⟨⟨j + 1, hj⟩, x⟩ => x.val = t % ks.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩}

/-- **Main Theorem M9 (`hub_c2_absorption_failure_boundary`)**:
Exact sharpness of the cycle-length threshold `k_j ≥ 3` in Theorem `M5`:
1. For EVERY nonempty `ks : List ℕ` with `∀ k ∈ ks, 3 ≤ k`, on `HubCycle (2 :: ks)`:
   - `hubGraph (2 :: ks)` is reflexive, strongly connected of diameter `2`, with `c³ = c²`;
   - Starting from `A0 = hubState (2 :: ks) 0`, for EVERY `t : ℕ`,
     `(cechReg G)^[t + 1] A0 = hubC2AbsorbedState ks (t + 1)` — `C_2` absorbs `{0, 1}` in `1` step
     and contributes factor `1` (NOT `2`) to the period;
   - `(cechReg G)^[t + 1] A0 = (cechReg G)^[1] A0 ↔ listLcm ks ∣ t`, so minimal period collapses to
     `listLcm ks`;
2. **Concrete instantiations**:
   - `C_2 ⊔ C_4 + h` (`n = 7`): exact period `4`;
   - `C_2 ⊔ C_3 + h` (`n = 6`): exact period `3 < 6 = Nat.lcm 2 3`. -/
theorem hub_c2_absorption_failure_boundary :
    (∀ (ks : List ℕ), ks ≠ [] → (∀ k ∈ ks, 3 ≤ k) →
      let G := hubGraph (2 :: ks)
      let A0 := hubState (2 :: ks) 0
      IsRefl G ∧
      (∀ u v, ∃ w, G u w ∧ G w v) ∧
      (∀ A, cechClos G (cechClos G (cechClos G A)) = cechClos G (cechClos G A)) ∧
      (∀ t : ℕ, (cechReg G)^[t + 1] A0 = hubC2AbsorbedState ks (t + 1)) ∧
      (∀ t : ℕ, (cechReg G)^[t + 1] A0 = (cechReg G)^[1] A0 ↔ listLcm ks ∣ t) ∧
      ((cechReg G)^[listLcm ks + 1] A0 = (cechReg G)^[1] A0 ∧
        ∀ t, 0 < t → t < listLcm ks → (cechReg G)^[t + 1] A0 ≠ (cechReg G)^[1] A0)) ∧
    (Fintype.card (HubVert [2, 4]) = 7 ∧ listLcm [4] = 4 ∧
     Fintype.card (HubVert [2, 3]) = 6 ∧ listLcm [3] = 3 ∧ Nat.lcm 2 3 = 6) := by
  refine ⟨?_, by decide⟩
  intro ks hne hge3
  let G := hubGraph (2 :: ks)
  let A0 := hubState (2 :: ks) 0
  have hlen_pos : 0 < ks.length := by
    cases ks with | nil => exact False.elim (hne rfl) | cons _ _ => exact Nat.zero_lt_succ _
  have hki_ge3 : ∀ j : Fin ks.length, 3 ≤ ks.get j := fun j => hge3 (ks.get j) (List.get_mem ks j)
  have hrefl : IsRefl G := fun _ => Or.inl rfl
  have hdiam : ∀ u v : HubVert (2 :: ks), ∃ w, G u w ∧ G w v := fun _ _ =>
    ⟨none, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
  have hc3 : ∀ A : Set (HubVert (2 :: ks)),
      cechClos G (cechClos G (cechClos G A)) = cechClos G (cechClos G A) := by
    intro A
    by_cases hex : ∃ a, a ∈ A
    · rcases hex with ⟨a, ha⟩
      have hnone : none ∈ cechClos G A := ⟨a, ha, Or.inr (Or.inr (Or.inl rfl))⟩
      have htop : ∀ v, v ∈ cechClos G (cechClos G A) := fun _ => ⟨none, hnone, Or.inr (Or.inl rfl)⟩
      ext v; exact ⟨fun _ => htop v, fun _ => ⟨v, htop v, hrefl v⟩⟩
    · have h0 : ∀ v, v ∉ cechClos G A := fun _ ⟨a, ha, _⟩ => hex ⟨a, ha⟩
      have h1 : ∀ v, v ∉ cechClos G (cechClos G A) := fun _ ⟨b, hb, _⟩ => h0 b hb
      ext v; exact ⟨fun ⟨c, hc, _⟩ => False.elim (h1 c hc), fun h => False.elim (h1 v h)⟩
  have hstep_gen : ∀ (t : ℕ) (S : Set (HubVert (2 :: ks))),
      none ∉ S →
      (∃ x : Fin ((2 :: ks).get ⟨0, Nat.zero_lt_succ _⟩), some ⟨⟨0, Nat.zero_lt_succ _⟩, x⟩ ∈ S) →
      (∀ (j : Fin ks.length) (x : Fin ((2 :: ks).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
        some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x⟩ ∈ S ↔ x.val = t % ks.get j) →
      cechReg G S = hubC2AbsorbedState ks (t + 1) := by
    intro t S hSnone hSc0 hScj
    have hclos_none : none ∈ cechClos G S := by
      rcases hSc0 with ⟨x, hx⟩
      exact ⟨some ⟨⟨0, Nat.zero_lt_succ _⟩, x⟩, hx, Or.inr (Or.inr (Or.inl rfl))⟩
    have hclos_c0 : ∀ y : Fin ((2 :: ks).get ⟨0, Nat.zero_lt_succ _⟩),
        some ⟨⟨0, Nat.zero_lt_succ _⟩, y⟩ ∈ cechClos G S := by
      intro y
      rcases hSc0 with ⟨x, hx⟩
      by_cases hxy : x = y
      · subst hxy; exact ⟨some ⟨⟨0, Nat.zero_lt_succ _⟩, x⟩, hx, Or.inl rfl⟩
      · refine ⟨some ⟨⟨0, Nat.zero_lt_succ _⟩, x⟩, hx, Or.inr (Or.inr (Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, x, y, rfl, rfl, ?_⟩))⟩
        have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        have hxlt := x.isLt; have hylt := y.isLt
        change y.val = (x.val + 1) % 2
        change x.val < 2 at hxlt; change y.val < 2 at hylt
        omega
    have hclos_cj : ∀ (j : Fin ks.length) (y : Fin ((2 :: ks).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)),
        some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, y⟩ ∈ cechClos G S ↔
          y.val = t % ks.get j ∨ y.val = (t + 1) % ks.get j := by
      intro j y
      have hkj := hki_ge3 j
      constructor
      · rintro ⟨w, hw, hwy⟩
        cases w with
        | none => exact False.elim (hSnone hw)
        | some p =>
          rcases p with ⟨i', x⟩
          rcases hwy with heq | hwn | hyn | ⟨idx, a, b, h1, h2, hmod⟩
          · injection heq with hsig
            have hi_eq : i' = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := congrArg Sigma.fst hsig
            subst hi_eq
            have hxy : x.val = y.val := congrArg (fun q : Σ i : Fin (2 :: ks).length, Fin ((2 :: ks).get i) => q.2.val) hsig
            left; rw [← hxy]; exact (hScj j x).mp hw
          · cases hwn
          · cases hyn
          · injection h1 with hs1; injection h2 with hs2
            have hi1 : i' = idx := congrArg Sigma.fst hs1
            have hi2 : idx = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := (congrArg Sigma.fst hs2).symm
            subst hi1 hi2
            have hax : a.val = x.val := (congrArg (fun q : Σ i : Fin (2 :: ks).length, Fin ((2 :: ks).get i) => q.2.val) hs1).symm
            have hby : b.val = y.val := (congrArg (fun q : Σ i : Fin (2 :: ks).length, Fin ((2 :: ks).get i) => q.2.val) hs2).symm
            have hxt : x.val = t % ks.get j := (hScj j x).mp hw
            right; rw [← hby, hmod, hax, hxt]; exact mod_add_left_mod t 1 (ks.get j)
      · intro hor
        let x0 : Fin ((2 :: ks).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
          ⟨t % ks.get j, Nat.mod_lt t (by omega)⟩
        have hx0S : some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x0⟩ ∈ S := (hScj j x0).mpr rfl
        rcases hor with hy0 | hy1
        · have hyx : y = x0 := Fin.ext hy0
          rw [hyx]; exact ⟨some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x0⟩, hx0S, Or.inl rfl⟩
        · refine ⟨some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x0⟩, hx0S,
            Or.inr (Or.inr (Or.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x0, y, rfl, rfl, ?_⟩))⟩
          change y.val = (t % ks.get j + 1) % ks.get j
          rw [hy1, mod_add_left_mod]
    ext v
    cases v with
    | none =>
      simp only [hubC2AbsorbedState, mem_ofPred_eq]
      refine ⟨fun hR => ?_, False.elim⟩
      let j0 : Fin ks.length := ⟨0, hlen_pos⟩
      have hk0 := hki_ge3 j0
      let z : Fin ((2 :: ks).get ⟨j0.val + 1, Nat.succ_lt_succ j0.isLt⟩) :=
        ⟨(t + 2) % ks.get j0, Nat.mod_lt _ (by omega)⟩
      have hz_in := (hclos_cj j0 z).mp (hR (some ⟨⟨j0.val + 1, Nat.succ_lt_succ j0.isLt⟩, z⟩) (Or.inr (Or.inr (Or.inl rfl))))
      have hne2 := mod_add_two_ne t (ks.get j0) hk0
      rcases hz_in with h0 | h1
      · exact hne2.1 h0
      · exact hne2.2 h1
    | some p =>
      rcases p with ⟨i, y⟩
      cases i with
      | mk iv hiv =>
        cases iv with
        | zero =>
          simp only [hubC2AbsorbedState, mem_ofPred_eq]
          refine ⟨fun _ => trivial, fun _ u huy => ?_⟩
          rcases huy with rfl | rfl | hne | ⟨idx, a, b, h1, h2, _⟩
          · exact hclos_c0 y
          · exact hclos_none
          · cases hne
          · injection h2 with hs2
            have hidx : idx = ⟨0, hiv⟩ := (congrArg Sigma.fst hs2).symm
            subst hidx; rw [h1]; exact hclos_c0 a
        | succ jv =>
          let j : Fin ks.length := ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩
          have hkj := hki_ge3 j
          simp only [hubC2AbsorbedState, mem_ofPred_eq]
          let yPrev : Fin ((2 :: ks).get ⟨jv + 1, hiv⟩) :=
            ⟨(y.val + ks.get j - 1) % ks.get j, Nat.mod_lt _ (by omega)⟩
          have hpred_edge : G (some ⟨⟨jv + 1, hiv⟩, yPrev⟩) (some ⟨⟨jv + 1, hiv⟩, y⟩) := by
            refine Or.inr (Or.inr (Or.inr ⟨⟨jv + 1, hiv⟩, yPrev, y, rfl, rfl, ?_⟩))
            change y.val = ((y.val + ks.get j - 1) % ks.get j + 1) % ks.get j
            exact (mod_pred_succ y.val (ks.get j) y.isLt (by omega)).symm
          constructor
          · intro hR
            have hy_c := (hclos_cj j y).mp (hR (some ⟨⟨jv + 1, hiv⟩, y⟩) (Or.inl rfl))
            have hp_c := (hclos_cj j yPrev).mp (hR (some ⟨⟨jv + 1, hiv⟩, yPrev⟩) hpred_edge)
            rcases hy_c with hy0 | hy1
            · exfalso
              dsimp [yPrev] at hp_c
              rw [hy0] at hp_c
              have hneP := mod_pred_ne_curr_next t (ks.get j) hkj
              rcases hp_c with h0 | h1
              · exact hneP.1 h0
              · exact hneP.2 h1
            · exact hy1
          · intro hy1 u huy
            rcases huy with heq | hne_u | hne_y | ⟨idx, a, b, h1, h2, hmod⟩
            · subst heq; exact (hclos_cj j y).mpr (Or.inr hy1)
            · subst hne_u; exact hclos_none
            · cases hne_y
            · injection h2 with hs2
              have hidx : idx = ⟨jv + 1, hiv⟩ := (congrArg Sigma.fst hs2).symm
              subst hidx
              have hby : b.val = y.val := (congrArg (fun q : Σ i : Fin (2 :: ks).length, Fin ((2 :: ks).get i) => q.2.val) hs2).symm
              rw [h1]; apply (hclos_cj j a).mpr; left
              change b.val = (a.val + 1) % ks.get j at hmod
              rw [hby, hy1] at hmod
              exact mod_succ_inj a.val t (ks.get j) a.isLt (by omega) hmod.symm
  have horbit : ∀ t : ℕ, (cechReg G)^[t + 1] A0 = hubC2AbsorbedState ks (t + 1) := by
    intro t
    induction t with
    | zero =>
      rw [Function.iterate_one]
      exact hstep_gen 0 A0 id ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩ (fun _ _ => Iff.rfl)
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact hstep_gen (m + 1) (hubC2AbsorbedState ks (m + 1)) id ⟨⟨0, Nat.zero_lt_two⟩, trivial⟩ (fun _ _ => Iff.rfl)
  have hper_iff : ∀ t : ℕ, (cechReg G)^[t + 1] A0 = (cechReg G)^[1] A0 ↔ listLcm ks ∣ t := by
    intro t
    rw [horbit t, horbit 0, listLcm_dvd_iff]
    constructor
    · intro heq k hk
      rcases List.mem_iff_get.mp hk with ⟨j, rfl⟩
      have hkj := hki_ge3 j
      let x1 : Fin ((2 :: ks).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := ⟨1, by change 1 < ks.get j; omega⟩
      have hpt : (some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x1⟩ : HubVert (2 :: ks)) ∈ hubC2AbsorbedState ks (t + 1) ↔
          (some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x1⟩ : HubVert (2 :: ks)) ∈ hubC2AbsorbedState ks 1 := by
        rw [heq]
      dsimp [hubC2AbsorbedState, x1] at hpt
      have h1mod : 1 = 1 % ks.get j := (Nat.mod_eq_of_lt (by omega)).symm
      have ht1 : 1 = (t + 1) % ks.get j := hpt.mpr h1mod
      have h0 : (0 : ℕ) = t % ks.get j :=
        mod_succ_inj 0 t (ks.get j) (by omega) (by omega) (by rw [Nat.zero_add, ← ht1, ← h1mod])
      exact Nat.dvd_of_mod_eq_zero h0.symm
    · intro hdvd
      ext v
      cases v with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨iv, hiv⟩, x⟩
        cases iv with
        | zero => rfl
        | succ jv =>
          dsimp [hubC2AbsorbedState]
          have hmod0 : t % ks.get ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩ = 0 :=
            Nat.mod_eq_zero_of_dvd (hdvd _ (List.get_mem ks ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩))
          have heq' : (t + 1) % ks.get ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩ = 1 % ks.get ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩ := by
            rw [← mod_add_left_mod t 1, hmod0, Nat.zero_add]
          change (x.val = (t + 1) % ks.get ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩) ↔
                 (x.val = 1 % ks.get ⟨jv, Nat.lt_of_succ_lt_succ hiv⟩)
          rw [heq']
  refine ⟨hrefl, hdiam, hc3, horbit, hper_iff, (hper_iff (listLcm ks)).mpr (dvd_refl _), ?_⟩
  intro t ht0 htlt heq
  have hdvd := (hper_iff t).mp heq
  have hle := Nat.le_of_dvd ht0 hdvd
  omega

end CechRegularizationDynamics
