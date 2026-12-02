module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.OrderDual
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Case R27 (`39-2`: `39B12 → 20M20`): Discrete 1-Lipschitz Abel Equation, Four-Layer Separation,
# and Bottleneck Level-Pigeonhole Phase Transition for Monotone $k$-th Iterative Roots in $\mathcal{O}_n$

Lean 4 (`v4.37.0-rc1`) + Mathlib formalization of all 9 core theorems using Mathlib's native
order-preserving transformation monoid `OrderHom (Fin n) (Fin n)` (`Fin n →o Fin n`) and
`GaloisConnection`:

1. `monotone_chain_no_nontrivial_cycles`: No periodic orbits of length `≥ 2` in `Fin n →o Fin n`;
   `Fix(f^k) = Fix(f)` and every monotone `k`-th root fixes `Fix(g)` pointwise.
2. `half_basin_decoupling`: Any monotone `k`-th root `f` of `g` independently preserves the left
   and right half-basins of every fixed point `p` of `g`, and is expanding on the left half-basin
   and contracting on the right half-basin.
3. `contracting_step_gap_necessity`: Strict contraction on positive points and local step-gap
   necessity (`x - g(x) ≥ k` whenever `g(x) > 0`; plus the general multi-basin gap bound).
4. `discrete_abel_lipschitz_necessity`: The orbit-height function `orbitHeight f` satisfies the
   discrete 1-Lipschitz Abel equation `IsDiscreteAbelRoot k g (orbitHeight f)` (`R_n^(k) ⊆ A_n^(k)`),
   and every 1-Lipschitz Abel height implies the local step-gap bound (`A_n^(k) ⊆ G_n^(k)`).
5. `bottleneck_level_pigeonhole_bound`: Universal bottleneck level-pigeonhole upper bound —
   for all `k ≥ 2`, `s ≥ 1` with `¬ k ∣ s`, if `∃ f : Fin n →o Fin n, f ^ k = T_s`, then
   `n ≤ s + k * (s / k) + 1`.
6. `explicit_piecewise_root_Ts`: Explicit 5-piece closed-form monotone `k`-th root of `T_s` for
   all `k ≥ 2`, `s ≥ 1` with `¬ k ∣ s` and `n ≤ s + k * (s / k) + 1`.
7. `truncated_shift_exact_dichotomy`: Exact divisibility–capacity phase transition
   `(∃ f : Fin n →o Fin n, f ^ k = T_s) ↔ k ∣ s ∨ n ≤ s + k * (s / k) + 1` for all `n ≥ 1, k ≥ 2, s ≥ 1`.
8. `four_tier_separation_witnesses`: Purely structural (zero brute-force, zero untrusted reflection)
   verification of all 4-layer separation witnesses at `n = 4, 6, 7, 8` (`k = 2`), culminating in
   `g_8 = (0, 0, 0, 0, 0, 2, 3, 4) ∈ (A_8^(2) ∩ I_8^(2)) \ R_8^(2)`.
9. `galois_adjoint_root_duality`: Right/left Galois adjoints via Mathlib `GaloisConnection`,
   bijective contravariant duality `(f ^ k)⁺ = (f⁺) ^ k`, `T_s⁺ = R_s`, and exact right-shift
   phase transition dichotomy for `R_s(x) = min(n - 1, x + s)`.
-/

namespace MonotoneIterativeRootsV4

open Finset
open scoped Classical

/-! ============================================================================
    SECTION 1: MONOID POWER HELPERS & THEOREM 1 (NO NONTRIVIAL CYCLES)
    ============================================================================ -/

/-- The order-preserving transformation monoid `𝒪_n := Fin n →o Fin n`. -/
abbrev On (n : ℕ) := Fin n →o Fin n

/-- Composition monoid structure on `𝒪_n = Fin n →o Fin n` (`1 = OrderHom.id`, `f * g = f.comp g`). -/
scoped instance instMonoidOn (n : ℕ) : Monoid (On n) where
  one := OrderHom.id
  mul f g := f.comp g
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_apply_on {n : ℕ} (x : Fin n) : (1 : On n) x = x := rfl

theorem pow_apply_zero {n : ℕ} (f : On n) (x : Fin n) : (f ^ 0) x = x := rfl

theorem pow_apply_succ {n : ℕ} (f : On n) (k : ℕ) (x : Fin n) :
    (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [pow_succ']
  rfl

theorem pow_apply_succ_right {n : ℕ} (f : On n) (k : ℕ) (x : Fin n) :
    (f ^ (k + 1)) x = (f ^ k) (f x) := by
  rw [pow_succ]
  rfl

theorem pow_apply_add {n : ℕ} (f : On n) (a b : ℕ) (x : Fin n) :
    (f ^ (a + b)) x = (f ^ a) ((f ^ b) x) := by
  rw [pow_add]
  rfl

theorem pow_apply_mul {n : ℕ} (f : On n) (a b : ℕ) (x : Fin n) :
    (f ^ (a * b)) x = ((f ^ a) ^ b) x := by
  rw [pow_mul]

/-- If `x ≤ f x`, then the orbit `(f ^ t) x` is non-decreasing. -/
theorem pow_le_pow_succ_of_le {n : ℕ} (f : On n) {x : Fin n} (h : x ≤ f x) (t : ℕ) :
    (f ^ t) x ≤ (f ^ (t + 1)) x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [pow_apply_succ f t, pow_apply_succ f (t + 1)]
    exact f.monotone ih

/-- If `f x ≤ x`, then the orbit `(f ^ t) x` is non-increasing. -/
theorem pow_succ_le_pow_of_le {n : ℕ} (f : On n) {x : Fin n} (h : f x ≤ x) (t : ℕ) :
    (f ^ (t + 1)) x ≤ (f ^ t) x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    calc (f ^ (t + 2)) x = f ((f ^ (t + 1)) x) := pow_apply_succ f (t + 1) x
      _ ≤ f ((f ^ t) x) := f.monotone ih
      _ = (f ^ (t + 1)) x := (pow_apply_succ f t x).symm

theorem le_pow_of_le {n : ℕ} (f : On n) {x : Fin n} (h : x ≤ f x) (k : ℕ) :
    x ≤ (f ^ k) x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (pow_le_pow_succ_of_le f h k)

theorem pow_le_of_le {n : ℕ} (f : On n) {x : Fin n} (h : f x ≤ x) (k : ℕ) :
    (f ^ k) x ≤ x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (pow_succ_le_pow_of_le f h k).trans ih

/-- **THEOREM 1 (`monotone_chain_no_nontrivial_cycles`)**:
    Every order-preserving self-map `f : Fin n →o Fin n` on a finite chain has NO periodic
    orbits of length `≥ 2`: for every `k ≥ 1`, `(f ^ k) x = x ↔ f x = x`.
    Consequently, any monotone `k`-th root `f` of `g` fixes `Fix(g)` pointwise! -/
theorem monotone_chain_no_nontrivial_cycles {n : ℕ} (f : On n) {k : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (f ^ k) x = x ↔ f x = x := by
  constructor
  · intro hfk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases le_total x (f x) with hle | hge
    · have h1 : f x ≤ (f ^ (m + 1)) x := by
        rw [pow_apply_succ_right]
        exact le_pow_of_le f (f.monotone hle) m
      rw [hfk] at h1
      exact le_antisymm h1 hle
    · have h1 : (f ^ (m + 1)) x ≤ f x := by
        rw [pow_apply_succ_right]
        exact pow_le_of_le f (f.monotone hge) m
      rw [hfk] at h1
      exact le_antisymm hge h1
  · intro hfx
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [pow_apply_succ_right, hfx]
      by_cases hm : m = 0
      · subst hm; rfl
      · exact ih (by omega)

/-- Fixed points of `g = f ^ k` are fixed pointwise by `f`. -/
theorem root_fixes_fixed_points {n : ℕ} {f g : On n} {k : ℕ} (hk : 1 ≤ k)
    (hroot : f ^ k = g) {p : Fin n} (hp : g p = p) : f p = p := by
  rw [← monotone_chain_no_nontrivial_cycles f hk p, hroot]
  exact hp

/-! ============================================================================
    SECTION 2: THEOREM 2 (HALF-BASIN DECOUPLING) & THEOREM 3 (STEP-GAP NECESSITY)
    ============================================================================ -/

/-- Left half-basin of a fixed point `p` of `g`: points `x ≤ p` attracted to `p` under `g`. -/
def LeftHalfBasin {n : ℕ} (g : On n) (p : Fin n) (x : Fin n) : Prop :=
  x ≤ p ∧ ∃ t : ℕ, (g ^ t) x = p

/-- Right half-basin of a fixed point `p` of `g`: points `x ≥ p` attracted to `p` under `g`. -/
def RightHalfBasin {n : ℕ} (g : On n) (p : Fin n) (x : Fin n) : Prop :=
  p ≤ x ∧ ∃ t : ℕ, (g ^ t) x = p

/-- **THEOREM 2 (`half_basin_decoupling`)**:
    If `f : Fin n →o Fin n` satisfies `f ^ k = g` (`k ≥ 1`) and `g p = p`, then:
    1. `f` preserves `LeftHalfBasin g p`, and on it `x ≤ f x ≤ p`;
    2. `f` preserves `RightHalfBasin g p`, and on it `p ≤ f x ≤ x`. -/
theorem half_basin_decoupling {n : ℕ} {f g : On n} {k : ℕ} (hk : 1 ≤ k)
    (hroot : f ^ k = g) {p : Fin n} (hp : g p = p) :
    (∀ x : Fin n, LeftHalfBasin g p x → LeftHalfBasin g p (f x) ∧ x ≤ f x ∧ f x ≤ p) ∧
    (∀ x : Fin n, RightHalfBasin g p x → RightHalfBasin g p (f x) ∧ p ≤ f x ∧ f x ≤ x) := by
  have hfp : f p = p := root_fixes_fixed_points hk hroot hp
  have hcomm : ∀ (t : ℕ) (x : Fin n), (g ^ t) (f x) = f ((g ^ t) x) := by
    intro t x
    rw [← hroot, ← pow_mul, ← pow_apply_succ_right, pow_apply_succ]
  refine ⟨?_, ?_⟩
  · rintro x ⟨hxp, t, ht⟩
    have hfxp : f x ≤ p := hfp ▸ f.monotone hxp
    have hgt : (g ^ t) (f x) = p := by rw [hcomm, ht, hfp]
    have hxfx : x ≤ f x := by
      by_contra hlt
      push Not at hlt
      have hle : (g ^ t) x ≤ x := by
        rw [← hroot, ← pow_mul]
        exact pow_le_of_le f (le_of_lt hlt) (k * t)
      rw [ht] at hle
      have hxp_eq : x = p := le_antisymm hxp hle
      rw [hxp_eq, hfp] at hlt
      exact lt_irrefl p hlt
    exact ⟨⟨hfxp, t, hgt⟩, hxfx, hfxp⟩
  · rintro x ⟨hpx, t, ht⟩
    have hpfx : p ≤ f x := hfp ▸ f.monotone hpx
    have hgt : (g ^ t) (f x) = p := by rw [hcomm, ht, hfp]
    have hfxx : f x ≤ x := by
      by_contra hlt
      push Not at hlt
      have hge : x ≤ (g ^ t) x := by
        rw [← hroot, ← pow_mul]
        exact le_pow_of_le f (le_of_lt hlt) (k * t)
      rw [ht] at hge
      have hxp_eq : x = p := le_antisymm hge hpx
      rw [hxp_eq, hfp] at hlt
      exact lt_irrefl p hlt
    exact ⟨⟨hpfx, t, hgt⟩, hpfx, hfxx⟩

/-- Strict contraction to `0`: every positive element strictly decreases (`g x < x`). -/
def IsStrictlyContractingToZero {n : ℕ} (g : On n) : Prop :=
  ∀ x : Fin n, 0 < x.val → g x < x

theorem strictlyContracting_zero {n : ℕ} (hn : 0 < n) {g : On n}
    (hg : IsStrictlyContractingToZero g) : g ⟨0, hn⟩ = ⟨0, hn⟩ := by
  by_contra hne
  have hpos : 0 < (g ⟨0, hn⟩).val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
  have hlt : g (g ⟨0, hn⟩) < g ⟨0, hn⟩ := hg (g ⟨0, hn⟩) hpos
  have hle : g ⟨0, hn⟩ ≤ g (g ⟨0, hn⟩) := g.monotone (Nat.zero_le _)
  exact not_lt_of_ge hle hlt

theorem strictlyContracting_le {n : ℕ} {g : On n}
    (hg : IsStrictlyContractingToZero g) (x : Fin n) : g x ≤ x := by
  by_cases h0 : x.val = 0
  · have hpos : 0 < n := by omega
    have hx : x = ⟨0, hpos⟩ := Fin.ext h0
    rw [hx, strictlyContracting_zero hpos hg]
  · exact le_of_lt (hg x (Nat.pos_of_ne_zero h0))

/-- **THEOREM 3 (`contracting_step_gap_necessity`)**:
    1. **General multi-basin step-gap bound**: for ANY `f, g : Fin n →o Fin n` with `f ^ k = g` (`k ≥ 1`)
       and any `x : Fin n`, if `g x < x` and `g (g x) ≠ g x` then `k ≤ x.val - (g x).val`;
       dually if `x < g x` and `g (g x) ≠ g x` then `k ≤ (g x).val - x.val`.
    2. **Single-basin contracting corollary**: if `g` is strictly contracting to `0` (`n ≥ 1`), then
       every monotone `k`-th root `f` satisfies `f 0 = 0`, `IsStrictlyContractingToZero f`, and
       the local step-gap bound `0 < (g x).val → k ≤ x.val - (g x).val` (`R_n^(k) ⊆ G_n^(k)`). -/
theorem contracting_step_gap_necessity {n : ℕ} {f g : On n} {k : ℕ}
    (hroot : f ^ k = g) :
    (∀ x : Fin n, g x < x → g (g x) ≠ g x → k ≤ x.val - (g x).val) ∧
    (∀ x : Fin n, x < g x → g (g x) ≠ g x → k ≤ (g x).val - x.val) ∧
    (IsStrictlyContractingToZero g →
      IsStrictlyContractingToZero f ∧
      (∀ x : Fin n, 0 < (g x).val → k ≤ x.val - (g x).val)) := by
  have hdec : ∀ x : Fin n, g x < x → g (g x) ≠ g x → k ≤ x.val - (g x).val := by
    intro x hgx hggx
    have hfx_le : f x ≤ x := by
      by_contra hgt; push Not at hgt
      have hle : x ≤ (f ^ k) x := le_pow_of_le f (le_of_lt hgt) k
      rw [hroot] at hle
      exact not_lt_of_ge hle hgx
    have hstrict : ∀ t : ℕ, t < k → ((f ^ (t + 1)) x).val < ((f ^ t) x).val := by
      intro t ht
      have hle := pow_succ_le_pow_of_le f hfx_le t
      by_contra hnot
      have heq : (f ^ (t + 1)) x = (f ^ t) x := Fin.ext (by omega)
      have hfix : f ((f ^ t) x) = (f ^ t) x := by rwa [pow_apply_succ] at heq
      have hconst : ∀ m : ℕ, (f ^ (t + m)) x = (f ^ t) x := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [← Nat.add_assoc, pow_apply_succ, ih, hfix]
      have hgk : g x = (f ^ t) x := by
        rw [← hroot]
        have hk_eq : k = t + (k - t) := by omega
        rw [hk_eq, hconst]
      have hggk : g (g x) = (f ^ t) x := by
        rw [← hroot, ← pow_apply_add]
        have hk2 : k + k = t + (2 * k - t) := by omega
        rw [hk2, hconst]
      exact hggx (hggk.trans hgk.symm)
    have htel : ∀ t : ℕ, t ≤ k → ((f ^ t) x).val + t ≤ x.val := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro htle
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
    have hfinal := htel k (le_refl k)
    rw [hroot] at hfinal
    omega
  have hinc : ∀ x : Fin n, x < g x → g (g x) ≠ g x → k ≤ (g x).val - x.val := by
    intro x hgx hggx
    have hfx_ge : x ≤ f x := by
      by_contra hlt; push Not at hlt
      have hle : (f ^ k) x ≤ x := pow_le_of_le f (le_of_lt hlt) k
      rw [hroot] at hle
      exact not_lt_of_ge hle hgx
    have hstrict : ∀ t : ℕ, t < k → ((f ^ t) x).val < ((f ^ (t + 1)) x).val := by
      intro t ht
      have hle := pow_le_pow_succ_of_le f hfx_ge t
      by_contra hnot
      have heq : (f ^ (t + 1)) x = (f ^ t) x := Fin.ext (by omega)
      have hfix : f ((f ^ t) x) = (f ^ t) x := by rwa [pow_apply_succ] at heq
      have hconst : ∀ m : ℕ, (f ^ (t + m)) x = (f ^ t) x := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [← Nat.add_assoc, pow_apply_succ, ih, hfix]
      have hgk : g x = (f ^ t) x := by
        rw [← hroot]
        have hk_eq : k = t + (k - t) := by omega
        rw [hk_eq, hconst]
      have hggk : g (g x) = (f ^ t) x := by
        rw [← hroot, ← pow_apply_add]
        have hk2 : k + k = t + (2 * k - t) := by omega
        rw [hk2, hconst]
      exact hggx (hggk.trans hgk.symm)
    have htel : ∀ t : ℕ, t ≤ k → x.val + t ≤ ((f ^ t) x).val := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro htle
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
    have hfinal := htel k (le_refl k)
    rw [hroot] at hfinal
    omega
  refine ⟨hdec, hinc, fun hg => ?_⟩
  have hf_strict : IsStrictlyContractingToZero f := by
    intro x hpos
    have hgx : g x < x := hg x hpos
    by_contra hnot
    have hle : x ≤ f x := not_lt.mp hnot
    have hle_k : x ≤ (f ^ k) x := le_pow_of_le f hle k
    rw [hroot] at hle_k
    exact not_lt_of_ge hle_k hgx
  refine ⟨hf_strict, fun x hgx_pos => ?_⟩
  have hx_pos : 0 < x.val := by
    have hle := strictlyContracting_le hg x
    exact lt_of_lt_of_le hgx_pos hle
  exact hdec x (hg x hx_pos) (ne_of_lt (hg (g x) hgx_pos))

/-! ============================================================================
    SECTION 3: THEOREM 4 (DISCRETE 1-LIPSCHITZ ABEL EQUATION)
    ============================================================================ -/

/-- Discrete 1-Lipschitz Abel height equation for a `k`-th root of `g : Fin n →o Fin n`:
    `h(0) = 0`, `0 ≤ h(i+1) - h(i) ≤ 1`, `g(x) = 0 → h(x) ≤ k`, `g(x) > 0 → h(x) = h(g(x)) + k`. -/
def IsDiscreteAbelRoot {n : ℕ} (hn : 0 < n) (k : ℕ) (g : On n) (h : Fin n → ℕ) : Prop :=
  h ⟨0, hn⟩ = 0 ∧
  (∀ (i : ℕ) (hi : i + 1 < n),
    h ⟨i, by omega⟩ ≤ h ⟨i + 1, hi⟩ ∧ h ⟨i + 1, hi⟩ ≤ h ⟨i, by omega⟩ + 1) ∧
  (∀ x : Fin n, (g x).val = 0 → h x ≤ k) ∧
  (∀ x : Fin n, 0 < (g x).val → h x = h (g x) + k)

/-- Every strictly contracting map reaches `0` in at most `x.val` steps. -/
theorem pow_zero_of_strict_contracting {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) :
    ∀ (m : ℕ) (x : Fin n), x.val ≤ m → (f ^ m) x = ⟨0, hn⟩ := by
  intro m
  induction m with
  | zero =>
    intro x hx
    exact Fin.ext (by change x.val = 0; omega)
  | succ m ih =>
    intro x hx
    rw [pow_apply_succ_right]
    by_cases hx0 : x.val = 0
    · have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0
      rw [hx_eq, strictlyContracting_zero hn hf]
      exact ih ⟨0, hn⟩ (Nat.zero_le m)
    · have hlt : (f x).val < x.val := hf x (Nat.pos_of_ne_zero hx0)
      exact ih (f x) (by omega)

/-- Orbit height `h_f(x) := min { t ≥ 0 | (f ^ t) x = 0 }` of a strictly contracting `f ∈ 𝒪_n`. -/
noncomputable def orbitHeight {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) (x : Fin n) : ℕ :=
  Nat.find (show ∃ t : ℕ, (f ^ t) x = ⟨0, hn⟩ from
    ⟨x.val, pow_zero_of_strict_contracting hn hf x.val x (le_refl _)⟩)

theorem pow_orbitHeight_eq_zero {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) (x : Fin n) :
    (f ^ orbitHeight hn hf x) x = ⟨0, hn⟩ :=
  Nat.find_spec (show ∃ t : ℕ, (f ^ t) x = ⟨0, hn⟩ from
    ⟨x.val, pow_zero_of_strict_contracting hn hf x.val x (le_refl _)⟩)

theorem orbitHeight_le_of_pow_zero {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) {x : Fin n} {t : ℕ}
    (ht : (f ^ t) x = ⟨0, hn⟩) : orbitHeight hn hf x ≤ t :=
  Nat.find_min' (show ∃ t : ℕ, (f ^ t) x = ⟨0, hn⟩ from
    ⟨x.val, pow_zero_of_strict_contracting hn hf x.val x (le_refl _)⟩) ht

theorem pow_ne_zero_of_lt_orbitHeight {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) {x : Fin n} {t : ℕ}
    (ht : t < orbitHeight hn hf x) : (f ^ t) x ≠ ⟨0, hn⟩ :=
  Nat.find_min (show ∃ t : ℕ, (f ^ t) x = ⟨0, hn⟩ from
    ⟨x.val, pow_zero_of_strict_contracting hn hf x.val x (le_refl _)⟩) ht

theorem orbitHeight_zero {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) : orbitHeight hn hf ⟨0, hn⟩ = 0 :=
  Nat.eq_zero_of_le_zero (orbitHeight_le_of_pow_zero hn hf rfl)

theorem orbitHeight_eq_zero_iff {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) (x : Fin n) :
    orbitHeight hn hf x = 0 ↔ x = ⟨0, hn⟩ := by
  constructor
  · intro h0
    have hs := pow_orbitHeight_eq_zero hn hf x
    rwa [h0, pow_apply_zero] at hs
  · rintro rfl; exact orbitHeight_zero hn hf

theorem orbitHeight_mono {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) {x y : Fin n} (hxy : x ≤ y) :
    orbitHeight hn hf x ≤ orbitHeight hn hf y := by
  apply orbitHeight_le_of_pow_zero hn hf
  have hy := pow_orbitHeight_eq_zero hn hf y
  have hle : (f ^ orbitHeight hn hf y) x ≤ (f ^ orbitHeight hn hf y) y :=
    (f ^ orbitHeight hn hf y).monotone hxy
  rw [hy] at hle
  exact Fin.ext (Nat.eq_zero_of_le_zero hle)

theorem orbitHeight_apply {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) {x : Fin n} (hx : 0 < x.val) :
    orbitHeight hn hf (f x) + 1 = orbitHeight hn hf x := by
  have hpos : 0 < orbitHeight hn hf x := by
    by_contra h0
    have h0' : orbitHeight hn hf x = 0 := by omega
    have hxeq := (orbitHeight_eq_zero_iff hn hf x).mp h0'
    have := congrArg Fin.val hxeq; dsimp only at this; omega
  apply le_antisymm
  · have hstep : (f ^ (orbitHeight hn hf x - 1)) (f x) = ⟨0, hn⟩ := by
      rw [← pow_apply_succ_right]
      have heq : orbitHeight hn hf x - 1 + 1 = orbitHeight hn hf x := by omega
      rw [heq]
      exact pow_orbitHeight_eq_zero hn hf x
    have hle := orbitHeight_le_of_pow_zero hn hf hstep
    omega
  · apply orbitHeight_le_of_pow_zero hn hf
    rw [pow_apply_succ_right]
    exact pow_orbitHeight_eq_zero hn hf (f x)

theorem orbitHeight_pow_add {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) :
    ∀ (t : ℕ) (x : Fin n), 0 < ((f ^ t) x).val →
      orbitHeight hn hf x = orbitHeight hn hf ((f ^ t) x) + t := by
  intro t
  induction t with
  | zero => intro x _; simp
  | succ t ih =>
    intro x hpos
    have hf0 := strictlyContracting_zero hn hf
    have hfx_pos : 0 < (f x).val := by
      by_contra h0
      have hfx0 : f x = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      rw [pow_apply_succ_right, hfx0] at hpos
      have h0pow : ∀ m : ℕ, (f ^ m) ⟨0, hn⟩ = ⟨0, hn⟩ := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [pow_apply_succ, ihm, hf0]
      rw [h0pow t] at hpos; simp at hpos
    have hx_pos : 0 < x.val := by
      have hle := strictlyContracting_le hf x
      exact lt_of_lt_of_le hfx_pos hle
    have h1 := orbitHeight_apply hn hf hx_pos
    have hpos' : 0 < ((f ^ t) (f x)).val := by rwa [← pow_apply_succ_right]
    have h2 := ih (f x) hpos'
    rw [pow_apply_succ_right]
    omega

theorem pow_zero_of_orbitHeight_le {n : ℕ} (hn : 0 < n) {f : On n}
    (hf : IsStrictlyContractingToZero f) {x : Fin n} {t : ℕ}
    (ht : orbitHeight hn hf x ≤ t) : (f ^ t) x = ⟨0, hn⟩ := by
  have hsub : t = (t - orbitHeight hn hf x) + orbitHeight hn hf x := by omega
  rw [hsub, pow_apply_add, pow_orbitHeight_eq_zero hn hf x]
  have hf0 := strictlyContracting_zero hn hf
  generalize t - orbitHeight hn hf x = m
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_apply_succ, ih, hf0]

/-- 1-Lipschitz telescoping helper for any height function `h : Fin n → ℕ`. -/
theorem lipschitz_le_add_sub {n : ℕ} {h : Fin n → ℕ}
    (hlip : ∀ (i : ℕ) (hi : i + 1 < n),
      h ⟨i, by omega⟩ ≤ h ⟨i + 1, hi⟩ ∧ h ⟨i + 1, hi⟩ ≤ h ⟨i, by omega⟩ + 1) :
    ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val → h b ≤ h a + d := by
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | succ d ih =>
    intro a b hab
    have hlt_b : b.val < n := b.isLt
    have h1 : h ⟨a.val + d, by omega⟩ ≤ h a + d := ih a ⟨a.val + d, by omega⟩ rfl
    have h2 := (hlip (a.val + d) (by omega)).2
    have hb_eq : (⟨a.val + d + 1, by omega⟩ : Fin n) = b := Fin.ext (by omega)
    rw [hb_eq] at h2
    omega

/-- **THEOREM 4 (`discrete_abel_lipschitz_necessity`)**:
    1. (`R_n^(k) ⊆ A_n^(k)`): If `g : Fin n →o Fin n` (`n ≥ 1`) is strictly contracting to `0`
       and `f ^ k = g` (`k ≥ 1`), then `orbitHeight f` satisfies the discrete 1-Lipschitz Abel
       equation `IsDiscreteAbelRoot hn k g (orbitHeight f)`.
    2. (`A_n^(k) ⊆ G_n^(k)`): Every 1-Lipschitz Abel solution `h` for a contracting `g` implies
       the local step-gap condition `0 < (g x).val → k ≤ x.val - (g x).val`! -/
theorem discrete_abel_lipschitz_necessity {n : ℕ} (hn : 0 < n) {k : ℕ}
    {g : On n} (hg : IsStrictlyContractingToZero g) :
    (∀ f : On n, f ^ k = g →
      ∃ hf : IsStrictlyContractingToZero f,
        IsDiscreteAbelRoot hn k g (orbitHeight hn hf)) ∧
    (∀ h : Fin n → ℕ, IsDiscreteAbelRoot hn k g h →
      ∀ x : Fin n, 0 < (g x).val → k ≤ x.val - (g x).val) := by
  refine ⟨?_, ?_⟩
  · intro f hroot
    have hf : IsStrictlyContractingToZero f :=
      ((contracting_step_gap_necessity hroot).2.2 hg).1
    refine ⟨hf, orbitHeight_zero hn hf, ?_, ?_, ?_⟩
    · intro i hi
      refine ⟨orbitHeight_mono hn hf (by change i ≤ i + 1; omega), ?_⟩
      have hlt : (f ⟨i + 1, hi⟩).val < i + 1 := hf ⟨i + 1, hi⟩ (by simp)
      have hle : f ⟨i + 1, hi⟩ ≤ ⟨i, by omega⟩ := by change (f ⟨i + 1, hi⟩).val ≤ i; omega
      have hm := orbitHeight_mono hn hf hle
      have happ := orbitHeight_apply hn hf (x := ⟨i + 1, hi⟩) (by simp)
      omega
    · intro x hgx0
      apply orbitHeight_le_of_pow_zero hn hf
      rw [hroot]
      exact Fin.ext hgx0
    · intro x hgx_pos
      have hpow_pos : 0 < ((f ^ k) x).val := by rwa [hroot]
      have h := orbitHeight_pow_add hn hf k x hpow_pos
      rwa [hroot] at h
  · intro h ⟨_, hlip, _, habel⟩ x hgx_pos
    have hle : (g x).val ≤ x.val := strictlyContracting_le hg x
    have htel := lipschitz_le_add_sub hlip (x.val - (g x).val) (g x) x (by omega)
    have hab := habel x hgx_pos
    omega

/-! ============================================================================
    SECTION 4: TRUNCATED LEFT SHIFT `T_s`, THEOREM 5 (BOTTLENECK PIGEONHOLE
    UPPER BOUND), THEOREM 6 (5-PIECE CLOSED-FORM ROOT) & THEOREM 7 (EXACT IFF)
    ============================================================================ -/

/-- Truncated left shift `T_s(x) := max(0, x - s)` in the monoid `𝒪_n = Fin n →o Fin n`. -/
def truncatedLeftShift (n : ℕ) (hn : 0 < n) (s : ℕ) : On n where
  toFun x := ⟨x.val - s, by omega⟩
  monotone' := fun a b hab => by
    change a.val - s ≤ b.val - s
    have : a.val ≤ b.val := hab
    omega

theorem truncatedLeftShift_strictlyContracting {n : ℕ} (hn : 0 < n) {s : ℕ} (hs : 1 ≤ s) :
    IsStrictlyContractingToZero (truncatedLeftShift n hn s) := by
  intro x hx
  change x.val - s < x.val
  omega

/-- **THEOREM 5 (`bottleneck_level_pigeonhole_bound`)**:
    For ALL `n ≥ 1`, `k ≥ 2`, `s ≥ 1` with `¬ k ∣ s`, if `truncatedLeftShift n hn s` possesses
    a monotone `k`-th root `f : Fin n →o Fin n` (`f ^ k = T_s`), then
    `n ≤ s + k * (s / k) + 1`. -/
theorem bottleneck_level_pigeonhole_bound {n : ℕ} (hn : 0 < n) {k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hndiv : ¬ k ∣ s)
    (hroot_ex : ∃ f : On n, f ^ k = truncatedLeftShift n hn s) :
    n ≤ s + k * (s / k) + 1 := by
  obtain ⟨f, hroot⟩ := hroot_ex
  set q := s / k
  set r := s % k
  have hr_pos : 1 ≤ r := by
    have hne : r ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_lt : r < k := Nat.mod_lt s (by omega)
  have hs_eq : s = k * q + r := by
    have hdm := Nat.div_add_mod s k
    change k * q + r = s at hdm
    omega
  have hg_sc : IsStrictlyContractingToZero (truncatedLeftShift n hn s) :=
    truncatedLeftShift_strictlyContracting hn hs
  have hf_sc : IsStrictlyContractingToZero f :=
    ((contracting_step_gap_necessity hroot).2.2 hg_sc).1
  by_contra hgt
  push Not at hgt
  -- Case `q = 0` (so `s < k`): direct step-gap contradiction at `x = s + 1 < n`!
  by_cases hq0 : q = 0
  · have hs_lt_k : s < k := by rw [hq0] at hs_eq; omega
    have hsp1 : s + 1 < n := by rw [hq0] at hgt; omega
    let x : Fin n := ⟨s + 1, hsp1⟩
    have hgap := ((contracting_step_gap_necessity hroot).2.2 hg_sc).2 x (by
      change 0 < (s + 1) - s; omega)
    change k ≤ (s + 1) - ((s + 1) - s) at hgap
    omega
  · -- Case `q ≥ 1`: Bottleneck level-pigeonhole on kernel `{1, ..., s}` and prefix `I_0 = [s+1, s + q*k + 1]`!
    let h : Fin n → ℕ := orbitHeight hn hf_sc
    -- Define level sets `M d := { x : Fin n | h x = d }`
    let M : ℕ → Finset (Fin n) := fun d => Finset.univ.filter (fun x : Fin n => h x = d)
    let Kset : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 1 ≤ x.val ∧ x.val ≤ s)
    let I0 : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => s + 1 ≤ x.val ∧ x.val ≤ s + k * q + 1)
    -- Step 1: `Kset` has cardinality `s` and is partitioned by `M 1, ..., M k`
    have hK_card : Kset.card = s := by
      let emb : Fin s ↪ Fin n :=
        ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
         fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)⟩
      have heq : Kset = Finset.univ.map emb := by
        ext ⟨x, hx⟩
        simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨x - 1, by omega⟩, Fin.ext (by change (x - 1) + 1 = x; omega)⟩
        · rintro ⟨⟨i, hi⟩, heq'⟩; cases heq'; omega
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hI0_card : I0.card = k * q + 1 := by
      let emb : Fin (k * q + 1) ↪ Fin n :=
        ⟨fun i => ⟨s + 1 + i.val, by have := i.isLt; omega⟩,
         fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)⟩
      have heq : I0 = Finset.univ.map emb := by
        ext ⟨x, hx⟩
        simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨x - (s + 1), by omega⟩, Fin.ext (by change s + 1 + (x - (s + 1)) = x; omega)⟩
        · rintro ⟨⟨i, hi⟩, heq'⟩; cases heq'; omega
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hmem_K_iff : ∀ x : Fin n, x ∈ Kset ↔ 1 ≤ h x ∧ h x ≤ k := by
      intro x
      simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra h0
          have h0' : h x = 0 := by omega
          have hx0 := (orbitHeight_eq_zero_iff hn hf_sc x).mp h0'
          have := congrArg Fin.val hx0; dsimp only at this; omega
        · apply orbitHeight_le_of_pow_zero hn hf_sc
          rw [hroot]; apply Fin.ext; change x.val - s = 0; omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hx0
          have hxeq : x = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
          have hz : h x = 0 := hxeq ▸ orbitHeight_zero hn hf_sc
          omega
        · have hpk := pow_zero_of_orbitHeight_le hn hf_sc h2
          rw [hroot] at hpk
          have := congrArg Fin.val hpk
          change x.val - s = 0 at this
          omega
    have hK_biUnion : Kset = (Finset.Icc 1 k).biUnion M := by
      ext x
      simp only [hmem_K_iff, Finset.mem_biUnion, Finset.mem_Icc, M, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h x, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨d, ⟨h1, h2⟩, hd⟩; rw [hd]; exact ⟨h1, h2⟩
    have hM_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) M := by
      intro a _ b _ hab
      change Disjoint (M a) (M b)
      rw [Finset.disjoint_filter]
      intro x _ ha hb; exact hab (ha.symm.trans hb)
    have hsum_M : ∑ j ∈ Finset.Icc 1 k, (M j).card = s := by
      rw [← Finset.card_biUnion hM_disj, ← hK_biUnion, hK_card]
    -- Step 2: Pigeonhole principle yields a bottleneck level `j* ∈ [1, k]` with `(M j*).card ≤ q`!
    have hbottleneck : ∃ jstar ∈ Finset.Icc 1 k, (M jstar).card ≤ q := by
      by_contra hall
      push Not at hall
      have hge : ∀ j ∈ Finset.Icc 1 k, q + 1 ≤ (M j).card := fun j hj => hall j hj
      have hsum_ge : ∑ j ∈ Finset.Icc 1 k, (q + 1) ≤ ∑ j ∈ Finset.Icc 1 k, (M j).card :=
        Finset.sum_le_sum hge
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id, hsum_M] at hsum_ge
      have hsub : k + 1 - 1 = k := by omega
      have hmul : k * (q + 1) = k * q + k := by ring
      rw [hsub, hmul] at hsum_ge
      omega
    obtain ⟨jstar, hjstar_mem, hjstar_card⟩ := hbottleneck
    rw [Finset.mem_Icc] at hjstar_mem
    -- Step 3: `f ^ t` is injective on `I0` for every `t ≤ k` (since `f ^ k = T_s` is injective on `I0`)!
    have hinj_I0 : ∀ t : ℕ, t ≤ k → Set.InjOn (fun x : Fin n => (f ^ t) x) (↑I0 : Set (Fin n)) := by
      intro t ht x hx y hy heq
      dsimp only at heq
      have hfk : (f ^ k) x = (f ^ k) y := by
        have hadd : k = (k - t) + t := by omega
        calc (f ^ k) x = (f ^ ((k - t) + t)) x := by conv_lhs => rw [hadd]
          _ = (f ^ (k - t)) ((f ^ t) x) := pow_apply_add f (k - t) t x
          _ = (f ^ (k - t)) ((f ^ t) y) := by rw [heq]
          _ = (f ^ ((k - t) + t)) y := (pow_apply_add f (k - t) t y).symm
          _ = (f ^ k) y := by conv_rhs => rw [hadd]
      rw [hroot] at hfk
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hval := congrArg Fin.val hfk
      change x.val - s = y.val - s at hval
      exact Fin.ext (by omega)
    -- Step 4: Every `x ∈ I0` has `h x ∈ [k + 1, 2 * k]`
    have hI0_height : ∀ x ∈ I0, k + 1 ≤ h x ∧ h x ≤ 2 * k := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      have hgx_pos : 0 < ((truncatedLeftShift n hn s) x).val := by
        change 0 < x.val - s; omega
      have hpow_pos : 0 < ((f ^ k) x).val := by rwa [hroot]
      have hadd := orbitHeight_pow_add hn hf_sc k x hpow_pos
      rw [hroot] at hadd
      have hgx_in_K : truncatedLeftShift n hn s x ∈ Kset := by
        simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and]
        change 1 ≤ x.val - s ∧ x.val - s ≤ s
        omega
      have hgx_h := (hmem_K_iff _).mp hgx_in_K
      change h x = h (truncatedLeftShift n hn s x) + k at hadd
      omega
    -- Step 5: Helper showing `h ((f ^ t) x) = h x - t` whenever `t < h x`
    have hdrop : ∀ (t : ℕ) (x : Fin n), t < h x → h ((f ^ t) x) + t = h x := by
      intro t x ht
      have hne : (f ^ t) x ≠ ⟨0, hn⟩ := pow_ne_zero_of_lt_orbitHeight hn hf_sc ht
      have hpos : 0 < ((f ^ t) x).val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
      exact (orbitHeight_pow_add hn hf_sc t x hpos).symm
    -- Step 6a: For every `i ∈ [1, jstar]`, `(M (k + i) ∩ I0).card ≤ q` via `f ^ (k + i - jstar)` into `M jstar`!
    have hle_case1 : ∀ i : ℕ, 1 ≤ i → i ≤ jstar → (M (k + i) ∩ I0).card ≤ q := by
      intro i hi1 hij
      let t := k + i - jstar
      have ht_le : t ≤ k := by omega
      have hmaps : Set.MapsTo (fun x : Fin n => (f ^ t) x) (↑(M (k + i) ∩ I0) : Set (Fin n)) (↑(M jstar) : Set (Fin n)) := by
        intro x hx
        have hx' := Finset.mem_inter.mp hx
        have hxh : h x = k + i := (Finset.mem_filter.mp hx'.1).2
        have hd := hdrop t x (by omega)
        simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hinj : Set.InjOn (fun x : Fin n => (f ^ t) x) (↑(M (k + i) ∩ I0) : Set (Fin n)) :=
        (hinj_I0 t ht_le).mono (by intro x hx; exact (Finset.mem_inter.mp hx).2)
      have hcard := Finset.card_le_card_of_injOn (fun x => (f ^ t) x) hmaps hinj
      exact hcard.trans hjstar_card
    -- Step 6b: For every `i ∈ [1, k]`, `(M (k + i) ∩ I0).card ≤ q`!
    have hle_all : ∀ i ∈ Finset.Icc 1 k, (M (k + i) ∩ I0).card ≤ q := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hij : i ≤ jstar
      · exact hle_case1 i hi.1 hij
      · let t := i - jstar
        have ht_le : t ≤ k := by omega
        have hmaps : Set.MapsTo (fun x : Fin n => (f ^ t) x)
            (↑(M (k + i) ∩ I0) : Set (Fin n)) (↑(M (k + jstar) ∩ I0) : Set (Fin n)) := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          have hxh : h x = k + i := (Finset.mem_filter.mp hx'.1).2
          have hxI0 := (Finset.mem_filter.mp hx'.2).2
          have hd := hdrop t x (by omega)
          have hft_h : h ((f ^ t) x) = k + jstar := by omega
          have hft_le_x : ((f ^ t) x).val ≤ x.val :=
            pow_le_of_le f (strictlyContracting_le hf_sc x) t
          have hft_ge : s + 1 ≤ ((f ^ t) x).val := by
            by_contra hle_s
            have hfk0 : (f ^ k) ((f ^ t) x) = ⟨0, hn⟩ := by
              rw [hroot]; apply Fin.ext; change ((f ^ t) x).val - s = 0; omega
            have hle_k := orbitHeight_le_of_pow_zero hn hf_sc hfk0
            change h ((f ^ t) x) ≤ k at hle_k
            omega
          simp only [Finset.mem_coe, Finset.mem_inter, M, I0, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨hft_h, hft_ge, by omega⟩
        have hinj : Set.InjOn (fun x : Fin n => (f ^ t) x) (↑(M (k + i) ∩ I0) : Set (Fin n)) :=
          (hinj_I0 t ht_le).mono (by intro x hx; exact (Finset.mem_inter.mp hx).2)
        have hcard := Finset.card_le_card_of_injOn (fun x => (f ^ t) x) hmaps hinj
        exact hcard.trans (hle_case1 jstar hjstar_mem.1 (le_refl jstar))
    -- Step 7: Partition `I0 = ⋃_{i=1..k} (M (k + i) ∩ I0)` gives `k * q + 1 ≤ k * q`, contradiction!
    have hI0_biUnion : I0 = (Finset.Icc 1 k).biUnion (fun i => M (k + i) ∩ I0) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter, M, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hxh := hI0_height x hx
        exact ⟨h x - k, ⟨by omega, by omega⟩, by omega, hx⟩
      · rintro ⟨_, _, _, hx⟩; exact hx
    have hMI_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) (fun i => M (k + i) ∩ I0) := by
      intro a _ b _ hab
      change Disjoint (M (k + a) ∩ I0) (M (k + b) ∩ I0)
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have ha : h x = k + a := (Finset.mem_filter.mp (Finset.mem_inter.mp hxa).1).2
      have hb : h x = k + b := (Finset.mem_filter.mp (Finset.mem_inter.mp hxb).1).2
      exact hab (by omega)
    have hsum_I0 : I0.card = ∑ i ∈ Finset.Icc 1 k, (M (k + i) ∩ I0).card := by
      conv_lhs => rw [hI0_biUnion]
      exact Finset.card_biUnion hMI_disj
    have hsum_le : ∑ i ∈ Finset.Icc 1 k, (M (k + i) ∩ I0).card ≤ ∑ _i ∈ Finset.Icc 1 k, q :=
      Finset.sum_le_sum hle_all
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_id, ← hsum_I0, hI0_card] at hsum_le
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hsum_le
    omega

/-- Raw 5-piece formula parameterized by `(q, r, k)` where `s = q * k + r`. -/
def piecewiseRootAux (q r k x : ℕ) : ℕ :=
  if x ≤ q then 0
  else if x ≤ q * k then x - q
  else if x ≤ q * k + r then q * (k - 1)
  else if x ≤ q * k + r + q then x - (q + r)
  else x - q

/-- Raw `Nat` formula for the 5-piece closed-form monotone `k`-th root of `T_s`. -/
def piecewiseRootNat (k s x : ℕ) : ℕ :=
  piecewiseRootAux (s / k) (s % k) k x

theorem piecewiseRootAux_le (q r k x : ℕ) : piecewiseRootAux q r k x ≤ x := by
  unfold piecewiseRootAux
  have hle : q * (k - 1) ≤ q * k := Nat.mul_le_mul_left q (Nat.sub_le k 1)
  split_ifs <;> omega

theorem piecewiseRootNat_le (k s x : ℕ) : piecewiseRootNat k s x ≤ x :=
  piecewiseRootAux_le (s / k) (s % k) k x

theorem piecewiseRootAux_mono {q r k : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    Monotone (piecewiseRootAux q r k) := by
  intro a b hab
  unfold piecewiseRootAux
  have hqk : q * k = q * (k - 1) + q := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

theorem piecewiseRootNat_mono {k s : ℕ} (hk : 2 ≤ k) (hndiv : ¬ k ∣ s) :
    Monotone (piecewiseRootNat k s) := by
  have hr : 1 ≤ s % k := by
    have hne : s % k ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact piecewiseRootAux_mono hk hr

/-- Explicit 5-piece closed-form order-preserving map in `𝒪_n` for `T_s`. -/
def piecewiseRootTs (n : ℕ) (k s : ℕ) (hk : 2 ≤ k) (hndiv : ¬ k ∣ s) : On n where
  toFun x := ⟨piecewiseRootNat k s x.val, lt_of_le_of_lt (piecewiseRootNat_le k s x.val) x.isLt⟩
  monotone' := fun _ _ hab => piecewiseRootNat_mono hk hndiv hab

/-- **THEOREM 6 (`explicit_piecewise_root_Ts`)**:
    For ALL `n ≥ 1`, `k ≥ 2`, `s ≥ 1` with `¬ k ∣ s` and `n ≤ s + k * (s / k) + 1`,
    the 5-piece closed-form monotone map `piecewiseRootTs` satisfies `f ^ k = T_s`! -/
theorem explicit_piecewise_root_Ts {n : ℕ} (hn : 0 < n) {k s : ℕ}
    (hk : 2 ≤ k) (hndiv : ¬ k ∣ s) (hn_le : n ≤ s + k * (s / k) + 1) :
    (piecewiseRootTs n k s hk hndiv) ^ k = truncatedLeftShift n hn s := by
  set q := s / k
  set r := s % k
  have hr_pos : 1 ≤ r := by
    have hne : r ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hr_lt : r < k := Nat.mod_lt s (by omega)
  have hkq_comm : k * q = q * k := Nat.mul_comm k q
  have hs_eq : s = q * k + r := by
    have hdm := Nat.div_add_mod s k
    change k * q + r = s at hdm
    omega
  have hqk_sub : q * k = q * (k - 1) + q := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
  let f := piecewiseRootTs n k s hk hndiv
  have hf_val : ∀ x : Fin n, (f x).val = piecewiseRootAux q r k x.val := fun _ => rfl
  clear_value q r
  -- Step 1: Linear regime `x ≤ q * k`: `((f ^ t) x).val = x.val - t * q` for all `t`!
  have hlin : ∀ (t : ℕ) (x : Fin n), x.val ≤ q * k → ((f ^ t) x).val = x.val - t * q := by
    intro t
    induction t with
    | zero => intro x _; simp
    | succ t ih =>
      intro x hx
      rw [pow_apply_succ, hf_val, ih x hx]
      unfold piecewiseRootAux
      have hmul : (t + 1) * q = t * q + q := by ring
      split_ifs <;> omega
  -- Step 2: Upper linear regime `s + t * q < x` for `t` steps staying above `s + q`
  have hhigh : ∀ (t : ℕ) (x : Fin n), s + t * q < x.val → ((f ^ t) x).val = x.val - t * q := by
    intro t
    induction t with
    | zero => intro x _; simp
    | succ t ih =>
      intro x hx
      have hmul : (t + 1) * q = t * q + q := by ring
      rw [pow_apply_succ, hf_val, ih x (by omega)]
      unfold piecewiseRootAux
      split_ifs <;> omega
  ext x
  change ((f ^ k) x).val = x.val - s
  have hx_le : x.val ≤ s + q * k := by
    have := x.isLt
    omega
  -- Split on the 4 regions of `x.val ≤ s + q * k`
  by_cases h1 : x.val ≤ q * k
  · rw [hlin k x h1]; omega
  · by_cases h2 : x.val ≤ s
    · have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq, pow_apply_succ_right]
      have hfx : (f x).val = q * (k - 1) := by
        rw [hf_val]; unfold piecewiseRootAux; split_ifs <;> omega
      rw [hlin (k - 1) (f x) (by omega), hfx]
      have hcomm : (k - 1) * q = q * (k - 1) := Nat.mul_comm (k - 1) q
      omega
    · by_cases h3 : x.val ≤ s + q
      · have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq, pow_apply_succ_right]
        have hfx : (f x).val = x.val - (q + r) := by
          rw [hf_val]; unfold piecewiseRootAux; split_ifs <;> omega
        rw [hlin (k - 1) (f x) (by omega), hfx]
        have hcomm : (k - 1) * q = q * (k - 1) := Nat.mul_comm (k - 1) q
        omega
      · -- Region 4: `s + q < x.val ≤ s + q * k` (so `q ≥ 1`!)
        have hq_pos : 0 < q := by
          by_contra hq0
          have hq0' : q = 0 := by omega
          rw [hq0', Nat.zero_mul, Nat.add_zero] at hx_le
          omega
        set m0 := (x.val - s - 1) / q
        have hm0_ge : 1 ≤ m0 := by
          have : q ≤ x.val - s - 1 := by omega
          exact (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
        have hm0_lt : m0 < k := by
          have : x.val - s - 1 < k * q := by omega
          exact (Nat.div_lt_iff_lt_mul hq_pos).mpr (by omega)
        have hm0_mul_le : m0 * q ≤ x.val - s - 1 := Nat.div_mul_le_self (x.val - s - 1) q
        have hm0_mul_gt : x.val - s - 1 < (m0 + 1) * q := by
          have hmod := Nat.div_add_mod (x.val - s - 1) q
          change q * m0 + (x.val - s - 1) % q = x.val - s - 1 at hmod
          have hmlt := Nat.mod_lt (x.val - s - 1) hq_pos
          have hcomm : q * m0 = m0 * q := Nat.mul_comm q m0
          have hadd : (m0 + 1) * q = m0 * q + q := by ring
          omega
        have hk_split : k = (k - (m0 + 1)) + (m0 + 1) := by omega
        rw [hk_split, pow_apply_add, pow_apply_succ]
        have hstep_m0 : ((f ^ m0) x).val = x.val - m0 * q := hhigh m0 x (by omega)
        have hstep_m0p1 : (f ((f ^ m0) x)).val = x.val - m0 * q - (q + r) := by
          rw [hf_val, hstep_m0]
          unfold piecewiseRootAux
          have hadd : (m0 + 1) * q = m0 * q + q := by ring
          split_ifs <;> omega
        have hle_qk' : (f ((f ^ m0) x)).val ≤ q * k := by
          rw [hstep_m0p1]
          have hadd : (m0 + 1) * q = m0 * q + q := by ring
          omega
        rw [hlin (k - (m0 + 1)) (f ((f ^ m0) x)) hle_qk', hstep_m0p1]
        have hmul_sum : (k - (m0 + 1)) * q + m0 * q + q = q * k := by
          have h1 : (k - (m0 + 1)) * q + (m0 + 1) * q = k * q := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : m0 + 1 ≤ k)]
          have h2 : (m0 + 1) * q = m0 * q + q := by ring
          omega
        omega

/-- **THEOREM 7 (`truncated_shift_exact_dichotomy`)**:
    For ALL `n ≥ 1`, `k ≥ 2`, `s ≥ 1`, the truncated left shift `T_s(x) = max(0, x - s)`
    possesses a monotone `k`-th iterative root `f ∈ 𝒪_n` (`f ^ k = T_s`) IF AND ONLY IF:
    `k ∣ s ∨ n ≤ s + k * (s / k) + 1`! -/
theorem truncated_shift_exact_dichotomy {n : ℕ} (hn : 0 < n) {k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (∃ f : On n, f ^ k = truncatedLeftShift n hn s) ↔
      k ∣ s ∨ n ≤ s + k * (s / k) + 1 := by
  constructor
  · intro hex
    by_cases hdiv : k ∣ s
    · exact Or.inl hdiv
    · exact Or.inr (bottleneck_level_pigeonhole_bound hn hk hs hdiv hex)
  · rintro (hdiv | hle)
    · refine ⟨truncatedLeftShift n hn (s / k), ?_⟩
      have hpow_ts : ∀ (t : ℕ) (x : Fin n),
          ((truncatedLeftShift n hn (s / k) ^ t) x).val = x.val - t * (s / k) := by
        intro t
        induction t with
        | zero => intro x; simp
        | succ t ih =>
          intro x
          rw [pow_apply_succ]
          change ((truncatedLeftShift n hn (s / k) ^ t) x).val - s / k = x.val - (t + 1) * (s / k)
          rw [ih x]
          have hmul : (t + 1) * (s / k) = t * (s / k) + s / k := by ring
          omega
      ext x
      change ((truncatedLeftShift n hn (s / k) ^ k) x).val = x.val - s
      rw [hpow_ts k x, Nat.mul_div_cancel' hdiv]
    · by_cases hdiv : k ∣ s
      · refine ⟨truncatedLeftShift n hn (s / k), ?_⟩
        have hpow_ts : ∀ (t : ℕ) (x : Fin n),
            ((truncatedLeftShift n hn (s / k) ^ t) x).val = x.val - t * (s / k) := by
          intro t
          induction t with
          | zero => intro x; simp
          | succ t ih =>
            intro x
            rw [pow_apply_succ]
            change ((truncatedLeftShift n hn (s / k) ^ t) x).val - s / k = x.val - (t + 1) * (s / k)
            rw [ih x]
            have hmul : (t + 1) * (s / k) = t * (s / k) + s / k := by ring
            omega
        ext x
        change ((truncatedLeftShift n hn (s / k) ^ k) x).val = x.val - s
        rw [hpow_ts k x, Nat.mul_div_cancel' hdiv]
      · exact ⟨piecewiseRootTs n k s hk hdiv, explicit_piecewise_root_Ts hn hk hdiv hle⟩

/-! ============================================================================
    SECTION 5: THEOREM 8 (FOUR-TIER STRUCTURAL SEPARATION WITNESSES, n = 4,6,7,8)
    ============================================================================ -/

/-- Witness 1 (`n = 4`): `g4 = (0, 0, 0, 2)` — contracting to `0` with set-theoretic square root
    `(0, 2, 0, 1)`, yet failing the step-gap bound at `x = 3` (`3 - 2 = 1 < 2`). -/
def witnessG4 : On 4 where
  toFun x := match x.val with
    | 3 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  monotone' a b hab := by
    have ha := a.isLt; have hb := b.isLt; have hle : a.val ≤ b.val := hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Unrestricted set-theoretic square root `(0, 2, 0, 1)` of `witnessG4`. -/
def witnessSetRoot4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 1 => ⟨2, by decide⟩
  | 3 => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Witness 2 (`n = 6`): `g6a = (0, 0, 1, 4, 5, 5)` — two fixed points `{0, 5}`, possesses a
    fixed-point-swapping set-theoretic square root `(5, 4, 3, 1, 0, 0)`, yet has NO monotone
    square root (blocked structurally by Theorem 3 multi-basin gap bound at `x = 2`). -/
def witnessG6FixedSwap : On 6 where
  toFun x := match x.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨5, by decide⟩
    | _ => ⟨5, by decide⟩
  monotone' a b hab := by
    have ha := a.isLt; have hb := b.isLt; have hle : a.val ≤ b.val := hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Unrestricted fixed-point-swapping set-theoretic square root `(5, 4, 3, 1, 0, 0)` of `g6a`. -/
def witnessSetRoot6FixedSwap (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Witness 3 (`n = 6`): `g6b = (0, 0, 0, 1, 1, 3)` — passes local step-gap (`G_6^(2)`),
    yet violates the discrete 1-Lipschitz Abel equation (`∉ A_6^(2)`). -/
def witnessG6StepGap : On 6 where
  toFun x := match x.val with
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  monotone' a b hab := by
    have ha := a.isLt; have hb := b.isLt; have hle : a.val ≤ b.val := hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Explicit 1-Lipschitz Abel height `h7 = (0, 1, 1, 2, 3, 3, 4)` for `T_3` on `Fin 7`. -/
def witnessAbelHeight7 (x : Fin 7) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | _ => 4

/-- Witness 5 (`n = 8`): `g8 = (0, 0, 0, 0, 0, 2, 3, 4)` — simultaneously satisfies the
    1-Lipschitz Abel equation (`∈ A_8^(2)`) AND possesses an Isaacs set-theoretic square root
    (`∈ I_8^(2)`), yet has NO monotone square root (`∉ R_8^(2)`). -/
def witnessG8 : On 8 where
  toFun x := match x.val with
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨0, by decide⟩
  monotone' a b hab := by
    have ha := a.isLt; have hb := b.isLt; have hle : a.val ≤ b.val := hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Explicit 1-Lipschitz Abel height `h8 = (0, 1, 1, 1, 2, 3, 3, 4)` for `witnessG8`. -/
def witnessAbelHeight8 (x : Fin 8) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | _ => 4

/-- Explicit Isaacs set-theoretic square root `(0, 4, 3, 0, 0, 6, 2, 1)` of `witnessG8`. -/
def witnessSetRoot8 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

/-- **THEOREM 8 (`four_tier_separation_witnesses`)**:
    Purely structural (zero brute-force enumeration, zero untrusted reflection) separation of ALL
    four obstruction layers for monotone square roots (`k = 2`):
    1. (`n = 4`, `I_4^(2) \ G_4^(2)`): `witnessG4 = (0,0,0,2)` has a set-theoretic square root,
       fails the step-gap bound at `x = 3`, and has no monotone square root (by Theorem 3).
    2. (`n = 6`, fixed-point swap): `witnessG6FixedSwap = (0,0,1,4,5,5)` has a fixed-point-swapping
       set-theoretic square root, yet has no monotone square root (by Theorem 3 multi-basin bound).
    3. (`n = 6`, `G_6^(2) \ A_6^(2)`): `witnessG6StepGap = (0,0,0,1,1,3)` satisfies step-gap,
       possesses NO discrete 1-Lipschitz Abel height, and hence no monotone square root (by Theorem 4).
    4. (`n = 7`, `A_7^(2) \ R_7^(2)` via bottleneck): `T_3 = (0,0,0,0,1,2,3)` satisfies 1-Lipschitz
       Abel via `witnessAbelHeight7`, yet has no monotone square root (by Theorem 7).
    5. (`n = 8`, `(A_8^(2) ∩ I_8^(2)) \ R_8^(2)`): `witnessG8 = (0,0,0,0,0,2,3,4)` satisfies BOTH
       1-Lipschitz Abel (`witnessAbelHeight8`) AND Isaacs set-root (`witnessSetRoot8`), yet has
       NO monotone square root (10-line structural order contradiction). -/
theorem four_tier_separation_witnesses :
    -- (1) n = 4: set-root exists, step-gap fails at x = 3, no monotone square root
    ((∀ x : Fin 4, witnessSetRoot4 (witnessSetRoot4 x) = witnessG4 x) ∧
      ¬ (∀ x : Fin 4, 0 < (witnessG4 x).val → 2 ≤ x.val - (witnessG4 x).val) ∧
      ¬ ∃ f : On 4, f ^ 2 = witnessG4) ∧
    -- (2) n = 6: fixed-point-swapping set-root exists, no monotone square root
    ((∀ x : Fin 6, witnessSetRoot6FixedSwap (witnessSetRoot6FixedSwap x) = witnessG6FixedSwap x) ∧
      ¬ ∃ f : On 6, f ^ 2 = witnessG6FixedSwap) ∧
    -- (3) n = 6: step-gap holds, Abel equation fails, no monotone square root
    ((∀ x : Fin 6, 0 < (witnessG6StepGap x).val → 2 ≤ x.val - (witnessG6StepGap x).val) ∧
      (¬ ∃ h : Fin 6 → ℕ, IsDiscreteAbelRoot (by decide : 0 < 6) 2 witnessG6StepGap h) ∧
      ¬ ∃ f : On 6, f ^ 2 = witnessG6StepGap) ∧
    -- (4) n = 7: T_3 passes 1-Lipschitz Abel, yet fails bottleneck (Theorem 7)
    (IsDiscreteAbelRoot (by decide : 0 < 7) 2 (truncatedLeftShift 7 (by decide) 3) witnessAbelHeight7 ∧
      ¬ ∃ f : On 7, f ^ 2 = truncatedLeftShift 7 (by decide) 3) ∧
    -- (5) n = 8: passes BOTH 1-Lipschitz Abel AND Isaacs set-root, yet has NO monotone square root
    (IsDiscreteAbelRoot (by decide : 0 < 8) 2 witnessG8 witnessAbelHeight8 ∧
      (∀ x : Fin 8, witnessSetRoot8 (witnessSetRoot8 x) = witnessG8 x) ∧
      ¬ ∃ f : On 8, f ^ 2 = witnessG8) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (1a) witnessSetRoot4² = witnessG4
    intro x; fin_cases x <;> rfl
  · -- (1b) witnessG4 fails step-gap at x = 3
    intro hgap
    have h3 := hgap ⟨3, by decide⟩ (by decide)
    change 2 ≤ 3 - 2 at h3; omega
  · -- (1c) witnessG4 has no monotone square root (by Theorem 3)
    rintro ⟨f, hroot⟩
    have hg4 : IsStrictlyContractingToZero witnessG4 := by
      intro x hx; fin_cases x <;> simp_all [witnessG4]
    have hgap := ((contracting_step_gap_necessity hroot).2.2 hg4).2 ⟨3, by decide⟩ (by decide)
    change 2 ≤ 3 - 2 at hgap; omega
  · -- (2a) witnessSetRoot6FixedSwap² = witnessG6FixedSwap
    intro x; fin_cases x <;> rfl
  · -- (2b) witnessG6FixedSwap has no monotone square root (by Theorem 3 multi-basin bound at x = 2)
    rintro ⟨f, hroot⟩
    have hgap := (contracting_step_gap_necessity hroot).1 ⟨2, by decide⟩ (by decide) (by decide)
    change 2 ≤ 2 - 1 at hgap; omega
  · -- (3a) witnessG6StepGap passes step-gap
    intro x hx; fin_cases x <;> simp_all [witnessG6StepGap]
  · -- (3b) witnessG6StepGap possesses NO 1-Lipschitz Abel height
    rintro ⟨h, _, hlip, _, hpos⟩
    have h3 := hpos ⟨3, by decide⟩ (by decide)
    have h4 := hpos ⟨4, by decide⟩ (by decide)
    have h5 := hpos ⟨5, by decide⟩ (by decide)
    have hlip45 : h ⟨5, by decide⟩ ≤ h ⟨4, by decide⟩ + 1 := (hlip 4 (by decide)).2
    change h ⟨3, by decide⟩ = h ⟨1, by decide⟩ + 2 at h3
    change h ⟨4, by decide⟩ = h ⟨1, by decide⟩ + 2 at h4
    change h ⟨5, by decide⟩ = h ⟨3, by decide⟩ + 2 at h5
    omega
  · -- (3c) witnessG6StepGap has no monotone square root (by Theorem 4 + (3b))
    rintro ⟨f, hroot⟩
    have hg6 : IsStrictlyContractingToZero witnessG6StepGap := by
      intro x hx; fin_cases x <;> simp_all [witnessG6StepGap]
    obtain ⟨hf, habel⟩ := (discrete_abel_lipschitz_necessity (by decide : 0 < 6) hg6).1 f hroot
    have h3 := habel.2.2.2 ⟨3, by decide⟩ (by decide)
    have h4 := habel.2.2.2 ⟨4, by decide⟩ (by decide)
    have h5 := habel.2.2.2 ⟨5, by decide⟩ (by decide)
    have hlip45 : orbitHeight (by decide) hf ⟨5, by decide⟩ ≤
        orbitHeight (by decide) hf ⟨4, by decide⟩ + 1 := (habel.2.1 4 (by decide)).2
    have hw3 : witnessG6StepGap ⟨3, by decide⟩ = ⟨1, by decide⟩ := rfl
    have hw4 : witnessG6StepGap ⟨4, by decide⟩ = ⟨1, by decide⟩ := rfl
    have hw5 : witnessG6StepGap ⟨5, by decide⟩ = ⟨3, by decide⟩ := rfl
    rw [hw3] at h3; rw [hw4] at h4; rw [hw5] at h5
    omega
  · -- (4a) T_3 on Fin 7 passes 1-Lipschitz Abel via witnessAbelHeight7
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [witnessAbelHeight7]
    · intro x hx
      fin_cases x <;> revert hx <;> decide
    · intro x hx
      fin_cases x <;> revert hx <;> decide
  · -- (4b) T_3 on Fin 7 has no monotone square root (1-line corollary of Theorem 7!)
    intro hex
    have hdich := (truncated_shift_exact_dichotomy (by decide : 0 < 7) (by decide : 2 ≤ 2)
      (by decide : 1 ≤ 3)).mp hex
    rcases hdich with ⟨m, hm⟩ | hle <;> omega
  · -- (5a) witnessG8 passes 1-Lipschitz Abel via witnessAbelHeight8
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [witnessAbelHeight8]
    · intro x hx; fin_cases x <;> simp_all [witnessG8, witnessAbelHeight8]
    · intro x hx; fin_cases x <;> simp_all [witnessG8, witnessAbelHeight8]
  · -- (5b) witnessSetRoot8² = witnessG8
    intro x; fin_cases x <;> rfl
  · -- (5c) Pure structural order contradiction: witnessG8 has NO monotone square root!
    rintro ⟨f, hroot⟩
    have hg8 : IsStrictlyContractingToZero witnessG8 := by
      intro x hx; fin_cases x <;> simp_all [witnessG8]
    have hf : IsStrictlyContractingToZero f :=
      ((contracting_step_gap_necessity hroot).2.2 hg8).1
    have hff : ∀ x : Fin 8, f (f x) = witnessG8 x := by
      intro x
      calc f (f x) = (f ^ 2) x := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, pow_apply_succ, pow_one]
        _ = witnessG8 x := by rw [hroot]
    have hf7_le : (f ⟨7, by decide⟩).val ≤ 6 := by
      have := hf ⟨7, by decide⟩ (by decide); omega
    have h56 : f ⟨5, by decide⟩ < f ⟨6, by decide⟩ := by
      by_contra hge
      have hle : f ⟨6, by decide⟩ ≤ f ⟨5, by decide⟩ := not_lt.mp hge
      have hm := f.monotone hle
      rw [hff ⟨6, by decide⟩, hff ⟨5, by decide⟩] at hm
      change 3 ≤ 2 at hm; omega
    have h67 : f ⟨6, by decide⟩ < f ⟨7, by decide⟩ := by
      by_contra hge
      have hle : f ⟨7, by decide⟩ ≤ f ⟨6, by decide⟩ := not_lt.mp hge
      have hm := f.monotone hle
      rw [hff ⟨7, by decide⟩, hff ⟨6, by decide⟩] at hm
      change 4 ≤ 3 at hm; omega
    -- `f(5) < f(6) < f(7) ≤ 6` forces `f(5) ≤ 4`; meanwhile `f(f(5)) = 2` forces `f(5) ≥ 3`
    have hf5_le4 : (f ⟨5, by decide⟩).val ≤ 4 := by
      have h1 : (f ⟨5, by decide⟩).val < (f ⟨6, by decide⟩).val := h56
      have h2 : (f ⟨6, by decide⟩).val < (f ⟨7, by decide⟩).val := h67
      omega
    have hf5_ge3 : 3 ≤ (f ⟨5, by decide⟩).val := by
      have hff5 : (f (f ⟨5, by decide⟩)).val = 2 := by
        rw [hff ⟨5, by decide⟩]; rfl
      by_cases h0 : (f ⟨5, by decide⟩).val = 0
      · have heq : f ⟨5, by decide⟩ = ⟨0, by decide⟩ := Fin.ext h0
        rw [heq, strictlyContracting_zero (by decide) hf] at hff5
        simp at hff5
      · have hlt := hf (f ⟨5, by decide⟩) (Nat.pos_of_ne_zero h0)
        omega
    -- Only two possibilities: `f(5) = 3` or `f(5) = 4`
    have hcases : (f ⟨5, by decide⟩).val = 3 ∨ (f ⟨5, by decide⟩).val = 4 := by omega
    rcases hcases with hf5_eq3 | hf5_eq4
    · -- Case `f(5) = 3`: then `f(3) = 2`, so `f(4) ≤ 2` (since `f(f(4)) = 0`), forcing `f(6) ≥ 5`!
      have hf5_fin : f ⟨5, by decide⟩ = ⟨3, by decide⟩ := Fin.ext hf5_eq3
      have hf3 : f ⟨3, by decide⟩ = ⟨2, by decide⟩ := by
        rw [← hf5_fin, hff ⟨5, by decide⟩]; rfl
      have hf4_le2 : (f ⟨4, by decide⟩).val ≤ 2 := by
        by_contra hgt
        have h3le : (⟨3, by decide⟩ : Fin 8) ≤ f ⟨4, by decide⟩ := by
          change 3 ≤ (f ⟨4, by decide⟩).val; omega
        have hm := f.monotone h3le
        rw [hf3, hff ⟨4, by decide⟩] at hm
        change 2 ≤ 0 at hm; omega
      have hf6_ge5 : 5 ≤ (f ⟨6, by decide⟩).val := by
        by_contra hlt5
        have hle4 : f ⟨6, by decide⟩ ≤ ⟨4, by decide⟩ := by
          change (f ⟨6, by decide⟩).val ≤ 4; omega
        have hm := f.monotone hle4
        rw [hff ⟨6, by decide⟩] at hm
        have hval : 3 ≤ (f ⟨4, by decide⟩).val := hm
        omega
      -- Now `5 ≤ f(6) < f(7) ≤ 6` forces `f(6) = 5` and `f(7) = 6`, giving `4 = f(f(7)) = f(6) = 5`!
      have hf6_eq5 : f ⟨6, by decide⟩ = ⟨5, by decide⟩ := by
        have h2 : (f ⟨6, by decide⟩).val < (f ⟨7, by decide⟩).val := h67
        exact Fin.ext (by change (f ⟨6, by decide⟩).val = 5; omega)
      have hf7_eq6 : f ⟨7, by decide⟩ = ⟨6, by decide⟩ := by
        have h2 : (f ⟨6, by decide⟩).val < (f ⟨7, by decide⟩).val := h67
        exact Fin.ext (by change (f ⟨7, by decide⟩).val = 6; omega)
      have hcontra := hff ⟨7, by decide⟩
      rw [hf7_eq6, hf6_eq5] at hcontra
      have hval : 5 = 4 := congrArg Fin.val hcontra
      omega
    · -- Case `f(5) = 4`: `4 = f(5) < f(6) < f(7) ≤ 6` forces `f(6) = 5`, giving `3 = f(f(6)) = f(5) = 4`!
      have hf5_fin : f ⟨5, by decide⟩ = ⟨4, by decide⟩ := Fin.ext hf5_eq4
      have hf6_eq5 : f ⟨6, by decide⟩ = ⟨5, by decide⟩ := by
        have h1 : (f ⟨5, by decide⟩).val < (f ⟨6, by decide⟩).val := h56
        have h2 : (f ⟨6, by decide⟩).val < (f ⟨7, by decide⟩).val := h67
        exact Fin.ext (by change (f ⟨6, by decide⟩).val = 5; omega)
      have hcontra := hff ⟨6, by decide⟩
      rw [hf6_eq5, hf5_fin] at hcontra
      have hval : 4 = 3 := congrArg Fin.val hcontra
      omega

/-! ============================================================================
    SECTION 6: THEOREM 9 (GALOIS ADJOINT DUALITY & RIGHT-SHIFT DICHOTOMY)
    ============================================================================ -/

/-- Upper (right) Galois adjoint `f⁺(y) := max { x ∈ Fin n | f(x) ≤ y }` for any `f ∈ 𝒪_n`
    fixing `0`. -/
def rightAdjoint {n : ℕ} (hn : 0 < n) (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩) : On n where
  toFun y := (Finset.univ.filter (fun x : Fin n => f x ≤ y)).max'
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0]; exact Nat.zero_le _⟩⟩
  monotone' y₁ y₂ hy := by
    apply Finset.max'_le
    intro x hx
    exact Finset.le_max' (Finset.univ.filter (fun z : Fin n => f z ≤ y₂)) x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hx).2 hy⟩)

/-- Mathlib `GaloisConnection` between `f` and its right adjoint `rightAdjoint hn f hf0`. -/
theorem galoisConnection_rightAdjoint {n : ℕ} (hn : 0 < n) (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩) :
    GaloisConnection f (rightAdjoint hn f hf0) := by
  intro x y
  constructor
  · intro hfx
    exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩)
  · intro hx
    have hmem := Finset.max'_mem (Finset.univ.filter (fun z : Fin n => f z ≤ y))
      ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0]; exact Nat.zero_le _⟩⟩
    exact le_trans (f.monotone hx) (Finset.mem_filter.mp hmem).2

/-- The right adjoint of a `0`-fixing map always fixes the top element `n - 1`. -/
theorem rightAdjoint_top {n : ℕ} (hn : 0 < n) (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩) :
    rightAdjoint hn f hf0 ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  apply le_antisymm
  · change (rightAdjoint hn f hf0 ⟨n - 1, by omega⟩).val ≤ n - 1; omega
  · exact (galoisConnection_rightAdjoint hn f hf0 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩).mp
      (by change (f ⟨n - 1, by omega⟩).val ≤ n - 1; omega)

/-- Lower (left) Galois adjoint `u⁻(x) := min { y ∈ Fin n | x ≤ u(y) }` for any `u ∈ 𝒪_n`
    fixing `n - 1`. -/
def leftAdjoint {n : ℕ} (hn : 0 < n) (u : On n) (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    On n where
  toFun x := (Finset.univ.filter (fun y : Fin n => x ≤ u y)).min'
    ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hu1]; change x.val ≤ n - 1; omega⟩⟩
  monotone' x₁ x₂ hx := by
    apply Finset.le_min'
    intro y hy
    exact Finset.min'_le (Finset.univ.filter (fun z : Fin n => x₁ ≤ u z)) y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hx (Finset.mem_filter.mp hy).2⟩)

/-- Mathlib `GaloisConnection` between `leftAdjoint hn u hu1` and `u`. -/
theorem galoisConnection_leftAdjoint {n : ℕ} (hn : 0 < n) (u : On n)
    (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    GaloisConnection (leftAdjoint hn u hu1) u := by
  intro x y
  constructor
  · intro hly
    have hmem := Finset.min'_mem (Finset.univ.filter (fun z : Fin n => x ≤ u z))
      ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hu1]; change x.val ≤ n - 1; omega⟩⟩
    exact le_trans (Finset.mem_filter.mp hmem).2 (u.monotone hly)
  · intro hxu
    exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩)

/-- The left adjoint of an `(n - 1)`-fixing map always fixes `0`. -/
theorem leftAdjoint_zero {n : ℕ} (hn : 0 < n) (u : On n)
    (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    leftAdjoint hn u hu1 ⟨0, hn⟩ = ⟨0, hn⟩ := by
  apply le_antisymm
  · exact (galoisConnection_leftAdjoint hn u hu1 ⟨0, hn⟩ ⟨0, hn⟩).mpr (Nat.zero_le _)
  · exact Nat.zero_le _

/-- Mutual inverse identity `leftAdjoint (rightAdjoint f) = f` via `GaloisConnection.l_unique`. -/
theorem leftAdjoint_rightAdjoint {n : ℕ} (hn : 0 < n) (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩) :
    leftAdjoint hn (rightAdjoint hn f hf0) (rightAdjoint_top hn f hf0) = f := by
  ext x
  exact congrArg Fin.val ((galoisConnection_leftAdjoint hn (rightAdjoint hn f hf0)
    (rightAdjoint_top hn f hf0)).l_unique (galoisConnection_rightAdjoint hn f hf0) (fun _ => rfl))

/-- Mutual inverse identity `rightAdjoint (leftAdjoint u) = u` via `GaloisConnection.u_unique`. -/
theorem rightAdjoint_leftAdjoint {n : ℕ} (hn : 0 < n) (u : On n)
    (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    rightAdjoint hn (leftAdjoint hn u hu1) (leftAdjoint_zero hn u hu1) = u := by
  ext y
  exact congrArg Fin.val ((galoisConnection_rightAdjoint hn (leftAdjoint hn u hu1)
    (leftAdjoint_zero hn u hu1)).u_unique (galoisConnection_leftAdjoint hn u hu1) (fun _ => rfl))

/-- Powers preserve fixed points (`0` and `n - 1`). -/
theorem pow_fix_of_fix {n : ℕ} {f : On n} {p : Fin n} (hp : f p = p) :
    ∀ k : ℕ, (f ^ k) p = p := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_apply_succ, ih, hp]

/-- Galois connection is preserved under all `k`-th iterates: `f ⊣ u → f^k ⊣ u^k`. -/
theorem galoisConnection_pow {n : ℕ} {f u : On n} (gc : GaloisConnection f u) :
    ∀ k : ℕ, GaloisConnection (fun x => (f ^ k) x) (fun y => (u ^ k) y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, one_apply_on]
  | succ k ih =>
    intro x y
    dsimp only
    rw [pow_apply_succ, pow_apply_succ_right]
    exact (gc ((f ^ k) x) y).trans (ih x (u y))

/-- Power homomorphism for right adjoints: `(f ^ k)⁺ = (f⁺) ^ k`. -/
theorem rightAdjoint_pow {n : ℕ} (hn : 0 < n) (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩) (k : ℕ) :
    rightAdjoint hn (f ^ k) (pow_fix_of_fix hf0 k) = (rightAdjoint hn f hf0) ^ k := by
  ext y
  have hgc1 := galoisConnection_rightAdjoint hn (f ^ k) (pow_fix_of_fix hf0 k)
  have hgc2 := galoisConnection_pow (galoisConnection_rightAdjoint hn f hf0) k
  exact congrArg Fin.val (hgc1.u_unique hgc2 (fun _ => rfl))

/-- Power homomorphism for left adjoints: `(u ^ k)⁻ = (u⁻) ^ k`. -/
theorem leftAdjoint_pow {n : ℕ} (hn : 0 < n) (u : On n)
    (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) (k : ℕ) :
    leftAdjoint hn (u ^ k) (pow_fix_of_fix hu1 k) = (leftAdjoint hn u hu1) ^ k := by
  ext x
  have hgc1 := galoisConnection_leftAdjoint hn (u ^ k) (pow_fix_of_fix hu1 k)
  have hgc2 := galoisConnection_pow (galoisConnection_leftAdjoint hn u hu1) k
  exact congrArg Fin.val (hgc1.l_unique hgc2 (fun _ => rfl))

/-- Truncated right shift `R_s(x) = min(n - 1, x + s)` on `Fin n` (`n ≥ 1`). -/
def truncatedRightShift (n : ℕ) (hn : 0 < n) (s : ℕ) : On n where
  toFun x := ⟨min (n - 1) (x.val + s), by omega⟩
  monotone' a b hab := by
    change min (n - 1) (a.val + s) ≤ min (n - 1) (b.val + s)
    have : a.val ≤ b.val := hab
    omega

/-- Exact Mathlib `GaloisConnection` between left shift `T_s` and right shift `R_s`. -/
theorem galoisConnection_shifts (n : ℕ) (hn : 0 < n) (s : ℕ) :
    GaloisConnection (truncatedLeftShift n hn s) (truncatedRightShift n hn s) := by
  intro x y
  change x.val - s ≤ y.val ↔ x.val ≤ min (n - 1) (y.val + s)
  have hx := x.isLt; have hy := y.isLt
  omega

/-- **THEOREM 9 (`galois_adjoint_root_duality`)**:
    1. Right/left Galois adjoints via Mathlib `GaloisConnection` form a mutual-inverse bijection
       between `0`-fixing and `(n - 1)`-fixing monotone maps in `𝒪_n`, commuting with all `k`-th
       iterates: `(f ^ k)⁺ = (f⁺) ^ k` and `(u ^ k)⁻ = (u⁻) ^ k`.
    2. `T_s ⊣ R_s` (`rightAdjoint T_s = R_s`), transferring Theorem 7 to yield the **exact
       divisibility–capacity phase transition for truncated right shifts `R_s(x) = min(n - 1, x + s)`**:
       For all `n ≥ 1`, `k ≥ 2`, `s ≥ 1`,
       `(∃ u : Fin n →o Fin n, u ^ k = R_s) ↔ k ∣ s ∨ n ≤ s + k * (s / k) + 1`. -/
theorem galois_adjoint_root_duality {n : ℕ} (hn : 0 < n) {k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (∀ (f : On n) (hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩),
      GaloisConnection f (rightAdjoint hn f hf0) ∧
      leftAdjoint hn (rightAdjoint hn f hf0) (rightAdjoint_top hn f hf0) = f ∧
      rightAdjoint hn (f ^ k) (pow_fix_of_fix hf0 k) = (rightAdjoint hn f hf0) ^ k) ∧
    (∀ (u : On n) (hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩),
      GaloisConnection (leftAdjoint hn u hu1) u ∧
      rightAdjoint hn (leftAdjoint hn u hu1) (leftAdjoint_zero hn u hu1) = u ∧
      leftAdjoint hn (u ^ k) (pow_fix_of_fix hu1 k) = (leftAdjoint hn u hu1) ^ k) ∧
    (rightAdjoint hn (truncatedLeftShift n hn s) (by ext; change 0 - s = 0; omega) =
      truncatedRightShift n hn s) ∧
    ((∃ u : On n, u ^ k = truncatedRightShift n hn s) ↔
      k ∣ s ∨ n ≤ s + k * (s / k) + 1) := by
  have hTs0 : truncatedLeftShift n hn s ⟨0, hn⟩ = ⟨0, hn⟩ := by ext; change 0 - s = 0; omega
  have hRs1 : truncatedRightShift n hn s ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    ext; change min (n - 1) (n - 1 + s) = n - 1; omega
  have hR_adj : rightAdjoint hn (truncatedLeftShift n hn s) hTs0 = truncatedRightShift n hn s := by
    ext y
    exact congrArg Fin.val
      ((galoisConnection_rightAdjoint hn (truncatedLeftShift n hn s) hTs0).u_unique
        (galoisConnection_shifts n hn s) (fun _ => rfl))
  have hL_adj : leftAdjoint hn (truncatedRightShift n hn s) hRs1 = truncatedLeftShift n hn s := by
    ext x
    exact congrArg Fin.val
      ((galoisConnection_leftAdjoint hn (truncatedRightShift n hn s) hRs1).l_unique
        (galoisConnection_shifts n hn s) (fun _ => rfl))
  refine ⟨?_, ?_, hR_adj, ?_⟩
  · intro f hf0
    exact ⟨galoisConnection_rightAdjoint hn f hf0,
      leftAdjoint_rightAdjoint hn f hf0,
      rightAdjoint_pow hn f hf0 k⟩
  · intro u hu1
    exact ⟨galoisConnection_leftAdjoint hn u hu1,
      rightAdjoint_leftAdjoint hn u hu1,
      leftAdjoint_pow hn u hu1 k⟩
  · rw [← truncated_shift_exact_dichotomy hn hk hs]
    constructor
    · rintro ⟨u, hroot⟩
      have hu1 : u ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ :=
        root_fixes_fixed_points (by omega : 1 ≤ k) hroot hRs1
      refine ⟨leftAdjoint hn u hu1, ?_⟩
      rw [← leftAdjoint_pow hn u hu1 k]
      have heq : leftAdjoint hn (u ^ k) (pow_fix_of_fix hu1 k) =
          leftAdjoint hn (truncatedRightShift n hn s) hRs1 := by
        simp only [hroot]
      rw [heq, hL_adj]
    · rintro ⟨f, hroot⟩
      have hf0 : f ⟨0, hn⟩ = ⟨0, hn⟩ :=
        root_fixes_fixed_points (by omega : 1 ≤ k) hroot hTs0
      refine ⟨rightAdjoint hn f hf0, ?_⟩
      rw [← rightAdjoint_pow hn f hf0 k]
      have heq : rightAdjoint hn (f ^ k) (pow_fix_of_fix hf0 k) =
          rightAdjoint hn (truncatedLeftShift n hn s) hTs0 := by
        simp only [hroot]
      rw [heq, hR_adj]


/-! ============================================================================
    SECTION 7: NATIVE MATHLIB4 `OrderDual` CONJUGATION DUALITY & SEPARATION
               FROM `GaloisConnection` ADJUNCTION
    ============================================================================ -/

/-- Underlying coordinate reversal `x ↦ n - 1 - x` on `Fin n`. -/
def revCoord {n : ℕ} (x : Fin n) : Fin n :=
  ⟨n - 1 - x.val, by omega⟩

theorem revCoord_invol {n : ℕ} (x : Fin n) : revCoord (revCoord x) = x := by
  apply Fin.ext
  change n - 1 - (n - 1 - x.val) = x.val
  omega

/-- Canonical Mathlib `OrderIso` reversing the finite chain `Fin n ≃o (Fin n)ᵒᵈ`. -/
def revFinEquiv (n : ℕ) : Fin n ≃o (Fin n)ᵒᵈ where
  toFun x := OrderDual.toDual (revCoord x)
  invFun y := revCoord (OrderDual.ofDual y)
  left_inv x := revCoord_invol x
  right_inv y := by
    apply OrderDual.ofDual_inj.mp
    exact revCoord_invol (OrderDual.ofDual y)
  map_rel_iff' {a b} := by
    change n - 1 - b.val ≤ n - 1 - a.val ↔ a.val ≤ b.val
    have ha := a.isLt; have hb := b.isLt
    omega

/-- Covariant order-reversal conjugation on `𝒪_n = Fin n →o Fin n` built via Mathlib `OrderHom.dual`. -/
def conjDual {n : ℕ} (f : On n) : On n :=
  let e : Fin n ≃o (Fin n)ᵒᵈ := revFinEquiv n
  (e.symm : (Fin n)ᵒᵈ →o Fin n).comp (f.dual.comp (e : Fin n →o (Fin n)ᵒᵈ))

theorem conjDual_apply {n : ℕ} (f : On n) (x : Fin n) :
    conjDual f x = revCoord (f (revCoord x)) := rfl

theorem conjDual_involutive {n : ℕ} (f : On n) : conjDual (conjDual f) = f := by
  ext x
  simp only [conjDual_apply, revCoord_invol]

theorem conjDual_one (n : ℕ) : conjDual (1 : On n) = 1 := by
  ext x
  simp only [conjDual_apply, one_apply_on, revCoord_invol]

theorem conjDual_mul {n : ℕ} (f g : On n) : conjDual (f * g) = conjDual f * conjDual g := by
  ext x
  change (revCoord (f (g (revCoord x)))).val =
    (revCoord (f (revCoord (revCoord (g (revCoord x)))))).val
  rw [revCoord_invol]

theorem conjDual_pow {n : ℕ} (f : On n) (k : ℕ) : conjDual (f ^ k) = (conjDual f) ^ k := by
  induction k with
  | zero => exact conjDual_one n
  | succ k ih =>
    rw [pow_succ, pow_succ, conjDual_mul, ih]

/-- `OrderDual` conjugation maps `LeftHalfBasin` bijectively to `RightHalfBasin`. -/
theorem conjDual_leftHalfBasin_iff {n : ℕ} (g : On n) (p x : Fin n) :
    LeftHalfBasin g p x ↔ RightHalfBasin (conjDual g) (revCoord p) (revCoord x) := by
  constructor
  · rintro ⟨hxp, t, ht⟩
    refine ⟨?_, t, ?_⟩
    · change n - 1 - p.val ≤ n - 1 - x.val
      have hp := p.isLt; have hx := x.isLt; have hle : x.val ≤ p.val := hxp
      omega
    · rw [← conjDual_pow, conjDual_apply, revCoord_invol, ht]
  · rintro ⟨hpx, t, ht⟩
    refine ⟨?_, t, ?_⟩
    · change x.val ≤ p.val
      have hp := p.isLt; have hx := x.isLt; have hle : n - 1 - p.val ≤ n - 1 - x.val := hpx
      omega
    · rw [← conjDual_pow, conjDual_apply, revCoord_invol] at ht
      have h := congrArg revCoord ht
      rw [revCoord_invol, revCoord_invol] at h
      exact h

/-- `OrderDual` conjugation maps the truncated left shift `T_s` identically to `R_s`. -/
theorem conjDual_truncatedLeftShift (n : ℕ) (hn : 0 < n) (s : ℕ) :
    conjDual (truncatedLeftShift n hn s) = truncatedRightShift n hn s := by
  ext x
  change n - 1 - (n - 1 - x.val - s) = min (n - 1) (x.val + s)
  have hx := x.isLt
  omega

/-- Minimal witness `f = (0, 1, 1)` on `Fin 3` separating `GaloisConnection` right adjunction
    (`rightAdjoint f = (0, 2, 2)`) from `OrderDual` conjugation (`conjDual f = (1, 1, 2)`). -/
def witnessGaloisVsDual : On 3 where
  toFun x := match x.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  monotone' a b hab := by
    have ha := a.isLt; have hb := b.isLt; have hle : a.val ≤ b.val := hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- **Order-Dual Conjugation vs. Galois Adjunction Theorem (`orderDual_vs_galois_duality`)**:
    1. `conjDual` via Mathlib `OrderDual` is a covariant monoid involution on `𝒪_n` swapping
       `LeftHalfBasin` and `RightHalfBasin` and sending `T_s ↦ R_s`;
    2. `GaloisConnection` right adjunction and `OrderDual` conjugation are **strictly distinct
       dualities** on `𝒪_n` (`rightAdjoint witnessGaloisVsDual ≠ conjDual witnessGaloisVsDual`),
       even though both agree on the truncated shift family (`rightAdjoint T_s = conjDual T_s = R_s`). -/
theorem orderDual_vs_galois_duality {n : ℕ} (hn : 0 < n) (s : ℕ) :
    (∀ f : On n, conjDual (conjDual f) = f) ∧
    (∀ (f : On n) (k : ℕ), conjDual (f ^ k) = (conjDual f) ^ k) ∧
    (conjDual (truncatedLeftShift n hn s) = truncatedRightShift n hn s) ∧
    (rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ≠ conjDual witnessGaloisVsDual) := by
  refine ⟨conjDual_involutive, conjDual_pow, conjDual_truncatedLeftShift n hn s, ?_⟩
  intro hEq
  have h0 := congrArg (fun u : On 3 => (u ⟨0, by decide⟩).val) hEq
  have hR : (rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩).val = 0 := by
    have hle : rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩ ≤ ⟨0, by decide⟩ := by
      by_contra hgt
      have h1le : (⟨1, by decide⟩ : Fin 3) ≤ rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩ := by
        change 1 ≤ (rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩).val
        have : ¬ (rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩).val ≤ 0 := hgt
        omega
      have hgc := (galoisConnection_rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl
        ⟨1, by decide⟩ ⟨0, by decide⟩).mpr h1le
      change 1 ≤ 0 at hgc
      omega
    have hval : (rightAdjoint (by decide : 0 < 3) witnessGaloisVsDual rfl ⟨0, by decide⟩).val ≤ 0 := hle
    omega
  have hD : (conjDual witnessGaloisVsDual ⟨0, by decide⟩).val = 1 := rfl
  omega

end MonotoneIterativeRootsV4

end
