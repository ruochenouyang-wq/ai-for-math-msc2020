module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Positive Association, Eventual Stochastic Monotonicity of Reversible Markov Chains & Poset Obstructions

Unified Lean 4 + Mathlib (`v4.37.0-rc1`) formalization for **Case `60-1` (`60J10 + 60E15 → 06A07`)**
under the v4.0 acceptance and verification standard.

## Overview of Main Results
- **Section 1 (M1 — Monotone Cone Geometry & Numerical Semigroup of Monotone Powers)**:
  Using Mathlib `PartialOrder (Fin n)`, `Matrix (Fin n) (Fin n) F`, `Finset.sum`, and arbitrary
  Archimedean linearly ordered fields `[Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]`,
  proves `monotone_upset_decomp_and_pa_iff_upset_pa` (bottom-peeling upset decomposition,
  `IsPA P pi ↔ IsUpsetPA P pi`, and `IsStochMonotone P M ↔ ∀ f, IsMonotone P f → IsMonotone P (M *ᵥ f)`)
  and `monotone_powers_semigroup`.
- **Section 2 (M2 — Necessary Order Geometry & Top-Peeling Strict Covariance)**:
  Proves `pa_unique_top_and_bottom` (every full-support PA finite poset has unique top & bottom)
  and `pa_strictly_increasing_strict_cov` (`Cov_π(v, 1_U) > 0` for strictly increasing `v` and
  nonempty proper upset `U`).
- **Section 3 (M3 — Main Exact Biconditional & Real Spectral-Theorem Bridge)**:
  Proves `eventual_monotonicity_iff_pa` over arbitrary Archimedean linearly ordered fields for all
  non-antichain finite posets, PLUS the real spectral-theorem bridge
  `reversible_real_spectral_hasSubdominantMode` over `ℝ` via Mathlib's
  `Matrix.IsHermitian.spectral_theorem`.
- **Section 4 (M4 — Exact `C_3` Numerical Semigroup `⟨2, 5⟩`)**:
  `c3_numerical_semigroup_2_5` (`IsStochMonotone c3Poset (P_C3 ^ k) ↔ k = 2 ∨ 4 ≤ k`, Frobenius
  number `3`).
- **Section 5 (M5 — Never-Monotone Reversible Chains on `M_3` and `N_5`)**:
  `m3_diamond_never_monotone` and `n5_pentagon_never_monotone`.
- **Section 6 (M6 — Non-Distributive `M_3 ⊕ 1` Uniform-PA Recovery)**:
  `m3_plus_top_restores_uniform_pa` (non-distributive, yet uniform PA holds and forces universal
  eventual monotonicity).
- **Section 7 (M7 — Distributive Non-FKG `B_2` & Antichain Boundaries)**:
  `b2_non_fkg_and_antichain_boundaries`.
-/

@[expose] public section

namespace EventualStochMonotonePA

open Matrix Finset

/-! ## Section 1 (M1): Poset & Markov Definitions, Upset Decomposition & Monotone-Power Semigroup -/

section CoreDefinitions

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Upper set (upset) predicate for an explicit Mathlib `PartialOrder (Fin n)`. -/
def IsUpset {n : ℕ} (P : PartialOrder (Fin n)) (U : Fin n → Prop) : Prop :=
  ∀ x y : Fin n, P.le x y → U x → U y

/-- A finite poset is non-antichain iff it has at least one strict relation `x < y`. -/
def IsNonAntichain {n : ℕ} (P : PartialOrder (Fin n)) : Prop :=
  ∃ x y : Fin n, P.le x y ∧ x ≠ y

/-- Monotone (order-preserving) function on `(Fin n, P)`. -/
def IsMonotone {n : ℕ} (P : PartialOrder (Fin n)) (f : Fin n → F) : Prop :=
  ∀ x y : Fin n, P.le x y → f x ≤ f y

/-- Strictly increasing function on `(Fin n, P)`. -/
def IsStrictlyInc {n : ℕ} (P : PartialOrder (Fin n)) (f : Fin n → F) : Prop :=
  ∀ x y : Fin n, P.le x y → x ≠ y → f x < f y

/-- Helper constructor for explicit `PartialOrder (Fin n)` with clean reducibility and `lt`. -/
@[instance_reducible]
def mkFinPoset {n : ℕ} (r : Fin n → Fin n → Prop)
    (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z)
    (ha : ∀ x y, r x y → r y x → x = y) : PartialOrder (Fin n) where
  le := r
  lt a b := r a b ∧ ¬ r b a
  le_refl := hr
  le_trans := ht
  le_antisymm := ha
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Indicator function `1_U : Fin n → F` of a predicate `U`. -/
noncomputable def ind {n : ℕ} (U : Fin n → Prop) (x : Fin n) : F :=
  letI := Classical.propDecidable (U x)
  if U x then 1 else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma ind_pos {n : ℕ} {U : Fin n → Prop} {x : Fin n} (hx : U x) : (ind U x : F) = 1 := by
  unfold ind; simp only [hx, ↓reduceIte]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma ind_neg {n : ℕ} {U : Fin n → Prop} {x : Fin n} (hx : ¬ U x) : (ind U x : F) = 0 := by
  unfold ind; simp only [hx, ↓reduceIte]

lemma ind_monotone_of_upset {n : ℕ} {P : PartialOrder (Fin n)} {U : Fin n → Prop} (hU : IsUpset P U) :
    IsMonotone (F := F) P (ind U) := by
  intro x y hxy; unfold ind
  by_cases hx : U x
  · have hy := hU x y hxy hx; simp only [hx, hy, ↓reduceIte, le_refl]
  · by_cases hy : U y
    · simp only [hx, hy, ↓reduceIte]; exact zero_le_one
    · simp only [hx, hy, ↓reduceIte, le_refl]

/-- Full-support probability distribution `pi : Fin n → F`. -/
def IsFullSupportProb {n : ℕ} (pi : Fin n → F) : Prop :=
  (∀ x : Fin n, 0 < pi x) ∧ (∑ x : Fin n, pi x) = 1

/-- Expectation `E_pi[f]`. -/
def expect {n : ℕ} (pi f : Fin n → F) : F :=
  ∑ x : Fin n, pi x * f x

/-- Covariance `Cov_pi(f, g) = E_pi[f g] - E_pi[f] E_pi[g]`. -/
def cov {n : ℕ} (pi f g : Fin n → F) : F :=
  expect pi (fun x => f x * g x) - expect pi f * expect pi g

/-- Squared `L²(pi)` norm `‖v‖²_{L²(pi)} = E_pi[v²]`. -/
def l2NormSq {n : ℕ} (pi v : Fin n → F) : F :=
  expect pi (fun x => v x * v x)

/-- Positive association (PA): `Cov_pi(f, g) ≥ 0` for all monotone `f, g`. -/
def IsPA {n : ℕ} (P : PartialOrder (Fin n)) (pi : Fin n → F) : Prop :=
  ∀ f g : Fin n → F, IsMonotone P f → IsMonotone P g → 0 ≤ cov pi f g

/-- Upset positive association: `Cov_pi(1_U, 1_V) ≥ 0` for all upsets `U, V`. -/
def IsUpsetPA {n : ℕ} (P : PartialOrder (Fin n)) (pi : Fin n → F) : Prop :=
  ∀ U V : Fin n → Prop, IsUpset P U → IsUpset P V → 0 ≤ cov pi (ind U) (ind V)

/-- Row-stochastic matrix `M : Matrix (Fin n) (Fin n) F`. -/
def IsStochastic {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i j : Fin n, 0 ≤ M i j) ∧ ∀ i : Fin n, (∑ j : Fin n, M i j) = 1

/-- Entrywise strictly positive matrix. -/
def IsStrictlyPos {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, 0 < M i j

/-- Detailed balance (`pi`-reversibility): `pi i * M i j = pi j * M j i`. -/
def IsReversible {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (pi : Fin n → F) : Prop :=
  ∀ i j : Fin n, pi i * M i j = pi j * M j i

/-- Stochastic monotonicity of a matrix `M` on `(Fin n, P)`. -/
def IsStochMonotone {n : ℕ} (P : PartialOrder (Fin n)) (M : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ U : Fin n → Prop, IsUpset P U → IsMonotone P (M.mulVec (ind U))

/-- Subdominant spectral mode specification for `(M, pi)` on `(Fin n, P)` over any ordered field `F`:
`M^k(i,j) = pi j + lam2^k * v2 i * pi j * v2 j / ‖v2‖² + R_k(i,j)` with `0 < lam2 < 1`,
`0 ≤ rho < lam2`, `|R_k(i,j)| ≤ C * rho^k`, and `v2` strictly increasing, mean-zero, nonzero norm. -/
def HasSubdominantMode {n : ℕ} (P : PartialOrder (Fin n)) (M : Matrix (Fin n) (Fin n) F)
    (pi : Fin n → F) : Prop :=
  ∃ (lam2 rho C : F) (v2 : Fin n → F),
    0 < lam2 ∧ lam2 < 1 ∧ 0 ≤ rho ∧ rho < lam2 ∧ 0 ≤ C ∧
    IsStrictlyInc P v2 ∧ expect pi v2 = 0 ∧ 0 < l2NormSq pi v2 ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ i j : Fin n,
      let main := pi j + lam2 ^ k * (v2 i * (pi j * v2 j) / l2NormSq pi v2);
      let err := (M ^ k) i j - main;
      -(C * rho ^ k) ≤ err ∧ err ≤ C * rho ^ k)

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma expect_add {n : ℕ} (pi f g : Fin n → F) :
    expect pi (fun x => f x + g x) = expect pi f + expect pi g := by
  unfold expect; simp_rw [mul_add, Finset.sum_add_distrib]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma expect_mul_left {n : ℕ} (pi : Fin n → F) (c : F) (f : Fin n → F) :
    expect pi (fun x => c * f x) = c * expect pi f := by
  unfold expect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma expect_const {n : ℕ} {pi : Fin n → F} (hsum : (∑ x : Fin n, pi x) = 1) (c : F) :
    expect pi (fun _ => c) = c := by
  unfold expect; rw [← Finset.sum_mul, hsum, one_mul]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_comm {n : ℕ} (pi f g : Fin n → F) : cov pi f g = cov pi g f := by
  unfold cov; congr 1
  · unfold expect; apply Finset.sum_congr rfl; intro x _; ring
  · ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_const_left {n : ℕ} {pi : Fin n → F} (hsum : (∑ x : Fin n, pi x) = 1) (c : F) (g : Fin n → F) :
    cov pi (fun _ => c) g = 0 := by
  unfold cov; rw [expect_mul_left, expect_const hsum, sub_self]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_add_left {n : ℕ} (pi f1 f2 g : Fin n → F) :
    cov pi (fun x => f1 x + f2 x) g = cov pi f1 g + cov pi f2 g := by
  unfold cov
  have h1 : expect pi (fun x => (f1 x + f2 x) * g x) =
      expect pi (fun x => f1 x * g x) + expect pi (fun x => f2 x * g x) := by
    rw [← expect_add]; unfold expect; apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, expect_add]; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_scale_left {n : ℕ} (pi : Fin n → F) (c : F) (f g : Fin n → F) :
    cov pi (fun x => c * f x) g = c * cov pi f g := by
  unfold cov
  have h1 : expect pi (fun x => c * f x * g x) = c * expect pi (fun x => f x * g x) := by
    rw [← expect_mul_left]; unfold expect; apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, expect_mul_left]; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_shift_left {n : ℕ} {pi : Fin n → F} (hsum : (∑ x : Fin n, pi x) = 1) (c : F) (f g : Fin n → F) :
    cov pi (fun x => c + f x) g = cov pi f g := by
  rw [cov_add_left, cov_const_left hsum, zero_add]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_eq_expect_of_mean_zero {n : ℕ} {pi v g : Fin n → F} (hmean : expect pi v = 0) :
    cov pi v g = expect pi (fun x => v x * g x) := by
  unfold cov; rw [hmean, zero_mul, sub_zero]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma cov_sum_left {n m : ℕ} (pi : Fin n → F) (w : Fin m → F) (h : Fin m → Fin n → F) (g : Fin n → F) :
    cov pi (fun x => ∑ r : Fin m, w r * h r x) g = ∑ r : Fin m, w r * cov pi (h r) g := by
  induction m with
  | zero => unfold cov expect; simp
  | succ m ih =>
    have hstep : (fun x : Fin n => ∑ r : Fin (m + 1), w r * h r x) =
        fun x => (∑ r : Fin m, w r.castSucc * h r.castSucc x) + w (Fin.last m) * h (Fin.last m) x := by
      funext x; exact Fin.sum_univ_castSucc _
    rw [hstep, cov_add_left, cov_scale_left, ih, Fin.sum_univ_castSucc]

omit [IsStrictOrderedRing F] in
lemma mulVec_const_of_stoch {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsStochastic M) (c : F) (i : Fin n) :
    M.mulVec (fun _ => c) i = c := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_mul, hM.2 i, one_mul]

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma mulVec_sum {n m : ℕ} (M : Matrix (Fin n) (Fin n) F) (w : Fin m → F)
    (h : Fin m → Fin n → F) (i : Fin n) :
    M.mulVec (fun j => ∑ r : Fin m, w r * h r j) i = ∑ r : Fin m, w r * M.mulVec (h r) i := by
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro j _; ring

/-- **Main Theorem M1a (`monotone_upset_decomp_and_pa_iff_upset_pa`)**:
For every finite poset `(Fin n, P)` (`n ≥ 1`) over any linearly ordered field `F`:
1. Every monotone function `f : Fin n → F` admits a finite positive upset-indicator decomposition
   `f x = c + ∑ r : Fin m, w r * ind (U r) x` with `w r > 0` and `IsUpset P (U r)`.
2. `IsPA P pi ↔ IsUpsetPA P pi` for any normalized weights `∑ x, pi x = 1`.
3. `IsStochMonotone P M ↔ ∀ f, IsMonotone P f → IsMonotone P (M.mulVec f)` for any stochastic `M`. -/
theorem monotone_upset_decomp_and_pa_iff_upset_pa {n : ℕ} (hn : 1 ≤ n) (P : PartialOrder (Fin n)) :
    (∀ f : Fin n → F, IsMonotone P f →
      ∃ (c : F) (m : ℕ) (w : Fin m → F) (U : Fin m → Fin n → Prop),
        (∀ r, 0 < w r) ∧
        (∀ r, IsUpset P (U r)) ∧
        (∀ x, f x = c + ∑ r : Fin m, w r * ind (U r) x)) ∧
    (∀ pi : Fin n → F, (∑ x : Fin n, pi x) = 1 → (IsPA P pi ↔ IsUpsetPA P pi)) ∧
    (∀ M : Matrix (Fin n) (Fin n) F, IsStochastic M →
      (IsStochMonotone P M ↔ ∀ f : Fin n → F, IsMonotone P f → IsMonotone P (M.mulVec f))) := by
  classical
  have hdecomp : ∀ f : Fin n → F, IsMonotone P f →
      ∃ (c : F) (m : ℕ) (w : Fin m → F) (U : Fin m → Fin n → Prop),
        (∀ r, 0 < w r) ∧
        (∀ r, IsUpset P (U r)) ∧
        (∀ x, f x = c + ∑ r : Fin m, w r * ind (U r) x) := by
    have hpeel : ∀ (k : ℕ) (c : F) (f : Fin n → F),
        IsMonotone P f →
        (∀ x, c ≤ f x) →
        (Finset.univ.filter fun x : Fin n => c < f x).card ≤ k →
        ∃ (m : ℕ) (w : Fin m → F) (U : Fin m → Fin n → Prop),
          (∀ r, 0 < w r) ∧
          (∀ r, IsUpset P (U r)) ∧
          (∀ x, f x = c + ∑ r : Fin m, w r * ind (U r) x) := by
      intro k; induction k with
      | zero =>
        intro c f _ hge hcnt
        refine ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun x => ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        have hemp : (Finset.univ.filter fun y : Fin n => c < f y) = ∅ :=
          Finset.card_eq_zero.mp (Nat.le_zero.mp hcnt)
        have hnot : ¬ (c < f x) := by
          intro hlt
          have hmem : x ∈ Finset.univ.filter (fun y : Fin n => c < f y) := by simp [hlt]
          rw [hemp] at hmem; simp at hmem
        exact le_antisymm (not_lt.mp hnot) (hge x)
      | succ k ih =>
        intro c f hmono hge hcnt
        let S : Finset (Fin n) := Finset.univ.filter fun x => c < f x
        by_cases hSne : S.Nonempty
        · obtain ⟨x0, hx0S, hx0min⟩ := Finset.exists_min_image S f hSne
          have hlt0 : c < f x0 := (Finset.mem_filter.mp hx0S).2
          let M : F := f x0
          let α : F := M - c
          have hα_pos : 0 < α := sub_pos.mpr hlt0
          let U0 : Fin n → Prop := fun x => M ≤ f x
          have hU0_up : IsUpset P U0 := fun x y hxy hx => le_trans hx (hmono x y hxy)
          let f' : Fin n → F := fun x => f x - α * ind U0 x
          have hf'_ge : ∀ x, c ≤ f' x := by
            intro x; dsimp only [f']
            by_cases hx : U0 x
            · rw [ind_pos hx, mul_one]; dsimp only [α, U0] at *; linarith
            · rw [ind_neg hx, mul_zero, sub_zero]; exact hge x
          have hf'_mono : IsMonotone P f' := by
            intro x y hxy; dsimp only [f']
            by_cases hx : U0 x
            · have hy := hU0_up x y hxy hx
              rw [ind_pos hx, ind_pos hy, mul_one]
              linarith [hmono x y hxy]
            · by_cases hy : U0 y
              · rw [ind_neg hx, ind_pos hy, mul_zero, mul_one, sub_zero]
                have hfx_eq_c : f x = c := by
                  rcases lt_or_eq_of_le (hge x) with hlt_x | heq_x
                  · exfalso; exact hx (hx0min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_x⟩))
                  · exact heq_x.symm
                rw [hfx_eq_c]; dsimp only [α, U0] at *; linarith
              · rw [ind_neg hx, ind_neg hy, mul_zero, sub_zero, sub_zero]; exact hmono x y hxy
          have hcnt_lt : (Finset.univ.filter fun x : Fin n => c < f' x).card < S.card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            constructor
            · intro x hx
              have hlt' : c < f' x := (Finset.mem_filter.mp hx).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [f'] at hlt'
              by_cases hUx : U0 x
              · rw [ind_pos hUx, mul_one] at hlt'; linarith
              · rw [ind_neg hUx, mul_zero, sub_zero] at hlt'; exact hlt'
            · intro heq
              have hx0_in : x0 ∈ Finset.univ.filter (fun x : Fin n => c < f' x) := by
                rw [heq]; exact hx0S
              have hlt' := (Finset.mem_filter.mp hx0_in).2
              dsimp only [f'] at hlt'
              have hx0U : U0 x0 := le_refl M
              rw [ind_pos hx0U, mul_one] at hlt'
              dsimp only [α, M] at hlt'; linarith
          have hSc : S.card ≤ k + 1 := hcnt
          obtain ⟨m, w, U, hw_pos, hU_up, hf'_eq⟩ := ih c f' hf'_mono hf'_ge (by omega)
          let w' : Fin (m + 1) → F := fun r => if h : r.val < m then w ⟨r.val, h⟩ else α
          let U' : Fin (m + 1) → Fin n → Prop := fun r => if h : r.val < m then U ⟨r.val, h⟩ else U0
          refine ⟨m + 1, w', U', ?_, ?_, ?_⟩
          · intro r; dsimp only [w']; split_ifs; exact hw_pos _; exact hα_pos
          · intro r; dsimp only [U']; split_ifs; exact hU_up _; exact hU0_up
          · intro x
            rw [Fin.sum_univ_castSucc]
            have hpref : (∑ r : Fin m, w' r.castSucc * ind (U' r.castSucc) x) =
                ∑ r : Fin m, w r * ind (U r) x := by
              apply Finset.sum_congr rfl; intro r _
              dsimp only [w', U']; simp [r.isLt]
            have hlast : w' (Fin.last m) * ind (U' (Fin.last m)) x = α * ind U0 x := by
              dsimp only [w', U']; simp
            rw [hpref, hlast, ← add_assoc, ← hf'_eq x]
            dsimp only [f']; ring
        · refine ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun x => ?_⟩
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          have hnot : ¬ (c < f x) := fun hlt => hSne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          exact le_antisymm (not_lt.mp hnot) (hge x)
    intro f hmono
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨x_min, _, hmin⟩ := Finset.exists_min_image Finset.univ f hne
    obtain ⟨m, w, U, hw, hU, hfeq⟩ :=
      hpeel _ (f x_min) f hmono (fun x => hmin x (Finset.mem_univ _)) (le_refl _)
    exact ⟨f x_min, m, w, U, hw, hU, hfeq⟩
  refine ⟨hdecomp, ?_, ?_⟩
  · intro pi hsum
    constructor
    · intro hpa U V hU hV
      exact hpa (ind U) (ind V) (ind_monotone_of_upset hU) (ind_monotone_of_upset hV)
    · intro hupa f g hf hg
      obtain ⟨cf, mf, wf, Uf, hwf, hUf, hfeq⟩ := hdecomp f hf
      obtain ⟨cg, mg, wg, Ug, hwg, hUg, hgeq⟩ := hdecomp g hg
      have heq1 : f = fun x => cf + ∑ r : Fin mf, wf r * ind (Uf r) x := funext hfeq
      have heq2 : g = fun x => cg + ∑ r : Fin mg, wg r * ind (Ug r) x := funext hgeq
      rw [heq1, cov_shift_left hsum, cov_sum_left]
      apply Finset.sum_nonneg; intro rf _
      apply mul_nonneg (le_of_lt (hwf rf))
      rw [cov_comm, heq2, cov_shift_left hsum, cov_sum_left]
      apply Finset.sum_nonneg; intro rg _
      exact mul_nonneg (le_of_lt (hwg rg)) (hupa (Ug rg) (Uf rf) (hUg rg) (hUf rf))
  · intro M hM
    constructor
    · intro hsm f hf x y hxy
      obtain ⟨c, m, w, U, hw, hU, hfeq⟩ := hdecomp f hf
      have hmv : ∀ i : Fin n, M.mulVec f i = c + ∑ r : Fin m, w r * M.mulVec (ind (U r)) i := by
        intro i
        have h1 : f = (fun _ => c) + (fun j => ∑ r : Fin m, w r * ind (U r) j) := funext hfeq
        rw [h1, Matrix.mulVec_add, Pi.add_apply, mulVec_const_of_stoch hM, mulVec_sum]
      rw [hmv x, hmv y]
      exact add_le_add (le_refl c) (Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hsm (U r) (hU r) x y hxy) (le_of_lt (hw r)))
    · intro hpres U hU
      exact hpres (ind U) (ind_monotone_of_upset hU)

lemma isStochastic_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : IsStochastic A) (hB : IsStochastic B) : IsStochastic (A * B) := by
  constructor
  · intro i j
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have h1 : (∑ k : Fin n, ∑ j : Fin n, A i k * B k j) = ∑ k : Fin n, A i k := by
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.mul_sum, hB.2 k, mul_one]
    rw [h1, hA.2 i]

lemma isStochastic_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) F} (hM : IsStochastic M) :
    ∀ k : ℕ, IsStochastic (M ^ k) := by
  intro k; induction k with
  | zero =>
    constructor
    · intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · intro i; simp [pow_zero, Matrix.one_apply]
  | succ k ih => rw [pow_succ]; exact isStochastic_mul ih hM

/-- **Main Theorem M1b (`monotone_powers_semigroup`)**:
Stochastically monotone stochastic matrices are closed under multiplication, and the set of
monotone powers `{k ≥ 1 : IsStochMonotone P (M ^ k)}` is closed under addition (`a, b ↦ a + b`). -/
theorem monotone_powers_semigroup {n : ℕ} (hn : 1 ≤ n) (P : PartialOrder (Fin n)) :
    (∀ A B : Matrix (Fin n) (Fin n) F, IsStochastic A → IsStochastic B →
      IsStochMonotone P A → IsStochMonotone P B → IsStochMonotone P (A * B)) ∧
    (∀ M : Matrix (Fin n) (Fin n) F, IsStochastic M →
      ∀ a b : ℕ, IsStochMonotone P (M ^ a) → IsStochMonotone P (M ^ b) →
        IsStochMonotone P (M ^ (a + b))) := by
  have hcomp : ∀ A B : Matrix (Fin n) (Fin n) F, IsStochastic A → IsStochastic B →
      IsStochMonotone P A → IsStochMonotone P B → IsStochMonotone P (A * B) := by
    intro A B hA hB hsmA hsmB U hU x y hxy
    rw [← Matrix.mulVec_mulVec]
    exact ((monotone_upset_decomp_and_pa_iff_upset_pa hn P).2.2 A hA).mp hsmA
      (B.mulVec (ind U)) (hsmB U hU) x y hxy
  refine ⟨hcomp, fun M hM a b ha hb => ?_⟩
  rw [pow_add]
  exact hcomp (M ^ a) (M ^ b) (isStochastic_pow hM a) (isStochastic_pow hM b) ha hb

end CoreDefinitions

/-! ## Section 2 (M2): Necessary Unique Top/Bottom & Top-Peeling Strict Covariance -/

section TopBottomAndStrictCov

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Main Theorem M2a (`pa_unique_top_and_bottom`)**:
Every finite poset `(Fin n, P)` (`n ≥ 1`) admitting a full-support positively associated
probability distribution `pi` possesses both a unique top element `top` and a unique bottom `bot`. -/
theorem pa_unique_top_and_bottom {n : ℕ} (hn : 1 ≤ n) (P : PartialOrder (Fin n)) (pi : Fin n → F)
    (hpi : IsFullSupportProb pi) (hpa : IsPA P pi) :
    (∃ top : Fin n, ∀ x : Fin n, P.le x top) ∧
    (∃ bot : Fin n, ∀ x : Fin n, P.le bot x) := by
  classical
  have hex_max_above : ∀ x : Fin n, ∃ m : Fin n, P.le x m ∧ ∀ y, P.le m y → y = m := by
    intro x
    let A : Finset (Fin n) := Finset.univ.filter fun y : Fin n => P.le x y
    let deg : Fin n → ℕ := fun y => (Finset.univ.filter fun z : Fin n => P.le z y).card
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image A deg
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_refl x⟩⟩
    have hxm : P.le x m := (Finset.mem_filter.mp hm).2
    refine ⟨m, hxm, fun y hmy => ?_⟩
    by_contra hne
    have hy_in : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_trans x m y hxm hmy⟩
    have hlt : deg m < deg y := Finset.card_lt_card (by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_trans z m y (Finset.mem_filter.mp hz).2 hmy⟩,
        fun heq => ?_⟩
      have hy_m : y ∈ Finset.univ.filter (fun z : Fin n => P.le z m) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_refl y⟩
      exact hne (P.le_antisymm y m (Finset.mem_filter.mp hy_m).2 hmy))
    exact Nat.not_lt.mpr (hmax y hy_in) hlt
  have hex_min_below : ∀ x : Fin n, ∃ m : Fin n, P.le m x ∧ ∀ y, P.le y m → y = m := by
    intro x
    let A : Finset (Fin n) := Finset.univ.filter fun y : Fin n => P.le y x
    let deg : Fin n → ℕ := fun y => (Finset.univ.filter fun z : Fin n => P.le z y).card
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image A deg
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_refl x⟩⟩
    have hmx : P.le m x := (Finset.mem_filter.mp hm).2
    refine ⟨m, hmx, fun y hym => ?_⟩
    by_contra hne
    have hy_in : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_trans y m x hym hmx⟩
    have hlt : deg y < deg m := Finset.card_lt_card (by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_trans z y m (Finset.mem_filter.mp hz).2 hym⟩,
        fun heq => ?_⟩
      have hm_y : m ∈ Finset.univ.filter (fun z : Fin n => P.le z y) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_refl m⟩
      exact hne (P.le_antisymm y m hym (Finset.mem_filter.mp hm_y).2))
    exact Nat.not_lt.mpr (hmin y hy_in) hlt
  constructor
  · obtain ⟨top, _, htop_max⟩ := hex_max_above ⟨0, hn⟩
    refine ⟨top, fun x => ?_⟩
    obtain ⟨m, hxm, hm_max⟩ := hex_max_above x
    suffices hm_eq : m = top by rw [← hm_eq]; exact hxm
    by_contra heq
    let Um : Fin n → Prop := fun z => z = m
    let Ut : Fin n → Prop := fun z => z = top
    have hUm : IsUpset P Um := fun a b hab ha => hm_max b (ha ▸ hab)
    have hUt : IsUpset P Ut := fun a b hab ha => htop_max b (ha ▸ hab)
    have hcov_ge := hpa (ind Um) (ind Ut) (ind_monotone_of_upset hUm) (ind_monotone_of_upset hUt)
    have hprod0 : expect pi (fun z => ind Um z * ind Ut z) = 0 := by
      unfold expect; apply Finset.sum_eq_zero; intro z _
      dsimp only
      by_cases h1 : z = m
      · have h2 : z ≠ top := fun e => heq (h1.symm.trans e)
        rw [ind_pos (U := Um) h1, ind_neg (U := Ut) h2]; ring
      · rw [ind_neg (U := Um) h1]; ring
    have hem : expect pi (ind Um) = pi m := by
      unfold expect
      have hc : (∑ z : Fin n, pi z * ind Um z) = ∑ z : Fin n, if z = m then pi m else 0 := by
        apply Finset.sum_congr rfl; intro z _; by_cases h : z = m
        · subst h; rw [ind_pos (U := Um) rfl]; simp
        · rw [ind_neg (U := Um) h]; simp [h]
      rw [hc, Finset.sum_ite_eq']; simp
    have het : expect pi (ind Ut) = pi top := by
      unfold expect
      have hc : (∑ z : Fin n, pi z * ind Ut z) = ∑ z : Fin n, if z = top then pi top else 0 := by
        apply Finset.sum_congr rfl; intro z _; by_cases h : z = top
        · subst h; rw [ind_pos (U := Ut) rfl]; simp
        · rw [ind_neg (U := Ut) h]; simp [h]
      rw [hc, Finset.sum_ite_eq']; simp
    unfold cov at hcov_ge; rw [hprod0, hem, het] at hcov_ge
    have hpos : 0 < pi m * pi top := mul_pos (hpi.1 m) (hpi.1 top)
    linarith
  · obtain ⟨bot, _, hbot_min⟩ := hex_min_below ⟨0, hn⟩
    refine ⟨bot, fun x => ?_⟩
    obtain ⟨m, hmx, hm_min⟩ := hex_min_below x
    suffices hm_eq : m = bot by rw [← hm_eq]; exact hmx
    by_contra heq
    let Um : Fin n → Prop := fun z => z ≠ m
    let Ub : Fin n → Prop := fun z => z ≠ bot
    have hUm : IsUpset P Um := fun a b hab ha hb => ha (hm_min a (hb ▸ hab))
    have hUb : IsUpset P Ub := fun a b hab ha hb => ha (hbot_min a (hb ▸ hab))
    have hcov_ge := hpa (ind Um) (ind Ub) (ind_monotone_of_upset hUm) (ind_monotone_of_upset hUb)
    have he_comp : ∀ a : Fin n, expect pi (ind (fun z => z ≠ a)) = 1 - pi a := by
      intro a; unfold expect
      have hadd : (∑ z : Fin n, pi z * ind (fun z => z ≠ a) z) + pi a = 1 := by
        rw [← hpi.2]
        have hite : pi a = ∑ z : Fin n, if z = a then pi a else 0 := by simp
        rw [hite, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _; by_cases h : z = a
        · subst h; rw [ind_neg (U := fun w => w ≠ z) (fun hc => hc rfl)]; simp
        · rw [ind_pos (U := fun w => w ≠ a) h]; simp [h]
      linarith
    have hprod : expect pi (fun z => ind Um z * ind Ub z) = 1 - pi m - pi bot := by
      unfold expect
      have hadd : (∑ z : Fin n, pi z * (ind Um z * ind Ub z)) + pi m + pi bot = 1 := by
        rw [← hpi.2]
        have hm' : pi m = ∑ z : Fin n, if z = m then pi m else 0 := by simp
        have hb' : pi bot = ∑ z : Fin n, if z = bot then pi bot else 0 := by simp
        rw [hm', hb', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _
        by_cases h1 : z = m
        · subst h1; rw [ind_neg (U := Um) (fun hc => hc rfl)]; simp [heq]
        · by_cases h2 : z = bot
          · subst h2; rw [ind_neg (U := Ub) (fun hc => hc rfl)]; simp [h1]
          · rw [ind_pos (U := Um) h1, ind_pos (U := Ub) h2]; simp [h1, h2]
      linarith
    unfold cov at hcov_ge; rw [hprod, he_comp m, he_comp bot] at hcov_ge
    have hpos : 0 < pi m * pi bot := mul_pos (hpi.1 m) (hpi.1 bot)
    nlinarith

/-- **Main Theorem M2b (`pa_strictly_increasing_strict_cov`)**:
Top-peeling strict positive covariance theorem: for every finite poset `(Fin n, P)` (`n ≥ 1`),
every full-support PA distribution `pi`, every strictly increasing `v : Fin n → F`, and every
nonempty proper upset `U`, we have `cov pi v (ind U) > 0` strictly (with explicit uniform lower
bound `α * pi top * pi b` where `α = v top - max_{x ≠ top} v x > 0` and `b ∉ U`). -/
theorem pa_strictly_increasing_strict_cov {n : ℕ} (hn : 1 ≤ n) (P : PartialOrder (Fin n)) (pi : Fin n → F)
    (hpi : IsFullSupportProb pi) (hpa : IsPA P pi) (v : Fin n → F) (hv : IsStrictlyInc P v)
    (U : Fin n → Prop) (hU : IsUpset P U) (hne : ∃ a, U a) (hpr : ∃ b, ¬ U b) :
    0 < cov pi v (ind U) := by
  classical
  obtain ⟨top, htop⟩ := (pa_unique_top_and_bottom hn P pi hpi hpa).1
  rcases hne with ⟨a, hUa⟩
  rcases hpr with ⟨b, hnUb⟩
  have htop_U : U top := hU a top (htop a) hUa
  have hb_ne_top : b ≠ top := fun e => hnUb (e ▸ htop_U)
  let S : Finset (Fin n) := Finset.univ.filter fun x => x ≠ top
  obtain ⟨x_max, hx_maxS, hmax⟩ := Finset.exists_max_image S v ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne_top⟩⟩
  have hx_ne : x_max ≠ top := (Finset.mem_filter.mp hx_maxS).2
  let M : F := v x_max
  let α : F := v top - M
  have hα_pos : 0 < α := sub_pos.mpr (hv x_max top (htop x_max) hx_ne)
  let w : Fin n → F := fun x => if x = top then M else v x
  let Utop : Fin n → Prop := fun x => x = top
  have hw_mono : IsMonotone P w := by
    intro x y hxy; dsimp only [w]
    by_cases hy : y = top
    · rw [hy]; simp only [↓reduceIte]
      by_cases hx : x = top
      · rw [hx]; simp
      · simp only [hx, ↓reduceIte]; exact hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    · have hx : x ≠ top := fun e => hy (P.le_antisymm y top (htop y) (e ▸ hxy))
      simp only [hx, hy, ↓reduceIte]
      by_cases heq : x = y
      · subst heq; exact le_refl _
      · exact le_of_lt (hv x y hxy heq)
  have hv_split : v = fun x => w x + α * ind Utop x := by
    funext x; dsimp only [w, α]
    by_cases hx : x = top
    · rw [hx, ind_pos (U := Utop) rfl]; simp
    · rw [ind_neg (U := Utop) hx]; simp [hx]
  rw [hv_split, cov_add_left, cov_scale_left]
  have hcov_w : 0 ≤ cov pi w (ind U) := hpa w (ind U) hw_mono (ind_monotone_of_upset hU)
  have hprod : expect pi (fun x => ind Utop x * ind U x) = pi top := by
    unfold expect
    have hc : (∑ x : Fin n, pi x * (ind Utop x * ind U x)) = ∑ x : Fin n, if x = top then pi top else 0 := by
      apply Finset.sum_congr rfl; intro x _; by_cases hx : x = top
      · rw [hx, ind_pos (U := Utop) rfl, ind_pos (U := U) htop_U]; simp
      · rw [ind_neg (U := Utop) hx]; simp [hx]
    rw [hc, Finset.sum_ite_eq']; simp
  have he_top : expect pi (ind Utop) = pi top := by
    unfold expect
    have hc : (∑ x : Fin n, pi x * ind Utop x) = ∑ x : Fin n, if x = top then pi top else 0 := by
      apply Finset.sum_congr rfl; intro x _; by_cases hx : x = top
      · rw [hx, ind_pos (U := Utop) rfl]; simp
      · rw [ind_neg (U := Utop) hx]; simp [hx]
    rw [hc, Finset.sum_ite_eq']; simp
  have h1mU_pos : 0 < 1 - expect pi (ind U) := by
    have heq : 1 - expect pi (ind U) = ∑ x : Fin n, pi x * (1 - ind U x) := by
      calc 1 - expect pi (ind U)
          = (∑ x : Fin n, pi x) - ∑ x : Fin n, pi x * ind U x := by rw [hpi.2]; rfl
        _ = ∑ x : Fin n, (pi x - pi x * ind U x) := by rw [← Finset.sum_sub_distrib]
        _ = ∑ x : Fin n, pi x * (1 - ind U x) := by
              apply Finset.sum_congr rfl; intro x _; ring
    rw [heq]
    apply Finset.sum_pos'
    · intro x _; by_cases hx : U x
      · rw [ind_pos hx]; simp
      · rw [ind_neg hx]; simp [le_of_lt (hpi.1 x)]
    · exact ⟨b, Finset.mem_univ _, by rw [ind_neg hnUb]; simp [hpi.1 b]⟩
  have hcov_top : 0 < cov pi (ind Utop) (ind U) := by
    unfold cov; rw [hprod, he_top]
    have hfac : pi top - pi top * expect pi (ind U) = pi top * (1 - expect pi (ind U)) := by ring
    rw [hfac]; exact mul_pos (hpi.1 top) h1mU_pos
  have hterm : 0 < α * cov pi (ind Utop) (ind U) := mul_pos hα_pos hcov_top
  linarith

end TopBottomAndStrictCov

/-! ## Section 3 (M3): Main Exact Biconditional (`eventual_monotonicity_iff_pa`) & Real Spectral-Theorem Bridge -/

section MainEquivalence

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Archimedean geometric dominance over any Archimedean linearly ordered field `F`:
if `0 ≤ ρ < λ` and `0 < B`, then for any `A : F` there exists `k0 ≥ 1` such that
`A * ρ^k ≤ B * λ^k` for all `k ≥ k0`. -/
lemma arch_geom_dominance [Archimedean F] {ρ lam A B : F} (hρ : 0 ≤ ρ) (hρlam : ρ < lam) (hB : 0 < B) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → A * ρ ^ k ≤ B * lam ^ k := by
  have hlam : 0 < lam := lt_of_le_of_lt hρ hρlam
  rcases lt_or_eq_of_le hρ with hρ_pos | rfl
  · let r : F := lam / ρ
    have hr_gt1 : 1 < r := (one_lt_div hρ_pos).mpr hρlam
    let δ : F := r - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hr_gt1
    have hBδ_pos : 0 < B * δ := mul_pos hB hδ_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (A / (B * δ))
    refine ⟨N + 1, by omega, fun k hk => ?_⟩
    have hNk : (N : F) < (k : F) := Nat.cast_lt.mpr (by omega)
    have harch_k : A / (B * δ) < (k : F) := lt_trans hN hNk
    have hA_lt : A < B * ((k : F) * δ) := by
      have h1 := (div_lt_iff₀ hBδ_pos).mp harch_k
      linarith
    have hbern : 1 + (k : F) * δ ≤ r ^ k := by
      have h := one_add_mul_le_pow (le_of_lt (by linarith : (-2 : F) < δ)) k
      have hr_eq : 1 + δ = r := by dsimp only [δ]; ring
      rwa [hr_eq] at h
    have hA_le_Br : A ≤ B * r ^ k := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hA_le_Br (le_of_lt (pow_pos hρ_pos k))
    have hrρ : B * r ^ k * ρ ^ k = B * lam ^ k := by
      rw [mul_assoc, ← mul_pow]
      have : r * ρ = lam := div_mul_cancel₀ lam (ne_of_gt hρ_pos)
      rw [this]
    rwa [hrρ] at hmul
  · refine ⟨1, le_refl 1, fun k hk => ?_⟩
    rw [zero_pow (by omega : k ≠ 0), mul_zero]
    exact le_of_lt (mul_pos hB (pow_pos hlam k))

/-- Reusable rank-2 reversible Markov chain builder:
`rank2Mat pi v2 lam2 i j = pi j + lam2 * v2 i * pi j * v2 j / ‖v2‖²`. -/
def rank2Mat {n : ℕ} (pi v2 : Fin n → F) (lam2 : F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => pi j + lam2 * (v2 i * (pi j * v2 j) / l2NormSq pi v2)

/-- Complete verification of strict positivity, stochasticity, reversibility, exact powers,
and `HasSubdominantMode` for `rank2Mat`. -/
lemma rank2Mat_properties {n : ℕ} (P : PartialOrder (Fin n)) (pi v2 : Fin n → F) (lam2 : F)
    (hpi : IsFullSupportProb pi) (hlam0 : 0 < lam2) (hlam1 : lam2 < 1)
    (hmean : expect pi v2 = 0) (hnorm : 0 < l2NormSq pi v2)
    (hstrict : IsStrictlyInc P v2)
    (hpos_cond : ∀ i j : Fin n, -(l2NormSq pi v2) < lam2 * (v2 i * v2 j)) :
    let M := rank2Mat pi v2 lam2
    IsStrictlyPos M ∧ IsStochastic M ∧ IsReversible M pi ∧
    (∀ k : ℕ, 1 ≤ k → M ^ k = rank2Mat pi v2 (lam2 ^ k)) ∧
    HasSubdominantMode P M pi := by
  intro M
  have hnorm_ne : l2NormSq pi v2 ≠ 0 := ne_of_gt hnorm
  have hsp : IsStrictlyPos M := by
    intro i j; dsimp only [M, rank2Mat, Matrix.of_apply]
    have hfac : pi j + lam2 * (v2 i * (pi j * v2 j) / l2NormSq pi v2) =
        pi j / l2NormSq pi v2 * (l2NormSq pi v2 + lam2 * (v2 i * v2 j)) := by
      field_simp [hnorm_ne]
    rw [hfac]
    exact mul_pos (div_pos (hpi.1 j) hnorm) (by linarith [hpos_cond i j])
  have hstoch : IsStochastic M := by
    refine ⟨fun i j => le_of_lt (hsp i j), fun i => ?_⟩
    dsimp only [M, rank2Mat, Matrix.of_apply]
    rw [Finset.sum_add_distrib, hpi.2]
    have hz : (∑ j : Fin n, lam2 * (v2 i * (pi j * v2 j) / l2NormSq pi v2)) = 0 := by
      have hfac : (∑ j : Fin n, lam2 * (v2 i * (pi j * v2 j) / l2NormSq pi v2)) =
          lam2 * v2 i / l2NormSq pi v2 * expect pi v2 := by
        unfold expect; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hfac, hmean, mul_zero]
    rw [hz, add_zero]
  have hrev : IsReversible M pi := by
    intro i j; dsimp only [M, rank2Mat, Matrix.of_apply]; ring
  have hpow : ∀ k : ℕ, 1 ≤ k → M ^ k = rank2Mat pi v2 (lam2 ^ k) := by
    intro k hk; cases k with
    | zero => omega
    | succ k' =>
      clear hk; induction k' with
      | zero => simp [M]
      | succ k' ih =>
        rw [pow_succ, ih]
        ext i j; simp only [M, Matrix.mul_apply, rank2Mat, Matrix.of_apply]
        have hexp : ∀ r : Fin n,
            (pi r + lam2 ^ (k' + 1) * (v2 i * (pi r * v2 r) / l2NormSq pi v2)) *
            (pi j + lam2 * (v2 r * (pi j * v2 j) / l2NormSq pi v2)) =
            pi r * pi j +
            (lam2 ^ (k' + 1) * v2 i * pi j / l2NormSq pi v2) * (pi r * v2 r) +
            (lam2 * pi j * v2 j / l2NormSq pi v2) * (pi r * v2 r) +
            (lam2 ^ (k' + 2) * v2 i * pi j * v2 j / (l2NormSq pi v2 * l2NormSq pi v2)) *
              (pi r * (v2 r * v2 r)) := by
          intro r; rw [pow_succ]; field_simp [hnorm_ne]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have h1 : (∑ r : Fin n, pi r) = 1 := hpi.2
        have h2 : (∑ r : Fin n, pi r * v2 r) = 0 := hmean
        have h3 : (∑ r : Fin n, pi r * (v2 r * v2 r)) = l2NormSq pi v2 := rfl
        rw [h1, h2, h3]; field_simp [hnorm_ne]; ring
  have hsub : HasSubdominantMode P M pi := by
    refine ⟨lam2, 0, 0, v2, hlam0, hlam1, le_refl 0, hlam0, le_refl 0, hstrict, hmean, hnorm, ?_⟩
    intro k hk i j
    rw [hpow k hk]; dsimp only [rank2Mat, Matrix.of_apply]; simp
  exact ⟨hsp, hstoch, hrev, hpow, hsub⟩

/-- Reusable rank-2 non-monotonicity engine: if `v2 x0 < v2 y0` (`P.le x0 y0`) and
`cov pi v2 (ind U) < 0` for an upset `U`, then `rank2Mat pi v2 lam2` fails stochastic monotonicity
at EVERY power `k ≥ 1`. -/
lemma rank2_never_monotone {n : ℕ} (P : PartialOrder (Fin n)) (pi v2 : Fin n → F) (lam2 : F)
    (hlam0 : 0 < lam2) (hmean : expect pi v2 = 0) (hnorm : 0 < l2NormSq pi v2)
    (hpow : ∀ k : ℕ, 1 ≤ k → (rank2Mat pi v2 lam2) ^ k = rank2Mat pi v2 (lam2 ^ k))
    (U : Fin n → Prop) (hU : IsUpset P U) (x0 y0 : Fin n) (hxy : P.le x0 y0)
    (hv_lt : v2 x0 < v2 y0) (hcov_neg : cov pi v2 (ind U) < 0) :
    ∀ k : ℕ, 1 ≤ k → ¬ IsStochMonotone P ((rank2Mat pi v2 lam2) ^ k) := by
  intro k hk hsm
  have hmono_k := hsm U hU x0 y0 hxy
  rw [hpow k hk] at hmono_k
  have hdiff_eq : (rank2Mat pi v2 (lam2 ^ k)).mulVec (ind U) y0 -
      (rank2Mat pi v2 (lam2 ^ k)).mulVec (ind U) x0 =
      lam2 ^ k * ((v2 y0 - v2 x0) * cov pi v2 (ind U) / l2NormSq pi v2) := by
    simp only [Matrix.mulVec, dotProduct, rank2Mat, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib, cov_eq_expect_of_mean_zero hmean]
    unfold expect
    have hfac : ∀ j : Fin n,
        (pi j + lam2 ^ k * (v2 y0 * (pi j * v2 j) / l2NormSq pi v2)) * ind U j -
        (pi j + lam2 ^ k * (v2 x0 * (pi j * v2 j) / l2NormSq pi v2)) * ind U j =
        (lam2 ^ k * (v2 y0 - v2 x0) / l2NormSq pi v2) * (pi j * (v2 j * ind U j)) := by
      intro j; ring
    simp_rw [hfac, ← Finset.mul_sum]; ring
  have hneg : lam2 ^ k * ((v2 y0 - v2 x0) * cov pi v2 (ind U) / l2NormSq pi v2) < 0 := by
    apply mul_neg_of_pos_of_neg (pow_pos hlam0 k)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hv_lt) hcov_neg) hnorm
  linarith

/-- **Main Theorem M3a (`eventual_monotonicity_iff_pa`)**:
Exact biconditional over ANY Archimedean linearly ordered field `F` (`[Field F] [LinearOrder F]
[IsStrictOrderedRing F] [Archimedean F]`) and ANY non-antichain finite poset `(Fin n, P)`:
`(i) IsPA P pi` iff `(ii)` every `pi`-reversible stochastic matrix `M` with `HasSubdominantMode P M pi`
is eventually stochastically monotone (`∃ k0 ≥ 1, ∀ k ≥ k0, IsStochMonotone P (M ^ k)`). -/
theorem eventual_monotonicity_iff_pa [Archimedean F] {n : ℕ} (hn : 1 ≤ n)
    (P : PartialOrder (Fin n)) (hna : IsNonAntichain P) (pi : Fin n → F)
    (hpi : IsFullSupportProb pi) :
    IsPA P pi ↔
    ∀ M : Matrix (Fin n) (Fin n) F, IsStochastic M → IsReversible M pi →
      HasSubdominantMode P M pi →
      ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → IsStochMonotone P (M ^ k) := by
  classical
  constructor
  · -- Direction `(⇒)`
    intro hpa M hM _hrev hsub
    rcases hsub with ⟨lam2, rho, C, v2, hlam0, _hlam1, hrho0, hrho_lt, hC0, hv_strict, hv_mean, hv_norm, herr⟩
    obtain ⟨top, htop⟩ := (pa_unique_top_and_bottom hn P pi hpi hpa).1
    rcases hna with ⟨x_na, y_na, hxy_na, hne_na⟩
    have hx_na_ne_top : x_na ≠ top := fun h => hne_na (P.le_antisymm x_na y_na hxy_na (h ▸ htop y_na))
    -- Uniform top-peeling margin `α = v2 top - max_{x ≠ top} v2 x > 0`
    let SnotTop : Finset (Fin n) := Finset.univ.filter fun x => x ≠ top
    obtain ⟨x_max, hx_maxS, hmax_v⟩ :=
      Finset.exists_max_image SnotTop v2 ⟨x_na, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_na_ne_top⟩⟩
    have hx_max_ne : x_max ≠ top := (Finset.mem_filter.mp hx_maxS).2
    let α : F := v2 top - v2 x_max
    have hα_pos : 0 < α := sub_pos.mpr (hv_strict x_max top (htop x_max) hx_max_ne)
    -- Minimum strict gap `dMin = min_{x < y} (v2 y - v2 x) > 0`
    let SPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => P.le p.1 p.2 ∧ p.1 ≠ p.2
    obtain ⟨pMin, hpMinS, hdMin_le⟩ :=
      Finset.exists_min_image SPairs (fun p => v2 p.2 - v2 p.1)
        ⟨(x_na, y_na), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_na, hne_na⟩⟩
    have hpMin_lt : P.le pMin.1 pMin.2 ∧ pMin.1 ≠ pMin.2 := (Finset.mem_filter.mp hpMinS).2
    let dMin : F := v2 pMin.2 - v2 pMin.1
    have hdMin_pos : 0 < dMin := sub_pos.mpr (hv_strict pMin.1 pMin.2 hpMin_lt.1 hpMin_lt.2)
    -- Minimum stationary weight `piMin = min_z pi z > 0`
    obtain ⟨z_min, _, hpi_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin n)) pi ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hpi_min_pos : 0 < pi z_min := hpi.1 z_min
    -- Uniform covariance lower bound across ALL nonempty proper upsets `U`
    have hcov_lb : ∀ U : Fin n → Prop, IsUpset P U → (∃ a, U a) → (∃ b, ¬ U b) →
        α * pi top * pi z_min ≤ cov pi v2 (ind U) := by
      intro U hU ⟨a, hUa⟩ ⟨b, hnUb⟩
      have htop_U : U top := hU a top (htop a) hUa
      let w : Fin n → F := fun x => if x = top then v2 x_max else v2 x
      let Utop : Fin n → Prop := fun x => x = top
      have hw_mono : IsMonotone P w := by
        intro x y hxy; dsimp only [w]
        by_cases hy : y = top
        · rw [hy]; simp only [↓reduceIte]
          by_cases hx : x = top
          · rw [hx]; simp
          · simp only [hx, ↓reduceIte]; exact hmax_v x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        · have hx : x ≠ top := fun e => hy (P.le_antisymm y top (htop y) (e ▸ hxy))
          simp only [hx, hy, ↓reduceIte]
          by_cases heq : x = y
          · subst heq; exact le_refl _
          · exact le_of_lt (hv_strict x y hxy heq)
      have hv_split : v2 = fun x => w x + α * ind Utop x := by
        funext x; dsimp only [w, α]
        by_cases hx : x = top
        · rw [hx, ind_pos (U := Utop) rfl]; simp
        · rw [ind_neg (U := Utop) hx]; simp [hx]
      rw [hv_split, cov_add_left, cov_scale_left]
      have hcov_w := hpa w (ind U) hw_mono (ind_monotone_of_upset hU)
      have hcov_top_eq : cov pi (ind Utop) (ind U) = pi top * (1 - expect pi (ind U)) := by
        unfold cov
        have hp : expect pi (fun x => ind Utop x * ind U x) = pi top := by
          unfold expect
          have hc : (∑ x : Fin n, pi x * (ind Utop x * ind U x)) = ∑ x : Fin n, if x = top then pi top else 0 := by
            apply Finset.sum_congr rfl; intro x _; by_cases hx : x = top
            · rw [hx, ind_pos (U := Utop) rfl, ind_pos (U := U) htop_U]; simp
            · rw [ind_neg (U := Utop) hx]; simp [hx]
          rw [hc, Finset.sum_ite_eq']; simp
        have he : expect pi (ind Utop) = pi top := by
          unfold expect
          have hc : (∑ x : Fin n, pi x * ind Utop x) = ∑ x : Fin n, if x = top then pi top else 0 := by
            apply Finset.sum_congr rfl; intro x _; by_cases hx : x = top
            · rw [hx, ind_pos (U := Utop) rfl]; simp
            · rw [ind_neg (U := Utop) hx]; simp [hx]
          rw [hc, Finset.sum_ite_eq']; simp
        rw [hp, he]; ring
      have h1mU_ge : pi z_min ≤ 1 - expect pi (ind U) := by
        have heq : 1 - expect pi (ind U) = ∑ x : Fin n, pi x * (1 - ind U x) := by
          calc 1 - expect pi (ind U)
              = (∑ x : Fin n, pi x) - ∑ x : Fin n, pi x * ind U x := by rw [hpi.2]; rfl
            _ = ∑ x : Fin n, (pi x - pi x * ind U x) := by rw [← Finset.sum_sub_distrib]
            _ = ∑ x : Fin n, pi x * (1 - ind U x) := by
                  apply Finset.sum_congr rfl; intro x _; ring
        rw [heq]
        have hle_b : pi b ≤ ∑ x : Fin n, pi x * (1 - ind U x) := by
          have hb_term : pi b = pi b * (1 - ind U b) := by rw [ind_neg hnUb]; ring
          rw [hb_term]
          exact Finset.single_le_sum (f := fun x : Fin n => pi x * (1 - ind U x))
            (fun x _ => by
              by_cases hx : U x
              · rw [ind_pos hx]; simp
              · rw [ind_neg hx]; simp [le_of_lt (hpi.1 x)]) (Finset.mem_univ b)
        exact le_trans (hpi_min b (Finset.mem_univ b)) hle_b
      rw [hcov_top_eq]
      have hprod_ge : α * (pi top * pi z_min) ≤ α * (pi top * (1 - expect pi (ind U))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mU_ge (le_of_lt (hpi.1 top))) (le_of_lt hα_pos)
      linarith
    let B : F := dMin * (α * pi top * pi z_min) / l2NormSq pi v2
    let A : F := (2 * n : ℕ) * C
    have hB_pos : 0 < B := div_pos (mul_pos hdMin_pos (mul_pos (mul_pos hα_pos (hpi.1 top)) hpi_min_pos)) hv_norm
    obtain ⟨k0, hk0, hdom⟩ := arch_geom_dominance hrho0 hrho_lt (A := A) hB_pos
    refine ⟨k0, hk0, fun k hk U hU x y hxy => ?_⟩
    by_cases heq_xy : x = y
    · subst heq_xy; exact le_refl _
    · by_cases hneU : ∃ a, U a
      · by_cases hprU : ∃ b, ¬ U b
        · have hk1 : 1 ≤ k := by omega
          suffices hsub0 : 0 ≤ (M ^ k).mulVec (ind U) y - (M ^ k).mulVec (ind U) x by linarith
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_sub_distrib]
          let mainDiff : Fin n → F := fun j =>
            lam2 ^ k * ((v2 y - v2 x) * (pi j * v2 j) / l2NormSq pi v2)
          let errY : Fin n → F := fun j =>
            (M ^ k) y j - (pi j + lam2 ^ k * (v2 y * (pi j * v2 j) / l2NormSq pi v2))
          let errX : Fin n → F := fun j =>
            (M ^ k) x j - (pi j + lam2 ^ k * (v2 x * (pi j * v2 j) / l2NormSq pi v2))
          have hsplit : (∑ j : Fin n, ((M ^ k) y j * ind U j - (M ^ k) x j * ind U j)) =
              (∑ j : Fin n, mainDiff j * ind U j) + (∑ j : Fin n, (errY j - errX j) * ind U j) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            dsimp only [mainDiff, errY, errX]; ring
          rw [hsplit]
          have hmain_eq : (∑ j : Fin n, mainDiff j * ind U j) =
              ((v2 y - v2 x) * cov pi v2 (ind U) / l2NormSq pi v2) * lam2 ^ k := by
            rw [cov_eq_expect_of_mean_zero hv_mean]; unfold expect
            have h1 : ∀ j : Fin n, mainDiff j * ind U j =
                ((v2 y - v2 x) / l2NormSq pi v2 * lam2 ^ k) * (pi j * (v2 j * ind U j)) := by
              intro j; dsimp only [mainDiff]; ring
            simp_rw [h1, ← Finset.mul_sum]; ring
          have hmain_ge : B * lam2 ^ k ≤ ∑ j : Fin n, mainDiff j * ind U j := by
            rw [hmain_eq]
            have hxy_d : dMin ≤ v2 y - v2 x :=
              hdMin_le (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, heq_xy⟩)
            have hU_c := hcov_lb U hU hneU hprU
            have h1 : dMin * (α * pi top * pi z_min) ≤ (v2 y - v2 x) * cov pi v2 (ind U) :=
              mul_le_mul hxy_d hU_c (le_of_lt (mul_pos (mul_pos hα_pos (hpi.1 top)) hpi_min_pos))
                (le_of_lt (sub_pos.mpr (hv_strict x y hxy heq_xy)))
            have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hv_norm)
            exact mul_le_mul_of_nonneg_right h2 (le_of_lt (pow_pos hlam0 k))
          have herr_ge : -(A * rho ^ k) ≤ ∑ j : Fin n, (errY j - errX j) * ind U j := by
            have hpt : ∀ j : Fin n, -(2 * (C * rho ^ k)) ≤ (errY j - errX j) * ind U j := by
              intro j
              have hnn : 0 ≤ C * rho ^ k := mul_nonneg hC0 (pow_nonneg hrho0 k)
              by_cases hUj : U j
              · rw [ind_pos hUj, mul_one]
                have hy1 := (herr k hk1 y j).1
                have hx2 := (herr k hk1 x j).2
                linarith
              · rw [ind_neg hUj, mul_zero]; linarith
            have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
            have hAeq : (n : F) * -(2 * (C * rho ^ k)) = -(A * rho ^ k) := by
              dsimp only [A]; push_cast; ring
            linarith
          have hdom_k := hdom k hk
          linarith
        · have hall : ind (F := F) U = fun _ => 1 := funext fun j =>
            ind_pos (Classical.byContradiction fun h => hprU ⟨j, h⟩)
          rw [hall, mulVec_const_of_stoch (isStochastic_pow hM k),
              mulVec_const_of_stoch (isStochastic_pow hM k)]
      · have hnone : ind (F := F) U = fun _ => 0 := funext fun j => ind_neg (fun h => hneU ⟨j, h⟩)
        rw [hnone, mulVec_const_of_stoch (isStochastic_pow hM k),
            mulVec_const_of_stoch (isStochastic_pow hM k)]
  · -- Direction `(⇐)`
    intro hev
    by_contra hnpa
    have hnupa : ¬ IsUpsetPA P pi := fun h =>
      hnpa (((monotone_upset_decomp_and_pa_iff_upset_pa hn P).2.1 pi hpi.2).mpr h)
    have hex_uv : ∃ U V : Fin n → Prop, IsUpset P U ∧ IsUpset P V ∧ cov pi (ind U) (ind V) < 0 := by
      by_contra hno
      apply hnupa; intro U V hU hV
      exact not_lt.mp fun hlt => hno ⟨U, V, hU, hV, hlt⟩
    rcases hex_uv with ⟨U, V, hU, hV, hcov_neg⟩
    -- Strictly increasing downset-cardinality function `h x = |{z : P.le z x}|`
    let h : Fin n → F := fun x => ((Finset.univ.filter fun z : Fin n => P.le z x).card : F)
    have hh_strict : IsStrictlyInc P h := by
      intro x y hxy hne; dsimp only [h]
      exact Nat.cast_lt.mpr (Finset.card_lt_card (by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_trans z x y (Finset.mem_filter.mp hz).2 hxy⟩,
          fun heq => ?_⟩
        have hy_in : y ∈ Finset.univ.filter (fun z : Fin n => P.le z x) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.le_refl y⟩
        exact hne (P.le_antisymm x y hxy (Finset.mem_filter.mp hy_in).2)))
    let cU : F := cov pi (ind U) (ind V)
    let cH : F := cov pi h (ind V)
    have hex_eps : ∃ ε : F, 0 < ε ∧ cU + ε * cH < 0 := by
      rcases le_or_gt cH 0 with hle | hcH_pos
      · exact ⟨1, one_pos, by linarith⟩
      · refine ⟨(-cU) / (2 * cH), div_pos (by linarith) (by linarith), ?_⟩
        have h2ne : (2 * cH) ≠ 0 := ne_of_gt (by linarith)
        have hval : (-cU) / (2 * cH) * cH = -cU / 2 := by field_simp [h2ne]
        rw [hval]; linarith
    rcases hex_eps with ⟨ε, hε_pos, hcov_raw_neg⟩
    let vRaw : Fin n → F := fun x => ind U x + ε * h x
    let μRaw : F := expect pi vRaw
    let v2 : Fin n → F := fun x => vRaw x - μRaw
    have hv2_strict : IsStrictlyInc P v2 := by
      intro x y hxy hne; dsimp only [v2, vRaw]
      have h1 : (ind U x : F) ≤ ind U y := ind_monotone_of_upset hU x y hxy
      have h2 : ε * h x < ε * h y := mul_lt_mul_of_pos_left (hh_strict x y hxy hne) hε_pos
      linarith
    have hv2_mean : expect pi v2 = 0 := by
      have h1 : v2 = fun x => vRaw x + (-μRaw) := funext fun _ => sub_eq_add_neg _ _
      rw [h1, expect_add, expect_const hpi.2]; dsimp only [μRaw]; ring
    have hv2_cov_neg : cov pi v2 (ind V) < 0 := by
      have h1 : v2 = fun x => (-μRaw) + vRaw x := funext fun _ => by dsimp only [v2]; ring
      rw [h1, cov_shift_left hpi.2]; dsimp only [vRaw]
      rw [cov_add_left, cov_scale_left]; exact hcov_raw_neg
    rcases hna with ⟨x0, y0, hx0y0, hne0⟩
    have hv2_norm : 0 < l2NormSq pi v2 := by
      unfold l2NormSq expect
      have hne_z : v2 x0 ≠ 0 ∨ v2 y0 ≠ 0 := by
        by_cases hx : v2 x0 = 0
        · right; intro hy; exact ne_of_lt (hv2_strict x0 y0 hx0y0 hne0) (hx.trans hy.symm)
        · left; exact hx
      apply Finset.sum_pos' (fun z _ => mul_nonneg (le_of_lt (hpi.1 z)) (mul_self_nonneg _))
      rcases hne_z with hx | hy
      · exact ⟨x0, Finset.mem_univ _, mul_pos (hpi.1 x0) (mul_self_pos.mpr hx)⟩
      · exact ⟨y0, Finset.mem_univ _, mul_pos (hpi.1 y0) (mul_self_pos.mpr hy)⟩
    obtain ⟨zMax, _, hzMax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun z => v2 z * v2 z) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let Msq : F := v2 zMax * v2 zMax + 1
    have hMsq_pos : 0 < Msq := by dsimp only [Msq]; nlinarith
    let lam2 : F := l2NormSq pi v2 / (l2NormSq pi v2 + 2 * Msq)
    have hden_pos : 0 < l2NormSq pi v2 + 2 * Msq := by linarith
    have hlam0 : 0 < lam2 := div_pos hv2_norm hden_pos
    have hlam1 : lam2 < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have hpos_cond : ∀ i j : Fin n, -(l2NormSq pi v2) < lam2 * (v2 i * v2 j) := by
      intro i j
      have hcs : -(2 * (v2 i * v2 j)) ≤ v2 i * v2 i + v2 j * v2 j := by nlinarith [sq_nonneg (v2 i + v2 j)]
      have hle1 : v2 i * v2 i + v2 j * v2 j ≤ 2 * (v2 zMax * v2 zMax) := by
        linarith [hzMax i (Finset.mem_univ _), hzMax j (Finset.mem_univ _)]
      have hlt_den : -(v2 i * v2 j) < l2NormSq pi v2 + 2 * Msq := by dsimp only [Msq]; linarith
      have hmul := mul_lt_mul_of_pos_left hlt_den hlam0
      have hrhs : lam2 * (l2NormSq pi v2 + 2 * Msq) = l2NormSq pi v2 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      rw [hrhs] at hmul; linarith
    have ⟨_, hM_stoch, hM_rev, hM_pow, hM_sub⟩ :=
      rank2Mat_properties P pi v2 lam2 hpi hlam0 hlam1 hv2_mean hv2_norm hv2_strict hpos_cond
    obtain ⟨k0, hk0, hmono_all⟩ := hev (rank2Mat pi v2 lam2) hM_stoch hM_rev hM_sub
    exact rank2_never_monotone P pi v2 lam2 hlam0 hv2_mean hv2_norm hM_pow
      V hV x0 y0 hx0y0 (hv2_strict x0 y0 hx0y0 hne0) hv2_cov_neg k0 hk0 (hmono_all k0 (le_refl k0))

/-- **Bonus Real Spectral-Theorem Bridge (`reversible_real_spectral_hasSubdominantMode`)**:
Connects Mathlib's `Matrix.IsHermitian.spectral_theorem` over `ℝ` directly to `HasSubdominantMode`:
for ANY real full-support `pi`-reversible matrix `M : Matrix (Fin n) (Fin n) ℝ`, the symmetrized
matrix `S i j = √(pi i) * M i j / √(pi j)` is Hermitian (`S.IsHermitian`). Whenever its orthonormal
eigenbasis `hS.eigenvectorBasis` has a simple stationary mode `r0` (`μ r0 = 1`, `u_{r0} i = √(pi i)`)
and a simple positive subdominant mode `r1 ≠ r0` (`0 < μ r1 < 1`, `|μ r| ≤ ρ < μ r1` for all
`r ∉ {r0, r1}`) whose rescaled right eigenvector `v2 i = u_{r1} i / √(pi i)` is strictly increasing
on `(Fin n, P)`, `M` satisfies `HasSubdominantMode P M pi`! -/
theorem reversible_real_spectral_hasSubdominantMode {n : ℕ}
    (P : PartialOrder (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) (pi : Fin n → ℝ)
    (hpi : IsFullSupportProb pi) (hrev : IsReversible M pi) :
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Real.sqrt (pi i) * M i j / Real.sqrt (pi j)
    ∃ hS : S.IsHermitian,
      ∀ (r0 r1 : Fin n) (ρ : ℝ), r0 ≠ r1 →
        hS.eigenvalues r0 = 1 →
        (∀ i : Fin n, hS.eigenvectorBasis r0 i = Real.sqrt (pi i)) →
        0 < hS.eigenvalues r1 → hS.eigenvalues r1 < 1 →
        0 ≤ ρ → ρ < hS.eigenvalues r1 →
        (∀ r : Fin n, r ≠ r0 → r ≠ r1 → |hS.eigenvalues r| ≤ ρ) →
        IsStrictlyInc P (fun i => hS.eigenvectorBasis r1 i / Real.sqrt (pi i)) →
        HasSubdominantMode P M pi := by
  intro S
  have hsqrt_pos : ∀ i : Fin n, 0 < Real.sqrt (pi i) := fun i => Real.sqrt_pos.mpr (hpi.1 i)
  have hsqrt_ne : ∀ i : Fin n, Real.sqrt (pi i) ≠ 0 := fun i => ne_of_gt (hsqrt_pos i)
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
    have h1 := hrev i j
    have hsq_i : Real.sqrt (pi i) ^ 2 = pi i := Real.sq_sqrt (le_of_lt (hpi.1 i))
    have hsq_j : Real.sqrt (pi j) ^ 2 = pi j := Real.sq_sqrt (le_of_lt (hpi.1 j))
    field_simp [hsqrt_ne i, hsqrt_ne j]
    rw [hsq_i, hsq_j]
    linarith
  refine ⟨hS, fun r0 r1 ρ hr01 hμ0 hu0 hμ1_pos hμ1_lt hρ0 hρ_lt hgap hv2_strict => ?_⟩
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Real.sqrt (pi i)
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (Real.sqrt (pi i))⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hsqrt_ne i)
    · rfl
  have hDinvD : Dinv * D = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hsqrt_ne i)
    · rfl
  have hM_conj : M = Dinv * S * D := by
    ext i j
    simp only [D, Dinv, S, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    field_simp [hsqrt_ne i, hsqrt_ne j]
  have hMpow : ∀ k : ℕ, M ^ k = Dinv * S ^ k * D := by
    intro k; induction k with
    | zero => simp [hDinvD]
    | succ k ih =>
      rw [pow_succ, ih, hM_conj, pow_succ]
      calc Dinv * S ^ k * D * (Dinv * S * D)
          = Dinv * S ^ k * (D * Dinv) * S * D := by simp only [Matrix.mul_assoc]
        _ = Dinv * (S ^ k * S) * D := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  -- Spectral expansion of `S ^ k`: `S ^ k = U * diagonal (μ ^ k) * Uᵀ`
  let U : Matrix (Fin n) (Fin n) ℝ := hS.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hS_spec : S = U * Matrix.diagonal hS.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id] using hS.spectral_theorem
  have hSpow : ∀ k : ℕ, S ^ k = U * Matrix.diagonal (fun r => (hS.eigenvalues r) ^ k) * star U := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      exact (Unitary.coe_mul_star_self hS.eigenvectorUnitary).symm
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hS_spec]
      calc U * Matrix.diagonal (fun r => hS.eigenvalues r ^ k) * star U *
              (U * Matrix.diagonal hS.eigenvalues * star U)
          = U * Matrix.diagonal (fun r => hS.eigenvalues r ^ k) * (star U * U) *
              Matrix.diagonal hS.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun r => hS.eigenvalues r ^ k) * Matrix.diagonal hS.eigenvalues) * star U := by
              rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun r => hS.eigenvalues r ^ (k + 1)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
  -- Orthonormality of `hS.eigenvectorBasis` translates directly to `expect pi v2 = 0` & `l2NormSq pi v2 = 1`
  let v2 : Fin n → ℝ := fun i => hS.eigenvectorBasis r1 i / Real.sqrt (pi i)
  have horth := hS.eigenvectorBasis.orthonormal
  have hv2_mean : expect pi v2 = 0 := by
    have h01 : inner ℝ (hS.eigenvectorBasis r0) (hS.eigenvectorBasis r1) = 0 := horth.2 hr01
    rw [PiLp.inner_apply] at h01
    unfold expect; dsimp only [v2]
    have hcongr : (∑ i : Fin n, pi i * (hS.eigenvectorBasis r1 i / Real.sqrt (pi i))) =
        ∑ i : Fin n, inner ℝ (hS.eigenvectorBasis r0 i) (hS.eigenvectorBasis r1 i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [hu0 i, RCLike.inner_apply, conj_trivial]
      have hsq : Real.sqrt (pi i) ^ 2 = pi i := Real.sq_sqrt (le_of_lt (hpi.1 i))
      field_simp [hsqrt_ne i]; rw [hsq]; ring
    rw [hcongr, h01]
  have hv2_norm_eq : l2NormSq pi v2 = 1 := by
    have h11 : inner ℝ (hS.eigenvectorBasis r1) (hS.eigenvectorBasis r1) = 1 := by
      rw [real_inner_self_eq_norm_sq, horth.1 r1]; norm_num
    rw [PiLp.inner_apply] at h11
    unfold l2NormSq expect; dsimp only [v2]
    have hcongr : (∑ i : Fin n, pi i * (hS.eigenvectorBasis r1 i / Real.sqrt (pi i) *
        (hS.eigenvectorBasis r1 i / Real.sqrt (pi i)))) =
        ∑ i : Fin n, inner ℝ (hS.eigenvectorBasis r1 i) (hS.eigenvectorBasis r1 i) := by
      apply Finset.sum_congr rfl; intro i _
      rw [RCLike.inner_apply, conj_trivial]
      have hsq : Real.sqrt (pi i) ^ 2 = pi i := Real.sq_sqrt (le_of_lt (hpi.1 i))
      field_simp [hsqrt_ne i]; rw [hsq]; ring
    rw [hcongr, h11]
  -- Entrywise expansion of `(M ^ k) i j`
  have hMk_entry : ∀ (k : ℕ) (i j : Fin n),
      (M ^ k) i j = ∑ r : Fin n, (hS.eigenvalues r) ^ k *
        ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))) := by
    intro k i j
    have hDinv_mul : ∀ (A : Matrix (Fin n) (Fin n) ℝ),
        (Dinv * A * D) i j = (Real.sqrt (pi i))⁻¹ * A i j * Real.sqrt (pi j) := by
      intro A
      simp only [D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hMpow k, hDinv_mul, hSpow k, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
      U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _; ring
  -- Bound the tail sum uniformly by `C * ρ ^ k`
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
    |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hS.eigenvalues r1, ρ, C, v2, hμ1_pos, hμ1_lt, hρ0, hρ_lt, hC0, hv2_strict, hv2_mean,
    by rw [hv2_norm_eq]; norm_num, ?_⟩
  intro k _hk i j
  dsimp only
  rw [hMk_entry k i j, hv2_norm_eq, div_one]
  -- Peel off `r0` and `r1` from the sum
  have hpeel : (∑ r : Fin n, (hS.eigenvalues r) ^ k *
      ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j)))) -
      (pi j + hS.eigenvalues r1 ^ k * (v2 i * (pi j * v2 j))) =
      ∑ r ∈ (Finset.univ.erase r0).erase r1, (hS.eigenvalues r) ^ k *
        ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))) := by
    have hr0_mem : r0 ∈ Finset.univ := Finset.mem_univ r0
    have hr1_mem : r1 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩
    rw [← Finset.add_sum_erase _ _ hr0_mem, ← Finset.add_sum_erase _ _ hr1_mem]
    have hterm0 : (hS.eigenvalues r0) ^ k *
        ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r0 i * (hS.eigenvectorBasis r0 j * Real.sqrt (pi j))) =
        pi j := by
      rw [hμ0, one_pow, one_mul, hu0 i, hu0 j]
      have hsq_j : Real.sqrt (pi j) ^ 2 = pi j := Real.sq_sqrt (le_of_lt (hpi.1 j))
      field_simp [hsqrt_ne i]; rw [hsq_j]
    have hterm1 : (hS.eigenvalues r1) ^ k *
        ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r1 i * (hS.eigenvectorBasis r1 j * Real.sqrt (pi j))) =
        hS.eigenvalues r1 ^ k * (v2 i * (pi j * v2 j)) := by
      dsimp only [v2]
      have hsq_j : Real.sqrt (pi j) ^ 2 = pi j := Real.sq_sqrt (le_of_lt (hpi.1 j))
      field_simp [hsqrt_ne i, hsqrt_ne j]; rw [hsq_j]
    rw [hterm0, hterm1]; ring
  rw [hpeel]
  have habs_le : |∑ r ∈ (Finset.univ.erase r0).erase r1, (hS.eigenvalues r) ^ k *
      ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j)))| ≤
      C * ρ ^ k := by
    calc |∑ r ∈ (Finset.univ.erase r0).erase r1, (hS.eigenvalues r) ^ k *
            ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j)))|
        ≤ ∑ r ∈ (Finset.univ.erase r0).erase r1, |(hS.eigenvalues r) ^ k *
            ((Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ (Finset.univ.erase r0).erase r1,
            |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))| * ρ ^ k := by
          apply Finset.sum_le_sum; intro r hr
          rw [abs_mul, abs_pow, mul_comm]
          have hr1_ne : r ≠ r1 := (Finset.mem_erase.mp hr).1
          have hr0_ne : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgap r hr0_ne hr1_ne) k) (abs_nonneg _)
      _ = (∑ r ∈ (Finset.univ.erase r0).erase r1,
            |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))|) * ρ ^ k := by
          rw [← Finset.sum_mul]
      _ ≤ C * ρ ^ k := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ0 k)
          have hsub1 : ∑ r ∈ (Finset.univ.erase r0).erase r1,
              |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))| ≤
              ∑ r : Fin n,
              |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          have hsub2 : (∑ r : Fin n,
              |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j * Real.sqrt (pi j))|) ≤
              ∑ j' : Fin n, ∑ r : Fin n,
              |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j' * Real.sqrt (pi j'))| :=
            Finset.single_le_sum
              (f := fun j' : Fin n => ∑ r : Fin n,
                |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j' * Real.sqrt (pi j'))|)
              (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          have hsub3 : (∑ j' : Fin n, ∑ r : Fin n,
              |(Real.sqrt (pi i))⁻¹ * hS.eigenvectorBasis r i * (hS.eigenvectorBasis r j' * Real.sqrt (pi j'))|) ≤ C :=
            Finset.single_le_sum
              (f := fun i' : Fin n => ∑ j' : Fin n, ∑ r : Fin n,
                |(Real.sqrt (pi i'))⁻¹ * hS.eigenvectorBasis r i' * (hS.eigenvectorBasis r j' * Real.sqrt (pi j'))|)
              (fun i' _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          exact le_trans hsub1 (le_trans hsub2 hsub3)
  exact abs_le.mp habs_le

end MainEquivalence

/-! ## Section 4 (M4): Exact `C_3` Numerical Semigroup `⟨2, 5⟩` (Frobenius Number 3) -/

section C3Witness

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The 3-element chain `C_3 = {0 < 1 < 2}` as a Mathlib `PartialOrder (Fin 3)`. -/
@[instance_reducible]
def c3Poset : PartialOrder (Fin 3) := inferInstance

/-- Uniform stationary distribution on `Fin 3`. -/
def unif3 : Fin 3 → F := fun _ => (1 : F) / 3

/-- Integer components of the strictly increasing subdominant eigenvector `v2 = (-5, -4, 9)`. -/
def v2C3Int : Fin 3 → ℤ
  | ⟨0, _⟩ => -5
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 9

/-- Integer components of the orthogonal third eigenvector `v3 = (13, -14, 1)`. -/
def v3C3Int : Fin 3 → ℤ
  | ⟨0, _⟩ => 13
  | ⟨1, _⟩ => -14
  | ⟨2, _⟩ => 1

/-- Spectral family on `C_3`: `1/3 + c2 * v2_i * v2_j / 122 + c3 * v3_i * v3_j / 366`. -/
def c3SpectralMat (c2 c3 : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j =>
    (1 : F) / 3 + c2 * ((v2C3Int i * v2C3Int j : ℤ) : F) / 122 +
    c3 * ((v3C3Int i * v3C3Int j : ℤ) : F) / 366

/-- Explicit strictly positive uniform-reversible chain `P_C3` with `λ₂ = 1/3`, `λ₃ = -1/6`. -/
def P_C3 : Matrix (Fin 3) (Fin 3) F :=
  c3SpectralMat ((1 : F) / 3) (-(1 : F) / 6)

/-- **Main Theorem M4 (`c3_numerical_semigroup_2_5`)**:
On `C_3 = {0 < 1 < 2}` with uniform stationary distribution `unif3`, `P_C3` is strictly positive,
stochastic, uniform-reversible, satisfies `HasSubdominantMode c3Poset P_C3 unif3`, and its
monotone-power set is EXACTLY the numerical semigroup `⟨2, 5⟩ = {k ≥ 1 : k = 2 ∨ 4 ≤ k}`
(Frobenius number `3`: non-monotone at `k = 1, 3`; monotone at `k = 2` and all `k ≥ 4`). -/
theorem c3_numerical_semigroup_2_5 :
    IsStrictlyPos (P_C3 (F := F)) ∧ IsStochastic (P_C3 (F := F)) ∧
    IsReversible (P_C3 (F := F)) unif3 ∧ HasSubdominantMode c3Poset (P_C3 (F := F)) unif3 ∧
    (∀ k : ℕ, 1 ≤ k → (IsStochMonotone c3Poset ((P_C3 (F := F)) ^ k) ↔ (k = 2 ∨ 4 ≤ k))) := by
  let lam2 : F := (1 : F) / 3
  let lam3 : F := -(1 : F) / 6
  have hsp : IsStrictlyPos (P_C3 (F := F)) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [P_C3, c3SpectralMat, v2C3Int, v3C3Int] <;> norm_num
  have hstoch : IsStochastic (P_C3 (F := F)) := by
    refine ⟨fun i j => le_of_lt (hsp i j), fun i => ?_⟩
    fin_cases i <;> simp [P_C3, c3SpectralMat, v2C3Int, v3C3Int, Fin.sum_univ_three] <;> norm_num
  have hrev : IsReversible (P_C3 (F := F)) unif3 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [P_C3, c3SpectralMat, unif3, v2C3Int, v3C3Int] <;> norm_num
  have hmul_spec : ∀ a2 a3 b2 b3 : F,
      c3SpectralMat a2 a3 * c3SpectralMat b2 b3 = c3SpectralMat (a2 * b2) (a3 * b3) := by
    intro a2 a3 b2 b3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, c3SpectralMat, v2C3Int, v3C3Int] <;> ring
  have hpow : ∀ k : ℕ, 1 ≤ k → (P_C3 (F := F)) ^ k = c3SpectralMat (lam2 ^ k) (lam3 ^ k) := by
    intro k hk; cases k with
    | zero => omega
    | succ k' =>
      clear hk; induction k' with
      | zero => simp [P_C3, lam2, lam3]
      | succ k' ih =>
        rw [pow_succ, ih]
        change c3SpectralMat (lam2 ^ (k' + 1)) (lam3 ^ (k' + 1)) * c3SpectralMat lam2 lam3 = _
        rw [hmul_spec, ← pow_succ, ← pow_succ]
  have hsub : HasSubdominantMode c3Poset (P_C3 (F := F)) unif3 := by
    let v2 : Fin 3 → F := fun i => (v2C3Int i : F)
    have hv2_mean : expect (unif3 (F := F)) v2 = 0 := by
      simp [expect, unif3, v2, v2C3Int, Fin.sum_univ_three]; norm_num
    have hv2_norm_eq : l2NormSq (unif3 (F := F)) v2 = 122 / 3 := by
      simp [l2NormSq, expect, unif3, v2, v2C3Int, Fin.sum_univ_three]; norm_num
    have hv2_strict : IsStrictlyInc c3Poset v2 := by
      intro x y hxy hne
      change x.val ≤ y.val at hxy
      fin_cases x <;> fin_cases y <;> simp [v2, v2C3Int] at hxy hne ⊢ <;> norm_num
    refine ⟨lam2, (1 : F) / 6, 1, v2, by dsimp [lam2]; norm_num, by dsimp [lam2]; norm_num,
      by norm_num, by dsimp [lam2]; norm_num, by norm_num, hv2_strict, hv2_mean,
      by rw [hv2_norm_eq]; norm_num, ?_⟩
    intro k hk i j; rw [hpow k hk]; dsimp only
    rw [hv2_norm_eq]
    have herr_eq : c3SpectralMat (lam2 ^ k) (lam3 ^ k) i j -
        (unif3 j + lam2 ^ k * (v2 i * (unif3 j * v2 j) / (122 / 3))) =
        lam3 ^ k * (((v3C3Int i * v3C3Int j : ℤ) : F) / 366) := by
      simp only [c3SpectralMat, Matrix.of_apply, unif3, v2]; push_cast; ring
    rw [herr_eq, one_mul]
    have hlam3_abs : -(1 / 6 : F) ^ k ≤ lam3 ^ k ∧ lam3 ^ k ≤ (1 / 6 : F) ^ k := by
      have hlam3_eq : lam3 = -((1 : F) / 6) := by dsimp [lam3]; ring
      rw [hlam3_eq, neg_pow]
      have hpos : (0 : F) ≤ (1 / 6 : F) ^ k := by positivity
      rcases neg_one_pow_eq_or F k with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
    have hcoeff : -1 ≤ (((v3C3Int i * v3C3Int j : ℤ) : F) / 366) ∧
        (((v3C3Int i * v3C3Int j : ℤ) : F) / 366) ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp [v3C3Int] <;> norm_num
    constructor <;> nlinarith
  refine ⟨hsp, hstoch, hrev, hsub, fun k hk => ?_⟩
  let sgnK : ℤ := if k % 2 = 0 then 1 else -1
  let scaleK : F := ((1 : F) / 6) ^ k / 366
  have hscale_pos : 0 < scaleK := by dsimp [scaleK]; positivity
  have hpow2_eq : lam2 ^ k = ((2 ^ k : ℕ) : F) * ((1 : F) / 6) ^ k := by
    have h26 : lam2 = (2 : F) * ((1 : F) / 6) := by dsimp [lam2]; ring
    rw [h26, mul_pow]; push_cast; rfl
  have hpow3_eq : lam3 ^ k = (sgnK : F) * ((1 : F) / 6) ^ k := by
    have hneg : lam3 = (-1 : F) * ((1 : F) / 6) := by dsimp [lam3]; ring
    rw [hneg, mul_pow]
    congr 1; dsimp only [sgnK]
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte, Int.cast_one]
      have hev : Even k := Nat.even_iff.mpr he
      exact hev.neg_one_pow
    · simp only [he, ↓reduceIte, Int.cast_neg, Int.cast_one]
      have hodd : Odd k := Nat.odd_iff.mpr (by omega)
      exact hodd.neg_one_pow
  have hdiff_formula : ∀ (x y : Fin 3) (s2 s3 : ℤ) (U : Fin 3 → Prop),
      s2 = (∑ j : Fin 3, @ite ℤ (U j) (Classical.propDecidable _) (v2C3Int j) 0) →
      s3 = (∑ j : Fin 3, @ite ℤ (U j) (Classical.propDecidable _) (v3C3Int j) 0) →
      ((P_C3 (F := F)) ^ k).mulVec (ind U) y - ((P_C3 (F := F)) ^ k).mulVec (ind U) x =
      scaleK * ((3 * (v2C3Int y - v2C3Int x) * s2 * ((2 ^ k : ℕ) : ℤ) +
                 (v3C3Int y - v3C3Int x) * s3 * sgnK : ℤ) : F) := by
    intro x y s2 s3 U hs2 hs3
    rw [hpow k hk]
    simp only [Matrix.mulVec, dotProduct, c3SpectralMat, Matrix.of_apply]
    rw [← Finset.sum_sub_distrib, hs2, hs3]
    simp only [Fin.sum_univ_three]
    have hite_ind : ∀ (j : Fin 3) (c : ℤ),
        (c : F) * ind U j = ((@ite ℤ (U j) (Classical.propDecidable _) c 0 : ℤ) : F) := by
      intro j c; by_cases hUj : U j
      · rw [ind_pos hUj]; simp [hUj]
      · rw [ind_neg hUj]; simp [hUj]
    have hterm : ∀ j : Fin 3,
        (1 / 3 + lam2 ^ k * ((v2C3Int y * v2C3Int j : ℤ) : F) / 122 +
         lam3 ^ k * ((v3C3Int y * v3C3Int j : ℤ) : F) / 366) * ind U j -
        (1 / 3 + lam2 ^ k * ((v2C3Int x * v2C3Int j : ℤ) : F) / 122 +
         lam3 ^ k * ((v3C3Int x * v3C3Int j : ℤ) : F) / 366) * ind U j =
        scaleK * (3 * ((v2C3Int y : F) - (v2C3Int x : F)) * ((@ite ℤ (U j) (Classical.propDecidable _) (v2C3Int j) 0 : ℤ) : F) * ((2 ^ k : ℕ) : F) +
                  ((v3C3Int y : F) - (v3C3Int x : F)) * ((@ite ℤ (U j) (Classical.propDecidable _) (v3C3Int j) 0 : ℤ) : F) * (sgnK : F)) := by
      intro j
      rw [← hite_ind j (v2C3Int j), ← hite_ind j (v3C3Int j), hpow2_eq, hpow3_eq]
      dsimp only [scaleK]; push_cast; ring
    rw [hterm 0, hterm 1, hterm 2]
    push_cast; ring
  have h2pow_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
    have hnat : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    exact_mod_cast hnat
  have h2pow_ge32 : 5 ≤ k → (32 : ℤ) ≤ (2 : ℤ) ^ k := fun h5 => by
    have hnat : 32 ≤ 2 ^ k := by
      have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h5
      simpa using this
    exact_mod_cast hnat
  constructor
  · intro hsm
    let U12 : Fin 3 → Prop := fun z => 1 ≤ z.val
    have hU12 : IsUpset c3Poset U12 := fun a b hab ha => le_trans ha hab
    have hmono01 := hsm U12 hU12 0 1 (Nat.zero_le 1)
    have hdiff := hdiff_formula 0 1 5 (-13) U12
      (by simp [Fin.sum_univ_three, U12, v2C3Int])
      (by simp [Fin.sum_univ_three, U12, v3C3Int])
    have hge0 : 0 ≤ scaleK * ((15 * ((2 ^ k : ℕ) : ℤ) + 351 * sgnK : ℤ) : F) := by
      have hsimp : 3 * (v2C3Int 1 - v2C3Int 0) * 5 * ((2 ^ k : ℕ) : ℤ) +
          (v3C3Int 1 - v3C3Int 0) * (-13) * sgnK = 15 * ((2 ^ k : ℕ) : ℤ) + 351 * sgnK := by
        simp [v2C3Int, v3C3Int]
      rw [← hsimp, ← hdiff]; linarith
    have hnum_ge : (0 : ℤ) ≤ 15 * ((2 ^ k : ℕ) : ℤ) + 351 * sgnK := by
      by_contra hlt
      have hneg : ((15 * ((2 ^ k : ℕ) : ℤ) + 351 * sgnK : ℤ) : F) < 0 := by
        exact_mod_cast (not_le.mp hlt)
      have := mul_neg_of_pos_of_neg hscale_pos hneg
      linarith
    have hne1 : k ≠ 1 := by intro h1; subst h1; dsimp [sgnK] at hnum_ge; omega
    have hne3 : k ≠ 3 := by intro h3; subst h3; dsimp [sgnK] at hnum_ge; omega
    omega
  · intro hk_mem U hU x y hxy
    by_cases hxy_eq : x = y
    · subst hxy_eq; exact le_refl _
    · by_cases h0 : U 0
      · have hall : ind (F := F) U = fun _ => 1 := funext fun z => ind_pos (hU 0 z (Nat.zero_le _) h0)
        rw [hall, mulVec_const_of_stoch (isStochastic_pow hstoch k),
            mulVec_const_of_stoch (isStochastic_pow hstoch k)]
      · by_cases h2 : U 2
        · by_cases h1 : U 1
          · suffices h : 0 ≤ ((P_C3 (F := F)) ^ k).mulVec (ind U) y - ((P_C3 (F := F)) ^ k).mulVec (ind U) x by linarith
            rw [hdiff_formula x y 5 (-13) U
              (by simp [Fin.sum_univ_three, h0, h1, h2, v2C3Int])
              (by simp [Fin.sum_univ_three, h0, h1, h2, v3C3Int])]
            apply mul_nonneg (le_of_lt hscale_pos)
            have hint : (0 : ℤ) ≤ 3 * (v2C3Int y - v2C3Int x) * 5 * ((2 ^ k : ℕ) : ℤ) +
                (v3C3Int y - v3C3Int x) * (-13) * sgnK := by
              change x.val ≤ y.val at hxy
              fin_cases x <;> fin_cases y <;> simp [v2C3Int, v3C3Int, sgnK] at hxy hxy_eq ⊢
              · rcases hk_mem with rfl | h4
                · decide
                · by_cases h5 : 5 ≤ k
                  · have := h2pow_ge32 h5; split_ifs <;> omega
                  · have hk4 : k = 4 := by omega
                    subst hk4; decide
              · split_ifs <;> omega
              · split_ifs <;> omega
            exact_mod_cast hint
          · suffices h : 0 ≤ ((P_C3 (F := F)) ^ k).mulVec (ind U) y - ((P_C3 (F := F)) ^ k).mulVec (ind U) x by linarith
            rw [hdiff_formula x y 9 1 U
              (by simp [Fin.sum_univ_three, h0, h1, h2, v2C3Int])
              (by simp [Fin.sum_univ_three, h0, h1, h2, v3C3Int])]
            apply mul_nonneg (le_of_lt hscale_pos)
            have hint : (0 : ℤ) ≤ 3 * (v2C3Int y - v2C3Int x) * 9 * ((2 ^ k : ℕ) : ℤ) +
                (v3C3Int y - v3C3Int x) * 1 * sgnK := by
              change x.val ≤ y.val at hxy
              fin_cases x <;> fin_cases y <;> simp [v2C3Int, v3C3Int, sgnK] at hxy hxy_eq ⊢ <;>
                split_ifs <;> omega
            exact_mod_cast hint
        · have hnone : ind (F := F) U = fun _ => 0 := funext fun z =>
            ind_neg fun hz => h2 (hU z 2 (Nat.le_of_lt_succ z.isLt) hz)
          rw [hnone, mulVec_const_of_stoch (isStochastic_pow hstoch k),
              mulVec_const_of_stoch (isStochastic_pow hstoch k)]

end C3Witness

/-! ## Section 5 (M5): Never-Monotone Reversible Chains on `M_3` (Diamond) & `N_5` (Pentagon) -/

section M3AndN5Witnesses

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The 5-element diamond lattice `M_3`: `0 < 1, 2, 3 < 4` with `{1, 2, 3}` an antichain. -/
@[instance_reducible]
def m3Poset : PartialOrder (Fin 5) :=
  mkFinPoset (fun x y => x = y ∨ x.val = 0 ∨ y.val = 4)
    (fun _ => Or.inl rfl)
    (fun x y z h1 h2 => by
      rcases h1 with rfl | hx0 | hy4
      · exact h2
      · exact Or.inr (Or.inl hx0)
      · rcases h2 with rfl | hy0 | hz4 <;> [exact Or.inr (Or.inr hy4); omega; exact Or.inr (Or.inr hz4)])
    (fun x y h1 h2 => by
      rcases h1 with rfl | hx0 | hy4
      · rfl
      · rcases h2 with rfl | hy0 | hx4 <;> [rfl; exact Fin.ext (hx0.trans hy0.symm); omega]
      · rcases h2 with rfl | hy0 | hx4 <;> [rfl; omega; exact Fin.ext (hx4.trans hy4.symm)])

/-- Uniform stationary distribution on `Fin 5`. -/
def unif5 : Fin 5 → F := fun _ => (1 : F) / 5

/-- Strictly increasing subdominant eigenvector `v2 = (-5, -4, -4, 6, 7)` on `M_3`. -/
def v2M3 : Fin 5 → F
  | ⟨0, _⟩ => -5
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => -4
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 7

/-- Explicit strictly positive uniform-reversible rank-2 chain `P_M3` on `M_3`. -/
def P_M3 : Matrix (Fin 5) (Fin 5) F := rank2Mat unif5 v2M3 ((1 : F) / 2)

/-- **Main Theorem M5a (`m3_diamond_never_monotone`)**:
On the 5-element diamond lattice `M_3` with uniform stationary measure `unif5`:
`¬ IsPA m3Poset unif5`, and `P_M3` is strictly positive, stochastic, uniform-reversible,
satisfies `HasSubdominantMode m3Poset P_M3 unif5`, yet is NEVER stochastically monotone for any `k ≥ 1`. -/
theorem m3_diamond_never_monotone :
    IsFullSupportProb (unif5 (F := F)) ∧ ¬ IsPA m3Poset (unif5 (F := F)) ∧
    IsStrictlyPos (P_M3 (F := F)) ∧ IsStochastic (P_M3 (F := F)) ∧
    IsReversible (P_M3 (F := F)) unif5 ∧ HasSubdominantMode m3Poset (P_M3 (F := F)) unif5 ∧
    (∀ k : ℕ, 1 ≤ k → ¬ IsStochMonotone m3Poset ((P_M3 (F := F)) ^ k)) := by
  have hpi : IsFullSupportProb (unif5 (F := F)) := by
    refine ⟨fun _ => by dsimp [unif5]; norm_num, ?_⟩
    simp [unif5]
  let U1 : Fin 5 → Prop := fun z => z.val = 1 ∨ z.val = 2 ∨ z.val = 4
  let U2 : Fin 5 → Prop := fun z => z.val = 3 ∨ z.val = 4
  have hU1 : IsUpset m3Poset U1 := by
    intro a b hab ha; rcases hab with rfl | ha0 | hb4
    · exact ha
    · dsimp [U1] at ha; omega
    · right; right; exact hb4
  have hU2 : IsUpset m3Poset U2 := by
    intro a b hab ha; rcases hab with rfl | ha0 | hb4
    · exact ha
    · dsimp [U2] at ha; omega
    · right; exact hb4
  have hnpa : ¬ IsPA m3Poset (unif5 (F := F)) := by
    intro hpa
    have hge := hpa (ind U1) (ind U2) (ind_monotone_of_upset hU1) (ind_monotone_of_upset hU2)
    have hval : cov (unif5 (F := F)) (ind U1) (ind U2) = -(1 : F) / 25 := by
      unfold cov expect unif5
      simp only [Fin.sum_univ_five]
      rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide), ind_pos (U := U1) (by decide),
          ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide),
          ind_neg (U := U2) (by decide), ind_neg (U := U2) (by decide), ind_neg (U := U2) (by decide),
          ind_pos (U := U2) (by decide), ind_pos (U := U2) (by decide)]
      norm_num
    rw [hval] at hge; linarith
  have hmean : expect (unif5 (F := F)) v2M3 = 0 := by
    simp [expect, unif5, v2M3, Fin.sum_univ_five]; norm_num
  have hnorm_eq : l2NormSq (unif5 (F := F)) v2M3 = 142 / 5 := by
    simp [l2NormSq, expect, unif5, v2M3, Fin.sum_univ_five]; norm_num
  have hnorm : 0 < l2NormSq (unif5 (F := F)) v2M3 := by rw [hnorm_eq]; norm_num
  have hstrict : IsStrictlyInc m3Poset (v2M3 (F := F)) := by
    intro x y hxy hne
    change x = y ∨ x.val = 0 ∨ y.val = 4 at hxy
    fin_cases x <;> fin_cases y <;> simp [v2M3] at hxy hne ⊢ <;> norm_num
  have hpos_cond : ∀ i j : Fin 5, -(l2NormSq (unif5 (F := F)) v2M3) < (1 / 2 : F) * (v2M3 i * v2M3 j) := by
    intro i j; rw [hnorm_eq]
    fin_cases i <;> fin_cases j <;> simp [v2M3] <;> norm_num
  have ⟨hsp, hst, hrev, hpow, hsub⟩ :=
    rank2Mat_properties m3Poset unif5 v2M3 ((1 : F) / 2) hpi (by norm_num) (by norm_num)
      hmean hnorm hstrict hpos_cond
  have hcov_neg : cov (unif5 (F := F)) v2M3 (ind U1) < 0 := by
    rw [cov_eq_expect_of_mean_zero hmean]; unfold expect unif5
    simp only [Fin.sum_univ_five]
    rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide), ind_pos (U := U1) (by decide),
        ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide)]
    simp [v2M3]; norm_num
  have hnever := rank2_never_monotone m3Poset unif5 v2M3 ((1 : F) / 2) (by norm_num) hmean hnorm hpow
    U1 hU1 0 1 (Or.inr (Or.inl rfl)) (hstrict 0 1 (Or.inr (Or.inl rfl)) (by decide)) hcov_neg
  exact ⟨hpi, hnpa, hsp, hst, hrev, hsub, hnever⟩

/-- The 5-element pentagon lattice `N_5`: `0 < 1 < 2 < 4` and `0 < 3 < 4`. -/
@[instance_reducible]
def n5Poset : PartialOrder (Fin 5) :=
  mkFinPoset (fun x y => x = y ∨ x.val = 0 ∨ y.val = 4 ∨ (x.val = 1 ∧ y.val = 2))
    (fun _ => Or.inl rfl)
    (fun x y z h1 h2 => by
      rcases h1 with rfl | hx0 | hy4 | ⟨hx1, hy2⟩
      · exact h2
      · exact Or.inr (Or.inl hx0)
      · rcases h2 with rfl | hy0 | hz4 | ⟨hy1, hz2⟩ <;>
          [exact Or.inr (Or.inr (Or.inl hy4)); omega; exact Or.inr (Or.inr (Or.inl hz4)); omega]
      · rcases h2 with rfl | hy0 | hz4 | ⟨hy1, hz2⟩ <;>
          [exact Or.inr (Or.inr (Or.inr ⟨hx1, hy2⟩)); omega; exact Or.inr (Or.inr (Or.inl hz4)); omega])
    (fun x y h1 h2 => by
      rcases h1 with rfl | hx0 | hy4 | ⟨hx1, hy2⟩
      · rfl
      · rcases h2 with rfl | hy0 | hx4 | ⟨hy1, hx2⟩ <;> [rfl; exact Fin.ext (hx0.trans hy0.symm); omega; omega]
      · rcases h2 with rfl | hy0 | hx4 | ⟨hy1, hx2⟩ <;> [rfl; omega; exact Fin.ext (hx4.trans hy4.symm); omega]
      · rcases h2 with rfl | hy0 | hx4 | ⟨hy1, hx2⟩ <;> omega)

/-- Strictly increasing subdominant eigenvector `v2 = (-6, -5, -4, 7, 8)` on `N_5`. -/
def v2N5 : Fin 5 → F
  | ⟨0, _⟩ => -6
  | ⟨1, _⟩ => -5
  | ⟨2, _⟩ => -4
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 8

/-- Explicit strictly positive uniform-reversible rank-2 chain `P_N5` on `N_5`. -/
def P_N5 : Matrix (Fin 5) (Fin 5) F := rank2Mat unif5 v2N5 ((1 : F) / 2)

/-- **Main Theorem M5b (`n5_pentagon_never_monotone`)**:
On the 5-element non-modular pentagon lattice `N_5` with uniform stationary measure `unif5`:
`¬ IsPA n5Poset unif5`, and `P_N5` is strictly positive, stochastic, uniform-reversible,
satisfies `HasSubdominantMode n5Poset P_N5 unif5`, yet is NEVER stochastically monotone for any `k ≥ 1`. -/
theorem n5_pentagon_never_monotone :
    ¬ IsPA n5Poset (unif5 (F := F)) ∧
    IsStrictlyPos (P_N5 (F := F)) ∧ IsStochastic (P_N5 (F := F)) ∧
    IsReversible (P_N5 (F := F)) unif5 ∧ HasSubdominantMode n5Poset (P_N5 (F := F)) unif5 ∧
    (∀ k : ℕ, 1 ≤ k → ¬ IsStochMonotone n5Poset ((P_N5 (F := F)) ^ k)) := by
  have hpi : IsFullSupportProb (unif5 (F := F)) := (m3_diamond_never_monotone (F := F)).1
  let U1 : Fin 5 → Prop := fun z => z.val = 1 ∨ z.val = 2 ∨ z.val = 4
  let U2 : Fin 5 → Prop := fun z => z.val = 3 ∨ z.val = 4
  have hU1 : IsUpset n5Poset U1 := by
    intro a b hab ha; rcases hab with rfl | ha0 | hb4 | ⟨ha1, hb2⟩
    · exact ha
    · dsimp [U1] at ha; omega
    · right; right; exact hb4
    · right; left; exact hb2
  have hU2 : IsUpset n5Poset U2 := by
    intro a b hab ha; rcases hab with rfl | ha0 | hb4 | ⟨ha1, hb2⟩
    · exact ha
    · dsimp [U2] at ha; omega
    · right; exact hb4
    · dsimp [U2] at ha; omega
  have hnpa : ¬ IsPA n5Poset (unif5 (F := F)) := by
    intro hpa
    have hge := hpa (ind U1) (ind U2) (ind_monotone_of_upset hU1) (ind_monotone_of_upset hU2)
    have hval : cov (unif5 (F := F)) (ind U1) (ind U2) = -(1 : F) / 25 := by
      unfold cov expect unif5
      simp only [Fin.sum_univ_five]
      rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide), ind_pos (U := U1) (by decide),
          ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide),
          ind_neg (U := U2) (by decide), ind_neg (U := U2) (by decide), ind_neg (U := U2) (by decide),
          ind_pos (U := U2) (by decide), ind_pos (U := U2) (by decide)]
      norm_num
    rw [hval] at hge; linarith
  have hmean : expect (unif5 (F := F)) v2N5 = 0 := by
    simp [expect, unif5, v2N5, Fin.sum_univ_five]; norm_num
  have hnorm_eq : l2NormSq (unif5 (F := F)) v2N5 = 190 / 5 := by
    simp [l2NormSq, expect, unif5, v2N5, Fin.sum_univ_five]; norm_num
  have hnorm : 0 < l2NormSq (unif5 (F := F)) v2N5 := by rw [hnorm_eq]; norm_num
  have hstrict : IsStrictlyInc n5Poset (v2N5 (F := F)) := by
    intro x y hxy hne
    change x = y ∨ x.val = 0 ∨ y.val = 4 ∨ (x.val = 1 ∧ y.val = 2) at hxy
    fin_cases x <;> fin_cases y <;> simp [v2N5] at hxy hne ⊢ <;> norm_num
  have hpos_cond : ∀ i j : Fin 5, -(l2NormSq (unif5 (F := F)) v2N5) < (1 / 2 : F) * (v2N5 i * v2N5 j) := by
    intro i j; rw [hnorm_eq]
    fin_cases i <;> fin_cases j <;> simp [v2N5] <;> norm_num
  have ⟨hsp, hst, hrev, hpow, hsub⟩ :=
    rank2Mat_properties n5Poset unif5 v2N5 ((1 : F) / 2) hpi (by norm_num) (by norm_num)
      hmean hnorm hstrict hpos_cond
  have hcov_neg : cov (unif5 (F := F)) v2N5 (ind U1) < 0 := by
    rw [cov_eq_expect_of_mean_zero hmean]; unfold expect unif5
    simp only [Fin.sum_univ_five]
    rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide), ind_pos (U := U1) (by decide),
        ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide)]
    simp [v2N5]; norm_num
  have hnever := rank2_never_monotone n5Poset unif5 v2N5 ((1 : F) / 2) (by norm_num) hmean hnorm hpow
    U1 hU1 0 1 (Or.inr (Or.inl rfl)) (hstrict 0 1 (Or.inr (Or.inl rfl)) (by decide)) hcov_neg
  exact ⟨hnpa, hsp, hst, hrev, hsub, hnever⟩

end M3AndN5Witnesses

/-! ## Section 6 (M6): Non-Distributive `M_3 ⊕ 1` Uniform-PA Recovery & Universal Eventual Monotonicity -/

section M3PlusTop

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The 6-element non-distributive lattice `M_3 ⊕ 1`: `0 < 1, 2, 3 < 4 < 5`. -/
@[instance_reducible]
def m3Plus1Poset : PartialOrder (Fin 6) :=
  mkFinPoset (fun x y => x = y ∨ x.val = 0 ∨ y.val = 5 ∨ (y.val = 4 ∧ x.val ≠ 5))
    (fun _ => Or.inl rfl)
    (fun x y z h1 h2 => by
      rcases h1 with rfl | hx0 | hy5 | ⟨hy4, hxne5⟩
      · exact h2
      · exact Or.inr (Or.inl hx0)
      · rcases h2 with rfl | hy0 | hz5 | ⟨hz4, hyne5⟩ <;>
          [exact Or.inr (Or.inr (Or.inl hy5)); omega; exact Or.inr (Or.inr (Or.inl hz5)); omega]
      · rcases h2 with rfl | hy0 | hz5 | ⟨hz4, hyne5⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hy4, hxne5⟩))
        · omega
        · exact Or.inr (Or.inr (Or.inl hz5))
        · exact Or.inr (Or.inr (Or.inr ⟨hz4, hxne5⟩)))
    (fun x y h1 h2 => by
      rcases h1 with rfl | hx0 | hy5 | ⟨hy4, hxne5⟩
      · rfl
      · rcases h2 with rfl | hy0 | hx5 | ⟨hx4, hyne5⟩ <;>
          [rfl; exact Fin.ext (hx0.trans hy0.symm); omega; omega]
      · rcases h2 with rfl | hy0 | hx5 | ⟨hx4, hyne5⟩ <;>
          [rfl; omega; exact Fin.ext (hx5.trans hy5.symm); omega]
      · rcases h2 with rfl | hy0 | hx5 | ⟨hx4, hyne5⟩ <;>
          [rfl; omega; omega; exact Fin.ext (hx4.trans hy4.symm)])

/-- Least upper bound predicate in `(Fin n, P)`. -/
def IsLub {n : ℕ} (P : PartialOrder (Fin n)) (a b u : Fin n) : Prop :=
  P.le a u ∧ P.le b u ∧ ∀ z, P.le a z → P.le b z → P.le u z

/-- Greatest lower bound predicate in `(Fin n, P)`. -/
def IsGlb {n : ℕ} (P : PartialOrder (Fin n)) (a b l : Fin n) : Prop :=
  P.le l a ∧ P.le l b ∧ ∀ z, P.le z a → P.le z b → P.le z l

/-- Uniform stationary distribution on `Fin 6`. -/
def unif6 : Fin 6 → F := fun _ => (1 : F) / 6

/-- **Main Theorem M6 (`m3_plus_top_restores_uniform_pa`)**:
Adjoining a new top element to `M_3` yields `M_3 ⊕ 1`:
1. Non-distributive (`1 ∧ (2 ∨ 3) = 1 ≠ 0 = (1 ∧ 2) ∨ (1 ∧ 3)`);
2. Full-support uniform measure `unif6` IS positively associated (`IsPA m3Plus1Poset unif6`);
3. By `eventual_monotonicity_iff_pa`, EVERY `unif6`-reversible stochastic chain on `M_3 ⊕ 1`
   with `HasSubdominantMode` is eventually stochastically monotone! -/
theorem m3_plus_top_restores_uniform_pa [Archimedean F] :
    (IsLub m3Plus1Poset 2 3 4 ∧
     IsGlb m3Plus1Poset 1 4 1 ∧
     IsGlb m3Plus1Poset 1 2 0 ∧
     IsGlb m3Plus1Poset 1 3 0 ∧
     IsLub m3Plus1Poset 0 0 0 ∧
     ((1 : Fin 6) ≠ 0)) ∧
    IsFullSupportProb (unif6 (F := F)) ∧
    IsPA m3Plus1Poset (unif6 (F := F)) ∧
    (∀ M : Matrix (Fin 6) (Fin 6) F, IsStochastic M → IsReversible M unif6 →
      HasSubdominantMode m3Plus1Poset M unif6 →
      ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → IsStochMonotone m3Plus1Poset (M ^ k)) := by
  have hnondist :
      IsLub m3Plus1Poset 2 3 4 ∧ IsGlb m3Plus1Poset 1 4 1 ∧
      IsGlb m3Plus1Poset 1 2 0 ∧ IsGlb m3Plus1Poset 1 3 0 ∧
      IsLub m3Plus1Poset 0 0 0 ∧ ((1 : Fin 6) ≠ 0) := by
    refine ⟨⟨Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)), fun z h2 h3 => ?_⟩,
            ⟨Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)), fun _ h1 _ => h1⟩,
            ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), fun z h1 h2 => ?_⟩,
            ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), fun z h1 h3 => ?_⟩,
            ⟨Or.inl rfl, Or.inl rfl, fun _ h0 _ => h0⟩, by decide⟩
    · change (2 : Fin 6) = z ∨ (2 : Fin 6).val = 0 ∨ z.val = 5 ∨ (z.val = 4 ∧ (2 : Fin 6).val ≠ 5) at h2
      change (3 : Fin 6) = z ∨ (3 : Fin 6).val = 0 ∨ z.val = 5 ∨ (z.val = 4 ∧ (3 : Fin 6).val ≠ 5) at h3
      change (4 : Fin 6) = z ∨ (4 : Fin 6).val = 0 ∨ z.val = 5 ∨ (z.val = 4 ∧ (4 : Fin 6).val ≠ 5)
      fin_cases z <;> simp at h2 h3 ⊢
    · change z = (1 : Fin 6) ∨ z.val = 0 ∨ (1 : Fin 6).val = 5 ∨ ((1 : Fin 6).val = 4 ∧ z.val ≠ 5) at h1
      change z = (2 : Fin 6) ∨ z.val = 0 ∨ (2 : Fin 6).val = 5 ∨ ((2 : Fin 6).val = 4 ∧ z.val ≠ 5) at h2
      change z = (0 : Fin 6) ∨ z.val = 0 ∨ (0 : Fin 6).val = 5 ∨ ((0 : Fin 6).val = 4 ∧ z.val ≠ 5)
      fin_cases z <;> simp at h1 h2 ⊢
    · change z = (1 : Fin 6) ∨ z.val = 0 ∨ (1 : Fin 6).val = 5 ∨ ((1 : Fin 6).val = 4 ∧ z.val ≠ 5) at h1
      change z = (3 : Fin 6) ∨ z.val = 0 ∨ (3 : Fin 6).val = 5 ∨ ((3 : Fin 6).val = 4 ∧ z.val ≠ 5) at h3
      change z = (0 : Fin 6) ∨ z.val = 0 ∨ (0 : Fin 6).val = 5 ∨ ((0 : Fin 6).val = 4 ∧ z.val ≠ 5)
      fin_cases z <;> simp at h1 h3 ⊢
  have hpi : IsFullSupportProb (unif6 (F := F)) := by
    refine ⟨fun _ => by dsimp [unif6]; norm_num, ?_⟩
    simp [unif6]
  have hpa : IsPA m3Plus1Poset (unif6 (F := F)) := by
    apply ((monotone_upset_decomp_and_pa_iff_upset_pa (by decide : 1 ≤ 6) m3Plus1Poset).2.1 unif6 hpi.2).mpr
    intro U V hU hV
    let u : Fin 6 → ℤ := fun i => @ite ℤ (U i) (Classical.propDecidable (U i)) 1 0
    let v : Fin 6 → ℤ := fun i => @ite ℤ (V i) (Classical.propDecidable (V i)) 1 0
    have hind_u : ∀ i : Fin 6, (ind U i : F) = (u i : F) := fun i => by
      dsimp only [u]; by_cases h : U i
      · rw [ind_pos h]; simp [h]
      · rw [ind_neg h]; simp [h]
    have hind_v : ∀ i : Fin 6, (ind V i : F) = (v i : F) := fun i => by
      dsimp only [v]; by_cases h : V i
      · rw [ind_pos h]; simp [h]
      · rw [ind_neg h]; simp [h]
    let sumU : ℤ := u 0 + u 1 + u 2 + u 3 + u 4 + u 5
    let sumV : ℤ := v 0 + v 1 + v 2 + v 3 + v 4 + v 5
    let sumUV : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5
    have hcov_eq : cov (unif6 (F := F)) (ind U) (ind V) = ((6 * sumUV - sumU * sumV : ℤ) : F) / 36 := by
      unfold cov expect unif6
      simp only [Fin.sum_univ_six, hind_u, hind_v]
      dsimp only [sumU, sumV, sumUV]; push_cast; ring
    rw [hcov_eq]
    apply div_nonneg _ (by norm_num)
    have hint : (0 : ℤ) ≤ 6 * sumUV - sumU * sumV := by
      have hbit_u : ∀ i : Fin 6, u i = 0 ∨ u i = 1 := fun i => by
        dsimp only [u]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hbit_v : ∀ i : Fin 6, v i = 0 ∨ v i = 1 := fun i => by
        dsimp only [v]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hmono_u : ∀ i j : Fin 6, m3Plus1Poset.le i j → u i ≤ u j := fun i j hij => by
        dsimp only [u]; by_cases hi : U i
        · have hj := hU i j hij hi; simp [hi, hj]
        · by_cases hj : U j <;> simp [hi, hj]
      have hmono_v : ∀ i j : Fin 6, m3Plus1Poset.le i j → v i ≤ v j := fun i j hij => by
        dsimp only [v]; by_cases hi : V i
        · have hj := hV i j hij hi; simp [hi, hj]
        · by_cases hj : V j <;> simp [hi, hj]
      have hu01 := hmono_u 0 1 (Or.inr (Or.inl rfl))
      have hu02 := hmono_u 0 2 (Or.inr (Or.inl rfl))
      have hu03 := hmono_u 0 3 (Or.inr (Or.inl rfl))
      have hu14 := hmono_u 1 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hu24 := hmono_u 2 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hu34 := hmono_u 3 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hu45 := hmono_u 4 5 (Or.inr (Or.inr (Or.inl rfl)))
      have hv01 := hmono_v 0 1 (Or.inr (Or.inl rfl))
      have hv02 := hmono_v 0 2 (Or.inr (Or.inl rfl))
      have hv03 := hmono_v 0 3 (Or.inr (Or.inl rfl))
      have hv14 := hmono_v 1 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hv24 := hmono_v 2 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hv34 := hmono_v 3 4 (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
      have hv45 := hmono_v 4 5 (Or.inr (Or.inr (Or.inl rfl)))
      have hprod_lb : ∀ x y : ℤ, (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → 0 ≤ x * y ∧ x + y - 1 ≤ x * y := by
        intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
      have h1 := hprod_lb _ _ (hbit_u 1) (hbit_v 1)
      have h2 := hprod_lb _ _ (hbit_u 2) (hbit_v 2)
      have h3 := hprod_lb _ _ (hbit_u 3) (hbit_v 3)
      dsimp only [sumU, sumV, sumUV]
      rcases hbit_u 0 with hu0 | hu0
      · rcases hbit_u 5 with hu5 | hu5
        · have hz : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 := by omega
          rw [hu0, hu5, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]; omega
        · rcases hbit_u 4 with hu4 | hu4
          · have hz : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by omega
            rw [hu0, hu4, hu5, hz.1, hz.2.1, hz.2.2]; omega
          · rcases hbit_v 0 with hv0 | hv0
            · rcases hbit_v 5 with hv5 | hv5
              · have hz : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 := by omega
                rw [hv0, hv5, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]; omega
              · rcases hbit_v 4 with hv4 | hv4
                · have hz : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by omega
                  rw [hv0, hv4, hv5, hz.1, hz.2.1, hz.2.2, hu5]; omega
                · rw [hu0, hu4, hu5, hv0, hv4, hv5]
                  let a : ℤ := u 1 + u 2 + u 3
                  let b : ℤ := v 1 + v 2 + v 3
                  let c : ℤ := u 1 * v 1 + u 2 * v 2 + u 3 * v 3
                  have ha_rng : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
                    dsimp [a]; rcases hbit_u 1 with h | h <;> rcases hbit_u 2 with h' | h' <;>
                      rcases hbit_u 3 with h'' | h'' <;> omega
                  have hb_rng : 0 ≤ b ∧ b ≤ 3 := by
                    dsimp [b]; rcases hbit_v 1 with h | h <;> rcases hbit_v 2 with h' | h' <;>
                      rcases hbit_v 3 with h'' | h'' <;> omega
                  have hc_lb : 0 ≤ c ∧ a + b - 3 ≤ c := by dsimp [a, b, c]; omega
                  have htarget : 0 ≤ 6 * (c + 2) - (a + 2) * (b + 2) := by
                    rcases ha_rng with ha | ha | ha | ha <;> rw [ha] at hc_lb ⊢ <;> omega
                  have heq : 6 * (0 * 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + 1 * 1 + 1 * 1) -
                      (0 + u 1 + u 2 + u 3 + 1 + 1) * (0 + v 1 + v 2 + v 3 + 1 + 1) =
                      6 * (c + 2) - (a + 2) * (b + 2) := by dsimp [a, b, c]; ring
                  rw [heq]; exact htarget
            · have hall : v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 1 ∧ v 4 = 1 ∧ v 5 = 1 := by
                rcases hbit_v 1 with h | h <;> rcases hbit_v 2 with h' | h' <;>
                  rcases hbit_v 3 with h'' | h'' <;> rcases hbit_v 4 with h4' | h4' <;>
                  rcases hbit_v 5 with h5' | h5' <;> omega
              rw [hv0, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2]; omega
      · have hall : u 1 = 1 ∧ u 2 = 1 ∧ u 3 = 1 ∧ u 4 = 1 ∧ u 5 = 1 := by
          rcases hbit_u 1 with h | h <;> rcases hbit_u 2 with h' | h' <;>
            rcases hbit_u 3 with h'' | h'' <;> rcases hbit_u 4 with h4' | h4' <;>
            rcases hbit_u 5 with h5' | h5' <;> omega
        rw [hu0, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2]; omega
    exact_mod_cast hint
  have hev : ∀ M : Matrix (Fin 6) (Fin 6) F, IsStochastic M → IsReversible M unif6 →
      HasSubdominantMode m3Plus1Poset M unif6 →
      ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k → IsStochMonotone m3Plus1Poset (M ^ k) :=
    (eventual_monotonicity_iff_pa (by decide : 1 ≤ 6) m3Plus1Poset
      ⟨0, 5, Or.inr (Or.inl rfl), by decide⟩ unif6 hpi).mp hpa
  exact ⟨hnondist, hpi, hpa, hev⟩

end M3PlusTop

/-! ## Section 7 (M7): Distributive Non-FKG `B_2` & Antichain Boundaries -/

section Boundaries

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The 4-element Boolean distributive lattice `B_2`: `0 < 1, 2 < 3`. -/
@[instance_reducible]
def b2Poset : PartialOrder (Fin 4) :=
  mkFinPoset (fun x y => x = y ∨ x.val = 0 ∨ y.val = 3)
    (fun _ => Or.inl rfl)
    (fun x y z h1 h2 => by
      rcases h1 with rfl | hx0 | hy3
      · exact h2
      · exact Or.inr (Or.inl hx0)
      · rcases h2 with rfl | hy0 | hz3 <;> [exact Or.inr (Or.inr hy3); omega; exact Or.inr (Or.inr hz3)])
    (fun x y h1 h2 => by
      rcases h1 with rfl | hx0 | hy3
      · rfl
      · rcases h2 with rfl | hy0 | hx3 <;> [rfl; exact Fin.ext (hx0.trans hy0.symm); omega]
      · rcases h2 with rfl | hy0 | hx3 <;> [rfl; omega; exact Fin.ext (hx3.trans hy3.symm)])

/-- Non-FKG full-support distribution `(1/10, 4/10, 4/10, 1/10)` on `B_2`. -/
def piB2 : Fin 4 → F
  | ⟨0, _⟩ => (1 : F) / 10
  | ⟨1, _⟩ => (4 : F) / 10
  | ⟨2, _⟩ => (4 : F) / 10
  | ⟨3, _⟩ => (1 : F) / 10

/-- Strictly increasing subdominant eigenvector `v2 = (-7, -1, 2, 3)` on `B_2`. -/
def v2B2 : Fin 4 → F
  | ⟨0, _⟩ => -7
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

/-- Explicit strictly positive `piB2`-reversible rank-2 chain `P_B2` on `B_2`. -/
def P_B2 : Matrix (Fin 4) (Fin 4) F := rank2Mat piB2 v2B2 ((1 : F) / 3)

/-- The `n`-element antichain poset (`x ≤ y ↔ x = y`). -/
@[instance_reducible]
def antichainPoset (n : ℕ) : PartialOrder (Fin n) :=
  mkFinPoset (fun x y => x = y) (fun _ => rfl) (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ h _ => h)

/-- **Main Theorem M7 (`b2_non_fkg_and_antichain_boundaries`)**:
1. On the distributive Boolean lattice `B_2` with non-FKG `piB2 = (1/10, 4/10, 4/10, 1/10)`:
   `¬ IsPA b2Poset piB2`, and `P_B2` is strictly positive, stochastic, `piB2`-reversible,
   satisfies `HasSubdominantMode`, yet fails stochastic monotonicity for ALL `k ≥ 1`.
2. On the `n`-element antichain (`n ≥ 2`): EVERY matrix is vacuously 1-step stochastically
   monotone, yet `¬ IsPA (antichainPoset n) pi` for EVERY full-support `pi`. -/
theorem b2_non_fkg_and_antichain_boundaries :
    (IsFullSupportProb (piB2 (F := F)) ∧ ¬ IsPA b2Poset (piB2 (F := F)) ∧
     IsStrictlyPos (P_B2 (F := F)) ∧ IsStochastic (P_B2 (F := F)) ∧
     IsReversible (P_B2 (F := F)) piB2 ∧ HasSubdominantMode b2Poset (P_B2 (F := F)) piB2 ∧
     (∀ k : ℕ, 1 ≤ k → ¬ IsStochMonotone b2Poset ((P_B2 (F := F)) ^ k))) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ M : Matrix (Fin n) (Fin n) F, IsStochMonotone (antichainPoset n) M) ∧
      (∀ pi : Fin n → F, IsFullSupportProb pi → ¬ IsPA (antichainPoset n) pi)) := by
  constructor
  · have hpi : IsFullSupportProb (piB2 (F := F)) := by
      refine ⟨fun x => by fin_cases x <;> simp [piB2], ?_⟩
      simp [piB2, Fin.sum_univ_four]; norm_num
    let U1 : Fin 4 → Prop := fun z => z.val = 1 ∨ z.val = 3
    let U2 : Fin 4 → Prop := fun z => z.val = 2 ∨ z.val = 3
    have hU1 : IsUpset b2Poset U1 := by
      intro a b hab ha; rcases hab with rfl | ha0 | hb3
      · exact ha
      · dsimp [U1] at ha; omega
      · right; exact hb3
    have hU2 : IsUpset b2Poset U2 := by
      intro a b hab ha; rcases hab with rfl | ha0 | hb3
      · exact ha
      · dsimp [U2] at ha; omega
      · right; exact hb3
    have hnpa : ¬ IsPA b2Poset (piB2 (F := F)) := by
      intro hpa
      have hge := hpa (ind U1) (ind U2) (ind_monotone_of_upset hU1) (ind_monotone_of_upset hU2)
      have hval : cov (piB2 (F := F)) (ind U1) (ind U2) = -(3 : F) / 20 := by
        unfold cov expect
        simp only [Fin.sum_univ_four]
        rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide),
            ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide),
            ind_neg (U := U2) (by decide), ind_neg (U := U2) (by decide),
            ind_pos (U := U2) (by decide), ind_pos (U := U2) (by decide)]
        simp [piB2]; norm_num
      rw [hval] at hge; linarith
    have hmean : expect (piB2 (F := F)) v2B2 = 0 := by
      simp [expect, piB2, v2B2, Fin.sum_univ_four]; norm_num
    have hnorm_eq : l2NormSq (piB2 (F := F)) v2B2 = 78 / 10 := by
      simp [l2NormSq, expect, piB2, v2B2, Fin.sum_univ_four]; norm_num
    have hnorm : 0 < l2NormSq (piB2 (F := F)) v2B2 := by rw [hnorm_eq]; norm_num
    have hstrict : IsStrictlyInc b2Poset (v2B2 (F := F)) := by
      intro x y hxy hne
      change x = y ∨ x.val = 0 ∨ y.val = 3 at hxy
      fin_cases x <;> fin_cases y <;> simp [v2B2] at hxy hne ⊢ <;> norm_num
    have hpos_cond : ∀ i j : Fin 4, -(l2NormSq (piB2 (F := F)) v2B2) < (1 / 3 : F) * (v2B2 i * v2B2 j) := by
      intro i j; rw [hnorm_eq]
      fin_cases i <;> fin_cases j <;> simp [v2B2] <;> norm_num
    have ⟨hsp, hst, hrev, hpow, hsub⟩ :=
      rank2Mat_properties b2Poset piB2 v2B2 ((1 : F) / 3) hpi (by norm_num) (by norm_num)
        hmean hnorm hstrict hpos_cond
    have hcov_neg : cov (piB2 (F := F)) v2B2 (ind U1) < 0 := by
      rw [cov_eq_expect_of_mean_zero hmean]; unfold expect
      simp only [Fin.sum_univ_four]
      rw [ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide),
          ind_neg (U := U1) (by decide), ind_pos (U := U1) (by decide)]
      simp [piB2, v2B2]; norm_num
    have hnever := rank2_never_monotone b2Poset piB2 v2B2 ((1 : F) / 3) (by norm_num) hmean hnorm hpow
      U1 hU1 0 1 (Or.inr (Or.inl rfl)) (hstrict 0 1 (Or.inr (Or.inl rfl)) (by decide)) hcov_neg
    exact ⟨hpi, hnpa, hsp, hst, hrev, hsub, hnever⟩
  · intro n hn2
    refine ⟨fun M U _ x y hxy => by subst hxy; exact le_refl _, fun pi hpi hpa => ?_⟩
    obtain ⟨top, htop⟩ := (pa_unique_top_and_bottom (by omega : 1 ≤ n) (antichainPoset n) pi hpi hpa).1
    have h0 : (⟨0, by omega⟩ : Fin n) = top := htop ⟨0, by omega⟩
    have h1 : (⟨1, by omega⟩ : Fin n) = top := htop ⟨1, by omega⟩
    have hval := congrArg Fin.val (h0.trans h1.symm)
    simp at hval

end Boundaries

end EventualStochMonotonePA
