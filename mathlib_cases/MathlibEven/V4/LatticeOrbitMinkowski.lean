module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lattice Polytope Orbit Minkowski Sums, Parabolic Shear Hole Counts & Elliptic Permanent-Hole Obstructions

Unified Lean 4 + Mathlib (`v4.37.0-rc1`) formalization for **Case `52-1` (`52B20 → 93B03 / 93C55`)**
under the v4.0 acceptance and verification standard.

## Overview of Main Results
- **Section 1 (M1 — State-Recurrence Equivalence, Rational Convex Relaxation & Static 2D IDP Baseline)**:
  Uses Mathlib `Matrix (Fin 2) (Fin 2) ℤ`, `Matrix.det`, `Finset.sum`, and `ℚ` (`Rat`) to prove
  `inReach_iff_state_recurrence`, `inReach_implies_inConvReach`, `inConvReach_iff_rat`, and
  `identity_T0_zero_holes_all_k`.
- **Section 2 (M2 — Parabolic Shear Unimodularity, Exact Strip Relaxation & Discrete Reachability)**:
  `shearMat_det` (via `Matrix.det`), `parabolic_shear_convReach_iff`, and `parabolic_shear_reach_iff`
  (via the Subset-Sum-Interval Lemma `exists_subset_sum_interval`) for all `m ≥ 1, k ≥ 1`.
- **Section 3 (M3 — Exact Blind-Spot Characterization & Sharp `m ∈ {1, 2}` Phase Transition)**:
  `parabolic_shear_hole_iff` and `parabolic_shear_phase_transition_m1_m2`.
- **Section 4 (M4 — Unified Exact Hole Count, Two-Regime Closed Forms & Time–Shear Duality)**:
  `parabolic_shear_unified_exact_hole_count` (both duplicate-free `shearHoleList` and Mathlib
  `Finset.card` of `shearHoleFinset` equal to `∑ d ∈ Finset.Icc 1 (min (k - 1) (m - 2)), d * (k - d) * (m - 1 - d)`)
  and `parabolic_shear_closed_forms_and_duality` (asymptotic linear law, transient dual cubic law,
  and exact time–shear duality `|Hole_k(S_m, T_0)| = |Hole_{m-1}(S_{k+1}, T_0)|`).
- **Section 5 (M5 — General Finite-Order Unimodular Corner-Monoid Permanent-Hole Obstruction)**:
  `elliptic_corner_monoid_permanent_hole` for any `A : Matrix (Fin 2) (Fin 2) ℤ` with `A ^ r = 1`.
- **Section 6 (M6 — Explicit Refutation of `"-I ∈ ⟨A⟩ ⇒ Eventual Healing"` via `rot90` & `rot60`)**:
  `rot90_and_rot60_permanent_holes_refute_negI_healing` on `P_tri = [(0,0), (1,1), (2,3)]`.
- **Section 7 (M7 — Positive Elliptic Healing Contrast & Failure Boundaries)**:
  `s1_rot90_healing_and_boundary_contrasts` (`S_1 rot90 S_1^{-1}` on `T_0` has a hole at `k = 2`
  and heals completely at `k = 3`, contrasted with non-unimodular `2 I_2` and proper-sublattice
  `U_diag = [(0,0), (1,1)]`).
-/

@[expose] public section

namespace LatticeOrbitMinkowski

open Matrix Finset

/-! ## Section 1 (M1): 2D Integer Lattice, Mathlib `Matrix`, State Recurrence & Rational Convex Relaxation -/

section CoreModel

/-- The 2D integer lattice `ℤ²`. -/
abbrev Z2 := ℤ × ℤ

/-- 2×2 integer matrices via Mathlib `Matrix`. -/
abbrev Mat2Z := Matrix (Fin 2) (Fin 2) ℤ

/-- Scalar multiplication on `ℤ²`. -/
def scale2 (c : ℤ) (v : Z2) : Z2 := (c * v.1, c * v.2)

/-- Euclidean inner product on `ℤ²`. -/
def dot2 (u v : Z2) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Action of a Mathlib `2×2` integer matrix on `ℤ²`. -/
def mulVec2 (A : Mat2Z) (v : Z2) : Z2 :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

/-- Exact bridge certifying that `mulVec2` matches Mathlib's `Matrix.mulVec` on `![v.1, v.2]`. -/
theorem mulVec2_eq_matrix_mulVec (A : Mat2Z) (v : Z2) :
    mulVec2 A v = (A.mulVec ![v.1, v.2] 0, A.mulVec ![v.1, v.2] 1) := by
  simp [mulVec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma dot2_add_right (c u v : Z2) : dot2 c (u + v) = dot2 c u + dot2 c v := by
  cases c; cases u; cases v; simp [dot2]; ring

lemma dot2_scale_right (c : Z2) (s : ℤ) (u : Z2) : dot2 c (scale2 s u) = s * dot2 c u := by
  cases c; cases u; simp [dot2, scale2]; ring

lemma mulVec2_one (v : Z2) : mulVec2 (1 : Mat2Z) v = v := by
  cases v; simp [mulVec2]

lemma mulVec2_zero (A : Mat2Z) : mulVec2 A (0, 0) = (0, 0) := by
  simp [mulVec2]

lemma mulVec2_add (A : Mat2Z) (u v : Z2) :
    mulVec2 A (u + v) = mulVec2 A u + mulVec2 A v := by
  cases u; cases v; simp [mulVec2]; constructor <;> ring

lemma mulVec2_mul (A B : Mat2Z) (v : Z2) :
    mulVec2 (A * B) v = mulVec2 A (mulVec2 B v) := by
  cases v
  simp only [mulVec2, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

lemma mat_pow_mod_of_pow_eq_one {A : Mat2Z} {r : ℕ} (hr : 0 < r) (hpow : A ^ r = 1) :
    ∀ k : ℕ, A ^ k = A ^ (k % r) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hlt : k < r
    · rw [Nat.mod_eq_of_lt hlt]
    · have hk : k = r + (k - r) := by omega
      have hmod : (r + (k - r)) % r = (k - r) % r := by
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      conv_lhs => rw [hk]
      rw [pow_add, hpow, one_mul, ih (k - r) (by omega), ← hmod, ← hk]

lemma sum_mulVec2 {k : ℕ} (A : Mat2Z) (f : Fin k → Z2) :
    mulVec2 A (∑ j : Fin k, f j) = ∑ j : Fin k, mulVec2 A (f j) := by
  induction k with
  | zero => exact mulVec2_zero A
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, mulVec2_add, ih]

lemma sum_scale2 {k : ℕ} (c : ℤ) (f : Fin k → Z2) :
    (∑ j : Fin k, scale2 c (f j)) = scale2 c (∑ j : Fin k, f j) := by
  induction k with
  | zero => simp [scale2]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, ih]
    cases (∑ i : Fin k, f i.castSucc); cases f (Fin.last k)
    simp [scale2]; constructor <;> ring

/-- State-space recurrence `x_0 = (0, 0)`, `x_{t+1} = A x_t + w_t` for `t = 0, ..., k - 1`. -/
def stateRecAux (A : Mat2Z) {k : ℕ} (w : Fin k → Z2) : (t : ℕ) → t ≤ k → Z2
  | 0, _ => (0, 0)
  | t + 1, ht => mulVec2 A (stateRecAux A w t (Nat.le_of_succ_le ht)) + w ⟨t, ht⟩

/-- Terminal state `x_k` of the discrete-time linear system `x_{t+1} = A x_t + w_t`. -/
def stateRec (A : Mat2Z) {k : ℕ} (w : Fin k → Z2) : Z2 :=
  stateRecAux A w k (le_refl k)

/-- Exact discrete `k`-step orbit Minkowski sum `R_k(A, U) = ∑_{j=0}^{k-1} A^j U`. -/
def InReach (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2) : Prop :=
  ∃ u : Fin k → Z2, (∀ j : Fin k, u j ∈ U) ∧
    (∑ j : Fin k, mulVec2 (A ^ j.val) (u j)) = p

/-- **Main Theorem M1a (`inReach_iff_state_recurrence`)**:
For every `A : Matrix (Fin 2) (Fin 2) ℤ`, input list `U`, horizon `k`, and target `p : ℤ²`,
`InReach A U k p` holds iff there exists a control sequence `w : Fin k → ℤ²` with `w t ∈ U`
whose state trajectory `x_0 = 0, x_{t+1} = A x_t + w_t` reaches `x_k = p`. -/
theorem inReach_iff_state_recurrence (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2) :
    InReach A U k p ↔
    ∃ w : Fin k → Z2, (∀ t : Fin k, w t ∈ U) ∧ stateRec A w = p := by
  have hrec : ∀ (k : ℕ) (w : Fin k → Z2),
      stateRec A w = ∑ j : Fin k, mulVec2 (A ^ j.val) (w ⟨k - 1 - j.val, by omega⟩) := by
    intro k
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w
      let w' : Fin k → Z2 := fun t => w ⟨t.val, by omega⟩
      have hstep : stateRec A w = mulVec2 A (stateRec A w') + w ⟨k, Nat.lt_succ_self k⟩ := by
        change mulVec2 A (stateRecAux A w k (Nat.le_succ k)) + w ⟨k, Nat.lt_succ_self k⟩ =
               mulVec2 A (stateRecAux A w' k (le_refl k)) + w ⟨k, Nat.lt_succ_self k⟩
        congr 2
        have heq : ∀ (t : ℕ) (ht : t ≤ k),
            stateRecAux A w t (le_trans ht (Nat.le_succ k)) = stateRecAux A w' t ht := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht => unfold stateRecAux; rw [iht (Nat.le_of_succ_le ht)]
        exact heq k (le_refl k)
      rw [hstep, ih w', sum_mulVec2, Fin.sum_univ_succ, add_comm]
      congr 1
      · simp only [Fin.val_zero, pow_zero, mulVec2_one]
        exact congrArg w (Fin.ext (by dsimp only; omega))
      · apply Finset.sum_congr rfl; intro j _
        have hweq : w ⟨k + 1 - 1 - (j.val + 1), by omega⟩ = w' ⟨k - 1 - j.val, by omega⟩ := by
          dsimp only [w']; congr 1; apply Fin.ext; dsimp only; omega
        simp only [Fin.val_succ, pow_succ', mulVec2_mul, hweq]
  constructor
  · rintro ⟨u, hu, hsum⟩
    refine ⟨fun t => u ⟨k - 1 - t.val, by omega⟩, fun t => hu _, ?_⟩
    rw [hrec, ← hsum]
    apply Finset.sum_congr rfl; intro j _
    congr 2; apply Fin.ext; dsimp only; omega
  · rintro ⟨w, hw, hst⟩
    refine ⟨fun j => w ⟨k - 1 - j.val, by omega⟩, fun j => hw _, ?_⟩
    rw [← hst, hrec]

/-- Weighted integer linear combination `∑_i w_i * v_i` of parallel lists. -/
def weightedSum : List ℕ → List Z2 → Z2
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | a :: ws, v :: vs => scale2 (a : ℤ) v + weightedSum ws vs

lemma weightedSum_add (w1 w2 : List ℕ) (V : List Z2)
    (h1 : w1.length = V.length) (h2 : w2.length = V.length) :
    weightedSum (List.zipWith (· + ·) w1 w2) V = weightedSum w1 V + weightedSum w2 V := by
  induction V generalizing w1 w2 with
  | nil => cases w1 <;> cases w2 <;> simp [weightedSum] at *
  | cons v vs ih =>
    cases w1 with
    | nil => simp at h1
    | cons a1 ws1 =>
      cases w2 with
      | nil => simp at h2
      | cons a2 ws2 =>
        simp only [List.length_cons, Nat.succ.injEq] at h1 h2
        simp only [List.zipWith_cons_cons, weightedSum, ih ws1 ws2 h1 h2]
        cases v; cases weightedSum ws1 vs; cases weightedSum ws2 vs
        simp only [scale2, Prod.mk_add_mk, Prod.mk.injEq, Int.natCast_add]
        constructor <;> ring

lemma weightedSum_scale (c : ℕ) (w : List ℕ) (V : List Z2) :
    weightedSum (w.map (c * ·)) V = scale2 (c : ℤ) (weightedSum w V) := by
  induction V generalizing w with
  | nil => cases w <;> simp [weightedSum, scale2]
  | cons v vs ih =>
    cases w with
    | nil => simp [weightedSum, scale2]
    | cons a ws =>
      simp only [List.map_cons, weightedSum, ih ws]
      cases v; cases weightedSum ws vs
      simp only [scale2, Prod.mk_add_mk, Prod.mk.injEq, Int.natCast_mul]
      constructor <;> ring

lemma list_sum_map_mul (c : ℕ) (w : List ℕ) : (w.map (c * ·)).sum = c * w.sum := by
  induction w with
  | nil => simp
  | cons a ws ih => simp [ih, Nat.mul_add]

lemma list_sum_zipWith_add (w1 w2 : List ℕ) (h : w1.length = w2.length) :
    (List.zipWith (· + ·) w1 w2).sum = w1.sum + w2.sum := by
  induction w1 generalizing w2 with
  | nil => cases w2 <;> simp at *
  | cons a1 ws1 ih =>
    cases w2 with
    | nil => simp at h
    | cons a2 ws2 =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.sum_cons, ih ws2 h]
      omega

lemma dot2_weightedSum_le (c : Z2) (M : ℤ) (w : List ℕ) (V : List Z2)
    (hlen : w.length = V.length) (hM : ∀ v ∈ V, dot2 c v ≤ M) :
    dot2 c (weightedSum w V) ≤ (w.sum : ℤ) * M := by
  induction V generalizing w with
  | nil =>
    cases w with
    | nil => simp [weightedSum, dot2]
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases w with
    | nil => simp at hlen
    | cons a ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [weightedSum, List.sum_cons, Int.natCast_add, Int.add_mul]
      rw [dot2_add_right, dot2_scale_right]
      have hv : dot2 c v ≤ M := hM v (List.mem_cons_self ..)
      have hvs : dot2 c (weightedSum ws vs) ≤ (ws.sum : ℤ) * M :=
        ih ws hlen (fun u hu => hM u (List.mem_cons_of_mem _ hu))
      have hmul : (a : ℤ) * dot2 c v ≤ (a : ℤ) * M :=
        Int.mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg a)
      omega

/-- Exact rational convex combination with denominator `D`: `q = D · x` for `x ∈ conv_ℚ(V)`. -/
def InConvHullD (V : List Z2) (D : ℕ) (q : Z2) : Prop :=
  ∃ w : List ℕ, w.length = V.length ∧ w.sum = D ∧ weightedSum w V = q

/-- Exact continuous `k`-step Minkowski convex relaxation `p ∈ (∑_{j=0}^{k-1} conv_ℚ(A^j U)) ∩ ℤ²`. -/
def InConvReach (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2) : Prop :=
  ∃ (D : ℕ) (q : Fin k → Z2), 0 < D ∧
    (∀ j : Fin k, InConvHullD (U.map (mulVec2 (A ^ j.val))) D (q j)) ∧
    (∑ j : Fin k, q j) = scale2 (D : ℤ) p

/-- Exact `k`-step reachability blind spot (hole) predicate. -/
def InHole (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2) : Prop :=
  InConvReach A U k p ∧ ¬ InReach A U k p

lemma inConvHullD_of_mem {V : List Z2} {v : Z2} (hv : v ∈ V) :
    InConvHullD V 1 v := by
  induction V with
  | nil => cases hv
  | cons x xs ih =>
    cases hv with
    | head =>
      refine ⟨1 :: List.replicate xs.length 0, by simp, ?_, ?_⟩
      · have hz : ∀ n : ℕ, (List.replicate n 0).sum = 0 := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ, ihn]
        simp [hz]
      · have hwz : ∀ L : List Z2, weightedSum (List.replicate L.length 0) L = (0, 0) := by
          intro L; induction L with
          | nil => rfl
          | cons y ys ihl =>
            simp only [List.length_cons, List.replicate_succ, weightedSum, ihl]
            cases y; simp [scale2]
        simp only [weightedSum, hwz]
        cases v; simp [scale2]
    | tail _ hmem =>
      rcases ih hmem with ⟨w, hlen, hsum, hw⟩
      refine ⟨0 :: w, by simp [hlen], by simp [hsum], ?_⟩
      simp only [weightedSum, hw]
      cases x; cases v; simp [scale2]

lemma inConvHullD_scale {V : List Z2} {D : ℕ} {q : Z2} (c : ℕ)
    (h : InConvHullD V D q) : InConvHullD V (c * D) (scale2 (c : ℤ) q) := by
  rcases h with ⟨w, hlen, hsum, hw⟩
  exact ⟨w.map (c * ·), by simp [hlen], by rw [list_sum_map_mul, hsum],
         by rw [weightedSum_scale, hw]⟩

lemma inConvHullD_add {V : List Z2} {D1 D2 : ℕ} {q1 q2 : Z2}
    (h1 : InConvHullD V D1 q1) (h2 : InConvHullD V D2 q2) :
    InConvHullD V (D1 + D2) (q1 + q2) := by
  rcases h1 with ⟨w1, hlen1, hsum1, hw1⟩
  rcases h2 with ⟨w2, hlen2, hsum2, hw2⟩
  refine ⟨List.zipWith (· + ·) w1 w2, ?_, ?_, ?_⟩
  · simp [hlen1, hlen2]
  · rw [list_sum_zipWith_add w1 w2 (by omega), hsum1, hsum2]
  · rw [weightedSum_add w1 w2 V hlen1 hlen2, hw1, hw2]

/-- **Main Theorem M1b (`inReach_implies_inConvReach`)**:
Every discrete `k`-step reachable point lies in the exact rational convex relaxation. -/
theorem inReach_implies_inConvReach (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2)
    (h : InReach A U k p) : InConvReach A U k p := by
  rcases h with ⟨u, hu, hsum⟩
  refine ⟨1, fun j => mulVec2 (A ^ j.val) (u j), by omega, ?_, ?_⟩
  · intro j
    exact inConvHullD_of_mem (List.mem_map_of_mem (hu j))
  · rw [hsum]; cases p; simp [scale2]

/-- Exact Mathlib `ℚ` (`Rat`) formulation of the rational convex relaxation:
`InConvReach A U k p` implies (and is equivalent to) the existence of explicit non-negative
rational simplex weights `r : Fin k → Fin U.length → ℚ` summing to `1` at each step `j`
whose Minkowski sum equals `(p.1, p.2)` in `ℚ × ℚ`. -/
theorem inConvReach_iff_rat (A : Mat2Z) (U : List Z2) (k : ℕ) (p : Z2) :
    InConvReach A U k p ↔
    ∃ r : Fin k → Fin U.length → ℚ,
      (∀ j i, 0 ≤ r j i) ∧
      (∀ j, (∑ i : Fin U.length, r j i) = 1) ∧
      (∑ j : Fin k, ∑ i : Fin U.length, r j i * ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ)) = (p.1 : ℚ) ∧
      (∑ j : Fin k, ∑ i : Fin U.length, r j i * ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ)) = (p.2 : ℚ) := by
  have hlist_sum_fin : ∀ (w : List ℕ) (V : List Z2) (hlen : w.length = V.length),
      (w.sum : ℚ) = ∑ i : Fin V.length, ((w.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ) ∧
      ((weightedSum w V).1 : ℚ) = ∑ i : Fin V.length, ((w.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ) * ((V.get i).1 : ℚ) ∧
      ((weightedSum w V).2 : ℚ) = ∑ i : Fin V.length, ((w.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ) * ((V.get i).2 : ℚ) := by
    intro w V hlen
    induction V generalizing w with
    | nil =>
      cases w with
      | nil => simp [weightedSum]
      | cons _ _ => simp at hlen
    | cons v vs ih =>
      cases w with
      | nil => simp at hlen
      | cons a ws =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rcases ih ws hlen with ⟨hs, h1, h2⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [List.sum_cons, Nat.cast_add, hs]
          change (a : ℚ) + (∑ i : Fin vs.length, ((ws.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ)) =
            ∑ i : Fin (vs.length + 1), (((a :: ws).get ⟨i.val, by simp [hlen]; omega⟩ : ℕ) : ℚ)
          symm; rw [Fin.sum_univ_succ]; rfl
        · simp only [weightedSum, scale2, Prod.fst_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, h1]
          change (a : ℚ) * (v.1 : ℚ) + (∑ i : Fin vs.length, ((ws.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ) * ((vs.get i).1 : ℚ)) =
            ∑ i : Fin (vs.length + 1), (((a :: ws).get ⟨i.val, by simp [hlen]; omega⟩ : ℕ) : ℚ) * (((v :: vs).get i).1 : ℚ)
          symm; rw [Fin.sum_univ_succ]; rfl
        · simp only [weightedSum, scale2, Prod.snd_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, h2]
          change (a : ℚ) * (v.2 : ℚ) + (∑ i : Fin vs.length, ((ws.get ⟨i.val, hlen.symm ▸ i.isLt⟩ : ℕ) : ℚ) * ((vs.get i).2 : ℚ)) =
            ∑ i : Fin (vs.length + 1), (((a :: ws).get ⟨i.val, by simp [hlen]; omega⟩ : ℕ) : ℚ) * (((v :: vs).get i).2 : ℚ)
          symm; rw [Fin.sum_univ_succ]; rfl
  constructor
  · rintro ⟨D, q, hD, hq, hsum⟩
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hex : ∀ j : Fin k, ∃ w : List ℕ, w.length = U.length ∧ w.sum = D ∧
        weightedSum w (U.map (mulVec2 (A ^ j.val))) = q j := by
      intro j
      rcases hq j with ⟨w, hlen, hsumw, hw⟩
      rw [List.length_map] at hlen
      exact ⟨w, hlen, hsumw, hw⟩
    let w : Fin k → List ℕ := fun j => Classical.choose (hex j)
    have hw_spec : ∀ j : Fin k, (w j).length = U.length ∧ (w j).sum = D ∧
        weightedSum (w j) (U.map (mulVec2 (A ^ j.val))) = q j :=
      fun j => Classical.choose_spec (hex j)
    refine ⟨fun j i => (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) / (D : ℚ), ?_, ?_, ?_, ?_⟩
    · intro j i; positivity
    · intro j
      have h1 := (hlist_sum_fin (w j) (U.map (mulVec2 (A ^ j.val)))
        (by rw [(hw_spec j).1, List.length_map])).1
      have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
      have hsum_eq : (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ)) = (D : ℚ) := by
        have hsumD : ((w j).sum : ℚ) = (D : ℚ) := by exact_mod_cast (hw_spec j).2.1
        have htr : (∑ i : Fin (U.map (mulVec2 (A ^ j.val))).length,
            (((w j).get ⟨i.val, by rw [(hw_spec j).1, ← hlen_map]; exact i.isLt⟩ : ℕ) : ℚ)) =
            ∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) :=
          Finset.sum_equiv (finCongr hlen_map) (by simp) (by intro i _; rfl)
        rw [← htr, ← h1, hsumD]
      rw [← Finset.sum_div, hsum_eq, div_self hDne]
    · have hstep : ∀ j : Fin k,
          (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) / (D : ℚ) *
            ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ)) = ((q j).1 : ℚ) / (D : ℚ) := by
        intro j
        have h2 := (hlist_sum_fin (w j) (U.map (mulVec2 (A ^ j.val)))
          (by rw [(hw_spec j).1, List.length_map])).2.1
        have hqeq : ((weightedSum (w j) (U.map (mulVec2 (A ^ j.val)))).1 : ℚ) = ((q j).1 : ℚ) := by
          rw [(hw_spec j).2.2]
        have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
        have hsum_eq : (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) *
            ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ)) = ((q j).1 : ℚ) := by
          rw [← hqeq, h2]
          exact (Finset.sum_equiv (finCongr hlen_map) (by simp) (by
            intro i _; simp [List.get_eq_getElem])).symm
        calc (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) / (D : ℚ) *
              ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ))
            = ∑ i : Fin U.length, ((((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) *
              ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ)) / (D : ℚ) := by
                apply Finset.sum_congr rfl; intro i _; ring
          _ = ((q j).1 : ℚ) / (D : ℚ) := by rw [← Finset.sum_div, hsum_eq]
      simp_rw [hstep, ← Finset.sum_div]
      have hfst : (∑ j : Fin k, ((q j).1 : ℚ)) = (D : ℚ) * (p.1 : ℚ) := by
        have hq1 : (∑ j : Fin k, (q j).1) = (D : ℤ) * p.1 := by
          have := congrArg Prod.fst hsum
          simpa [Prod.fst_sum, scale2] using this
        have hcast : ((∑ j : Fin k, (q j).1 : ℤ) : ℚ) = ((D : ℤ) * p.1 : ℤ) := by rw [hq1]
        simpa [Int.cast_sum] using hcast
      rw [hfst, mul_div_cancel_left₀ _ hDne]
    · have hstep : ∀ j : Fin k,
          (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) / (D : ℚ) *
            ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ)) = ((q j).2 : ℚ) / (D : ℚ) := by
        intro j
        have h2 := (hlist_sum_fin (w j) (U.map (mulVec2 (A ^ j.val)))
          (by rw [(hw_spec j).1, List.length_map])).2.2
        have hqeq : ((weightedSum (w j) (U.map (mulVec2 (A ^ j.val)))).2 : ℚ) = ((q j).2 : ℚ) := by
          rw [(hw_spec j).2.2]
        have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
        have hsum_eq : (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) *
            ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ)) = ((q j).2 : ℚ) := by
          rw [← hqeq, h2]
          exact (Finset.sum_equiv (finCongr hlen_map) (by simp) (by
            intro i _; simp [List.get_eq_getElem])).symm
        calc (∑ i : Fin U.length, (((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) / (D : ℚ) *
              ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ))
            = ∑ i : Fin U.length, ((((w j).get ⟨i.val, (hw_spec j).1.symm ▸ i.isLt⟩ : ℕ) : ℚ) *
              ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ)) / (D : ℚ) := by
                apply Finset.sum_congr rfl; intro i _; ring
          _ = ((q j).2 : ℚ) / (D : ℚ) := by rw [← Finset.sum_div, hsum_eq]
      simp_rw [hstep, ← Finset.sum_div]
      have hsnd : (∑ j : Fin k, ((q j).2 : ℚ)) = (D : ℚ) * (p.2 : ℚ) := by
        have hq2 : (∑ j : Fin k, (q j).2) = (D : ℤ) * p.2 := by
          have := congrArg Prod.snd hsum
          simpa [Prod.snd_sum, scale2] using this
        have hcast : ((∑ j : Fin k, (q j).2 : ℤ) : ℚ) = ((D : ℤ) * p.2 : ℤ) := by rw [hq2]
        simpa [Int.cast_sum] using hcast
      rw [hsnd, mul_div_cancel_left₀ _ hDne]
  · rintro ⟨r, hr0, hr1, hsum1, hsum2⟩
    let D : ℕ := ∏ j : Fin k, ∏ i : Fin U.length, (r j i).den
    have hDpos : 0 < D := Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (r j i).den_pos
    have hdvd : ∀ j i, (r j i).den ∣ D := fun j i =>
      dvd_trans (Finset.dvd_prod_of_mem (fun i => (r j i).den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun j => ∏ i : Fin U.length, (r j i).den) (Finset.mem_univ j))
    let wN : Fin k → Fin U.length → ℕ := fun j i => (r j i).num.toNat * (D / (r j i).den)
    have hwN_cast : ∀ j i, ((wN j i : ℕ) : ℚ) = (D : ℚ) * r j i := by
      intro j i
      have hnum0 : 0 ≤ (r j i).num := Rat.num_nonneg.mpr (hr0 j i)
      have hden_ne : ((r j i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r j i).den_nz
      have hdiv : ((D / (r j i).den : ℕ) : ℚ) * ((r j i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd j i)
      have hnum_eq : (((r j i).num.toNat : ℕ) : ℚ) = ((r j i).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum0
      dsimp only [wN]
      rw [Nat.cast_mul, hnum_eq]
      conv_rhs => rw [← Rat.num_div_den (r j i)]
      field_simp [hden_ne]
      linear_combination ((r j i).num : ℚ) * hdiv
    let wL : Fin k → List ℕ := fun j => List.ofFn (wN j)
    let q : Fin k → Z2 := fun j => weightedSum (wL j) (U.map (mulVec2 (A ^ j.val)))
    refine ⟨D, q, hDpos, ?_, ?_⟩
    · intro j
      refine ⟨wL j, by simp [wL], ?_, rfl⟩
      have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
      have h1 := (hlist_sum_fin (wL j) (U.map (mulVec2 (A ^ j.val)))
        (by simp [wL])).1
      have hsum_q : ((wL j).sum : ℚ) = (D : ℚ) := by
        rw [h1]
        have htr : (∑ i : Fin (U.map (mulVec2 (A ^ j.val))).length,
            (((wL j).get ⟨i.val, by rw [List.length_ofFn, ← hlen_map]; exact i.isLt⟩ : ℕ) : ℚ)) =
            ∑ i : Fin U.length, ((wN j i : ℕ) : ℚ) :=
          Finset.sum_equiv (finCongr hlen_map) (by simp) (by
            intro i _; simp only [wL, List.get_eq_getElem, List.getElem_ofFn]; rfl)
        rw [htr]
        simp_rw [hwN_cast]
        rw [← Finset.mul_sum, hr1 j, mul_one]
      exact_mod_cast hsum_q
    · have hq_fst : ∀ j : Fin k, ((q j).1 : ℚ) = (D : ℚ) * ∑ i : Fin U.length, r j i * ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ) := by
        intro j
        have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
        have h2 := (hlist_sum_fin (wL j) (U.map (mulVec2 (A ^ j.val))) (by simp [wL])).2.1
        dsimp only [q]; rw [h2]
        have htr : (∑ i : Fin (U.map (mulVec2 (A ^ j.val))).length,
            (((wL j).get ⟨i.val, by rw [List.length_ofFn, ← hlen_map]; exact i.isLt⟩ : ℕ) : ℚ) *
            (((U.map (mulVec2 (A ^ j.val))).get i).1 : ℚ)) =
            ∑ i : Fin U.length, ((wN j i : ℕ) : ℚ) * ((mulVec2 (A ^ j.val) (U.get i)).1 : ℚ) :=
          Finset.sum_equiv (finCongr hlen_map) (by simp) (by
            intro i _; simp only [wL, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]; rfl)
        rw [htr]
        simp_rw [hwN_cast, mul_assoc, ← Finset.mul_sum]
      have hq_snd : ∀ j : Fin k, ((q j).2 : ℚ) = (D : ℚ) * ∑ i : Fin U.length, r j i * ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ) := by
        intro j
        have hlen_map : (U.map (mulVec2 (A ^ j.val))).length = U.length := List.length_map _
        have h2 := (hlist_sum_fin (wL j) (U.map (mulVec2 (A ^ j.val))) (by simp [wL])).2.2
        dsimp only [q]; rw [h2]
        have htr : (∑ i : Fin (U.map (mulVec2 (A ^ j.val))).length,
            (((wL j).get ⟨i.val, by rw [List.length_ofFn, ← hlen_map]; exact i.isLt⟩ : ℕ) : ℚ) *
            (((U.map (mulVec2 (A ^ j.val))).get i).2 : ℚ)) =
            ∑ i : Fin U.length, ((wN j i : ℕ) : ℚ) * ((mulVec2 (A ^ j.val) (U.get i)).2 : ℚ) :=
          Finset.sum_equiv (finCongr hlen_map) (by simp) (by
            intro i _; simp only [wL, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]; rfl)
        rw [htr]
        simp_rw [hwN_cast, mul_assoc, ← Finset.mul_sum]
      apply Prod.ext
      · apply Int.cast_injective (α := ℚ)
        simp only [scale2, Prod.fst_sum, Int.cast_sum, hq_fst, ← Finset.mul_sum, hsum1, Int.cast_mul, Int.cast_natCast]
      · apply Int.cast_injective (α := ℚ)
        simp only [scale2, Prod.snd_sum, Int.cast_sum, hq_snd, ← Finset.mul_sum, hsum2, Int.cast_mul, Int.cast_natCast]

/-- Rational convexity of `InConvReach`: any non-negative integer combination of two points
in `InConvReach` yielding an integer point remains in `InConvReach`. -/
theorem inConvReach_convex_comb {A : Mat2Z} {U : List Z2} {k : ℕ} {p1 p2 p : Z2}
    {a b : ℕ} (hab : 0 < a + b)
    (h1 : InConvReach A U k p1) (h2 : InConvReach A U k p2)
    (hcomb : scale2 (a : ℤ) p1 + scale2 (b : ℤ) p2 = scale2 ((a + b : ℕ) : ℤ) p) :
    InConvReach A U k p := by
  rcases h1 with ⟨D1, q1, hD1, hq1, hsum1⟩
  rcases h2 with ⟨D2, q2, hD2, hq2, hsum2⟩
  let D := (a + b) * (D1 * D2)
  have hD : 0 < D := Nat.mul_pos hab (Nat.mul_pos hD1 hD2)
  let q : Fin k → Z2 := fun j =>
    scale2 ((a * D2 : ℕ) : ℤ) (q1 j) + scale2 ((b * D1 : ℕ) : ℤ) (q2 j)
  refine ⟨D, q, hD, ?_, ?_⟩
  · intro j
    have ha' := inConvHullD_scale (a * D2) (hq1 j)
    have hb' := inConvHullD_scale (b * D1) (hq2 j)
    have hadd := inConvHullD_add ha' hb'
    have hDeq : a * D2 * D1 + b * D1 * D2 = D := by dsimp [D]; ring
    rwa [hDeq] at hadd
  · dsimp [q]
    rw [Finset.sum_add_distrib, sum_scale2, sum_scale2, hsum1, hsum2]
    have hfst := congrArg Prod.fst hcomb
    have hsnd := congrArg Prod.snd hcomb
    simp only [scale2, Prod.fst_add, Prod.snd_add, Int.natCast_add] at hfst hsnd
    cases p1; cases p2; cases p
    simp only [scale2, Prod.mk_add_mk, Prod.mk.injEq]
    dsimp [D]
    constructor
    · linear_combination (D1 : ℤ) * (D2 : ℤ) * hfst
    · linear_combination (D1 : ℤ) * (D2 : ℤ) * hsnd

/-- Supporting half-plane inequality for `InConvReach`: for every `c : ℤ²` and every
`p ∈ InConvReach A U k`, `⟨c, p⟩ ≤ ∑_{j<k} M_j` whenever `∀ u ∈ U, ⟨c, A^j u⟩ ≤ M_j`. -/
theorem inConvReach_dot_le {A : Mat2Z} {U : List Z2} {k : ℕ} {p : Z2}
    (hp : InConvReach A U k p) (c : Z2) (M : Fin k → ℤ)
    (hM : ∀ (j : Fin k) (u : Z2), u ∈ U → dot2 c (mulVec2 (A ^ j.val) u) ≤ M j) :
    dot2 c p ≤ ∑ j : Fin k, M j := by
  rcases hp with ⟨D, q, hD, hq, hsum⟩
  have hstep : ∀ j : Fin k, dot2 c (q j) ≤ (D : ℤ) * M j := by
    intro j
    rcases hq j with ⟨w, hlen, hsumw, hw⟩
    have hle := dot2_weightedSum_le c (M j) w (U.map (mulVec2 (A ^ j.val))) hlen
      (by intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hM j u hu)
    rwa [hw, hsumw] at hle
  have hdot_sum : ∀ (m : ℕ) (f : Fin m → Z2), dot2 c (∑ j : Fin m, f j) = ∑ j : Fin m, dot2 c (f j) := by
    intro m; induction m with
    | zero => intro _; simp [dot2]
    | succ m ih =>
      intro f
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, dot2_add_right, ih]
  have hall : dot2 c (∑ j : Fin k, q j) ≤ (D : ℤ) * ∑ j : Fin k, M j := by
    rw [hdot_sum k q, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hstep j
  rw [hsum, dot2_scale_right] at hall
  have hDpos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  nlinarith

/-- The standard unit unimodular lattice triangle `T_0 = [(0,0), (1,0), (0,1)]`. -/
def T0 : List Z2 := [(0, 0), (1, 0), (0, 1)]

/-- **Main Theorem M1c (`identity_T0_zero_holes_all_k`)**:
Static 2D IDP baseline: when `A = 1` (`I_2`), the unit unimodular triangle `T_0` has ZERO
reachability blind spots for every horizon `k : ℕ`. -/
theorem identity_T0_zero_holes_all_k (k : ℕ) (p : Z2) :
    ¬ InHole (1 : Mat2Z) T0 k p := by
  rintro ⟨hconv, hnot⟩
  apply hnot
  have hx0 : 0 ≤ p.1 := by
    have h := inConvReach_dot_le hconv (-1, 0) (fun _ => 0) (by
      intro j u hu; simp only [one_pow, mulVec2_one]
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · cases hu)
    simp [dot2] at h; omega
  have hy0 : 0 ≤ p.2 := by
    have h := inConvReach_dot_le hconv (0, -1) (fun _ => 0) (by
      intro j u hu; simp only [one_pow, mulVec2_one]
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · cases hu)
    simp [dot2] at h; omega
  have hxy : p.1 + p.2 ≤ (k : ℤ) := by
    have h := inConvReach_dot_le hconv (1, 1) (fun _ => 1) (by
      intro j u hu; simp only [one_pow, mulVec2_one]
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · cases hu)
    simp [dot2] at h; omega
  let x := p.1.toNat
  let y := p.2.toNat
  have hxk : x + y ≤ k := by omega
  refine ⟨fun j => if j.val < x then (1, 0) else if j.val < x + y then (0, 1) else (0, 0), ?_, ?_⟩
  · intro j
    by_cases h1 : j.val < x
    · simp [h1, T0]
    · by_cases h2 : j.val < x + y <;> simp [h1, h2, T0]
  · simp only [one_pow, mulVec2_one]
    have hfst : (∑ j : Fin k, (if j.val < x then ((1 : ℤ), (0 : ℤ)) else if j.val < x + y then (0, 1) else (0, 0))).1 = (x : ℤ) := by
      have haux : ∀ n : ℕ,
          (∑ j : Fin n, (if j.val < x then (1 : ℤ) else 0)) = ((min n x : ℕ) : ℤ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          by_cases h : n < x <;> simp [h] <;> omega
      have h1 := haux k
      have hmin : min k x = x := by omega
      rw [hmin] at h1
      rw [Prod.fst_sum, ← h1]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : j.val < x <;> simp [h]
      split_ifs <;> rfl
    have hsnd : (∑ j : Fin k, (if j.val < x then ((1 : ℤ), (0 : ℤ)) else if j.val < x + y then (0, 1) else (0, 0))).2 = (y : ℤ) := by
      have haux : ∀ n : ℕ,
          (∑ j : Fin n, (if j.val < x then (0 : ℤ) else if j.val < x + y then 1 else 0)) =
            ((min n (x + y) - min n x : ℕ) : ℤ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          by_cases h1 : n < x
          · simp [h1]; omega
          · by_cases h2 : n < x + y <;> simp [h1, h2] <;> omega
      have h1 := haux k
      have hmin1 : min k (x + y) = x + y := by omega
      have hmin2 : min k x = x := by omega
      rw [hmin1, hmin2, Nat.add_sub_cancel_left] at h1
      rw [Prod.snd_sum, ← h1]
      apply Finset.sum_congr rfl; intro j _
      by_cases h : j.val < x <;> simp [h]
      split_ifs <;> rfl
    apply Prod.ext
    · rw [hfst]; omega
    · rw [hsnd]; omega

end CoreModel

/-! ## Section 2 (M2): Parabolic Shear `S_m` — Unimodularity, Exact Strip Relaxation & Subset-Sum-Interval Reachability -/

section ParabolicShear

/-- Parabolic shear matrix `S_m = !![1, 0; m, 1] ∈ SL_2(ℤ)`. -/
def shearMat (m : ℕ) : Mat2Z := !![1, 0; (m : ℤ), 1]

/-- **Main Theorem M2a (`shearMat_det`)**:
Every parabolic shear matrix `S_m` is unimodular (`det(S_m) = 1`) via Mathlib `Matrix.det`. -/
theorem shearMat_det (m : ℕ) : (shearMat m).det = 1 := by
  simp [shearMat, Matrix.det_fin_two_of]

/-- Exact closed form for matrix powers of the parabolic shear: `S_m^j = !![1, 0; j * m, 1]`. -/
lemma shearMat_pow (m j : ℕ) : (shearMat m) ^ j = !![1, 0; ((j * m : ℕ) : ℤ), 1] := by
  induction j with
  | zero =>
    ext i l; fin_cases i <;> fin_cases l <;> simp [shearMat]
  | succ j ih =>
    rw [pow_succ', ih]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.succ_mul, add_comm]

/-- Minimum sum of `x` distinct integers in `{0, ..., k - 1}`: `sMin x = x(x - 1) / 2`. -/
def sMin (x : ℕ) : ℕ := x * (x - 1) / 2

/-- Maximum sum of `x` distinct integers in `{0, ..., k - 1}`: `sMax k x = x(2k - 1 - x) / 2`. -/
def sMax (k x : ℕ) : ℕ := x * (2 * k - 1 - x) / 2

lemma two_mul_sMin (x : ℕ) : 2 * sMin x = x * (x - 1) := by
  unfold sMin
  cases x with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h | h
    · have : (n + 1) * n = 2 * ((n + 1) * (n / 2)) := by
        calc (n + 1) * n = (n + 1) * (2 * (n / 2)) := by congr 1; omega
          _ = 2 * ((n + 1) * (n / 2)) := by ring
      omega
    · have : (n + 1) * n = 2 * (((n + 1) / 2) * n) := by
        calc (n + 1) * n = (2 * ((n + 1) / 2)) * n := by congr 1; omega
          _ = 2 * (((n + 1) / 2) * n) := by ring
      omega

lemma two_mul_sMax {k x : ℕ} (_hx : x ≤ k) : 2 * sMax k x = x * (2 * k - 1 - x) := by
  unfold sMax
  have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hpar with h | h
  · have : x * (2 * k - 1 - x) = 2 * ((x / 2) * (2 * k - 1 - x)) := by
      calc x * (2 * k - 1 - x) = (2 * (x / 2)) * (2 * k - 1 - x) := by congr 1; omega
        _ = 2 * ((x / 2) * (2 * k - 1 - x)) := by ring
    omega
  · have : x * (2 * k - 1 - x) = 2 * (x * ((2 * k - 1 - x) / 2)) := by
      calc x * (2 * k - 1 - x) = x * (2 * ((2 * k - 1 - x) / 2)) := by congr 1; omega
        _ = 2 * (x * ((2 * k - 1 - x) / 2)) := by ring
    omega

lemma sMin_succ (n : ℕ) : sMin (n + 1) = sMin n + n := by
  have h1 := two_mul_sMin (n + 1)
  have h2 := two_mul_sMin n
  cases n with
  | zero => simp [sMin]
  | succ n' =>
    simp only [Nat.add_sub_cancel] at h1 h2
    have h3 : (n' + 1 + 1) * (n' + 1) = (n' + 1) * n' + 2 * (n' + 1) := by ring
    omega

lemma sMax_sub_sMin {k x : ℕ} (hx : x ≤ k) :
    sMax k x - sMin x = x * (k - x) ∧ sMin x ≤ sMax k x := by
  have h1 := two_mul_sMin x
  have h2 := two_mul_sMax hx
  cases x with
  | zero => simp [sMin, sMax]
  | succ x' =>
    have hinner : 2 * k - 1 - (x' + 1) = x' + 2 * (k - (x' + 1)) := by omega
    have hdiff : (x' + 1) * (2 * k - 1 - (x' + 1)) =
        (x' + 1) * x' + 2 * ((x' + 1) * (k - (x' + 1))) := by
      rw [hinner]; ring
    simp only [Nat.add_sub_cancel] at h1
    omega

/-- **Subset-Sum-Interval Lemma (`exists_subset_sum_interval`)**:
Every integer `s ∈ [sMin x, sMax k x]` is the exact sum of `x` distinct indices in `Fin k`. -/
lemma exists_subset_sum_interval (k : ℕ) :
    ∀ (x s : ℕ), x ≤ k → sMin x ≤ s → s ≤ sMax k x →
    ∃ a : Fin k → Bool,
      (∑ j : Fin k, if a j then ((1 : ℤ), (j.val : ℤ)) else (0, 0)) = ((x : ℤ), (s : ℤ)) := by
  induction k with
  | zero =>
    intro x s hx hlo hhi
    have hx0 : x = 0 := by omega
    subst hx0; simp [sMin, sMax] at hlo hhi
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨fun j => Fin.elim0 j, rfl⟩
  | succ k ih =>
    intro x s hx hlo hhi
    by_cases hx0 : x = 0
    · subst hx0; simp [sMin, sMax] at hlo hhi
      have hs0 : s = 0 := by omega
      subst hs0
      exact ⟨fun _ => false, by simp⟩
    · by_cases hxk : x = k + 1
      · subst hxk
        have hsEq : s = sMin (k + 1) := by
          have h1 := (sMax_sub_sMin (k := k + 1) (x := k + 1) (le_refl _)).1
          simp at h1; omega
        subst hsEq
        refine ⟨fun _ => true, ?_⟩
        simp only [↓reduceIte]
        have haux : ∀ n : ℕ, (∑ j : Fin n, ((1 : ℤ), (j.val : ℤ))) = ((n : ℤ), (sMin n : ℤ)) := by
          intro n; induction n with
          | zero => simp [sMin]; rfl
          | succ n ihn =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last, ihn, sMin_succ, Prod.mk_add_mk]
            simp
        exact haux (k + 1)
      · have hxle : x ≤ k := by omega
        by_cases hle : s ≤ sMax k x
        · rcases ih x s hxle hlo hle with ⟨a, ha⟩
          refine ⟨fun j => if hj : j.val < k then a ⟨j.val, hj⟩ else false, ?_⟩
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ ((Fin.last k).val < k) := by simp
          simp only [hlast, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          have hrest : (∑ j : Fin k, if (if hj : j.castSucc.val < k then a ⟨j.castSucc.val, hj⟩ else false) = true
                then ((1 : ℤ), (j.castSucc.val : ℤ)) else (0, 0)) = ((x : ℤ), (s : ℤ)) := by
            rw [← ha]
            apply Finset.sum_congr rfl; intro j _
            simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
          rw [hrest]; simp
        · have hge : k ≤ s := by
            have h1 := two_mul_sMax hxle
            cases x with
            | zero => omega
            | succ x' =>
              cases x' with
              | zero => simp [sMax] at hle; omega
              | succ x'' =>
                have hmul := Nat.mul_le_mul (by omega : 2 ≤ x'' + 1 + 1)
                  (by omega : k - 1 ≤ 2 * k - 1 - (x'' + 1 + 1))
                omega
          have hlo' : sMin (x - 1) ≤ s - k := by
            have h1 := two_mul_sMin (x - 1)
            have h2 := two_mul_sMax hxle
            cases x with
            | zero => omega
            | succ x' =>
              simp only [Nat.add_sub_cancel] at h1 ⊢
              cases x' with
              | zero => simp [sMin]
              | succ x'' =>
                simp only [Nat.add_sub_cancel] at h1 ⊢
                have hz : (2 * k : ℤ) + ((x'' + 1 : ℕ) : ℤ) * (x'' : ℤ) ≤
                    ((x'' + 1 + 1 : ℕ) : ℤ) * ((2 * k - 1 - (x'' + 1 + 1) : ℕ) : ℤ) + 2 := by
                  have hcast1 : ((2 * k - 1 - (x'' + 1 + 1) : ℕ) : ℤ) = 2 * (k : ℤ) - (x'' : ℤ) - 3 := by omega
                  rw [hcast1]; push_cast
                  have hx'k : (x'' : ℤ) + 2 ≤ (k : ℤ) := by omega
                  nlinarith
                have hnat : 2 * k + (x'' + 1) * x'' ≤ (x'' + 1 + 1) * (2 * k - 1 - (x'' + 1 + 1)) + 2 := by
                  exact_mod_cast hz
                omega
          have hhi' : s - k ≤ sMax k (x - 1) := by
            have h1 := two_mul_sMax (k := k + 1) (x := x) hx
            have h2 := two_mul_sMax (k := k) (x := x - 1) (by omega)
            have hz : ((x : ℤ) * ((2 * (k + 1) - 1 - x : ℕ) : ℤ)) =
                2 * (k : ℤ) + ((x - 1 : ℕ) : ℤ) * ((2 * k - 1 - (x - 1) : ℕ) : ℤ) := by
              have c1 : ((2 * (k + 1) - 1 - x : ℕ) : ℤ) = 2 * (k : ℤ) + 1 - (x : ℤ) := by omega
              have c2 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
              have c3 : ((2 * k - 1 - (x - 1) : ℕ) : ℤ) = 2 * (k : ℤ) - (x : ℤ) := by omega
              rw [c1, c2, c3]; ring
            have hnat : x * (2 * (k + 1) - 1 - x) = 2 * k + (x - 1) * (2 * k - 1 - (x - 1)) := by
              exact_mod_cast hz
            omega
          rcases ih (x - 1) (s - k) (by omega) hlo' hhi' with ⟨a, ha⟩
          refine ⟨fun j => if hj : j.val < k then a ⟨j.val, hj⟩ else true, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Fin.val_castSucc, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          have hrest : (∑ j : Fin k, if (if hj : j.val < k then a ⟨j.val, hj⟩ else true) = true
                then ((1 : ℤ), (j.val : ℤ)) else (0, 0)) = (((x - 1 : ℕ) : ℤ), ((s - k : ℕ) : ℤ)) := by
            rw [← ha]; apply Finset.sum_congr rfl; intro j _; simp only [j.isLt, ↓reduceDIte]
          rw [hrest]
          apply Prod.ext <;> simp <;> omega

/-- Weighted extremal bounds on `∑ j * α_j` for `0 ≤ α_j ≤ D`, `∑ α_j = D * x`. -/
lemma weighted_index_bounds {k : ℕ} (D x : ℕ) (hx : x ≤ k) (α : Fin k → ℕ)
    (hle : ∀ j : Fin k, α j ≤ D)
    (hsum : (∑ j : Fin k, (α j : ℤ)) = (D : ℤ) * (x : ℤ)) :
    (D : ℤ) * (sMin x : ℤ) ≤ (∑ j : Fin k, ((j.val : ℤ) * (α j : ℤ))) ∧
    (∑ j : Fin k, ((j.val : ℤ) * (α j : ℤ))) ≤ (D : ℤ) * (sMax k x : ℤ) := by
  constructor
  · have hpt : ∀ j : Fin k,
        (if j.val < x then ((j.val : ℤ) - (x : ℤ)) * (D : ℤ) else 0) ≤
        ((j.val : ℤ) - (x : ℤ)) * (α j : ℤ) := by
      intro j
      by_cases hj : j.val < x
      · simp only [hj, ↓reduceIte]
        have h1 : (α j : ℤ) ≤ (D : ℤ) := Int.ofNat_le.mpr (hle j)
        nlinarith
      · simp only [hj, ↓reduceIte]
        have h2 : (0 : ℤ) ≤ (α j : ℤ) := Int.natCast_nonneg _
        nlinarith
    have hlow := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    have hlhs : (∑ j : Fin k, if j.val < x then ((j.val : ℤ) - (x : ℤ)) * (D : ℤ) else 0) =
        ((sMin x : ℤ) - (x : ℤ) * (x : ℤ)) * (D : ℤ) := by
      have haux : ∀ n : ℕ,
          (∑ j : Fin n, if j.val < x then ((j.val : ℤ) - (x : ℤ)) * (D : ℤ) else 0) =
          ((sMin (min n x) : ℤ) - ((min n x : ℕ) : ℤ) * (x : ℤ)) * (D : ℤ) := by
        intro n; induction n with
        | zero => simp [sMin]
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih]
          by_cases hnx : n < x
          · simp only [hnx, ↓reduceIte]
            have hm1 : min (n + 1) x = n + 1 := by omega
            have hm2 : min n x = n := by omega
            rw [hm1, hm2, sMin_succ]; push_cast; ring
          · simp only [hnx, ↓reduceIte, add_zero]
            have hm1 : min (n + 1) x = x := by omega
            have hm2 : min n x = x := by omega
            rw [hm1, hm2]
      rw [haux k, show min k x = x by omega]
    have hrhs : (∑ j : Fin k, ((j.val : ℤ) - (x : ℤ)) * (α j : ℤ)) =
        (∑ j : Fin k, (j.val : ℤ) * (α j : ℤ)) - (x : ℤ) * (∑ j : Fin k, (α j : ℤ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlhs, hrhs, hsum] at hlow
    nlinarith
  · let t := k - x
    have hpt : ∀ j : Fin k,
        ((j.val : ℤ) - (t : ℤ)) * (α j : ℤ) ≤
        (if t ≤ j.val then ((j.val : ℤ) - (t : ℤ)) * (D : ℤ) else 0) := by
      intro j
      by_cases hj : t ≤ j.val
      · simp only [hj, ↓reduceIte]
        have h1 : (α j : ℤ) ≤ (D : ℤ) := Int.ofNat_le.mpr (hle j)
        nlinarith
      · simp only [hj, ↓reduceIte]
        have h2 : (0 : ℤ) ≤ (α j : ℤ) := Int.natCast_nonneg _
        nlinarith
    have hup := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    have hrhs : (∑ j : Fin k, if t ≤ j.val then ((j.val : ℤ) - (t : ℤ)) * (D : ℤ) else 0) =
        (sMin x : ℤ) * (D : ℤ) := by
      have haux : ∀ n : ℕ,
          (∑ j : Fin n, if t ≤ j.val then ((j.val : ℤ) - (t : ℤ)) * (D : ℤ) else 0) =
          (sMin (n - t) : ℤ) * (D : ℤ) := by
        intro n; induction n with
        | zero => simp [sMin]
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih]
          by_cases htn : t ≤ n
          · simp only [htn, ↓reduceIte]
            have hsub : n + 1 - t = (n - t) + 1 := by omega
            rw [hsub, sMin_succ]
            have hc : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by omega
            push_cast; rw [hc]; ring
          · simp only [htn, ↓reduceIte, add_zero]
            have h1 : n + 1 - t = 0 := by omega
            have h2 : n - t = 0 := by omega
            rw [h1, h2]
      rw [haux k, show k - t = x by dsimp [t]; omega]
    have hlhs : (∑ j : Fin k, ((j.val : ℤ) - (t : ℤ)) * (α j : ℤ)) =
        (∑ j : Fin k, (j.val : ℤ) * (α j : ℤ)) - (t : ℤ) * (∑ j : Fin k, (α j : ℤ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlhs, hrhs, hsum] at hup
    have hgap : (sMin x : ℤ) + (t : ℤ) * (x : ℤ) = (sMax k x : ℤ) := by
      have hg := sMax_sub_sMin hx
      have htx : t * x = x * (k - x) := by dsimp [t]; exact Nat.mul_comm _ _
      omega
    nlinarith

/-- **Main Theorem M2b (`parabolic_shear_convReach_iff`)**:
For every `m ≥ 1`, every `k ≥ 1`, and every lattice point `p = (x, y) : ℤ²`,
`p ∈ InConvReach (shearMat m) T0 k` holds iff `0 ≤ x ≤ k` and
`m * sMin x ≤ y ≤ m * sMax k x + (k - x)`. -/
theorem parabolic_shear_convReach_iff (m k : ℕ) (_hm : 1 ≤ m) (_hk : 1 ≤ k) (p : Z2) :
    InConvReach (shearMat m) T0 k p ↔
    ∃ x y : ℕ, p = ((x : ℤ), (y : ℤ)) ∧ x ≤ k ∧
      m * sMin x ≤ y ∧ y ≤ m * sMax k x + (k - x) := by
  have hmap : ∀ j : ℕ, (T0.map (mulVec2 ((shearMat m) ^ j))) =
      [(0, 0), (1, ((j * m : ℕ) : ℤ)), (0, 1)] := by
    intro j
    rw [shearMat_pow]
    simp [T0, mulVec2]
  constructor
  · rintro ⟨D, q, hD, hq, hsum⟩
    have hex : ∀ j : Fin k, ∃ α β : ℕ, α + β ≤ D ∧
        q j = ((α : ℤ), ((j.val * m * α + β : ℕ) : ℤ)) := by
      intro j
      rcases hq j with ⟨w, hlen, hsumw, hw⟩
      rw [hmap] at hlen hw
      match w with
      | [w0, w1, w2] =>
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsumw
        refine ⟨w1, w2, by omega, ?_⟩
        rw [← hw]
        simp only [weightedSum, scale2, Prod.mk_add_mk, Prod.mk.injEq, Int.natCast_add, Int.natCast_mul]
        exact ⟨by ring, by ring⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
    let α : Fin k → ℕ := fun j => Classical.choose (hex j)
    let β : Fin k → ℕ := fun j => Classical.choose (Classical.choose_spec (hex j))
    have hαβ : ∀ j : Fin k, α j + β j ≤ D ∧
        q j = ((α j : ℤ), ((j.val * m * α j + β j : ℕ) : ℤ)) :=
      fun j => Classical.choose_spec (Classical.choose_spec (hex j))
    have hEq1 : (∑ j : Fin k, (α j : ℤ)) = (D : ℤ) * p.1 := by
      have h1 := congrArg Prod.fst hsum
      simp only [Prod.fst_sum, scale2] at h1
      rw [← h1]; apply Finset.sum_congr rfl; intro j _; rw [(hαβ j).2]
    have hEq2 : (m : ℤ) * (∑ j : Fin k, (j.val : ℤ) * (α j : ℤ)) +
        (∑ j : Fin k, (β j : ℤ)) = (D : ℤ) * p.2 := by
      have h2 := congrArg Prod.snd hsum
      simp only [Prod.snd_sum, scale2] at h2
      rw [← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [(hαβ j).2]; push_cast; ring
    have hα_nonneg : (0 : ℤ) ≤ ∑ j : Fin k, (α j : ℤ) :=
      Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
    have hβ_nonneg : (0 : ℤ) ≤ ∑ j : Fin k, (β j : ℤ) :=
      Finset.sum_nonneg fun j _ => Int.natCast_nonneg _
    have hja_nonneg : (0 : ℤ) ≤ ∑ j : Fin k, (j.val : ℤ) * (α j : ℤ) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hsum_αβ_le : (∑ j : Fin k, (α j : ℤ)) + (∑ j : Fin k, (β j : ℤ)) ≤ (D : ℤ) * (k : ℤ) := by
      rw [← Finset.sum_add_distrib]
      calc (∑ j : Fin k, ((α j : ℤ) + (β j : ℤ)))
          ≤ ∑ _j : Fin k, (D : ℤ) := Finset.sum_le_sum fun j _ => by
            have := (hαβ j).1; omega
        _ = (k : ℤ) * (D : ℤ) := by simp
        _ = (D : ℤ) * (k : ℤ) := by ring
    have hDpos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
    have hp1_nonneg : 0 ≤ p.1 := by nlinarith
    have hp2_nonneg : 0 ≤ p.2 := by nlinarith
    let x := p.1.toNat
    let y := p.2.toNat
    have hxEq : (x : ℤ) = p.1 := by omega
    have hyEq : (y : ℤ) = p.2 := by omega
    rw [← hxEq] at hEq1
    rw [← hyEq] at hEq2
    have hxk : x ≤ k := by
      have : (D : ℤ) * (x : ℤ) ≤ (D : ℤ) * (k : ℤ) := by omega
      have : (x : ℤ) ≤ (k : ℤ) := by nlinarith
      omega
    have hwb := weighted_index_bounds D x hxk α (fun j => by have := (hαβ j).1; omega) hEq1
    have hlo : m * sMin x ≤ y := by
      have : (D : ℤ) * ((m * sMin x : ℕ) : ℤ) ≤ (D : ℤ) * (y : ℤ) := by
        push_cast; nlinarith
      have : ((m * sMin x : ℕ) : ℤ) ≤ (y : ℤ) := by nlinarith
      omega
    have hhi : y ≤ m * sMax k x + (k - x) := by
      have hβle : (∑ j : Fin k, (β j : ℤ)) ≤ (D : ℤ) * ((k - x : ℕ) : ℤ) := by
        have hsub : ((k - x : ℕ) : ℤ) = (k : ℤ) - (x : ℤ) := by omega
        rw [hsub]; nlinarith
      have : (D : ℤ) * (y : ℤ) ≤ (D : ℤ) * ((m * sMax k x + (k - x) : ℕ) : ℤ) := by
        push_cast; nlinarith
      have : (y : ℤ) ≤ ((m * sMax k x + (k - x) : ℕ) : ℤ) := by nlinarith
      omega
    refine ⟨x, y, ?_, hxk, hlo, hhi⟩
    cases p; simp only [Prod.mk.injEq]; exact ⟨hxEq.symm, hyEq.symm⟩
  · rintro ⟨x, y, rfl, hxk, hlo, hhi⟩
    have hpLo : InReach (shearMat m) T0 k ((x : ℤ), ((m * sMin x : ℕ) : ℤ)) := by
      refine ⟨fun j => if j.val < x then (1, 0) else (0, 0), ?_, ?_⟩
      · intro j; by_cases h : j.val < x <;> simp [h, T0]
      · have haux : ∀ n : ℕ,
            (∑ j : Fin n, mulVec2 ((shearMat m) ^ j.val) (if j.val < x then (1, 0) else (0, 0))) =
            (((min n x : ℕ) : ℤ), ((m * sMin (min n x) : ℕ) : ℤ)) := by
          intro n; induction n with
          | zero => simp [sMin]; rfl
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih, shearMat_pow]
            by_cases hnx : n < x
            · simp only [hnx, ↓reduceIte, mulVec2,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Prod.mk_add_mk, Prod.mk.injEq]
              have hm1 : min (n + 1) x = n + 1 := by omega
              have hm2 : min n x = n := by omega
              rw [hm1, hm2, sMin_succ]; push_cast; constructor <;> ring
            · simp only [hnx, ↓reduceIte, mulVec2,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Prod.mk_add_mk, Prod.mk.injEq]
              have hm1 : min (n + 1) x = x := by omega
              have hm2 : min n x = x := by omega
              rw [hm1, hm2]; constructor <;> ring
        rw [haux k, show min k x = x by omega]
    have hpHi : InReach (shearMat m) T0 k ((x : ℤ), ((m * sMax k x + (k - x) : ℕ) : ℤ)) := by
      let t := k - x
      refine ⟨fun j => if t ≤ j.val then (1, 0) else (0, 1), ?_, ?_⟩
      · intro j; by_cases h : t ≤ j.val <;> simp [h, T0]
      · have haux : ∀ n : ℕ,
            (∑ j : Fin n, mulVec2 ((shearMat m) ^ j.val) (if t ≤ j.val then (1, 0) else (0, 1))) =
            (((n - t : ℕ) : ℤ), ((m * (sMin (n - t) + t * (n - t)) + min n t : ℕ) : ℤ)) := by
          intro n; induction n with
          | zero => simp [sMin]; rfl
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih, shearMat_pow]
            by_cases htn : t ≤ n
            · simp only [htn, ↓reduceIte, mulVec2,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Prod.mk_add_mk, Prod.mk.injEq]
              have hsub : n + 1 - t = (n - t) + 1 := by omega
              have hm1 : min (n + 1) t = t := by omega
              have hm2 : min n t = t := by omega
              rw [hsub, hm1, hm2, sMin_succ]
              have hc : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by omega
              push_cast; rw [hc]; constructor <;> ring
            · simp only [htn, ↓reduceIte, mulVec2,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                Prod.mk_add_mk, Prod.mk.injEq]
              have h1 : n + 1 - t = 0 := by omega
              have h2 : n - t = 0 := by omega
              have hm1 : min (n + 1) t = n + 1 := by omega
              have hm2 : min n t = n := by omega
              rw [h1, h2, hm1, hm2]; simp [sMin]
        have hfin := haux k
        have hkt : k - t = x := by dsimp [t]; omega
        have hmt : min k t = k - x := by dsimp [t]; omega
        have hgap : sMin x + t * x = sMax k x := by
          have hg := sMax_sub_sMin hxk
          have htx : t * x = x * (k - x) := by dsimp [t]; exact Nat.mul_comm _ _
          omega
        rwa [hkt, hmt, hgap] at hfin
    by_cases hEq : m * sMin x = m * sMax k x + (k - x)
    · have hyEq : y = m * sMin x := by omega
      subst hyEq
      exact inReach_implies_inConvReach _ _ _ _ hpLo
    · let a := m * sMax k x + (k - x) - y
      let b := y - m * sMin x
      have hab : 0 < a + b := by dsimp [a, b]; omega
      apply inConvReach_convex_comb (a := a) (b := b) hab
        (inReach_implies_inConvReach _ _ _ _ hpLo)
        (inReach_implies_inConvReach _ _ _ _ hpHi)
      simp only [scale2, Prod.mk_add_mk, Prod.mk.injEq]
      constructor
      · push_cast; ring
      · dsimp [a, b]
        have ha' : ((m * sMax k x + (k - x) - y : ℕ) : ℤ) =
            ((m * sMax k x + (k - x) : ℕ) : ℤ) - (y : ℤ) := by omega
        have hb' : ((y - m * sMin x : ℕ) : ℤ) = (y : ℤ) - ((m * sMin x : ℕ) : ℤ) := by omega
        rw [ha', hb']; push_cast; ring

/-- **Main Theorem M2c (`parabolic_shear_reach_iff`)**:
For every `m ≥ 1`, every `k ≥ 1`, and every lattice point `p : ℤ²`,
`InReach (shearMat m) T0 k p` holds iff `p = (x, m * s + b)` for `x ≤ k`,
`sMin x ≤ s ≤ sMax k x`, and `b ≤ k - x`. -/
theorem parabolic_shear_reach_iff (m k : ℕ) (_hm : 1 ≤ m) (_hk : 1 ≤ k) (p : Z2) :
    InReach (shearMat m) T0 k p ↔
    ∃ x s b : ℕ, p = ((x : ℤ), ((m * s + b : ℕ) : ℤ)) ∧
      x ≤ k ∧ sMin x ≤ s ∧ s ≤ sMax k x ∧ b ≤ k - x := by
  constructor
  · rintro ⟨u, hu, hsum⟩
    let α : Fin k → ℕ := fun j => if u j = (1, 0) then 1 else 0
    let β : Fin k → ℕ := fun j => if u j = (0, 1) then 1 else 0
    have hu_eq : ∀ j : Fin k, mulVec2 ((shearMat m) ^ j.val) (u j) =
        ((α j : ℤ), ((j.val * m * α j + β j : ℕ) : ℤ)) := by
      intro j
      rw [shearMat_pow]
      rcases List.mem_cons.mp (hu j) with h | h
      · simp [h, α, β, mulVec2]
      · rcases List.mem_cons.mp h with h | h
        · simp [h, α, β, mulVec2]
        · rcases List.mem_cons.mp h with h | h
          · simp [h, α, β, mulVec2]
          · cases h
    have hαβ : ∀ j : Fin k, α j + β j ≤ 1 := by
      intro j
      rcases List.mem_cons.mp (hu j) with h | h
      · simp [h, α, β]
      · rcases List.mem_cons.mp h with h | h
        · simp [h, α, β]
        · rcases List.mem_cons.mp h with h | h
          · simp [h, α, β]
          · cases h
    let x := ∑ j : Fin k, α j
    let s := ∑ j : Fin k, j.val * α j
    let b := ∑ j : Fin k, β j
    have hxb : x + b ≤ k := by
      calc x + b = ∑ j : Fin k, (α j + β j) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ => hαβ j
        _ = k := by simp
    have hwb := weighted_index_bounds 1 x (by omega) α (fun j => by have := hαβ j; omega)
      (by simp [x])
    have hs_cast : (∑ j : Fin k, (j.val : ℤ) * (α j : ℤ)) = (s : ℤ) := by
      dsimp [s]; push_cast; rfl
    rw [hs_cast] at hwb
    simp only [Nat.cast_one, one_mul] at hwb
    refine ⟨x, s, b, ?_, by omega, by omega, by omega, by omega⟩
    rw [← hsum]
    apply Prod.ext
    · simp only [Prod.fst_sum, hu_eq, x, Nat.cast_sum]
    · simp only [Prod.snd_sum, hu_eq, s, b]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
  · rintro ⟨x, s, b, rfl, hxk, hlo, hhi, hble⟩
    rcases exists_subset_sum_interval k x s hxk hlo hhi with ⟨a, ha⟩
    let falseCount : ℕ → ℕ := fun n =>
      ∑ j : Fin k, if j.val < n ∧ a j = false then 1 else 0
    have hfc_step : ∀ (n : ℕ) (hn : n < k),
        falseCount (n + 1) = falseCount n + (if a ⟨n, hn⟩ = false then 1 else 0) := by
      intro n hn
      dsimp only [falseCount]
      have hsplit : ∀ j : Fin k,
          (if j.val < n + 1 ∧ a j = false then (1 : ℕ) else 0) =
          (if j.val < n ∧ a j = false then 1 else 0) +
          (if j = ⟨n, hn⟩ then (if a ⟨n, hn⟩ = false then 1 else 0) else 0) := by
        intro j
        by_cases hj : j = ⟨n, hn⟩
        · subst hj; simp
        · have hne : j.val ≠ n := fun h => hj (Fin.ext h)
          by_cases hlt : j.val < n
          · have hlt' : j.val < n + 1 := by omega
            simp [hj, hlt, hlt']
          · have hlt' : ¬ (j.val < n + 1) := by omega
            simp [hj, hlt, hlt']
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hfc_total : x + falseCount k = k := by
      have hfst := congrArg Prod.fst ha
      simp only [Prod.fst_sum] at hfst
      have h1 : (∑ j : Fin k, (if a j = true then 1 else 0)) = x := by
        have h1z : (((∑ j : Fin k, (if a j = true then 1 else 0)) : ℕ) : ℤ) = (x : ℤ) := by
          rw [Nat.cast_sum, ← hfst]
          apply Finset.sum_congr rfl; intro j _; cases a j <;> simp
        exact_mod_cast h1z
      have h2 : falseCount k = ∑ j : Fin k, (if a j = false then 1 else 0) := by
        dsimp only [falseCount]
        apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
      rw [← h1, h2, ← Finset.sum_add_distrib]
      calc (∑ j : Fin k, ((if a j = true then 1 else 0) + (if a j = false then 1 else 0)))
          = ∑ _j : Fin k, 1 := Finset.sum_congr rfl fun j _ => by cases a j <;> simp
        _ = k := by simp
    let u : Fin k → Z2 := fun j =>
      if a j then (1, 0) else if falseCount j.val < b then (0, 1) else (0, 0)
    refine ⟨u, ?_, ?_⟩
    · intro j; dsimp only [u]
      by_cases h1 : a j = true
      · simp [h1, T0]
      · by_cases h2 : falseCount j.val < b <;> simp [h1, h2, T0]
    · have haux : ∀ (n : ℕ) (hn : n ≤ k),
          (∑ j : Fin n, mulVec2 ((shearMat m) ^ j.val) (u ⟨j.val, by omega⟩)) =
          ((∑ j : Fin n, if a ⟨j.val, by omega⟩ then (1 : ℤ) else 0),
           (m : ℤ) * (∑ j : Fin n, if a ⟨j.val, by omega⟩ then (j.val : ℤ) else 0) +
           ((min (falseCount n) b : ℕ) : ℤ)) := by
        intro n hn; induction n with
        | zero => simp [falseCount]; rfl
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hn), shearMat_pow]
          have hfc := hfc_step n hn
          dsimp only [u]
          cases ha_n : a ⟨n, hn⟩
          · rw [ha_n] at hfc
            simp only [Fin.val_castSucc, Fin.val_last, Fin.sum_univ_castSucc, ha_n,
              Bool.false_eq_true, ↓reduceIte] at hfc ⊢
            by_cases hlt : falseCount n < b
            · simp only [hlt, ↓reduceIte, mulVec2, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk_add_mk, Prod.mk.injEq]
              have hm1 : min (falseCount (n + 1)) b = min (falseCount n) b + 1 := by omega
              rw [hm1]; push_cast; constructor <;> ring
            · simp only [hlt, ↓reduceIte, mulVec2, Matrix.of_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk_add_mk, Prod.mk.injEq]
              have hm1 : min (falseCount (n + 1)) b = min (falseCount n) b := by omega
              rw [hm1]; constructor <;> ring
          · rw [ha_n] at hfc
            simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ha_n,
              Bool.true_eq_false, ↓reduceIte, Nat.add_zero] at hfc ⊢
            simp only [mulVec2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, Prod.mk_add_mk, Prod.mk.injEq]
            rw [hfc]; push_cast; constructor <;> ring
      have hfin := haux k (le_refl k)
      have hfst := congrArg Prod.fst ha
      have hsnd := congrArg Prod.snd ha
      simp only [Prod.fst_sum, Prod.snd_sum] at hfst hsnd
      have h1 : (∑ j : Fin k, if a j then (1 : ℤ) else 0) = (x : ℤ) := by
        rw [← hfst]; apply Finset.sum_congr rfl; intro j _; cases a j <;> simp
      have h2 : (∑ j : Fin k, if a j then (j.val : ℤ) else 0) = (s : ℤ) := by
        rw [← hsnd]; apply Finset.sum_congr rfl; intro j _; cases a j <;> simp
      have hminb : min (falseCount k) b = b := by omega
      rw [hfin, h1, h2, hminb]
      simp

end ParabolicShear

/-! ## Section 3 (M3): Exact Hole Characterization & Sharp `m ∈ {1, 2}` Phase Transition -/

section HolePhaseTransition

/-- **Main Theorem M3a (`parabolic_shear_hole_iff`)**:
Exact arithmetic characterization of every reachability blind spot in `Hole_k(S_m, T_0)` for
all `m ≥ 1` and all `k ≥ 1`. -/
theorem parabolic_shear_hole_iff (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (p : Z2) :
    InHole (shearMat m) T0 k p ↔
    ∃ x s r : ℕ, 0 < x ∧ x < k ∧ sMin x ≤ s ∧ s < sMax k x ∧
      k - x < r ∧ r < m ∧ p = ((x : ℤ), ((m * s + r : ℕ) : ℤ)) := by
  unfold InHole
  rw [parabolic_shear_convReach_iff m k hm hk, parabolic_shear_reach_iff m k hm hk]
  constructor
  · rintro ⟨⟨x, y, rfl, hxk, hlo, hhi⟩, hnot⟩
    let s := y / m
    let r := y % m
    have hyEq : y = m * s + r := (Nat.div_add_mod y m).symm
    have hrlt : r < m := Nat.mod_lt y (by omega)
    have hsMin_le : sMin x ≤ s := by
      by_cases hgt : s < sMin x
      · have h1 : m * (s + 1) ≤ m * sMin x := Nat.mul_le_mul_left m (by omega)
        rw [Nat.mul_succ] at h1; omega
      · omega
    have hsLeMax : s ≤ sMax k x := by
      by_cases hgt : sMax k x < s
      · exfalso; apply hnot
        have hge : m * sMax k x ≤ y := by
          have : m * sMax k x ≤ m * s := Nat.mul_le_mul_left m (by omega)
          omega
        refine ⟨x, sMax k x, y - m * sMax k x, ?_, hxk, (sMax_sub_sMin hxk).2, le_refl _, by omega⟩
        simp only [Prod.mk.injEq]; exact ⟨trivial, by omega⟩
      · omega
    have hlt_max : s < sMax k x := by
      by_cases heq : s = sMax k x
      · exfalso; apply hnot
        refine ⟨x, sMax k x, r, ?_, hxk, (sMax_sub_sMin hxk).2, le_refl _, ?_⟩
        · simp only [Prod.mk.injEq]; exact ⟨trivial, by rw [← heq, ← hyEq]⟩
        · rw [heq] at hyEq; omega
      · omega
    have hrgt : k - x < r := by
      by_cases hle : r ≤ k - x
      · exfalso; apply hnot
        refine ⟨x, s, r, ?_, hxk, hsMin_le, by omega, hle⟩
        simp only [Prod.mk.injEq]; exact ⟨trivial, by rw [← hyEq]⟩
      · omega
    have hx_pos : 0 < x := by
      by_cases hx0 : x = 0
      · subst hx0; simp [sMin, sMax] at hsMin_le hlt_max
      · omega
    have hx_lt : x < k := by
      by_cases hxe : x = k
      · subst hxe
        have hgap := (sMax_sub_sMin (k := x) (x := x) (le_refl x)).1
        simp at hgap; omega
      · omega
    exact ⟨x, s, r, hx_pos, hx_lt, hsMin_le, hlt_max, hrgt, hrlt, by rw [← hyEq]⟩
  · rintro ⟨x, s, r, hx0, hxk, hsMin_le, hs_lt, hr_gt, hr_lt, rfl⟩
    constructor
    · refine ⟨x, m * s + r, rfl, by omega, ?_, ?_⟩
      · have : m * sMin x ≤ m * s := Nat.mul_le_mul_left m hsMin_le
        omega
      · have h1 : m * (s + 1) ≤ m * sMax k x := Nat.mul_le_mul_left m (by omega)
        rw [Nat.mul_succ] at h1; omega
    · rintro ⟨x', s', b', hpEq, _, _, _, hb'⟩
      simp only [Prod.mk.injEq] at hpEq
      have hxEq : x' = x := by omega
      subst hxEq
      have hyEq : m * s + r = m * s' + b' := by omega
      have hmod1 : (m * s + r) % m = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      have hmod2 : (m * s' + b') % m = b' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hyEq] at hmod1; omega

/-- **Main Theorem M3b (`parabolic_shear_phase_transition_m1_m2`)**:
Sharp threshold below `m = 3`: for `m ∈ {1, 2}`, the parabolic shear system has ZERO
reachability blind spots for ALL horizons `k : ℕ`. -/
theorem parabolic_shear_phase_transition_m1_m2 (m k : ℕ) (hm : m = 1 ∨ m = 2) (p : Z2) :
    ¬ InHole (shearMat m) T0 k p := by
  by_cases hk0 : k = 0
  · subst hk0
    rintro ⟨⟨D, q, hD, _, hsum⟩, hnot⟩
    apply hnot
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum ⊢
    cases p with
    | mk px py =>
      change (0, 0) = scale2 (D : ℤ) (px, py) at hsum
      simp only [scale2, Prod.mk.injEq] at hsum
      have hDne : (D : ℤ) ≠ 0 := by omega
      have hpx : px = 0 := by
        rcases Int.mul_eq_zero.mp hsum.1.symm with h | h; exact (hDne h).elim; exact h
      have hpy : py = 0 := by
        rcases Int.mul_eq_zero.mp hsum.2.symm with h | h; exact (hDne h).elim; exact h
      subst hpx; subst hpy; rfl
  · rw [parabolic_shear_hole_iff m k (by omega) (by omega)]
    rintro ⟨x, s, r, _, hxk, _, _, hr_gt, hr_lt, _⟩
    omega

end HolePhaseTransition

/-! ## Section 4 (M4): Unified Exact Hole Count (`Finset.card` & `Nodup`), Closed Forms & Time–Shear Duality -/

section UnifiedHoleCount

/-- Exact unified hole-count formula via Mathlib `Finset.Icc`:
`∑ d ∈ Finset.Icc 1 (min (k - 1) (m - 2)), d * (k - d) * (m - 1 - d)`. -/
def shearHoleSum (m k : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (min (k - 1) (m - 2)), d * (k - d) * (m - 1 - d)

/-- Explicit duplicate-free list of blind spots at fixed abscissa `x`. -/
def shearHoleListForX (m k x : ℕ) : List Z2 :=
  (List.range (sMax k x - sMin x)).flatMap fun ds =>
    (List.range (m - 1 - (k - x))).map fun dr =>
      ((x : ℤ), ((m * (sMin x + ds) + (k - x + 1 + dr) : ℕ) : ℤ))

/-- Explicit duplicate-free list of ALL blind spots of `(shearMat m, T0)` at horizon `k`. -/
def shearHoleList (m k : ℕ) : List Z2 :=
  (List.range (k - 1)).flatMap fun ix => shearHoleListForX m k (ix + 1)

/-- Finite set of all blind spots of `(shearMat m, T0)` at horizon `k` (via Mathlib `Finset`). -/
def shearHoleFinset (m k : ℕ) : Finset Z2 :=
  (shearHoleList m k).toFinset

lemma mem_shearHoleListForX {m k x : ℕ} (_hm : 1 ≤ m) (_hx0 : 0 < x) (hxk : x < k) (p : Z2) :
    p ∈ shearHoleListForX m k x ↔
    ∃ s r : ℕ, sMin x ≤ s ∧ s < sMax k x ∧ k - x < r ∧ r < m ∧
      p = ((x : ℤ), ((m * s + r : ℕ) : ℤ)) := by
  unfold shearHoleListForX
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨ds, hds, dr, hdr, rfl⟩
    have hsm := (sMax_sub_sMin (k := k) (x := x) (by omega)).2
    exact ⟨sMin x + ds, k - x + 1 + dr, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨s, r, hs1, hs2, hr1, hr2, rfl⟩
    refine ⟨s - sMin x, by omega, r - (k - x + 1), by omega, ?_⟩
    simp only [Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    congr 1
    have h1 : sMin x + (s - sMin x) = s := by omega
    rw [h1]; omega

lemma nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a b, a ∈ L → b ∈ L → f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have hab : b = a := hinj b a (List.mem_cons_of_mem _ hb) (List.mem_cons_self ..) hfab
    subst hab; exact hnd.1 hb

lemma nodup_flatMap_disjoint {α β : Type} {f : α → List β} {L : List α}
    (hnd : L.Nodup)
    (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a b, a ∈ L → b ∈ L → a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih hnd.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
              (fun x y hx hy => hdisj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)),
            ?_⟩
    intro y hya z hz hEq
    subst hEq
    rcases List.mem_flatMap.mp hz with ⟨b, hb, hyb⟩
    have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a b (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) hne y hya hyb

lemma length_shearHoleListForX (m k x : ℕ) (hxk : x ≤ k) :
    (shearHoleListForX m k x).length = x * (k - x) * (m - 1 - (k - x)) := by
  unfold shearHoleListForX
  have hlen : ∀ (L : List ℕ) (c : ℕ) (f : ℕ → List Z2),
      (∀ a ∈ L, (f a).length = c) → (L.flatMap f).length = L.length * c := by
    intro L c f hc; induction L with
    | nil => simp
    | cons a ls ih =>
      rw [List.flatMap_cons, List.length_append, hc a (List.mem_cons_self ..),
          ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring
  rw [hlen _ (m - 1 - (k - x)) _ (by intro ds _; simp), List.length_range, (sMax_sub_sMin hxk).1]

/-- **Main Theorem M4a (`parabolic_shear_unified_exact_hole_count`)**:
For every `m ≥ 1` and every `k ≥ 1`:
1. `(shearHoleList m k).Nodup`;
2. `∀ p, p ∈ shearHoleList m k ↔ InHole (shearMat m) T0 k p` (and identically for `shearHoleFinset`);
3. `(shearHoleList m k).length = shearHoleSum m k`;
4. `(shearHoleFinset m k).card = shearHoleSum m k`. -/
theorem parabolic_shear_unified_exact_hole_count (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (shearHoleList m k).Nodup ∧
    (∀ p : Z2, p ∈ shearHoleList m k ↔ InHole (shearMat m) T0 k p) ∧
    (∀ p : Z2, p ∈ shearHoleFinset m k ↔ InHole (shearMat m) T0 k p) ∧
    (shearHoleList m k).length = shearHoleSum m k ∧
    (shearHoleFinset m k).card = shearHoleSum m k := by
  have hnodup : (shearHoleList m k).Nodup := by
    unfold shearHoleList
    apply nodup_flatMap_disjoint List.nodup_range
    · intro ix hix
      rw [List.mem_range] at hix
      unfold shearHoleListForX
      apply nodup_flatMap_disjoint List.nodup_range
      · intro ds _
        apply nodup_map_inj List.nodup_range
        intro dr1 dr2 _ _ heq
        simp only [Prod.mk.injEq] at heq; omega
      · intro ds1 ds2 _ _ hne p hp1 hp2
        simp only [List.mem_map, List.mem_range] at hp1 hp2
        rcases hp1 with ⟨dr1, hdr1, rfl⟩
        rcases hp2 with ⟨dr2, hdr2, heq⟩
        simp only [Prod.mk.injEq] at heq
        have h1 : m * (sMin (ix + 1) + ds1) + (k - (ix + 1) + 1 + dr1) =
                  m * (sMin (ix + 1) + ds2) + (k - (ix + 1) + 1 + dr2) := by omega
        have hr1 : k - (ix + 1) + 1 + dr1 < m := by omega
        have hr2 : k - (ix + 1) + 1 + dr2 < m := by omega
        have hq1 : (m * (sMin (ix + 1) + ds1) + (k - (ix + 1) + 1 + dr1)) / m = sMin (ix + 1) + ds1 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, Nat.add_zero]
        have hq2 : (m * (sMin (ix + 1) + ds2) + (k - (ix + 1) + 1 + dr2)) / m = sMin (ix + 1) + ds2 := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, Nat.add_zero]
        rw [h1] at hq1; omega
    · intro ix1 ix2 h1 h2 hne p hp1 hp2
      rw [List.mem_range] at h1 h2
      rw [mem_shearHoleListForX hm (by omega) (by omega)] at hp1 hp2
      rcases hp1 with ⟨_, _, _, _, _, _, rfl⟩
      rcases hp2 with ⟨_, _, _, _, _, _, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
  have hmem : ∀ p : Z2, p ∈ shearHoleList m k ↔ InHole (shearMat m) T0 k p := by
    intro p
    rw [parabolic_shear_hole_iff m k hm hk]
    unfold shearHoleList
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨ix, hix, hp⟩
      rw [mem_shearHoleListForX hm (by omega) (by omega)] at hp
      rcases hp with ⟨s, r, hs1, hs2, hr1, hr2, rfl⟩
      exact ⟨ix + 1, s, r, by omega, by omega, hs1, hs2, hr1, hr2, rfl⟩
    · rintro ⟨x, s, r, hx0, hxk, hs1, hs2, hr1, hr2, rfl⟩
      refine ⟨x - 1, by omega, ?_⟩
      have hxEq : x - 1 + 1 = x := by omega
      rw [hxEq, mem_shearHoleListForX hm hx0 hxk]
      exact ⟨s, r, hs1, hs2, hr1, hr2, rfl⟩
  have hlen : (shearHoleList m k).length = shearHoleSum m k := by
    have hlen_flat : ∀ (L : List ℕ) (f : ℕ → List Z2),
        (L.flatMap f).length = (L.map (fun a => (f a).length)).sum := by
      intro L f; induction L with
      | nil => simp
      | cons a ls ih => simp [List.flatMap_cons, ih]
    unfold shearHoleList shearHoleSum
    rw [hlen_flat]
    have hlist_to_finset : ∀ (n : ℕ) (g : ℕ → ℕ),
        ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
      intro n g; induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero, ih, Finset.sum_range_succ]
    rw [hlist_to_finset]
    have hsum1 : (∑ ix ∈ Finset.range (k - 1), (shearHoleListForX m k (ix + 1)).length) =
        ∑ d ∈ Finset.Icc 1 (k - 1), d * (k - d) * (m - 1 - d) := by
      apply Finset.sum_nbij (fun ix => k - (ix + 1))
      · intro ix hix; rw [Finset.mem_range] at hix; rw [Finset.mem_Icc]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_Icc] at hd
        exact ⟨k - 1 - d, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro ix hix
        rw [Finset.mem_range] at hix
        rw [length_shearHoleListForX m k (ix + 1) (by omega)]
        have h1 : k - (k - (ix + 1)) = ix + 1 := by omega
        rw [h1, Nat.mul_comm (ix + 1) (k - (ix + 1))]
    rw [hsum1]
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left _ _))
    intro d hd hnot
    rw [Finset.mem_Icc] at hd hnot
    have hgt : m - 2 < d := by omega
    have hz : m - 1 - d = 0 := by omega
    rw [hz, Nat.mul_zero]
  refine ⟨hnodup, hmem, ?_, hlen, ?_⟩
  · intro p; rw [shearHoleFinset, List.mem_toFinset, hmem]
  · rw [shearHoleFinset, List.toFinset_card_of_nodup hnodup, hlen]

/-- Master integer polynomial identity for `12 * ∑_{d=1}^N d*(k-d)*(m-1-d)`. -/
lemma twelve_mul_shearHoleSum_Icc (k m N : ℕ) (hNk : N ≤ k) (hNm : N + 1 ≤ m) :
    (12 : ℤ) * ((∑ d ∈ Finset.Icc 1 N, d * (k - d) * (m - 1 - d) : ℕ) : ℤ) =
    (N : ℤ) * ((N : ℤ) + 1) *
      (6 * (k : ℤ) * ((m - 1 : ℕ) : ℤ)
       - 2 * ((k : ℤ) + ((m - 1 : ℕ) : ℤ)) * (2 * (N : ℤ) + 1)
       + 3 * (N : ℤ) * ((N : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.cast_add, mul_add, ih (by omega) (by omega)]
    have hdk : ((k - (N + 1) : ℕ) : ℤ) = (k : ℤ) - ((N : ℤ) + 1) := by omega
    have hdm : ((m - 1 - (N + 1) : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) - ((N : ℤ) + 1) := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hdk, hdm]
    ring

/-- **Main Theorem M4b (`parabolic_shear_closed_forms_and_duality`)**:
Three exact algebraic laws for the blind-spot cardinality `(shearHoleFinset m k).card`:
1. **Asymptotic tetrahedral linear law** (`3 ≤ m`, `m - 1 ≤ k`):
   `12 * |Hole_k(S_m, T_0)| = m * (m - 1) * (m - 2) * (2 * k - m + 1)`.
2. **Transient cubic dual law** (`2 ≤ k`, `k ≤ m - 1`):
   `12 * |Hole_k(S_m, T_0)| = (k + 1) * k * (k - 1) * (2 * m - k - 2)`.
3. **Exact Time–Shear Duality** (`2 ≤ m`, `1 ≤ k`):
   `|Hole_k(S_m, T_0)| = |Hole_{m-1}(S_{k+1}, T_0)|`. -/
theorem parabolic_shear_closed_forms_and_duality :
    (∀ m k : ℕ, 3 ≤ m → m - 1 ≤ k →
      12 * (shearHoleFinset m k).card = m * (m - 1) * (m - 2) * (2 * k - m + 1)) ∧
    (∀ m k : ℕ, 2 ≤ k → k ≤ m - 1 →
      12 * (shearHoleFinset m k).card = (k + 1) * k * (k - 1) * (2 * m - k - 2)) ∧
    (∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      (shearHoleFinset m k).card = (shearHoleFinset (k + 1) (m - 1)).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m k hm hmk
    rw [(parabolic_shear_unified_exact_hole_count m k (by omega) (by omega)).2.2.2.2]
    unfold shearHoleSum
    have hmin : min (k - 1) (m - 2) = m - 2 := by omega
    rw [hmin]
    have h12 := twelve_mul_shearHoleSum_Icc k m (m - 2) (by omega) (by omega)
    have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have c2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have c3 : ((2 * k - m + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (m : ℤ) + 1 := by omega
    rw [c1, c2] at h12
    have hcast : ((m * (m - 1) * (m - 2) * (2 * k - m + 1) : ℕ) : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (2 * (k : ℤ) - (m : ℤ) + 1) := by
      simp only [Nat.cast_mul, c1, c2, c3]
    have hring : ((m : ℤ) - 2) * (((m : ℤ) - 2) + 1) *
        (6 * (k : ℤ) * ((m : ℤ) - 1)
         - 2 * ((k : ℤ) + ((m : ℤ) - 1)) * (2 * ((m : ℤ) - 2) + 1)
         + 3 * ((m : ℤ) - 2) * (((m : ℤ) - 2) + 1)) =
        (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * (2 * (k : ℤ) - (m : ℤ) + 1) := by ring
    omega
  · intro m k hk hkm
    rw [(parabolic_shear_unified_exact_hole_count m k (by omega) (by omega)).2.2.2.2]
    unfold shearHoleSum
    have hmin : min (k - 1) (m - 2) = k - 1 := by omega
    rw [hmin]
    have h12 := twelve_mul_shearHoleSum_Icc k m (k - 1) (by omega) (by omega)
    have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have c2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have c3 : ((2 * m - k - 2 : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) - 2 := by omega
    rw [c1, c2] at h12
    have hcast : (((k + 1) * k * (k - 1) * (2 * m - k - 2) : ℕ) : ℤ) =
        ((k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - 1) * (2 * (m : ℤ) - (k : ℤ) - 2) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, c1, c3]
    have hring : ((k : ℤ) - 1) * (((k : ℤ) - 1) + 1) *
        (6 * (k : ℤ) * ((m : ℤ) - 1)
         - 2 * ((k : ℤ) + ((m : ℤ) - 1)) * (2 * ((k : ℤ) - 1) + 1)
         + 3 * ((k : ℤ) - 1) * (((k : ℤ) - 1) + 1)) =
        ((k : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - 1) * (2 * (m : ℤ) - (k : ℤ) - 2) := by ring
    omega
  · intro m k hm hk
    rw [(parabolic_shear_unified_exact_hole_count m k (by omega) hk).2.2.2.2,
        (parabolic_shear_unified_exact_hole_count (k + 1) (m - 1) (by omega) (by omega)).2.2.2.2]
    unfold shearHoleSum
    have hmin : min (k - 1) (m - 2) = min (m - 1 - 1) (k + 1 - 2) := by omega
    rw [hmin]
    apply Finset.sum_congr rfl; intro d _
    have e1 : k + 1 - 1 - d = k - d := by omega
    rw [e1]; ring

end UnifiedHoleCount

/-! ## Section 5 (M5): General Finite-Order Unimodular Corner-Monoid Permanent-Hole Obstruction -/

section EllipticObstruction

/-- Additive submonoid of `ℤ²` generated by a predicate `Gen : Z2 → Prop`. -/
inductive InGenMonoid (Gen : Z2 → Prop) : Z2 → Prop
  | zero : InGenMonoid Gen (0, 0)
  | add_gen : ∀ {x g : Z2}, InGenMonoid Gen x → Gen g → InGenMonoid Gen (x + g)

lemma inGenMonoid_sum {Gen : Z2 → Prop} {k : ℕ} (f : Fin k → Z2)
    (hf : ∀ j : Fin k, Gen (f j)) : InGenMonoid Gen (∑ j : Fin k, f j) := by
  induction k with
  | zero => simp; exact InGenMonoid.zero
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact InGenMonoid.add_gen (ih _ fun j => hf j.castSucc) (hf (Fin.last k))

/-- Corner base vertex `V_k = ∑_{j=0}^{k-1} v_{j mod r}` for an `r`-periodic matrix `A`. -/
def cornerBase {r : ℕ} (hr : 0 < r) (v : Fin r → Z2) (k : ℕ) : Z2 :=
  ∑ j : Fin k, v ⟨j.val % r, Nat.mod_lt _ hr⟩

/-- Local corner monoid generator predicate `⋃_{j<r} (A^j U - v_j)`. -/
def CornerGen (A : Mat2Z) (U : List Z2) {r : ℕ} (v : Fin r → Z2) (g : Z2) : Prop :=
  ∃ (j : Fin r) (u : Z2), u ∈ U ∧ g = mulVec2 (A ^ j.val) u - v j

/-- **Main Theorem M5 (`elliptic_corner_monoid_permanent_hole`)**:
General finite-order unimodular permanent corner-hole obstruction:
Let `A : Matrix (Fin 2) (Fin 2) ℤ` have finite order `r > 0` (`A ^ r = 1`), `U : List Z2`, and
`v : Fin r → Z2` with each `v j ∈ A^j U`. If a lattice offset `w0 : ℤ²` satisfies:
1. `V_r + w0 ∈ InConvReach A U r`, and
2. `w0 ∉ InGenMonoid (CornerGen A U v)`,
then for **every horizon `k ≥ r`**, `cornerBase hr v k + w0` is a permanent reachability blind spot. -/
theorem elliptic_corner_monoid_permanent_hole {A : Mat2Z} {U : List Z2} {r : ℕ}
    (hr : 0 < r) (hpow : A ^ r = 1) (v : Fin r → Z2)
    (hv : ∀ j : Fin r, v j ∈ U.map (mulVec2 (A ^ j.val)))
    (w0 : Z2)
    (hconv_r : InConvReach A U r (cornerBase hr v r + w0))
    (hnot_mon : ¬ InGenMonoid (CornerGen A U v) w0) :
    ∀ k : ℕ, r ≤ k → InHole A U k (cornerBase hr v k + w0) := by
  intro k hk
  constructor
  · rcases hconv_r with ⟨D, q, hD, hq, hsum_r⟩
    let q' : Fin k → Z2 := fun j =>
      if hj : j.val < r then q ⟨j.val, hj⟩ else scale2 (D : ℤ) (v ⟨j.val % r, Nat.mod_lt _ hr⟩)
    refine ⟨D, q', hD, ?_, ?_⟩
    · intro j
      dsimp only [q']
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]; exact hq ⟨j.val, hj⟩
      · simp only [hj, ↓reduceDIte]
        have hmem : v ⟨j.val % r, Nat.mod_lt _ hr⟩ ∈ U.map (mulVec2 (A ^ j.val)) := by
          rw [mat_pow_mod_of_pow_eq_one hr hpow j.val]
          exact hv ⟨j.val % r, Nat.mod_lt _ hr⟩
        have h1 := inConvHullD_scale D (inConvHullD_of_mem hmem)
        simpa [Nat.mul_one] using h1
    · have hsplit : ∀ (d : ℕ) (hd : r + d ≤ k),
          (∑ j : Fin (r + d), q' ⟨j.val, by omega⟩) =
          (∑ j : Fin r, q j) +
          scale2 (D : ℤ) ((∑ j : Fin (r + d), v ⟨j.val % r, Nat.mod_lt _ hr⟩) - cornerBase hr v r) := by
        intro d; induction d with
        | zero =>
          intro hd
          have h1 : (∑ j : Fin (r + 0), q' ⟨j.val, by omega⟩) = ∑ j : Fin r, q j :=
            Finset.sum_equiv (finCongr (Nat.add_zero r)) (by simp) (by
              intro j _; dsimp [q']; simp)
          have h2 : (∑ j : Fin (r + 0), v ⟨j.val % r, Nat.mod_lt _ hr⟩) = cornerBase hr v r :=
            Finset.sum_equiv (finCongr (Nat.add_zero r)) (by simp) (by intro j _; rfl)
          rw [h1, h2, sub_self]; simp [scale2]
        | succ d ih =>
          intro hd
          have hstep1 : (∑ j : Fin (r + (d + 1)), q' ⟨j.val, by omega⟩) =
              (∑ j : Fin (r + d), q' ⟨j.val, by omega⟩) + q' ⟨r + d, by omega⟩ :=
            Fin.sum_univ_castSucc (n := r + d) (fun j => q' ⟨j.val, by omega⟩)
          have hstep2 : (∑ j : Fin (r + (d + 1)), v ⟨j.val % r, Nat.mod_lt _ hr⟩) =
              (∑ j : Fin (r + d), v ⟨j.val % r, Nat.mod_lt _ hr⟩) + v ⟨(r + d) % r, Nat.mod_lt _ hr⟩ :=
            Fin.sum_univ_castSucc (n := r + d) (fun j => v ⟨j.val % r, Nat.mod_lt _ hr⟩)
          rw [hstep1, hstep2, ih (by omega)]
          have hnotlt : ¬ (r + d < r) := by omega
          dsimp only [q']; simp only [hnotlt, ↓reduceDIte]
          cases (∑ j : Fin r, q j)
          cases (∑ j : Fin (r + d), v ⟨j.val % r, Nat.mod_lt _ hr⟩)
          cases cornerBase hr v r
          cases v ⟨(r + d) % r, Nat.mod_lt _ hr⟩
          simp only [scale2, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
          constructor <;> ring
      have hfin := hsplit (k - r) (by omega)
      have hk_eq : r + (k - r) = k := by omega
      have h1 : (∑ j : Fin (r + (k - r)), q' ⟨j.val, by omega⟩) = ∑ j : Fin k, q' j :=
        Finset.sum_equiv (finCongr hk_eq) (by simp) (by intro j _; rfl)
      have h2 : (∑ j : Fin (r + (k - r)), v ⟨j.val % r, Nat.mod_lt _ hr⟩) = cornerBase hr v k :=
        Finset.sum_equiv (finCongr hk_eq) (by simp) (by intro j _; rfl)
      rw [h1, h2, hsum_r] at hfin
      rw [hfin]
      cases cornerBase hr v k; cases cornerBase hr v r; cases w0
      simp only [scale2, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
      constructor <;> ring
  · rintro ⟨u, hu, hsum⟩
    apply hnot_mon
    have hw0 : w0 = ∑ j : Fin k, (mulVec2 (A ^ j.val) (u j) - v ⟨j.val % r, Nat.mod_lt _ hr⟩) := by
      have hadd : cornerBase hr v k +
          (∑ j : Fin k, (mulVec2 (A ^ j.val) (u j) - v ⟨j.val % r, Nat.mod_lt _ hr⟩)) =
          ∑ j : Fin k, mulVec2 (A ^ j.val) (u j) := by
        unfold cornerBase
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        abel
      rw [hsum] at hadd
      exact add_left_cancel hadd.symm
    rw [hw0]
    apply inGenMonoid_sum
    intro j
    refine ⟨⟨j.val % r, Nat.mod_lt _ hr⟩, u j, hu j, ?_⟩
    rw [mat_pow_mod_of_pow_eq_one hr hpow j.val]

end EllipticObstruction

/-! ## Section 6 (M6): Explicit Refutation of `"-I ∈ ⟨A⟩ ⇒ Eventual Healing"` (`rot90` & `rot60`) -/

section NegIRefutation

/-- 90-degree lattice rotation `rot90 = !![0, -1; 1, 0] ∈ SL_2(ℤ)` of order 4. -/
def rot90 : Mat2Z := !![0, -1; 1, 0]

/-- 60-degree lattice rotation `rot60 = !![0, -1; 1, 1] ∈ SL_2(ℤ)` of order 6. -/
def rot60 : Mat2Z := !![0, -1; 1, 1]

/-- Area-`1/2` unimodular triangle `P_tri = [(0,0), (1,1), (2,3)]`. -/
def P_tri : List Z2 := [(0, 0), (1, 1), (2, 3)]

/-- Unimodularity and exact order/negation properties of `rot90` via Mathlib `Matrix.det` and `^`. -/
theorem rot90_props :
    rot90.det = 1 ∧ rot90 ^ 2 = -1 ∧ rot90 ^ 4 = 1 := by
  refine ⟨by simp [rot90, Matrix.det_fin_two_of], ?_, ?_⟩
  · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unimodularity and exact order/negation properties of `rot60` via Mathlib `Matrix.det` and `^`. -/
theorem rot60_props :
    rot60.det = 1 ∧ rot60 ^ 3 = -1 ∧ rot60 ^ 6 = 1 := by
  have h3 : rot60 ^ 3 = -1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot60, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [rot60, Matrix.det_fin_two_of], h3, ?_⟩
  rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, h3]; simp

/-- Corner supporting vertices for `rot90` on `P_tri` (functional `c = (-3, -2)`). -/
def vRot90 : Fin 4 → Z2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (-3, 2)
  | ⟨2, _⟩ => (-2, -3)
  | ⟨3, _⟩ => (0, 0)

/-- Corner supporting vertices for `rot60` on `P_tri` (functional `c = (-1, -4)`). -/
def vRot60 : Fin 6 → Z2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 0)
  | ⟨2, _⟩ => (0, 0)
  | ⟨3, _⟩ => (-2, -3)
  | ⟨4, _⟩ => (3, -5)
  | ⟨5, _⟩ => (5, -2)

lemma rot90_pow_eval :
    rot90 ^ 0 = 1 ∧
    rot90 ^ 1 = !![0, -1; 1, 0] ∧
    rot90 ^ 2 = !![-1, 0; 0, -1] ∧
    rot90 ^ 3 = !![0, 1; -1, 0] := by
  refine ⟨pow_zero _, pow_one _, ?_, ?_⟩
  · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, sq, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]

lemma rot60_pow_eval :
    rot60 ^ 0 = 1 ∧
    rot60 ^ 1 = !![0, -1; 1, 1] ∧
    rot60 ^ 2 = !![-1, -1; 1, 0] ∧
    rot60 ^ 3 = !![-1, 0; 0, -1] ∧
    rot60 ^ 4 = !![0, 1; -1, -1] ∧
    rot60 ^ 5 = !![1, 1; -1, 0] := by
  have h2 : rot60 ^ 2 = !![-1, -1; 1, 0] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot60, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : rot60 ^ 3 = !![-1, 0; 0, -1] := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, h2, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot60, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : rot60 ^ 4 = !![0, 1; -1, -1] := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, h3, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot60, Matrix.mul_apply, Fin.sum_univ_two]
  have h5 : rot60 ^ 5 = !![1, 1; -1, 0] := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, h4, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot60, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨pow_zero _, pow_one _, h2, h3, h4, h5⟩

/-- **Main Theorem M6 (`rot90_and_rot60_permanent_holes_refute_negI_healing`)**:
Explicit refutation of `"-I ∈ ⟨A⟩ ⇒ eventual healing"` on the area-`1/2` unimodular triangle
`P_tri = [(0,0), (1,1), (2,3)]`:
1. `rot90` (`det = 1`, `rot90^2 = -1`, `rot90^4 = 1`) has a permanent corner blind spot for ALL `k ≥ 4`;
2. `rot60` (`det = 1`, `rot60^3 = -1`, `rot60^6 = 1`) has a permanent corner blind spot for ALL `k ≥ 6`. -/
theorem rot90_and_rot60_permanent_holes_refute_negI_healing :
    (∀ k : ℕ, 4 ≤ k → InHole rot90 P_tri k (cornerBase (by omega) vRot90 k + (1, 0))) ∧
    (∀ k : ℕ, 6 ≤ k → InHole rot60 P_tri k (cornerBase (by omega) vRot60 k + (-1, 1))) := by
  rcases rot90_pow_eval with ⟨_, r90_1, r90_2, r90_3⟩
  rcases rot60_pow_eval with ⟨_, r60_1, r60_2, r60_3, r60_4, r60_5⟩
  have hP3 : ∀ u : Z2, u ∈ P_tri → u = (0, 0) ∨ u = (1, 1) ∨ u = (2, 3) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact Or.inr (Or.inr rfl)
        · cases hu
  constructor
  · apply elliptic_corner_monoid_permanent_hole (by omega) rot90_props.2.2 vRot90
    · intro j
      fin_cases j <;> simp [vRot90, P_tri, r90_1, r90_2, r90_3, mulVec2]
    · refine ⟨2, fun j => match j with
        | ⟨0, _⟩ => (1, 1)
        | ⟨1, _⟩ => (-6, 4)
        | ⟨2, _⟩ => (-4, -6)
        | ⟨3, _⟩ => (1, -1), by omega, ?_, ?_⟩
      · intro j
        fin_cases j
        · refine ⟨[1, 1, 0], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 0, 2], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r90_1, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 0, 2], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r90_2, mulVec2, weightedSum, scale2]
        · refine ⟨[1, 1, 0], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r90_3, mulVec2, weightedSum, scale2]
      · simp [Fin.sum_univ_four, cornerBase, vRot90, scale2]
    · have hgen_inv : ∀ g : Z2, CornerGen rot90 P_tri vRot90 g →
          dot2 (-3, -2) g ≤ 0 ∧ (dot2 (-3, -2) g ≥ -3 → g.1 + g.2 = 0) := by
        rintro g ⟨j, u, hu, rfl⟩
        rcases hP3 u hu with rfl | rfl | rfl <;>
          fin_cases j <;> simp [vRot90, r90_1, r90_2, r90_3, mulVec2, dot2]
      have hmon_inv : ∀ x : Z2, InGenMonoid (CornerGen rot90 P_tri vRot90) x →
          dot2 (-3, -2) x ≤ 0 ∧ (dot2 (-3, -2) x ≥ -3 → x.1 + x.2 = 0) := by
        intro x hx
        induction hx with
        | zero => simp [dot2]
        | @add_gen y g _ hg ih =>
          have hgi := hgen_inv g hg
          rw [dot2_add_right]
          refine ⟨by omega, fun hge => ?_⟩
          have h1 := ih.2 (by omega)
          have h2 := hgi.2 (by omega)
          simp only [Prod.fst_add, Prod.snd_add]; omega
      intro hmem
      have hres := (hmon_inv (1, 0) hmem).2 (by decide)
      simp at hres
  · apply elliptic_corner_monoid_permanent_hole (by omega) rot60_props.2.2 vRot60
    · intro j
      fin_cases j <;> simp [vRot60, P_tri, r60_1, r60_2, r60_3, r60_4, r60_5, mulVec2]
    · refine ⟨2, fun j => match j with
        | ⟨0, _⟩ => (1, 1)
        | ⟨1, _⟩ => (0, 0)
        | ⟨2, _⟩ => (0, 0)
        | ⟨3, _⟩ => (-4, -6)
        | ⟨4, _⟩ => (6, -10)
        | ⟨5, _⟩ => (7, -3), by omega, ?_, ?_⟩
      · intro j
        fin_cases j
        · refine ⟨[1, 1, 0], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, mulVec2, weightedSum, scale2]
        · refine ⟨[2, 0, 0], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r60_1, mulVec2, weightedSum, scale2]
        · refine ⟨[2, 0, 0], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r60_2, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 0, 2], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r60_3, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 0, 2], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r60_4, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 1, 1], by simp [P_tri], by decide, ?_⟩
          simp [P_tri, r60_5, mulVec2, weightedSum, scale2]
      · simp [Fin.sum_univ_six, cornerBase, vRot60, scale2]
    · have hgen_inv : ∀ g : Z2, CornerGen rot60 P_tri vRot60 g →
          dot2 (-1, -4) g ≤ 0 ∧ (dot2 (-1, -4) g ≥ -3 → g.1 = 0 ∨ g.1 ≤ -2) := by
        rintro g ⟨j, u, hu, rfl⟩
        rcases hP3 u hu with rfl | rfl | rfl <;>
          fin_cases j <;> simp [vRot60, r60_1, r60_2, r60_3, r60_4, r60_5, mulVec2, dot2]
      have hmon_inv : ∀ x : Z2, InGenMonoid (CornerGen rot60 P_tri vRot60) x →
          dot2 (-1, -4) x ≤ 0 ∧ (dot2 (-1, -4) x ≥ -3 → x.1 = 0 ∨ x.1 ≤ -2) := by
        intro x hx
        induction hx with
        | zero => simp [dot2]
        | @add_gen y g _ hg ih =>
          have hgi := hgen_inv g hg
          rw [dot2_add_right]
          refine ⟨by omega, fun hge => ?_⟩
          have h1 := ih.2 (by omega)
          have h2 := hgi.2 (by omega)
          simp only [Prod.fst_add]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
      intro hmem
      have hres := (hmon_inv (-1, 1) hmem).2 (by decide)
      omega

end NegIRefutation

/-! ## Section 7 (M7): Positive Elliptic Healing Contrast & Failure Boundaries -/

section HealingAndBoundaries

/-- Conjugate elliptic matrix `S_1 rot90 S_1^{-1} = !![1, -1; 2, -1] ∈ SL_2(ℤ)` of order 4. -/
def s1Rot90 : Mat2Z := !![1, -1; 2, -1]

/-- Non-unimodular dilation `2 I_2 = !![2, 0; 0, 2]` (`det = 4`). -/
def twoId : Mat2Z := !![2, 0; 0, 2]

/-- Proper-sublattice (rank-1) diagonal input set `U_diag = [(0,0), (1,1)]`. -/
def U_diag : List Z2 := [(0, 0), (1, 1)]

lemma s1Rot90_pow_eval :
    s1Rot90 ^ 0 = 1 ∧
    s1Rot90 ^ 1 = !![1, -1; 2, -1] ∧
    s1Rot90 ^ 2 = !![-1, 0; 0, -1] ∧
    s1Rot90 ^ 4 = 1 := by
  have h2 : s1Rot90 ^ 2 = !![-1, 0; 0, -1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [s1Rot90, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : s1Rot90 ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨pow_zero _, pow_one _, h2, h4⟩

/-- **Main Theorem M7 (`s1_rot90_healing_and_boundary_contrasts`)**:
1. **Positive Elliptic Healing Contrast (`S_1 rot90 S_1^{-1}` on `T_0`)**:
   - `s1Rot90.det = 1` and `s1Rot90 ^ 4 = 1`;
   - At `k = 2`, `(1, 1)` is a reachability blind spot (`InHole s1Rot90 T0 2 (1, 1)`);
   - At `k = 3`, ALL blind spots completely heal (`∀ p, ¬ InHole s1Rot90 T0 3 p`).
2. **Non-Unimodular Boundary (`2 I_2` on `T_0`)**: `twoId.det = 4` and `(1, 1) ∈ InHole twoId T0 2`.
3. **Proper-Sublattice Boundary (`U_diag = [(0,0), (1,1)]` under `rot90`)**:
   For EVERY `k ≥ 2`, `(0, 1) ∈ InHole rot90 U_diag k` (checkerboard parity obstruction). -/
theorem s1_rot90_healing_and_boundary_contrasts :
    (s1Rot90.det = 1 ∧ s1Rot90 ^ 4 = 1) ∧
    InHole s1Rot90 T0 2 (1, 1) ∧
    (∀ p : Z2, ¬ InHole s1Rot90 T0 3 p) ∧
    (twoId.det = 4 ∧ InHole twoId T0 2 (1, 1)) ∧
    (∀ k : ℕ, 2 ≤ k → InHole rot90 U_diag k (0, 1)) := by
  rcases s1Rot90_pow_eval with ⟨_, s1, s2, s4⟩
  rcases rot90_pow_eval with ⟨_, r1, r2, r3⟩
  have hT0 : ∀ v : Z2, v ∈ T0 → v = (0, 0) ∨ v = (1, 0) ∨ v = (0, 1) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr (Or.inr rfl)
        · cases hv
  refine ⟨⟨by simp [s1Rot90, Matrix.det_fin_two_of], s4⟩, ?_, ?_, ⟨by simp [twoId, Matrix.det_fin_two_of], ?_⟩, ?_⟩
  · -- 1a. `(1, 1) ∈ InHole s1Rot90 T0 2`
    constructor
    · refine ⟨2, fun j => match j with | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (1, 2), by omega, ?_, ?_⟩
      · intro j; fin_cases j
        · refine ⟨[1, 1, 0], by simp [T0], by decide, ?_⟩
          simp [T0, mulVec2, weightedSum, scale2]
        · refine ⟨[1, 1, 0], by simp [T0], by decide, ?_⟩
          simp [T0, s1, mulVec2, weightedSum, scale2]
      · simp [Fin.sum_univ_two, scale2]
    · rintro ⟨u, hu, hsum⟩
      rw [Fin.sum_univ_two] at hsum
      rcases hT0 (u 0) (hu 0) with h0 | h0 | h0 <;>
        rcases hT0 (u 1) (hu 1) with h1 | h1 | h1 <;>
        simp [h0, h1, s1, mulVec2] at hsum
  · -- 1b. Complete healing at `k = 3`: `∀ p, ¬ InHole s1Rot90 T0 3 p`
    intro p
    rintro ⟨hconv, hnot⟩
    apply hnot
    have hb1 : dot2 (1, 1) p ≤ 4 := by
      have h := inConvReach_dot_le hconv (1, 1) (fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0) (by
        intro j u hu; fin_cases j <;> rcases hT0 u hu with rfl | rfl | rfl <;>
          simp [s1, s2, mulVec2, dot2])
      simpa [Fin.sum_univ_three] using h
    have hb2 : dot2 (-1, -1) p ≤ 3 := by
      have h := inConvReach_dot_le hconv (-1, -1) (fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1) (by
        intro j u hu; fin_cases j <;> rcases hT0 u hu with rfl | rfl | rfl <;>
          simp [s1, s2, mulVec2, dot2])
      simpa [Fin.sum_univ_three] using h
    have hb3 : dot2 (-3, 2) p ≤ 6 := by
      have h := inConvReach_dot_le hconv (-3, 2) (fun j => match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3) (by
        intro j u hu; fin_cases j <;> rcases hT0 u hu with rfl | rfl | rfl <;>
          simp [s1, s2, mulVec2, dot2])
      simpa [Fin.sum_univ_three] using h
    have hb4 : dot2 (3, -2) p ≤ 5 := by
      have h := inConvReach_dot_le hconv (3, -2) (fun j => match j with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2) (by
        intro j u hu; fin_cases j <;> rcases hT0 u hu with rfl | rfl | rfl <;>
          simp [s1, s2, mulVec2, dot2])
      simpa [Fin.sum_univ_three] using h
    rcases p with ⟨px, py⟩
    simp only [dot2] at hb1 hb2 hb3 hb4
    have hbox : -2 ≤ px ∧ px ≤ 2 ∧ -2 ≤ py ∧ py ≤ 3 := by omega
    let step0 (u : Z2) : Z2 := u
    let step1 (u : Z2) : Z2 := (u.1 - u.2, 2 * u.1 - u.2)
    let step2 (u : Z2) : Z2 := (-u.1, -u.2)
    have hstep0 : ∀ u : Z2, mulVec2 (s1Rot90 ^ 0) u = step0 u := by
      intro u; cases u; simp [mulVec2, step0]
    have hstep1 : ∀ u : Z2, mulVec2 (s1Rot90 ^ 1) u = step1 u := by
      intro u; cases u; simp [s1, mulVec2, step1]; constructor <;> ring
    have hstep2 : ∀ u : Z2, mulVec2 (s1Rot90 ^ 2) u = step2 u := by
      intro u; cases u; simp [s2, mulVec2, step2]
    let checkBox : Bool :=
      (List.finRange 5).all fun ix =>
        (List.finRange 6).all fun iy =>
          let x : ℤ := (ix.val : ℤ) - 2
          let y : ℤ := (iy.val : ℤ) - 2
          if x + y ≤ 4 && -x - y ≤ 3 && -3 * x + 2 * y ≤ 6 && 3 * x - 2 * y ≤ 5 then
            T0.any fun u0 => T0.any fun u1 => T0.any fun u2 =>
              (step0 u0 + step1 u1 + step2 u2) == (x, y)
          else true
    have hcheck : checkBox = true := by decide
    have hix : (px + 2).toNat < 5 := by omega
    have hiy : (py + 2).toNat < 6 := by omega
    have hall1 := List.all_eq_true.mp hcheck ⟨(px + 2).toNat, hix⟩ (List.mem_finRange _)
    have hall2 := List.all_eq_true.mp hall1 ⟨(py + 2).toNat, hiy⟩ (List.mem_finRange _)
    have hxEq : (((px + 2).toNat : ℤ) - 2) = px := by omega
    have hyEq : (((py + 2).toNat : ℤ) - 2) = py := by omega
    simp only [hxEq, hyEq] at hall2
    have hcond : (px + py ≤ 4 && -px - py ≤ 3 && -3 * px + 2 * py ≤ 6 && 3 * px - 2 * py ≤ 5) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [hcond, ↓reduceIte] at hall2
    rcases List.any_eq_true.mp hall2 with ⟨u0, hu0, hall3⟩
    rcases List.any_eq_true.mp hall3 with ⟨u1, hu1, hall4⟩
    rcases List.any_eq_true.mp hall4 with ⟨u2, hu2, heq⟩
    have heq' := beq_iff_eq.mp heq
    refine ⟨fun j => match j with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2, ?_, ?_⟩
    · intro j; fin_cases j <;> assumption
    · rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        hstep0, hstep1, hstep2, heq']
  · -- 2. Non-unimodular boundary: `(1, 1) ∈ InHole twoId T0 2`
    constructor
    · refine ⟨2, fun j => match j with | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (2, 2), by omega, ?_, ?_⟩
      · intro j; fin_cases j
        · refine ⟨[2, 0, 0], by simp [T0], by decide, ?_⟩
          simp [T0, mulVec2, weightedSum, scale2]
        · refine ⟨[0, 1, 1], by simp [T0], by decide, ?_⟩
          simp [T0, twoId, mulVec2, weightedSum, scale2]
      · simp [Fin.sum_univ_two, scale2]
    · rintro ⟨u, hu, hsum⟩
      rw [Fin.sum_univ_two] at hsum
      rcases hT0 (u 0) (hu 0) with h0 | h0 | h0 <;>
        rcases hT0 (u 1) (hu 1) with h1 | h1 | h1 <;>
        simp [h0, h1, twoId, mulVec2] at hsum
  · -- 3. Rank-1 sublattice boundary: `∀ k ≥ 2, (0, 1) ∈ InHole rot90 U_diag k`
    intro k hk
    constructor
    · refine ⟨2, fun j => match j.val with | 0 => (1, 1) | 1 => (-1, 1) | _ => (0, 0), by omega, ?_, ?_⟩
      · intro j
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero =>
          refine ⟨[1, 1], by simp [U_diag], by decide, ?_⟩
          simp [U_diag, mulVec2, weightedSum, scale2]
        | succ n =>
          cases n with
          | zero =>
            refine ⟨[1, 1], by simp [U_diag], by decide, ?_⟩
            simp [U_diag, r1, mulVec2, weightedSum, scale2]
          | succ n' =>
            refine ⟨[2, 0], by simp [U_diag], by decide, ?_⟩
            simp [U_diag, weightedSum, mulVec2_zero, scale2]
      · have haux : ∀ n : ℕ, 2 ≤ n →
            (∑ j : Fin n, match j.val with | 0 => ((1 : ℤ), (1 : ℤ)) | 1 => (-1, 1) | _ => (0, 0)) = (0, 2) := by
          intro n h2; induction n with
          | zero => omega
          | succ n ih =>
            by_cases hn1 : n = 1
            · subst hn1; simp [Fin.sum_univ_two]
            · rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [ih (by omega)]
              have hn2 : 2 ≤ n := by omega
              match n, hn2 with
              | n' + 2, _ => simp
        rw [haux k hk]; simp [scale2]
    · rintro ⟨u, hu, hsum⟩
      have heven_step : ∀ j : Fin k,
          ((mulVec2 (rot90 ^ j.val) (u j)).1 + (mulVec2 (rot90 ^ j.val) (u j)).2) % 2 = 0 := by
        intro j
        rw [mat_pow_mod_of_pow_eq_one (by omega) rot90_props.2.2 j.val]
        have hm4 : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
        have hu2 : u j = (0, 0) ∨ u j = (1, 1) := by
          rcases List.mem_cons.mp (hu j) with h | h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr h
            · cases h
        rcases hm4 with h | h | h | h <;> rw [h] <;>
          rcases hu2 with hu' | hu' <;> simp [hu', r1, r2, r3, mulVec2]
      have heven_sum : ((∑ j : Fin k, mulVec2 (rot90 ^ j.val) (u j)).1 +
          (∑ j : Fin k, mulVec2 (rot90 ^ j.val) (u j)).2) % 2 = 0 := by
        have haux : ∀ (n : ℕ) (f : Fin n → Z2),
            (∀ j : Fin n, ((f j).1 + (f j).2) % 2 = 0) →
            ((∑ j : Fin n, f j).1 + (∑ j : Fin n, f j).2) % 2 = 0 := by
          intro n f hf; induction n with
          | zero => simp
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]
            have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
            have h2 := hf (Fin.last n)
            simp only [Prod.fst_add, Prod.snd_add]; omega
        exact haux k _ heven_step
      rw [hsum] at heven_sum
      omega

end HealingAndBoundaries

end LatticeOrbitMinkowski
