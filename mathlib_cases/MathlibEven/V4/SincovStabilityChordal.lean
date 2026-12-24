module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Hyers–Ulam Stability of Sincov's Functional Equation on Graphs (`39B82 → 91B06`)

Mathlib-native v4.0 module (`R23`, Case `39-1`; Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
formalizing all 11 core theorems (`M1`–`M11`):
1. (`M1`) Coboundary cycle-sum vanishing & Chebyshev lower bound (`coboundary_cycle_sum_and_lower_bound`);
2. (`M2`) Constructive Bellman–Ford difference-constraint potential duality over arbitrary
   `[Field F] [LinearOrder F] [IsStrictOrderedRing F]` (`bellman_ford_potential_duality`);
3. (`M3`) Chordal cycle triangulation bound & forest/chordal upper bounds
   (`chordal_cycle_triangulation_and_upper_bound`);
4. (`M4`) Universal staircase rational cycle witness & exact chordal circumference formula
   `C_HU(G) = 1 - 2/c(G)`, complete-graph corollary `C_HU(K_n) = (n - 2)/n`, and forest iff
   (`universal_cycle_witness_and_chordal_exact_circumference`);
5. (`M5`) Non-chordal unit lower bound & exact Chordality–Sub-Unity Dichotomy
   `IsChordal G ↔ ∃ C < 1, HUUpperBound G C`
   (`nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy`);
6. (`M6`) Exact cohomological finiteness criterion `C_HU(G) < ∞ ↔ H¹(Cl(G); F) = 0` via Mathlib
   `Submodule.exists_isCompl` and `LinearMap.exists_leftInverse_of_injective`
   (`h1_clique_complex_finiteness_iff`);
7. (`M7`) Universal-vertex cone bound (`≤ 1`) & exact wheel-graph phase jump `W_3 = 1/2` vs.
   `W_k = 1` (`k ≥ 4`) (`wheel_exact_threshold_jump`);
8. (`M8`) Universal-vertex-free critical boundary: octahedron `K_{2,2,2}` exact `C_HU = 1`
   (`octahedron_exact_one_without_universal_vertex`);
9. (`M9`) 6-vertex super-unity triangulated disk `Disk6` exact `C_HU = 3/2` (both structural
   lower & upper bounds, zero cycle enumeration) (`disk6_exact_three_halves_superunity_boundary`);
10. (`M10`) Unbounded instability of `C_4` (`H¹ ≠ 0`, `C_HU = ∞`) & genuine Mathlib `ℝ` `sInf`
    instantiation (`unbounded_c4_and_real_instantiation`);
11. (`M11`) Unbounded `C_HU` on finite `H¹(Cl(G); F) = 0` triangulated square grids `D_N`
    (`gridDisk_h1_zero_and_lower_bound`, `gridDisk_h1_zero_unbounded_hu`).
-/

namespace SincovStabilityChordal

open Finset
open scoped Classical

/-! ============================================================================
    SECTION 1: CORE DEFINITIONS, CYCLES, AND COBOUNDARY CYCLE-SUM LOWER BOUND
    ============================================================================ -/

/-- Skew-symmetric edge function `f : Fin n → Fin n → F` (`f v u = - f u v`). -/
def IsSkew {n : ℕ} {F : Type*} [AddGroup F] (f : Fin n → Fin n → F) : Prop :=
  ∀ u v : Fin n, f v u = - f u v

theorem IsSkew.diag_zero {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {f : Fin n → Fin n → F} (h : IsSkew f) (u : Fin n) : f u u = 0 := by
  have hu := h u u
  linarith

/-- Local Sincov / Koczkodaj triad defect bound `δ` on all triangles of `G`. -/
def HasSincovDefect {n : ℕ} {F : Type*} [AddCommGroup F] [LinearOrder F]
    (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → F) (δ : F) : Prop :=
  ∀ u v w : Fin n, G.Adj u v → G.Adj v w → G.Adj u w → |f u v + f v w - f u w| ≤ δ

/-- Global Chebyshev ($L_\infty$) coboundary approximation of `f` on `G` within error `c`. -/
def HasPotentialApprox {n : ℕ} {F : Type*} [AddCommGroup F] [LinearOrder F]
    (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → F) (c : F) : Prop :=
  ∃ φ : Fin n → F, ∀ u v : Fin n, G.Adj u v → |f u v - (φ v - φ u)| ≤ c

/-- `C` is a Hyers–Ulam stability upper bound for `G` over `F`. -/
def HUUpperBound {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (C : F) : Prop :=
  ∀ f : Fin n → Fin n → F, IsSkew f → HasSincovDefect G f 1 → HasPotentialApprox G f C

/-- `C` is an attained Hyers–Ulam stability lower bound for `G` over `F`. -/
def HUAttainedLowerBound {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (C : F) : Prop :=
  ∃ f : Fin n → Fin n → F, IsSkew f ∧ HasSincovDefect G f 1 ∧
    ∀ c : F, c < C → ¬ HasPotentialApprox G f c

/-- `C` is the exact (attained) Hyers–Ulam stability constant of `G` over `F`. -/
def IsExactHUConst {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (C : F) : Prop :=
  HUUpperBound G C ∧ HUAttainedLowerBound G C

/-- Simple directed cycle in `G`: a duplicate-free list `C` of length `≥ 3` with cyclic adjacency. -/
def IsSimpleCycle {n : ℕ} (G : SimpleGraph (Fin n)) (C : List (Fin n)) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ (i : ℕ) (hi : i < C.length),
      G.Adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))

/-- Sum of `f` along the directed edges of a cycle `C`. -/
def cycleSum {n : ℕ} {F : Type*} [AddCommMonoid F] (f : Fin n → Fin n → F) (C : List (Fin n)) : F :=
  if h : 0 < C.length then
    ∑ i : Fin C.length, f (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ h))
  else 0

/-- Next-index cyclic shift bijection on `Fin L` (`L > 0`). -/
def nextIdx {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

theorem nextIdx_bijective {L : ℕ} (hL : 0 < L) : Function.Bijective (nextIdx hL) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hval : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
    ext
    have ha := a.isLt; have hb := b.isLt
    by_cases ha' : a.val + 1 = L
    · by_cases hb' : b.val + 1 = L
      · omega
      · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · by_cases hb' : b.val + 1 = L
      · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro y
    by_cases hy : y.val = 0
    · refine ⟨⟨L - 1, by omega⟩, Fin.ext ?_⟩
      show (L - 1 + 1) % L = y.val
      rw [Nat.sub_add_cancel hL, Nat.mod_self, hy]
    · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
      show (y.val - 1 + 1) % L = y.val
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt y.isLt]

/-- Coboundary sum around any nonempty cyclic list vanishes identically. -/
theorem cycleSum_coboundary {n : ℕ} {F : Type*} [AddCommGroup F] (φ : Fin n → F) (C : List (Fin n)) :
    cycleSum (fun u v => φ v - φ u) C = 0 := by
  unfold cycleSum
  split_ifs with h
  · rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin C.length, φ (C[(i.val + 1) % C.length]'(Nat.mod_lt _ h)) =
        ∑ i : Fin C.length, φ (C[i.val]'i.isLt) :=
      Fintype.sum_bijective (nextIdx h) (nextIdx_bijective h) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  · rfl

/-- Linearity of `cycleSum` under subtraction. -/
theorem cycleSum_sub {n : ℕ} {F : Type*} [AddCommGroup F] (f g : Fin n → Fin n → F) (C : List (Fin n)) :
    cycleSum (fun u v => f u v - g u v) C = cycleSum f C - cycleSum g C := by
  unfold cycleSum
  split_ifs with h
  · rw [Finset.sum_sub_distrib]
  · simp

/-- Reversing a simple cycle produces a simple cycle of the same length. -/
theorem IsSimpleCycle.reverse {n : ℕ} {G : SimpleGraph (Fin n)} {C : List (Fin n)}
    (hC : IsSimpleCycle G C) : IsSimpleCycle G C.reverse := by
  obtain ⟨hlen, hnd, hadj⟩ := hC
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnd, ?_⟩
  intro i hi
  have hlenR : C.reverse.length = C.length := List.length_reverse
  have hiC : i < C.length := hlenR ▸ hi
  have hpos : 0 < C.length := by omega
  rw [List.getElem_reverse hi, List.getElem_reverse (Nat.mod_lt _ (by omega))]
  by_cases hlast : i + 1 = C.length
  · have hm : (i + 1) % C.reverse.length = 0 := by rw [hlenR, hlast, Nat.mod_self]
    have h1 : C.length - 1 - i = 0 := by omega
    have h2 : C.length - 1 - (i + 1) % C.reverse.length = C.length - 1 := by omega
    have ha := hadj (C.length - 1) (by omega)
    have hm2 : (C.length - 1 + 1) % C.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    have hL : C[C.length - 1 - i]'(by omega) = C[0]'hpos := by congr 1
    have hR : C[C.length - 1 - (i + 1) % C.reverse.length]'(by omega) = C[C.length - 1]'(by omega) := by congr 1
    rw [hL, hR]
    exact (G.adj_comm _ _).mp (by simpa [hm2] using ha)
  · have hm : (i + 1) % C.reverse.length = i + 1 := by rw [hlenR, Nat.mod_eq_of_lt (by omega)]
    have hj : C.length - 1 - (i + 1) < C.length := by omega
    have ha := hadj (C.length - 1 - (i + 1)) hj
    have hm2 : (C.length - 1 - (i + 1) + 1) % C.length = C.length - 1 - i := by
      have : C.length - 1 - (i + 1) + 1 = C.length - 1 - i := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hR : C[C.length - 1 - (i + 1) % C.reverse.length]'(by omega) =
        C[C.length - 1 - (i + 1)]'hj := by congr 1; omega
    rw [hR]
    exact (G.adj_comm _ _).mp (by simpa [hm2] using ha)

/-- Reversing a cycle negates `cycleSum` for any skew-symmetric flow `f`. -/
theorem cycleSum_reverse {n : ℕ} {F : Type*} [AddCommGroup F]
    {f : Fin n → Fin n → F} (hskew : IsSkew f) (C : List (Fin n)) :
    cycleSum f C.reverse = - cycleSum f C := by
  unfold cycleSum
  have hlenR : C.reverse.length = C.length := List.length_reverse
  by_cases h : 0 < C.length
  · have hR : 0 < C.reverse.length := hlenR ▸ h
    simp only [h, hR, dite_true]
    rw [← Finset.sum_neg_distrib]
    let e : Fin C.reverse.length → Fin C.length := fun i =>
      ⟨(C.length - 1 - ((i.val + 1) % C.length)), by omega⟩
    have he_bij : Function.Bijective e := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have hval : C.length - 1 - (a.val + 1) % C.length =
            C.length - 1 - (b.val + 1) % C.length := congrArg Fin.val hab
        have hma : (a.val + 1) % C.length < C.length := Nat.mod_lt _ h
        have hmb : (b.val + 1) % C.length < C.length := Nat.mod_lt _ h
        have hm : (a.val + 1) % C.length = (b.val + 1) % C.length := by omega
        have h1 : nextIdx h ⟨a.val, hlenR ▸ a.isLt⟩ = nextIdx h ⟨b.val, hlenR ▸ b.isLt⟩ :=
          Fin.ext hm
        have h2 := (nextIdx_bijective h).1 h1
        have hv : a.val = b.val := congrArg (Fin.val (n := C.length)) h2
        exact Fin.ext hv
      · intro y
        obtain ⟨x, hx⟩ := (nextIdx_bijective h).2 ⟨C.length - 1 - y.val, by omega⟩
        refine ⟨⟨x.val, hlenR.symm ▸ x.isLt⟩, Fin.ext ?_⟩
        show C.length - 1 - (x.val + 1) % C.length = y.val
        have hxv : (x.val + 1) % C.length = C.length - 1 - y.val := congrArg Fin.val hx
        rw [hxv]; omega
    refine Fintype.sum_bijective e he_bij _ _ (fun i => ?_)
    have hi : i.val < C.length := hlenR ▸ i.isLt
    have hidx1 : C.reverse[i.val]'i.isLt = C[C.length - 1 - i.val]'(by omega) := by
      simp
    have hidx2 : C.reverse[(i.val + 1) % C.reverse.length]'(Nat.mod_lt _ hR) =
        C[C.length - 1 - (i.val + 1) % C.length]'(by omega) := by
      have h1 := List.getElem_reverse (l := C) (i := (i.val + 1) % C.reverse.length) (Nat.mod_lt _ hR)
      refine h1.trans ?_; congr 1
      exact congrArg (fun k => C.length - 1 - (i.val + 1) % k) hlenR
    rw [hidx1, hidx2, hskew]
    congr 1
    by_cases hlast : i.val + 1 = C.length
    · have hm2 : (i.val + 1) % C.length = 0 := by rw [hlast, Nat.mod_self]
      have hev : (e i).val = C.length - 1 := by simp [e, hm2]
      have hnext : ((e i).val + 1) % C.length = 0 := by
        rw [hev, Nat.sub_add_cancel h, Nat.mod_self]
      have hL : C[C.length - 1 - (i.val + 1) % C.length]'(by omega) = C[(e i).val]'(e i).isLt := by
        congr 1
      have hR' : C[C.length - 1 - i.val]'(by omega) = C[((e i).val + 1) % C.length]'(Nat.mod_lt _ h) := by
        congr 1; omega
      rw [hL, hR']
    · have hm2 : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hev : (e i).val = C.length - 1 - (i.val + 1) := by simp [e, hm2]
      have hnext : ((e i).val + 1) % C.length = C.length - 1 - i.val := by
        rw [hev, show C.length - 1 - (i.val + 1) + 1 = C.length - 1 - i.val by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hL : C[C.length - 1 - (i.val + 1) % C.length]'(by omega) = C[(e i).val]'(e i).isLt := by
        congr 1
      have hR' : C[C.length - 1 - i.val]'(by omega) = C[((e i).val + 1) % C.length]'(Nat.mod_lt _ h) := by
        congr 1; omega
      rw [hL, hR']
  · have hR : ¬ (0 < C.reverse.length) := by omega
    simp [h]

/-- **THEOREM 1 (`coboundary_cycle_sum_and_lower_bound`)**:
    1. Every coboundary `dφ` sums to `0` around every cycle `C`;
    2. If `HasPotentialApprox G f c`, then for every simple cycle `C`,
       `|cycleSum f C| ≤ C.length * c`. -/
theorem coboundary_cycle_sum_and_lower_bound {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} {f : Fin n → Fin n → F} {c : F} :
    (∀ (φ : Fin n → F) (C : List (Fin n)), cycleSum (fun u v => φ v - φ u) C = 0) ∧
    (HasPotentialApprox G f c → ∀ C : List (Fin n), IsSimpleCycle G C →
      |cycleSum f C| ≤ (C.length : F) * c) := by
  refine ⟨cycleSum_coboundary, ?_⟩
  rintro ⟨φ, hφ⟩ C ⟨hlen, _, hadj⟩
  have hpos : 0 < C.length := by omega
  have heq : cycleSum f C = cycleSum (fun u v => f u v - (φ v - φ u)) C := by
    rw [cycleSum_sub, cycleSum_coboundary, sub_zero]
  rw [heq]
  unfold cycleSum
  simp only [hpos, dite_true]
  calc |∑ i : Fin C.length, (f (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) -
        (φ (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) - φ (C[i.val]'i.isLt)))|
      ≤ ∑ i : Fin C.length, |f (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) -
        (φ (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) - φ (C[i.val]'i.isLt))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin C.length, c := Finset.sum_le_sum (fun i _ => hφ _ _ (hadj i.val i.isLt))
    _ = (C.length : F) * c := by simp

/-! ============================================================================
    SECTION 2: EXACT BELLMAN–FORD DIFFERENTIAL-CONSTRAINT POTENTIAL DUALITY
    ============================================================================ -/

/-- Directed walk predicate: nonempty list `W` with consecutive adjacent vertices in `G`. -/
def IsWalk {n : ℕ} (G : SimpleGraph (Fin n)) (W : List (Fin n)) : Prop :=
  W ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < W.length), G.Adj (W[i]'(by omega)) (W[i + 1]'hi)

/-- Weight of a directed walk `W` under edge weight function `w : Fin n → Fin n → F`. -/
def walkWeight {n : ℕ} {F : Type*} [AddCommMonoid F] (w : Fin n → Fin n → F) : List (Fin n) → F
  | [] => 0
  | [_] => 0
  | u :: v :: rest => w u v + walkWeight w (v :: rest)

theorem walkWeight_append_cons {n : ℕ} {F : Type*} [AddCommMonoid F]
    (w : Fin n → Fin n → F) (P : List (Fin n)) (x : Fin n) (Q : List (Fin n)) :
    walkWeight w (P ++ x :: Q) = walkWeight w (P ++ [x]) + walkWeight w (x :: Q) := by
  induction P with
  | nil => simp [walkWeight]
  | cons a P ih =>
    cases P with
    | nil => simp [walkWeight]
    | cons b P' =>
      change w a b + walkWeight w ((b :: P') ++ x :: Q) =
        (w a b + walkWeight w ((b :: P') ++ [x])) + walkWeight w (x :: Q)
      rw [ih, add_assoc]

theorem walkWeight_concat {n : ℕ} {F : Type*} [AddCommMonoid F]
    (w : Fin n → Fin n → F) (P : List (Fin n)) (u v : Fin n) :
    walkWeight w (P ++ [u, v]) = walkWeight w (P ++ [u]) + w u v := by
  have h := walkWeight_append_cons w P u [v]
  simpa [walkWeight] using h

theorem walkWeight_eq_sum {n : ℕ} {F : Type*} [AddCommMonoid F]
    (w : Fin n → Fin n → F) (W : List (Fin n)) :
    walkWeight w W = ∑ i : Fin (W.length - 1), w (W[i.val]'(by omega)) (W[i.val + 1]'(by omega)) := by
  induction W with
  | nil => simp [walkWeight]
  | cons a t ih =>
    cases t with
    | nil => simp [walkWeight]
    | cons b r =>
      have hlen : (a :: b :: r).length - 1 = r.length + 1 := by simp
      have hsum : ∑ i : Fin ((a :: b :: r).length - 1),
            w ((a :: b :: r)[i.val]'(by omega)) ((a :: b :: r)[i.val + 1]'(by omega)) =
          ∑ i : Fin (r.length + 1),
            w ((a :: b :: r)[i.val]'(by simp only [List.length_cons]; omega))
              ((a :: b :: r)[i.val + 1]'(by simp only [List.length_cons]; omega)) :=
        Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => rfl)
      rw [hsum, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ, walkWeight]
      congr 1

theorem walkWeight_closed_eq_cycleSum {n : ℕ} {F : Type*} [AddCommMonoid F]
    (w : Fin n → Fin n → F) (B : List (Fin n)) (hB : 0 < B.length) :
    walkWeight w (B ++ [B[0]'hB]) = cycleSum w B := by
  rw [walkWeight_eq_sum]
  unfold cycleSum
  simp only [hB, dite_true]
  have hlen : (B ++ [B[0]'hB]).length - 1 = B.length := by simp
  refine Fintype.sum_equiv (finCongr hlen) _ _ (fun i => ?_)
  have hi : i.val < B.length := by simp at i; omega
  have hL1 : (B ++ [B[0]'hB])[i.val]'(by omega) = B[i.val]'hi := List.getElem_append_left hi
  rw [hL1]
  congr 1
  simp only [finCongr_apply, Fin.val_cast]
  by_cases hlast : i.val + 1 = B.length
  · have hmod : (i.val + 1) % B.length = 0 := by rw [hlast, Nat.mod_self]
    have hL : (B ++ [B[0]'hB])[i.val + 1]'(by simp; omega) = B[0]'hB := by
      rw [List.getElem_append_right (by omega)]
      have h0 : i.val + 1 - B.length = 0 := by omega
      simp [h0]
    have hR : B[(i.val + 1) % B.length]'(Nat.mod_lt _ hB) = B[0]'hB := by congr 1
    rw [hL, hR]
  · have hlt : i.val + 1 < B.length := by omega
    have hmod : (i.val + 1) % B.length = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hL : (B ++ [B[0]'hB])[i.val + 1]'(by simp; omega) = B[i.val + 1]'hlt :=
      List.getElem_append_left hlt
    have hR : B[(i.val + 1) % B.length]'(Nat.mod_lt _ hB) = B[i.val + 1]'hlt := by congr 1
    rw [hL, hR]

theorem exists_dup_indices {α : Type*} {L : List α} (h : ¬ L.Nodup) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < L.length), L[i]'(by omega) = L[j]'hj := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases hmem : a ∈ t
    · obtain ⟨k, hk, htk⟩ := List.getElem_of_mem hmem
      refine ⟨0, k + 1, Nat.zero_lt_succ k, by simp; omega, ?_⟩
      simpa using htk.symm
    · have hnt : ¬ t.Nodup := fun ht => h ⟨hmem, ht⟩
      obtain ⟨i, j, hij, hj, heq⟩ := ih hnt
      refine ⟨i + 1, j + 1, by omega, by simp; omega, ?_⟩
      simpa using heq

/-- Helper: splitting a walk `W` at a repeated vertex `W[i] = W[j]` (`i < j`) into an inner closed
    walk `Win` and a strictly shorter outer walk `Wout` sharing the same endpoints as `W`. -/
theorem split_walk_at_dup {n : ℕ} {F : Type*} [AddCommGroup F]
    {G : SimpleGraph (Fin n)} (w : Fin n → Fin n → F)
    {W : List (Fin n)} (hW : IsWalk G W)
    {i j : ℕ} (hij : i < j) (hj : j < W.length) (hWij : W[i]'(by omega) = W[j]'hj) :
    ∃ (Win Wout : List (Fin n)) (hWin : IsWalk G Win) (hWout : IsWalk G Wout),
      2 ≤ Win.length ∧ Win.length = j - i + 1 ∧ Wout.length = W.length - (j - i) ∧
      Win.head hWin.1 = Win.getLast hWin.1 ∧
      Wout.head hWout.1 = W.head hW.1 ∧
      Wout.getLast hWout.1 = W.getLast hW.1 ∧
      walkWeight w W = walkWeight w Wout + walkWeight w Win := by
  have hiW : i < W.length := by omega
  let P := W.take i
  let M := (W.drop (i + 1)).take (j - i - 1)
  let Q := W.drop (j + 1)
  have hP_len : P.length = i := by simp [P]; omega
  have hM_len : M.length = j - i - 1 := by simp [M]; omega
  have hQ_len : Q.length = W.length - (j + 1) := by simp [Q]
  have hdrop_i : W.drop i = W[i]'hiW :: (M ++ W[j]'hj :: Q) := by
    have h2' : W.drop i = W[i]'hiW :: W.drop (i + 1) := List.drop_eq_getElem_cons hiW
    have h3' : W.drop (i + 1) = M ++ W.drop j := by
      have : (W.drop (i + 1)).drop (j - i - 1) = W.drop j := by
        rw [List.drop_drop]; congr 1; omega
      rw [← this]; exact (List.take_append_drop (j - i - 1) (W.drop (i + 1))).symm
    have h4' : W.drop j = W[j]'hj :: Q := List.drop_eq_getElem_cons hj
    rw [h2', h3', h4']
  have hsplit : W = P ++ W[i]'hiW :: (M ++ W[j]'hj :: Q) := by
    calc W = P ++ W.drop i := (List.take_append_drop i W).symm
      _ = P ++ W[i]'hiW :: (M ++ W[j]'hj :: Q) := by rw [hdrop_i]
  let Win := (W[i]'hiW :: M) ++ [W[j]'hj]
  let Wout := P ++ W[i]'hiW :: Q
  have hWin_len : Win.length = j - i + 1 := by simp [Win, hM_len]; omega
  have hWout_len : Wout.length = W.length - (j - i) := by simp [Wout, hP_len, hQ_len]; omega
  have hweight_split : walkWeight w W = walkWeight w Wout + walkWeight w Win := by
    have hA := walkWeight_append_cons w P (W[i]'hiW) (M ++ W[j]'hj :: Q)
    have hB' := walkWeight_append_cons w (W[i]'hiW :: M) (W[j]'hj) Q
    have hC := walkWeight_append_cons w P (W[i]'hiW) Q
    have hQeq : walkWeight w (W[j]'hj :: Q) = walkWeight w (W[i]'hiW :: Q) := by rw [hWij]
    have hseq : W[i]'hiW :: (M ++ W[j]'hj :: Q) = (W[i]'hiW :: M) ++ W[j]'hj :: Q := rfl
    rw [hsplit, hA, hseq, hB', hQeq, hC]
    dsimp only [Win]
    abel
  have hWin_walk : IsWalk G Win := by
    refine ⟨by simp [Win], fun k hk => ?_⟩
    have hget : ∀ (t : ℕ) (ht : t < Win.length), Win[t]'ht = W[i + t]'(by omega) := by
      intro t ht
      have h1 : W.drop i = Win ++ Q := by
        rw [hdrop_i]; simp [Win, List.append_assoc]
      have hlt : t < (W.drop i).length := by rw [h1, List.length_append]; omega
      have h2' : (W.drop i)[t]'hlt = Win[t]'ht := by
        have := List.getElem_append_left (as := Win) (bs := Q) (h' := by rw [List.length_append]; omega) ht
        simpa [h1] using this
      rw [← h2', List.getElem_drop]
    rw [hget k (by omega), hget (k + 1) hk]
    have ha := hW.2 (i + k) (by omega)
    simpa [Nat.add_assoc] using ha
  have hWout_walk : IsWalk G Wout := by
    refine ⟨by simp [Wout], fun k hk => ?_⟩
    by_cases hki : k + 1 < i
    · have h1 : Wout[k]'(by omega) = W[k]'(by omega) := by
        simp only [Wout, List.getElem_append_left (by omega : k < P.length), P, List.getElem_take]
      have h2' : Wout[k + 1]'hk = W[k + 1]'(by omega) := by
        simp only [Wout, List.getElem_append_left (by omega : k + 1 < P.length), P, List.getElem_take]
      rw [h1, h2']; exact hW.2 k (by omega)
    · by_cases hk_eq : k + 1 = i
      · have h1 : Wout[k]'(by omega) = W[k]'(by omega) := by
          simp only [Wout, List.getElem_append_left (by omega : k < P.length), P, List.getElem_take]
        have h2' : Wout[k + 1]'hk = W[i]'hiW := by
          simp only [Wout, List.getElem_append_right (by omega : P.length ≤ k + 1)]
          have : k + 1 - P.length = 0 := by omega
          simp [this]
        rw [h1, h2']
        have ha := hW.2 k (by omega)
        simpa [hk_eq] using ha
      · by_cases hk_i : k = i
        · have h1 : Wout[k]'(by omega) = W[j]'hj := by
            simp only [Wout, List.getElem_append_right (by omega : P.length ≤ k)]
            have : k - P.length = 0 := by omega
            simp [this, hWij]
          have h2' : Wout[k + 1]'hk = W[j + 1]'(by omega) := by
            simp only [Wout, List.getElem_append_right (by omega : P.length ≤ k + 1)]
            have : k + 1 - P.length = 1 := by omega
            simp [this, Q, List.getElem_drop]
          rw [h1, h2']; exact hW.2 j (by omega)
        · have h1 : Wout[k]'(by omega) = W[j + (k - i)]'(by omega) := by
            simp only [Wout, List.getElem_append_right (by omega : P.length ≤ k)]
            have hs : k - P.length = (k - i - 1) + 1 := by omega
            simp only [hs, List.getElem_cons_succ, Q, List.getElem_drop]
            congr 1; omega
          have h2' : Wout[k + 1]'hk = W[j + (k - i) + 1]'(by omega) := by
            simp only [Wout, List.getElem_append_right (by omega : P.length ≤ k + 1)]
            have hs : k + 1 - P.length = (k - i) + 1 := by omega
            simp only [hs, List.getElem_cons_succ, Q, List.getElem_drop]
            congr 1; omega
          rw [h1, h2']; exact hW.2 (j + (k - i)) (by omega)
  have hWin_closed : Win.head hWin_walk.1 = Win.getLast hWin_walk.1 := by
    simp only [Win, List.head_append_of_ne_nil (List.cons_ne_nil _ _), List.head_cons,
      List.getLast_append_singleton]
    exact hWij
  have hWout_head : Wout.head hWout_walk.1 = W.head hW.1 := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    by_cases hi0 : i = 0
    · simp only [Wout, P, hi0, List.take_zero, List.nil_append, List.getElem_cons_zero]
    · simp only [Wout, List.getElem_append_left (by omega : 0 < P.length), P, List.getElem_take]
  have hWout_last : Wout.getLast hWout_walk.1 = W.getLast hW.1 := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    have hleP : P.length ≤ Wout.length - 1 := by omega
    have hge : Wout[Wout.length - 1]'(by omega) = (W[i]'hiW :: Q)[Wout.length - 1 - P.length]'(by simp [Wout, hWout_len, hP_len, hQ_len]; omega) :=
      List.getElem_append_right hleP
    rw [hge]
    by_cases hQ0 : Q.length = 0
    · have hs : Wout.length - 1 - P.length = 0 := by omega
      have h1 : (W[i]'hiW :: Q)[Wout.length - 1 - P.length]'(by simp [hWout_len, hP_len, hQ_len]; omega) = W[i]'hiW := by
        simp [hs]
      rw [h1, hWij]; congr 1; omega
    · have hs : Wout.length - 1 - P.length = (Q.length - 1) + 1 := by omega
      have h1 : (W[i]'hiW :: Q)[Wout.length - 1 - P.length]'(by simp [hWout_len, hP_len, hQ_len]; omega) =
          Q[Q.length - 1]'(by omega) := by
        simp [hs]
      rw [h1]; simp only [Q, List.getElem_drop]; congr 1; rw [hQ_len]; omega
  exact ⟨Win, Wout, hWin_walk, hWout_walk, by omega, hWin_len, hWout_len,
    hWin_closed, hWout_head, hWout_last, hweight_split⟩

/-- If all simple cycles have nonnegative `w`-weight and `w u v + w v u ≥ 0`,
    then every closed walk of length `≥ 2` has nonnegative `w`-weight. -/
theorem closed_walk_weight_nonneg {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → F}
    (h2 : ∀ u v, G.Adj u v → 0 ≤ w u v + w v u)
    (hcyc : ∀ C : List (Fin n), IsSimpleCycle G C → 0 ≤ cycleSum w C) :
    ∀ (m : ℕ) (W : List (Fin n)) (hW : IsWalk G W), W.length = m → 2 ≤ W.length →
      W.head hW.1 = W.getLast hW.1 → 0 ≤ walkWeight w W := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W hW hlen hge hclosed
    let B := W.dropLast
    have hBlen : B.length = W.length - 1 := List.length_dropLast
    have hBpos : 0 < B.length := by omega
    have hW_eq : W = B ++ [B[0]'hBpos] := by
      have hlast : W.getLast hW.1 = B[0]'hBpos := by
        rw [← hclosed, List.head_eq_getElem_zero]
        exact (List.getElem_dropLast (by omega)).symm
      rw [← hlast, List.dropLast_append_getLast hW.1]
    by_cases hnd : B.Nodup
    · by_cases h1 : B.length = 1
      · exfalso
        have ha := hW.2 0 (by omega)
        have h0 : W[0]'(by omega) = W[1]'(by omega) := by
          have hl : W.getLast hW.1 = W[1]'(by omega) := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [← List.head_eq_getElem_zero hW.1, hclosed, hl]
        rw [h0] at ha
        exact G.ne_of_adj ha rfl
      · by_cases h2len : B.length = 2
        · have hW3 : W.length = 3 := by omega
          have hW_list : W = [W[0]'(by omega), W[1]'(by omega), W[2]'(by omega)] := by
            match W, hW3 with | [a, b, c], _ => rfl
          have heq02 : W[0]'(by omega) = W[2]'(by omega) := by
            have hl : W.getLast hW.1 = W[2]'(by omega) := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [← List.head_eq_getElem_zero hW.1, hclosed, hl]
          have hadj01 : G.Adj (W[0]'(by omega)) (W[1]'(by omega)) := hW.2 0 (by omega)
          rw [hW_list]
          simp only [walkWeight, add_zero, ← heq02]
          exact h2 _ _ hadj01
        · have h3 : 3 ≤ B.length := by omega
          have hsc : IsSimpleCycle G B := by
            refine ⟨h3, hnd, fun i hi => ?_⟩
            by_cases hlast : i + 1 = B.length
            · have hm : (i + 1) % B.length = 0 := by rw [hlast, Nat.mod_self]
              have ha := hW.2 i (by omega)
              have h1 : B[i]'hi = W[i]'(by omega) := List.getElem_dropLast (by omega)
              have h2' : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = W[i + 1]'(by omega) := by
                have hA : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[0]'hBpos := by congr 1
                rw [hA, List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hW.1,
                    hclosed, List.getLast_eq_getElem]
                congr 1; omega
              rw [h1, h2']; exact ha
            · have hm : (i + 1) % B.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              have ha := hW.2 i (by omega)
              have h1 : B[i]'hi = W[i]'(by omega) := List.getElem_dropLast (by omega)
              have h2' : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = W[i + 1]'(by omega) := by
                have hA : B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[i + 1]'(by omega) := by congr 1
                rw [hA]; exact List.getElem_dropLast (by rw [List.length_dropLast]; omega)
              rw [h1, h2']; exact ha
          rw [hW_eq, walkWeight_closed_eq_cycleSum w B hBpos]
          exact hcyc B hsc
    · obtain ⟨i, j, hij, hj, hBij⟩ := exists_dup_indices hnd
      have hWij : W[i]'(by omega) = W[j]'(by omega) := by
        have h1 : B[i]'(by omega) = W[i]'(by omega) := List.getElem_dropLast (by rw [List.length_dropLast]; omega)
        have h2' : B[j]'hj = W[j]'(by omega) := List.getElem_dropLast (by rw [List.length_dropLast]; omega)
        rw [← h1, ← h2', hBij]
      obtain ⟨Win, Wout, hWin, hWout, hge_in, hlen_in, hlen_out, hcl_in, hhd_out, hlt_out, hwt⟩ :=
        split_walk_at_dup w hW hij (by omega) hWij
      have hnn_in : 0 ≤ walkWeight w Win :=
        ih Win.length (by omega) Win hWin rfl hge_in hcl_in
      have hnn_out : 0 ≤ walkWeight w Wout :=
        ih Wout.length (by omega) Wout hWout rfl (by omega) (by rw [hhd_out, hlt_out, hclosed])
      rw [hwt]; linarith

/-- Any walk `W` ending at `v` can be shortened to a duplicate-free walk `W'` ending at `v`
    of `≤` weight whenever all closed walks have nonnegative weight. -/
theorem walk_shortening {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → F}
    (hclosed_nn : ∀ (W : List (Fin n)) (hW : IsWalk G W), 2 ≤ W.length →
      W.head hW.1 = W.getLast hW.1 → 0 ≤ walkWeight w W) :
    ∀ (m : ℕ) (W : List (Fin n)) (hW : IsWalk G W), W.length = m →
      ∃ (W' : List (Fin n)) (hW' : IsWalk G W'), W'.Nodup ∧
        W'.getLast hW'.1 = W.getLast hW.1 ∧ walkWeight w W' ≤ walkWeight w W := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W hW hlen
    by_cases hnd : W.Nodup
    · exact ⟨W, hW, hnd, rfl, le_refl _⟩
    · obtain ⟨i, j, hij, hj, hWij⟩ := exists_dup_indices hnd
      obtain ⟨Win, Wout, hWin, hWout, hge_in, hlen_in, hlen_out, hcl_in, _, hlt_out, hwt⟩ :=
        split_walk_at_dup w hW hij hj hWij
      have hnn_in : 0 ≤ walkWeight w Win := hclosed_nn Win hWin hge_in hcl_in
      obtain ⟨W', hW', hnd', hlast', hwt'⟩ := ih Wout.length (by omega) Wout hWout rfl
      exact ⟨W', hW', hnd', by rw [hlast', hlt_out], by linarith⟩

/-- Bellman–Ford `k`-step minimum walk weight to `v` starting from any vertex (cost `0`). -/
noncomputable def bfDist {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → F) : ℕ → Fin n → F
  | 0, _ => 0
  | k + 1, v =>
    (List.finRange n).foldl
      (fun acc u => if G.Adj u v then min acc (bfDist G w k u + w u v) else acc)
      (bfDist G w k v)

theorem bfDist_step_le_prev {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → F) (k : ℕ) (v : Fin n) :
    bfDist G w (k + 1) v ≤ bfDist G w k v := by
  have hgen : ∀ (L : List (Fin n)) (init : F),
      L.foldl (fun acc u => if G.Adj u v then min acc (bfDist G w k u + w u v) else acc) init ≤ init := by
    intro L; induction L with
    | nil => intro init; exact le_refl _
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]
      refine le_trans (ih _) ?_
      split_ifs
      · exact min_le_left _ _
      · exact le_refl _
  exact hgen (List.finRange n) (bfDist G w k v)

theorem bfDist_step_le_edge {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → F) (k : ℕ) {u v : Fin n} (hadj : G.Adj u v) :
    bfDist G w (k + 1) v ≤ bfDist G w k u + w u v := by
  have hle_init : ∀ (L : List (Fin n)) (init : F),
      L.foldl (fun acc x => if G.Adj x v then min acc (bfDist G w k x + w x v) else acc) init ≤ init := by
    intro L; induction L with
    | nil => intro init; exact le_refl _
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons]
      refine le_trans (ih _) ?_; split_ifs; exact min_le_left _ _; exact le_refl _
  have hmem : ∀ (L : List (Fin n)) (init : F), u ∈ L →
      L.foldl (fun acc x => if G.Adj x v then min acc (bfDist G w k x + w x v) else acc) init ≤
        bfDist G w k u + w u v := by
    intro L; induction L with
    | nil => intro _ hu; cases hu
    | cons x xs ih =>
      intro init hu; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hu with rfl | hxs
      · simp only [hadj, ite_true]
        exact le_trans (hle_init xs _) (min_le_right _ _)
      · exact ih _ hxs
  exact hmem (List.finRange n) (bfDist G w k v) (List.mem_finRange u)

theorem bfDist_realized {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → F) :
    ∀ (k : ℕ) (v : Fin n),
      ∃ (W : List (Fin n)) (hW : IsWalk G W), W.length ≤ k + 1 ∧
        W.getLast hW.1 = v ∧ walkWeight w W = bfDist G w k v := by
  intro k; induction k with
  | zero =>
    intro v
    exact ⟨[v], ⟨by simp, fun i hi => by simp at hi⟩, le_refl _, rfl, rfl⟩
  | succ k ih =>
    intro v
    have hfold : ∀ (L : List (Fin n)) (init : F),
        (∃ (W : List (Fin n)) (hW : IsWalk G W), W.length ≤ k + 2 ∧
          W.getLast hW.1 = v ∧ walkWeight w W = init) →
        ∃ (W : List (Fin n)) (hW : IsWalk G W), W.length ≤ k + 2 ∧
          W.getLast hW.1 = v ∧
          walkWeight w W =
            L.foldl (fun acc u => if G.Adj u v then min acc (bfDist G w k u + w u v) else acc) init := by
      intro L; induction L with
      | nil => intro init hinit; exact hinit
      | cons u us ihL =>
        intro init hinit; simp only [List.foldl_cons]
        apply ihL
        split_ifs with hadj
        · by_cases hle : init ≤ bfDist G w k u + w u v
          · rw [min_eq_left hle]; exact hinit
          · rw [min_eq_right (le_of_not_ge hle)]
            obtain ⟨W, hW, hWlen, hWlast, hWwt⟩ := ih u
            have hWpos : 0 < W.length := List.length_pos_iff.mpr hW.1
            have hW_eq : W = W.dropLast ++ [u] := by
              rw [← hWlast, List.dropLast_append_getLast hW.1]
            have hWv_walk : IsWalk G (W ++ [v]) := by
              refine ⟨by simp, fun i hi => ?_⟩
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hilt : i + 1 < W.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
                exact hW.2 i hilt
              · have hi_eq : i = W.length - 1 := by omega
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                have h0 : i + 1 - W.length = 0 := by omega
                simp only [h0, List.getElem_singleton]
                have hWu : W[i]'(by omega) = u := by
                  rw [← hWlast, List.getLast_eq_getElem]; congr 1
                rw [hWu]; exact hadj
            refine ⟨W ++ [v], hWv_walk, by simp; omega, by simp, ?_⟩
            rw [hW_eq, List.append_assoc, List.singleton_append, walkWeight_concat, ← hW_eq, hWwt]
        · exact hinit
    obtain ⟨W0, hW0, hW0len, hW0last, hW0wt⟩ := ih v
    exact hfold (List.finRange n) (bfDist G w k v) ⟨W0, hW0, by omega, hW0last, hW0wt⟩

theorem bfDist_le_walkWeight {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → F) :
    ∀ (k : ℕ) (W : List (Fin n)) (hW : IsWalk G W), W.length ≤ k + 1 →
      bfDist G w k (W.getLast hW.1) ≤ walkWeight w W := by
  intro k; induction k with
  | zero =>
    intro W hW hlen
    have hpos : 0 < W.length := List.length_pos_iff.mpr hW.1
    have h1 : W.length = 1 := by omega
    match W, h1 with
    | [v], _ => simp [bfDist, walkWeight]
  | succ k ih =>
    intro W hW hlen
    have hpos : 0 < W.length := List.length_pos_iff.mpr hW.1
    by_cases h1 : W.length = 1
    · match W, h1 with
      | [v], _ =>
        have hstep := bfDist_step_le_prev G w k v
        have hih := ih [v] hW (by simp)
        exact le_trans hstep hih
    · have hge2 : 2 ≤ W.length := by omega
      let W0 := W.dropLast
      let v := W.getLast hW.1
      have hW0_len : W0.length = W.length - 1 := List.length_dropLast
      have hW0_walk : IsWalk G W0 := by
        refine ⟨by intro h; have := congrArg List.length h; simp [W0, List.length_dropLast] at this; omega,
                fun i hi => ?_⟩
        have h1' : W0[i]'(by omega) = W[i]'(by omega) :=
          List.getElem_dropLast (by rw [List.length_dropLast]; omega)
        have h2' : W0[i + 1]'hi = W[i + 1]'(by omega) :=
          List.getElem_dropLast (by rw [List.length_dropLast]; omega)
        rw [h1', h2']; exact hW.2 i (by omega)
      let u := W0.getLast hW0_walk.1
      have hadj : G.Adj u v := by
        have ha := hW.2 (W.length - 2) (by omega)
        have hu : u = W[W.length - 2]'(by omega) := by
          have h1' : u = W0[W0.length - 1]'(by omega) := List.getLast_eq_getElem hW0_walk.1
          rw [h1', List.getElem_dropLast (by rw [List.length_dropLast]; omega)]; congr 1; omega
        have hv : v = W[W.length - 2 + 1]'(by omega) := by
          have h1' : v = W[W.length - 1]'(by omega) := List.getLast_eq_getElem hW.1
          rw [h1']; congr 1; omega
        rw [hu, hv]; exact ha
      have hW_eq : W = W0 ++ [v] := (List.dropLast_append_getLast hW.1).symm
      have hW0_eq : W0 = W0.dropLast ++ [u] := (List.dropLast_append_getLast hW0_walk.1).symm
      have hwt : walkWeight w W = walkWeight w W0 + w u v := by
        have hseq : W0 ++ [v] = W0.dropLast ++ [u, v] := by
          calc W0 ++ [v] = (W0.dropLast ++ [u]) ++ [v] := congrArg (· ++ [v]) hW0_eq
            _ = W0.dropLast ++ [u, v] := by simp [List.append_assoc]
        calc walkWeight w W = walkWeight w (W0 ++ [v]) := by rw [hW_eq]
          _ = walkWeight w (W0.dropLast ++ [u, v]) := by rw [hseq]
          _ = walkWeight w (W0.dropLast ++ [u]) + w u v := walkWeight_concat w W0.dropLast u v
          _ = walkWeight w W0 + w u v := by rw [← hW0_eq]
      have hih := ih W0 hW0_walk (by omega)
      rw [hwt]
      exact le_trans (bfDist_step_le_edge G w k hadj) (add_le_add hih le_rfl)

/-- **THEOREM 2 (`bellman_ford_potential_duality`)**:
    Over ANY linearly ordered field `F`, for ANY finite simple graph `G : SimpleGraph (Fin n)`,
    ANY skew-symmetric `f`, and ANY `c ≥ 0`:
    `HasPotentialApprox G f c ↔ ∀ C, IsSimpleCycle G C → cycleSum f C ≤ C.length * c`. -/
theorem bellman_ford_potential_duality {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} {f : Fin n → Fin n → F} (hskew : IsSkew f)
    {c : F} (hc : 0 ≤ c) :
    HasPotentialApprox G f c ↔
      ∀ C : List (Fin n), IsSimpleCycle G C → cycleSum f C ≤ (C.length : F) * c := by
  constructor
  · intro hpot C hC
    have h := coboundary_cycle_sum_and_lower_bound.2 hpot C hC
    exact le_trans (le_abs_self _) h
  · intro hcyc
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩
    · let w : Fin n → Fin n → F := fun u v => c + f u v
      have h2 : ∀ u v, G.Adj u v → 0 ≤ w u v + w v u := fun u v _ => by
        simp only [w, hskew u v]; linarith
      have hcyc_w : ∀ C : List (Fin n), IsSimpleCycle G C → 0 ≤ cycleSum w C := fun C hC => by
        have hrev := hcyc C.reverse hC.reverse
        rw [cycleSum_reverse hskew, List.length_reverse] at hrev
        have hpos : 0 < C.length := by have := hC.1; omega
        have hsum_w : cycleSum w C = (C.length : F) * c + cycleSum f C := by
          unfold cycleSum; simp only [hpos, dite_true, w]
          rw [Finset.sum_add_distrib]; simp
        rw [hsum_w]; linarith
      have hclosed_nn : ∀ (W : List (Fin n)) (hW : IsWalk G W), 2 ≤ W.length →
          W.head hW.1 = W.getLast hW.1 → 0 ≤ walkWeight w W :=
        fun W hW hge hcl => closed_walk_weight_nonneg h2 hcyc_w W.length W hW rfl hge hcl
      have hn_eq : (n - 1) + 1 = n := by omega
      have hstab : ∀ v : Fin n, bfDist G w n v = bfDist G w (n - 1) v := fun v => by
        apply le_antisymm
        · have hstep := bfDist_step_le_prev G w (n - 1) v
          rwa [hn_eq] at hstep
        · obtain ⟨W, hW, _, hWlast, hWwt⟩ := bfDist_realized G w n v
          obtain ⟨W', hW', hnd', hlast', hwt'⟩ := walk_shortening hclosed_nn W.length W hW rfl
          have hlen' : W'.length ≤ n := by
            simpa using List.Nodup.length_le_card hnd'
          have hle := bfDist_le_walkWeight G w (n - 1) W' hW' (by omega)
          rw [hlast', hWlast] at hle
          linarith
      refine ⟨fun v => bfDist G w (n - 1) v, fun u v hadj => ?_⟩
      have h1 : bfDist G w (n - 1) v ≤ bfDist G w (n - 1) u + (c + f u v) := by
        rw [← hstab v]
        have hstep := bfDist_step_le_edge G w (n - 1) hadj
        rwa [hn_eq] at hstep
      have h2' : bfDist G w (n - 1) u ≤ bfDist G w (n - 1) v + (c + f v u) := by
        rw [← hstab u]
        have hstep := bfDist_step_le_edge G w (n - 1) ((G.adj_comm _ _).mp hadj)
        rwa [hn_eq] at hstep
      rw [hskew u v] at h2'
      rw [abs_le]
      constructor <;> linarith

/-! ============================================================================
    SECTION 3: CHORDAL CYCLE TRIANGULATION & FOREST / CHORDAL UPPER BOUNDS
    ============================================================================ -/

/-- Two indices `i, j : Fin L` are cyclically equal or adjacent on `C_L`. -/
def CyclicClose (L : ℕ) (i j : Fin L) : Prop :=
  i = j ∨ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val

/-- A graph `G` is **chordal** iff every simple cycle of length `≥ 4` possesses a chord. -/
def IsChordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ C : List (Fin n), IsSimpleCycle G C → 4 ≤ C.length →
    ∃ i j : Fin C.length, ¬ CyclicClose C.length i j ∧ G.Adj (C[i.val]'i.isLt) (C[j.val]'j.isLt)

/-- Acyclic graph (forest): no simple cycles. -/
def IsForest {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ C : List (Fin n), ¬ IsSimpleCycle G C

/-- Circumference `c ≥ 3` of a cyclic graph `G`: longest simple cycle has length `c`. -/
def HasCircumference {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  3 ≤ c ∧ (∃ C : List (Fin n), IsSimpleCycle G C ∧ C.length = c) ∧
    (∀ C : List (Fin n), IsSimpleCycle G C → C.length ≤ c)

/-- Helper: splitting a simple cycle `C` along a chord `(C[a], C[b])` with `a + 2 ≤ b` and
    `b - a + 2 ≤ L` produces two strictly shorter simple cycles `C₁, C₂` with
    `C₁.length + C₂.length = C.length + 2` and `cycleSum f C = cycleSum f C₁ + cycleSum f C₂`. -/
theorem split_cycle_along_chord {n : ℕ} {F : Type*} [AddCommGroup F]
    {G : SimpleGraph (Fin n)} {f : Fin n → Fin n → F} (hskew : IsSkew f)
    {C : List (Fin n)} (hC : IsSimpleCycle G C)
    {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < C.length) (hwrap : b - a + 2 ≤ C.length)
    (hchord : G.Adj (C[a]'(by omega)) (C[b]'hb)) :
    ∃ C₁ C₂ : List (Fin n),
      IsSimpleCycle G C₁ ∧ IsSimpleCycle G C₂ ∧
      C₁.length < C.length ∧ C₂.length < C.length ∧
      C₁.length + C₂.length = C.length + 2 ∧
      cycleSum f C = cycleSum f C₁ + cycleSum f C₂ := by
  obtain ⟨hlen, hnd, hadj⟩ := hC
  let C₁ := (C.drop a).take (b - a + 1)
  let C₂ := C.take (a + 1) ++ C.drop b
  have hL1 : C₁.length = b - a + 1 := by simp [C₁]; omega
  have hL2 : C₂.length = C.length - (b - a) + 1 := by simp [C₂]; omega
  have hC1_get : ∀ (k : ℕ) (hk : k < C₁.length), C₁[k]'hk = C[a + k]'(by omega) := by
    intro k hk; simp [C₁]
  have hC2_get : ∀ (k : ℕ) (hk : k < C₂.length),
      C₂[k]'hk = if hk' : k ≤ a then C[k]'(by omega) else C[b + (k - a - 1)]'(by omega) := by
    intro k hk
    have htlen : (C.take (a + 1)).length = a + 1 := by simp; omega
    split_ifs with hk'
    · simp only [C₂, List.getElem_append_left (by omega : k < (C.take (a + 1)).length), List.getElem_take]
    · simp only [C₂, List.getElem_append_right (by omega : (C.take (a + 1)).length ≤ k), List.getElem_drop]
      congr 1; omega
  have hnd1 : C₁.Nodup := (hnd.drop).take
  have hnd2 : C₂.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro x y hxy
    have hx := hC2_get x.val x.isLt
    have hy := hC2_get y.val y.isLt
    have hxL : x.val < C₂.length := x.isLt
    have hyL : y.val < C₂.length := y.isLt
    change C₂[x.val]'x.isLt = C₂[y.val]'y.isLt at hxy
    rw [hx, hy] at hxy
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    split_ifs at hxy with hxa hya hya
    · have hfin : (⟨x.val, by omega⟩ : Fin C.length) = ⟨y.val, by omega⟩ := hinj hxy
      have hv : x.val = y.val := congrArg (Fin.val (n := C.length)) hfin
      exact Fin.ext hv
    · have hfin : (⟨x.val, by omega⟩ : Fin C.length) = ⟨b + (y.val - a - 1), by omega⟩ := hinj hxy
      have hv : x.val = b + (y.val - a - 1) := congrArg Fin.val hfin
      omega
    · have hfin : (⟨b + (x.val - a - 1), by omega⟩ : Fin C.length) = ⟨y.val, by omega⟩ := hinj hxy
      have hv : b + (x.val - a - 1) = y.val := congrArg Fin.val hfin
      omega
    · have hfin : (⟨b + (x.val - a - 1), by omega⟩ : Fin C.length) = ⟨b + (y.val - a - 1), by omega⟩ := hinj hxy
      have hv : b + (x.val - a - 1) = b + (y.val - a - 1) := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hsc1 : IsSimpleCycle G C₁ := by
    refine ⟨by omega, hnd1, fun i hi => ?_⟩
    rw [hC1_get i hi, hC1_get ((i + 1) % C₁.length) (Nat.mod_lt _ (by omega))]
    by_cases hlast : i + 1 = C₁.length
    · have hm : (i + 1) % C₁.length = 0 := by rw [hlast, Nat.mod_self]
      have h1 : C[a + i]'(by omega) = C[b]'hb := by congr 1; omega
      have h2 : C[a + (i + 1) % C₁.length]'(by omega) = C[a]'(by omega) := by congr 1; omega
      rw [h1, h2]; exact (G.adj_comm _ _).mp hchord
    · have hm : (i + 1) % C₁.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have ha := hadj (a + i) (by omega)
      have hm2 : (a + i + 1) % C.length = a + (i + 1) := Nat.mod_eq_of_lt (by omega)
      have h2 : C[a + (i + 1) % C₁.length]'(by omega) = C[(a + i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        congr 1; omega
      rw [h2]; exact ha
  have hsc2 : IsSimpleCycle G C₂ := by
    refine ⟨by omega, hnd2, fun i hi => ?_⟩
    rw [hC2_get i hi, hC2_get ((i + 1) % C₂.length) (Nat.mod_lt _ (by omega))]
    by_cases hlast : i + 1 = C₂.length
    · have hm : (i + 1) % C₂.length = 0 := by rw [hlast, Nat.mod_self]
      have hni : ¬ (i ≤ a) := by omega
      have h0le : (i + 1) % C₂.length ≤ a := by omega
      simp only [hni, h0le, dite_false, dite_true]
      have ha := hadj (C.length - 1) (by omega)
      have hm2 : (C.length - 1 + 1) % C.length = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have h1 : C[b + (i - a - 1)]'(by omega) = C[C.length - 1]'(by omega) := by congr 1; omega
      have h2 : C[(i + 1) % C₂.length]'(by omega) = C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        congr 1; omega
      rw [h1, h2]; exact ha
    · have hm : (i + 1) % C₂.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hi1 : i < a
      · have hA : i ≤ a := by omega
        have hB : (i + 1) % C₂.length ≤ a := by omega
        simp only [hA, hB, dite_true]
        have ha := hadj i (by omega)
        have h2 : C[(i + 1) % C₂.length]'(by omega) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
          congr 1; rw [hm, Nat.mod_eq_of_lt (by omega)]
        rw [h2]; exact ha
      · by_cases hieq : i = a
        · have hA : i ≤ a := by omega
          have hB : ¬ ((i + 1) % C₂.length ≤ a) := by omega
          simp only [hA, hB, dite_true, dite_false]
          have h1 : C[i]'(by omega) = C[a]'(by omega) := by congr 1
          have h2 : C[b + ((i + 1) % C₂.length - a - 1)]'(by omega) = C[b]'hb := by congr 1; omega
          rw [h1, h2]; exact hchord
        · have hA : ¬ (i ≤ a) := by omega
          have hB : ¬ ((i + 1) % C₂.length ≤ a) := by omega
          simp only [hA, hB, dite_false]
          have ha := hadj (b + (i - a - 1)) (by omega)
          have h2 : C[b + ((i + 1) % C₂.length - a - 1)]'(by omega) =
              C[(b + (i - a - 1) + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1; rw [hm, Nat.mod_eq_of_lt (by omega)]; omega
          rw [h2]; exact ha
  have hsum : cycleSum f C = cycleSum f C₁ + cycleSum f C₂ := by
    have hpos : 0 < C.length := by omega
    have hpos1 : 0 < C₁.length := by omega
    have hpos2 : 0 < C₂.length := by omega
    rw [← walkWeight_closed_eq_cycleSum f C hpos,
        ← walkWeight_closed_eq_cycleSum f C₁ hpos1,
        ← walkWeight_closed_eq_cycleSum f C₂ hpos2]
    let P := C.take a
    let M := (C.drop (a + 1)).take (b - a - 1)
    let Q := C.drop (b + 1)
    have haC : a < C.length := by omega
    have hdrop_a : C.drop a = C[a]'haC :: (M ++ C[b]'hb :: Q) := by
      have h2' : C.drop a = C[a]'haC :: C.drop (a + 1) := List.drop_eq_getElem_cons haC
      have h3' : C.drop (a + 1) = M ++ C.drop b := by
        have : (C.drop (a + 1)).drop (b - a - 1) = C.drop b := by
          rw [List.drop_drop]; congr 1; omega
        rw [← this]; exact (List.take_append_drop (b - a - 1) (C.drop (a + 1))).symm
      have h4' : C.drop b = C[b]'hb :: Q := List.drop_eq_getElem_cons hb
      rw [h2', h3', h4']
    have hC_split : C = P ++ C[a]'haC :: (M ++ C[b]'hb :: Q) := by
      calc C = P ++ C.drop a := (List.take_append_drop a C).symm
        _ = P ++ C[a]'haC :: (M ++ C[b]'hb :: Q) := by rw [hdrop_a]
    have hC1_eq : C₁ = (C[a]'haC :: M) ++ [C[b]'hb] := by
      have hMlen : M.length = b - a - 1 := by simp [M]; omega
      simp only [C₁, hdrop_a]
      have hlen1 : ((C[a]'haC :: M) ++ [C[b]'hb]).length = b - a + 1 := by simp [hMlen]; omega
      have hseq : C[a]'haC :: (M ++ C[b]'hb :: Q) = ((C[a]'haC :: M) ++ [C[b]'hb]) ++ Q := by
        simp [List.append_assoc]
      rw [hseq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hC2_eq : C₂ = P ++ C[a]'haC :: C[b]'hb :: Q := by
      have htake : C.take (a + 1) = P ++ [C[a]'haC] := by
        simp [P]
      have hdrop : C.drop b = C[b]'hb :: Q := List.drop_eq_getElem_cons hb
      simp only [C₂, htake, hdrop, List.append_assoc, List.singleton_append]
    have hC1_0 : C₁[0]'hpos1 = C[a]'haC := by rw [hC1_get 0 hpos1]; simp
    have hC2_0 : C₂[0]'hpos2 = C[0]'hpos := by rw [hC2_get 0 hpos2]; simp
    have hwC : walkWeight f (C ++ [C[0]'hpos]) =
        walkWeight f (P ++ [C[a]'haC]) + walkWeight f ((C[a]'haC :: M) ++ [C[b]'hb]) +
        walkWeight f (C[b]'hb :: (Q ++ [C[0]'hpos])) := by
      have hseq : C ++ [C[0]'hpos] = P ++ C[a]'haC :: (M ++ C[b]'hb :: (Q ++ [C[0]'hpos])) := by
        calc C ++ [C[0]'hpos]
            = (P ++ C[a]'haC :: (M ++ C[b]'hb :: Q)) ++ [C[0]'hpos] :=
                congrArg (· ++ [C[0]'hpos]) hC_split
          _ = P ++ C[a]'haC :: (M ++ C[b]'hb :: (Q ++ [C[0]'hpos])) := by simp [List.append_assoc]
      rw [hseq, walkWeight_append_cons]
      have hseq2 : C[a]'haC :: (M ++ C[b]'hb :: (Q ++ [C[0]'hpos])) =
          (C[a]'haC :: M) ++ C[b]'hb :: (Q ++ [C[0]'hpos]) := rfl
      have hw2 := walkWeight_append_cons f (C[a]'haC :: M) (C[b]'hb) (Q ++ [C[0]'hpos])
      rw [hseq2, hw2, ← add_assoc]
    have hwC1 : walkWeight f (C₁ ++ [C₁[0]'hpos1]) =
        walkWeight f ((C[a]'haC :: M) ++ [C[b]'hb]) + f (C[b]'hb) (C[a]'haC) := by
      rw [hC1_0, hC1_eq]
      have hseq : ((C[a]'haC :: M) ++ [C[b]'hb]) ++ [C[a]'haC] =
          (C[a]'haC :: M) ++ [C[b]'hb, C[a]'haC] := by simp [List.append_assoc]
      rw [hseq, walkWeight_concat]
    have hwC2 : walkWeight f (C₂ ++ [C₂[0]'hpos2]) =
        walkWeight f (P ++ [C[a]'haC]) + f (C[a]'haC) (C[b]'hb) +
        walkWeight f (C[b]'hb :: (Q ++ [C[0]'hpos])) := by
      rw [hC2_0, hC2_eq]
      have hseq : (P ++ C[a]'haC :: C[b]'hb :: Q) ++ [C[0]'hpos] =
          P ++ C[a]'haC :: (C[b]'hb :: (Q ++ [C[0]'hpos])) := by simp [List.append_assoc]
      rw [hseq, walkWeight_append_cons]
      simp only [walkWeight, ← add_assoc]
    rw [hwC, hwC1, hwC2, hskew (C[a]'haC) (C[b]'hb)]
    abel
  exact ⟨C₁, C₂, hsc1, hsc2, by omega, by omega, by omega, hsum⟩

/-- **Chordal Cycle Triangulation Bound**: in any chordal graph `G`, every simple cycle `C`
    satisfies `|cycleSum f C| ≤ (C.length - 2) * δ` whenever `HasSincovDefect G f δ`. -/
theorem chordal_cycle_sum_bound {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} (hchord : IsChordal G)
    {f : Fin n → Fin n → F} (hskew : IsSkew f) {δ : F} (hdef : HasSincovDefect G f δ) :
    ∀ (L : ℕ) (C : List (Fin n)), C.length = L → IsSimpleCycle G C →
      |cycleSum f C| ≤ ((L - 2 : ℕ) : F) * δ := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro C hlen hC
    have hge3 : 3 ≤ L := hlen ▸ hC.1
    by_cases h3 : L = 3
    · subst h3
      match C, hlen, hC with
      | [a, b, c], _, ⟨_, _, hadj⟩ =>
        have ha01 : G.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : G.Adj b c := by simpa using hadj 1 (by simp)
        have ha20 : G.Adj c a := by simpa using hadj 2 (by simp)
        have hcs : cycleSum f [a, b, c] = f a b + f b c - f a c := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c] (by simp)]
          simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, walkWeight, add_zero]
          rw [hskew a c]; ring
        rw [hcs]
        simpa using hdef a b c ha01 ha12 ((G.adj_comm _ _).mp ha20)
    · have hge4 : 4 ≤ C.length := by omega
      obtain ⟨i, j, hnotc, hadj⟩ := hchord C hC hge4
      have hne : i ≠ j := fun h => hnotc (Or.inl h)
      have hsplit_aux : ∀ (a b : Fin C.length), a.val < b.val → ¬ CyclicClose C.length a b →
          G.Adj (C[a.val]'a.isLt) (C[b.val]'b.isLt) → |cycleSum f C| ≤ ((L - 2 : ℕ) : F) * δ := by
        intro a b hab hnc hch
        have hab2 : a.val + 2 ≤ b.val := by
          by_contra hlt
          have h1 : a.val + 1 = b.val := by omega
          apply hnc; right; left
          rw [h1, Nat.mod_eq_of_lt b.isLt]
        have hwrap : b.val - a.val + 2 ≤ C.length := by
          by_contra hlt
          have h1 : b.val + 1 = C.length ∧ a.val = 0 := by omega
          apply hnc; right; right
          rw [h1.1, Nat.mod_self, h1.2]
        obtain ⟨C₁, C₂, hsc1, hsc2, hlt1, hlt2, hadd, hsum⟩ :=
          split_cycle_along_chord hskew hC hab2 b.isLt hwrap hch
        have hb1 := ih C₁.length (by omega) C₁ rfl hsc1
        have hb2 := ih C₂.length (by omega) C₂ rfl hsc2
        have h1ge : 3 ≤ C₁.length := hsc1.1
        have h2ge : 3 ≤ C₂.length := hsc2.1
        have hcast : ((C₁.length - 2 : ℕ) : F) + ((C₂.length - 2 : ℕ) : F) = ((L - 2 : ℕ) : F) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [hsum]
        calc |cycleSum f C₁ + cycleSum f C₂|
            ≤ |cycleSum f C₁| + |cycleSum f C₂| := abs_add_le _ _
          _ ≤ ((C₁.length - 2 : ℕ) : F) * δ + ((C₂.length - 2 : ℕ) : F) * δ := add_le_add hb1 hb2
          _ = (((C₁.length - 2 : ℕ) : F) + ((C₂.length - 2 : ℕ) : F)) * δ := by ring
          _ = ((L - 2 : ℕ) : F) * δ := by rw [hcast]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsplit_aux i j hlt hnotc hadj
      · exact hsplit_aux j i hgt (fun h => hnotc (by
          rcases h with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2))) ((G.adj_comm _ _).mp hadj)

/-- **THEOREM 3 (`chordal_cycle_triangulation_and_upper_bound`)**:
    1. In any chordal graph `G`, `|cycleSum f C| ≤ (C.length - 2) * δ` for every simple cycle `C`;
    2. Every forest (`IsForest G`) satisfies `HUUpperBound G 0`;
    3. Every cyclic chordal graph `G` with circumference `c ≥ 3` satisfies
       `HUUpperBound G (1 - 2 / (c : F))`. -/
theorem chordal_cycle_triangulation_and_upper_bound {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} :
    (IsChordal G → ∀ {f : Fin n → Fin n → F} {δ : F}, IsSkew f → HasSincovDefect G f δ →
      ∀ C : List (Fin n), IsSimpleCycle G C → |cycleSum f C| ≤ ((C.length - 2 : ℕ) : F) * δ) ∧
    (IsForest G → HUUpperBound G (0 : F)) ∧
    (∀ c : ℕ, IsChordal G → HasCircumference G c → HUUpperBound G (1 - 2 / (c : F))) := by
  refine ⟨fun hch f δ hskew hdef C hC => chordal_cycle_sum_bound hch hskew hdef C.length C rfl hC,
          fun hfor f hskew _ => (bellman_ford_potential_duality hskew (le_refl 0)).mpr
            (fun C hC => absurd hC (hfor C)),
          fun c hch hcirc f hskew hdef => ?_⟩
  have hc3 : 3 ≤ c := hcirc.1
  have hc_pos : (0 : F) < (c : F) := by exact_mod_cast (show 0 < c by omega)
  have hbound_nn : (0 : F) ≤ 1 - 2 / (c : F) := by
    rw [sub_nonneg, div_le_one hc_pos]
    have : (2 : ℕ) ≤ c := by omega
    exact_mod_cast this
  rw [bellman_ford_potential_duality hskew hbound_nn]
  intro C hC
  have hL3 : 3 ≤ C.length := hC.1
  have hLc : C.length ≤ c := hcirc.2.2 C hC
  have htri := chordal_cycle_sum_bound hch hskew hdef C.length C rfl hC
  rw [mul_one] at htri
  have hle1 : cycleSum f C ≤ ((C.length - 2 : ℕ) : F) := le_trans (le_abs_self _) htri
  have hcast : ((C.length - 2 : ℕ) : F) = (C.length : F) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ C.length)]; simp
  rw [hcast] at hle1
  have hL_le_c : (C.length : F) ≤ (c : F) := by exact_mod_cast hLc
  have hdiv : (2 : F) * (C.length : F) / (c : F) ≤ 2 := by
    rw [div_le_iff₀ hc_pos]; linarith
  have hmul : (C.length : F) * (1 - 2 / (c : F)) = (C.length : F) - (2 : F) * (C.length : F) / (c : F) := by
    ring
  linarith

/-! ============================================================================
    SECTION 4: UNIVERSAL RATIONAL CYCLE WITNESS & EXACT CHORDAL CIRCUMFERENCE FORMULA
    ============================================================================ -/

/-- Position map of a simple cycle `C` (`pos C v = i + 1` if `v = C[i]`, else `0`). -/
noncomputable def cyclePos {n : ℕ} (C : List (Fin n)) (v : Fin n) : ℕ :=
  if h : ∃ i : Fin C.length, C[i.val]'i.isLt = v then (Classical.choose h).val + 1 else 0

theorem cyclePos_getElem {n : ℕ} {C : List (Fin n)} (hnd : C.Nodup) (i : Fin C.length) :
    cyclePos C (C[i.val]'i.isLt) = i.val + 1 := by
  unfold cyclePos
  have hex : ∃ j : Fin C.length, C[j.val]'j.isLt = C[i.val]'i.isLt := ⟨i, rfl⟩
  simp only [hex, dite_true]
  have hspec := Classical.choose_spec hex
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have heq : Classical.choose hex = i := hinj hspec
  rw [heq]

/-- **Universal Rational Cycle Witness `witnessCycle C`**:
    for ANY simple cycle `C` of length `L ≥ 3`, assigns
    `f_C(u, v) = 1 - 2 * (pos v - pos u) / L` whenever `pos u < pos v` (skew-symmetrically).
    Its triad defect is `∈ {0, +1, -1}` on EVERY triple of `K_n`, and `cycleSum f_C C = L - 2`! -/
noncomputable def witnessCycle {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : List (Fin n)) (u v : Fin n) : F :=
  let pu := cyclePos C u
  let pv := cyclePos C v
  let L : F := (C.length : F)
  if pu < pv then 1 - 2 * (((pv : F) - (pu : F)) / L)
  else if pv < pu then -(1 - 2 * (((pu : F) - (pv : F)) / L))
  else 0

theorem witnessCycle_skew {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : List (Fin n)) : IsSkew (witnessCycle (F := F) C) := by
  intro u v
  unfold witnessCycle; dsimp only
  by_cases h1 : cyclePos C u < cyclePos C v
  · have h2 : ¬ (cyclePos C v < cyclePos C u) := by omega
    simp [h1, h2]
  · by_cases h2 : cyclePos C v < cyclePos C u
    · simp [h1, h2]
    · simp [h1, h2]

theorem witnessCycle_defect_le_one {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : SimpleGraph (Fin n)) (C : List (Fin n)) :
    HasSincovDefect G (witnessCycle (F := F) C) 1 := by
  intro u v w _ _ _
  let pu := cyclePos C u
  let pv := cyclePos C v
  let pw := cyclePos C w
  let L : F := (C.length : F)
  have htri : ∀ (a b c : ℕ),
      let g : ℕ → ℕ → F := fun x y =>
        if x < y then 1 - 2 * (((y : F) - (x : F)) / L)
        else if y < x then -(1 - 2 * (((x : F) - (y : F)) / L))
        else 0
      |g a b + g b c - g a c| ≤ 1 := by
    intro a b c g
    have hcase : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
        (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) ∨
        (a = b) ∨ (b = c) ∨ (a = c) := by omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
    · have h3 : a < c := by omega
      have : g a b + g b c - g a c = 1 := by
        simp only [g, h1, h2, h3, ite_true]; ring
      rw [this, abs_one]
    · have h3 : a < b := by omega
      have hnb : ¬ (b < c) := by omega
      have : g a b + g b c - g a c = -1 := by
        simp only [g, h3, hnb, h2, h1, ite_true, ite_false]; ring
      rw [this, abs_neg, abs_one]
    · have h3 : b < c := by omega
      have hna : ¬ (a < b) := by omega
      have : g a b + g b c - g a c = -1 := by
        simp only [g, hna, h1, h3, h2, ite_true, ite_false]; ring
      rw [this, abs_neg, abs_one]
    · have h3 : b < a := by omega
      have hna : ¬ (a < b) := by omega
      have hnac : ¬ (a < c) := by omega
      have : g a b + g b c - g a c = 1 := by
        simp only [g, hna, h3, h1, hnac, h2, ite_true, ite_false]; ring
      rw [this, abs_one]
    · have h3 : c < b := by omega
      have hnb : ¬ (b < c) := by omega
      have hnac : ¬ (a < c) := by omega
      have : g a b + g b c - g a c = 1 := by
        simp only [g, h2, hnb, h3, hnac, h1, ite_true, ite_false]; ring
      rw [this, abs_one]
    · have h3 : c < a := by omega
      have hna : ¬ (a < b) := by omega
      have hnb : ¬ (b < c) := by omega
      have hnac : ¬ (a < c) := by omega
      have : g a b + g b c - g a c = -1 := by
        simp only [g, hna, h2, hnb, h1, hnac, h3, ite_true, ite_false]; ring
      rw [this, abs_neg, abs_one]
    · have h0 : g a a = 0 := by simp [g]
      rw [h0, zero_add, sub_self, abs_zero]; linarith
    · have h0 : g b b = 0 := by simp [g]
      rw [h0, add_zero, sub_self, abs_zero]; linarith
    · have h0 : g a a = 0 := by simp [g]
      have hsk : g b a = - g a b := by
        simp only [g]
        by_cases h1 : a < b
        · have h2 : ¬ (b < a) := by omega
          simp [h1, h2]
        · by_cases h2 : b < a
          · simp [h1, h2]
          · simp [h1, h2]
      rw [h0, hsk, add_neg_cancel, sub_zero, abs_zero]; linarith
  exact htri pu pv pw

theorem witnessCycle_cycleSum {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {C : List (Fin n)} (hnd : C.Nodup) (hge : 3 ≤ C.length) :
    cycleSum (witnessCycle (F := F) C) C = (C.length : F) - 2 := by
  have hpos : 0 < C.length := by omega
  have hLne : (C.length : F) ≠ 0 := by exact_mod_cast (show C.length ≠ 0 by omega)
  unfold cycleSum
  simp only [hpos, dite_true]
  have hterm : ∀ i : Fin C.length,
      witnessCycle (F := F) C (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) =
        1 - 2 / (C.length : F) := by
    intro i
    unfold witnessCycle; dsimp only
    rw [cyclePos_getElem hnd i, cyclePos_getElem hnd ⟨(i.val + 1) % C.length, Nat.mod_lt _ hpos⟩]
    by_cases hlast : i.val + 1 = C.length
    · have hm : (i.val + 1) % C.length = 0 := by rw [hlast, Nat.mod_self]
      have h1 : ¬ (i.val + 1 < 0 + 1) := by omega
      have h2 : 0 + 1 < i.val + 1 := by omega
      simp only [hm, h1, h2, ite_true, ite_false]
      have hiF : ((i.val + 1 : ℕ) : F) = (C.length : F) := by exact_mod_cast hlast
      rw [hiF]; push_cast
      field_simp [hLne]
      ring
    · have hm : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : i.val + 1 < i.val + 1 + 1 := by omega
      simp only [hm, h1, ite_true]
      push_cast
      field_simp [hLne]
      ring
  have hsum : ∑ i : Fin C.length,
      witnessCycle (F := F) C (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) =
      ∑ _i : Fin C.length, (1 - 2 / (C.length : F)) :=
    Finset.sum_congr rfl (fun i _ => hterm i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLne]

/-- **THEOREM 4 (`universal_cycle_witness_and_chordal_exact_circumference`)**:
    1. Universal witness lower bound: any graph `G` with a simple cycle of length `L ≥ 3`
       satisfies `HUAttainedLowerBound G (1 - 2 / (L : F))`;
    2. **Exact Chordal Circumference Formula**: any cyclic chordal graph `G` with circumference `c ≥ 3`
       satisfies `IsExactHUConst G (1 - 2 / (c : F))`;
    3. **Complete Graph Corollary**: for every `n ≥ 3`, `⊤ : SimpleGraph (Fin n)` satisfies
       `IsExactHUConst (⊤ : SimpleGraph (Fin n)) (((n : F) - 2) / (n : F))`;
    4. **Zero-Stability Forest Equivalence**: `IsForest G ↔ HUUpperBound G (0 : F)`. -/
theorem universal_cycle_witness_and_chordal_exact_circumference {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ (G : SimpleGraph (Fin n)) (C : List (Fin n)), IsSimpleCycle G C →
      HUAttainedLowerBound G (1 - 2 / (C.length : F))) ∧
    (∀ (G : SimpleGraph (Fin n)) (c : ℕ), IsChordal G → HasCircumference G c →
      IsExactHUConst G (1 - 2 / (c : F))) ∧
    (3 ≤ n → IsExactHUConst (⊤ : SimpleGraph (Fin n)) (((n : F) - 2) / (n : F))) ∧
    (∀ G : SimpleGraph (Fin n), IsForest G ↔ HUUpperBound G (0 : F)) := by
  have hlow : ∀ (G : SimpleGraph (Fin n)) (C : List (Fin n)), IsSimpleCycle G C →
      HUAttainedLowerBound G (1 - 2 / (C.length : F)) := by
    intro G C hC
    refine ⟨witnessCycle C, witnessCycle_skew C, witnessCycle_defect_le_one G C, ?_⟩
    intro c hc hpot
    have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot C hC
    rw [witnessCycle_cycleSum hC.2.1 hC.1] at hbd
    have hLpos : (0 : F) < (C.length : F) := by exact_mod_cast (show 0 < C.length by have := hC.1; omega)
    have hLne : (C.length : F) ≠ 0 := ne_of_gt hLpos
    have h1 : (C.length : F) * c < (C.length : F) * (1 - 2 / (C.length : F)) :=
      mul_lt_mul_of_pos_left hc hLpos
    have h2 : (C.length : F) * (1 - 2 / (C.length : F)) = (C.length : F) - 2 := by
      field_simp [hLne]
    have h3 : (C.length : F) - 2 ≤ |(C.length : F) - 2| := le_abs_self _
    linarith
  have hchord_exact : ∀ (G : SimpleGraph (Fin n)) (c : ℕ), IsChordal G → HasCircumference G c →
      IsExactHUConst G (1 - 2 / (c : F)) := by
    intro G c hch hcirc
    refine ⟨chordal_cycle_triangulation_and_upper_bound.2.2 c hch hcirc, ?_⟩
    obtain ⟨C, hC, hlen⟩ := hcirc.2.1
    rw [← hlen]; exact hlow G C hC
  refine ⟨hlow, hchord_exact, ?_, ?_⟩
  · intro hn
    have hch : IsChordal (⊤ : SimpleGraph (Fin n)) := by
      intro C hC h4
      refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_⟩
      · rintro (heq | h1 | h2)
        · have hv : (0 : ℕ) = 2 := congrArg Fin.val heq
          omega
        · have h1' : (0 + 1) % C.length = 2 := h1
          rw [Nat.mod_eq_of_lt (by omega)] at h1'; omega
        · have h2' : (2 + 1) % C.length = 0 := h2
          rw [Nat.mod_eq_of_lt (by omega)] at h2'; omega
      · show C[0]'(by omega) ≠ C[2]'(by omega)
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hC.2.1
        have hfin : (⟨0, by omega⟩ : Fin C.length) = ⟨2, by omega⟩ := hinj heq
        have hv : (0 : ℕ) = 2 := congrArg Fin.val hfin
        omega
    have hcirc : HasCircumference (⊤ : SimpleGraph (Fin n)) n := by
      refine ⟨hn, ⟨List.finRange n, ?_, List.length_finRange⟩, fun C hC => ?_⟩
      · refine ⟨by simpa using hn, List.nodup_finRange n, fun i hi => ?_⟩
        show (List.finRange n)[i]'hi ≠
          (List.finRange n)[(i + 1) % (List.finRange n).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
        have hi_n : i < n := by simpa using hi
        simp only [List.getElem_finRange]
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_cast, List.length_finRange] at hval
        by_cases hlast : i + 1 = n
        · rw [hlast, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · simpa using List.Nodup.length_le_card hC.2.1
    have hex := hchord_exact ⊤ n hch hcirc
    have hnne : (n : F) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have heq : (1 : F) - 2 / (n : F) = ((n : F) - 2) / (n : F) := by field_simp [hnne]
    rwa [heq] at hex
  · intro G
    constructor
    · exact chordal_cycle_triangulation_and_upper_bound.2.1
    · intro h0 C hC
      obtain ⟨f, hskew, hdef, hno⟩ := hlow G C hC
      have hpos : (0 : F) < 1 - 2 / (C.length : F) := by
        have hL3 : 3 ≤ C.length := hC.1
        have hLp : (0 : F) < (C.length : F) := by exact_mod_cast (show 0 < C.length by omega)
        rw [sub_pos, div_lt_one hLp]
        exact_mod_cast (show 2 < C.length by omega)
      exact hno 0 hpos (h0 f hskew hdef)

/-! ============================================================================
    SECTION 5: NON-CHORDAL UNIT LOWER BOUND & CHORDALITY–SUB-UNITY DICHOTOMY
    ============================================================================ -/

/-- Oriented cycle indicator skew flow `cycleIndicator C`: `+1` on forward edges of `C`,
    `-1` on backward edges of `C`, `0` elsewhere. -/
noncomputable def cycleIndicator {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (C : List (Fin n)) (u v : Fin n) : F :=
  if ∃ i : Fin C.length, C[i.val]'i.isLt = u ∧
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v then 1
  else if ∃ i : Fin C.length, C[i.val]'i.isLt = v ∧
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = u then -1
  else 0

theorem cycleIndicator_skew {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {C : List (Fin n)} (hge : 3 ≤ C.length) (hnd : C.Nodup) :
    IsSkew (cycleIndicator (F := F) C) := by
  intro u v
  have hdisj : ¬ ((∃ i : Fin C.length, C[i.val]'i.isLt = u ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = v) ∧
      (∃ j : Fin C.length, C[j.val]'j.isLt = v ∧
        C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = u)) := by
    rintro ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have h1 : (⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = j :=
      hinj (hi2.trans hj1.symm)
    have h2 : (⟨(j.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = i :=
      hinj (hj2.trans hi1.symm)
    have hv1 : (i.val + 1) % C.length = j.val := congrArg Fin.val h1
    have hv2 : (j.val + 1) % C.length = i.val := congrArg Fin.val h2
    have hiL := i.isLt; have hjL := j.isLt
    by_cases ha : i.val + 1 = C.length
    · rw [ha, Nat.mod_self] at hv1
      rw [← hv1, Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1
      by_cases hb : j.val + 1 = C.length
      · rw [hb, Nat.mod_self] at hv2; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
  unfold cycleIndicator
  by_cases h1 : ∃ i : Fin C.length, C[i.val]'i.isLt = u ∧
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v
  · have h2 : ¬ ∃ i : Fin C.length, C[i.val]'i.isLt = v ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = u :=
      fun h => hdisj ⟨h1, h⟩
    simp [h1, h2]
  · by_cases h2 : ∃ i : Fin C.length, C[i.val]'i.isLt = v ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = u
    · simp [h1, h2]
    · simp [h1, h2]

theorem cycleIndicator_defect_le_one {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} {C : List (Fin n)} (hC : IsSimpleCycle G C) (h4 : 4 ≤ C.length)
    (hchordless : ∀ i j : Fin C.length, ¬ CyclicClose C.length i j → ¬ G.Adj (C[i.val]'i.isLt) (C[j.val]'j.isLt)) :
    HasSincovDefect G (cycleIndicator (F := F) C) 1 := by
  intro u v w huv hvw huw
  have hnd := hC.2.1
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  let onC : Fin n → Fin n → Prop := fun x y =>
    (∃ i : Fin C.length, C[i.val]'i.isLt = x ∧
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y) ∨
    (∃ i : Fin C.length, C[i.val]'i.isLt = y ∧
      C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = x)
  have hval_zero : ∀ x y, ¬ onC x y → cycleIndicator (F := F) C x y = 0 := by
    intro x y hno; unfold cycleIndicator
    have h1 : ¬ ∃ i : Fin C.length, C[i.val]'i.isLt = x ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y := fun h => hno (Or.inl h)
    have h2 : ¬ ∃ i : Fin C.length, C[i.val]'i.isLt = y ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = x := fun h => hno (Or.inr h)
    simp only [h1, h2, ite_false]
  have hval_le1 : ∀ x y, |cycleIndicator (F := F) C x y| ≤ 1 := by
    intro x y; unfold cycleIndicator; split_ifs <;> simp
  -- Arithmetic helper: three cyclic `+1` steps on `Fin L` (`L ≥ 4`) can never return to start!
  have hno_3cycle : ∀ (x y z : ℕ), x < C.length → y < C.length → z < C.length →
      (x + 1) % C.length = y → (y + 1) % C.length = z → (z + 1) % C.length = x → False := by
    intro x y z hx hy hz hxy hyz hzx
    have hstep : ∀ a b : ℕ, a < C.length → (a + 1) % C.length = b →
        (a + 1 < C.length ∧ b = a + 1) ∨ (a + 1 = C.length ∧ b = 0) := by
      intro a b ha hab
      by_cases hlt : a + 1 < C.length
      · left; exact ⟨hlt, by rw [← hab, Nat.mod_eq_of_lt hlt]⟩
      · right; have heq : a + 1 = C.length := by omega
        exact ⟨heq, by rw [← hab, heq, Nat.mod_self]⟩
    rcases hstep x y hx hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hstep _ z hy hyz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hstep _ x hz hzx with ⟨_, h0⟩ | ⟨_, h0⟩ <;> omega
  have hno_two : ∀ a b c : Fin n, G.Adj a c → onC a b → onC b c → False := by
    intro a b c hac hab hbc
    have hstep : ∀ x y, onC x y → ∃ ix iy : Fin C.length,
        C[ix.val]'ix.isLt = x ∧ C[iy.val]'iy.isLt = y ∧
        ((ix.val + 1) % C.length = iy.val ∨ (iy.val + 1) % C.length = ix.val) := by
      rintro x y (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
      · exact ⟨i, ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩, h1, h2, Or.inl rfl⟩
      · exact ⟨⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩, i, h2, h1, Or.inr rfl⟩
    obtain ⟨ia, ib, ha, hb, hab_idx⟩ := hstep a b hab
    obtain ⟨ib', ic, hb', hc, hbc_idx⟩ := hstep b c hbc
    have hib : ib = ib' := hinj (hb.trans hb'.symm)
    subst hib
    have hne_ac : ia ≠ ic := fun heq => by
      subst heq; rw [← ha, ← hc] at hac; exact G.ne_of_adj hac rfl
    have hnot_close : ¬ CyclicClose C.length ia ic := by
      rintro (heq | h1 | h2)
      · exact hne_ac heq
      · rcases hab_idx with hA | hA <;> rcases hbc_idx with hB | hB
        · have : ib = ic := Fin.ext (hA.symm.trans h1)
          subst this
          have hlt := ib.isLt
          by_cases hlast : ib.val + 1 = C.length
          · rw [hlast, Nat.mod_self] at hB; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hB; omega
        · have : nextIdx (by omega) ia = nextIdx (by omega) ic := Fin.ext (hA.trans hB.symm)
          exact hne_ac ((nextIdx_bijective (by omega)).1 this)
        · exact hne_ac (Fin.ext (hA.symm.trans hB))
        · exact hno_3cycle ic.val ib.val ia.val ic.isLt ib.isLt ia.isLt hB hA h1
      · rcases hab_idx with hA | hA <;> rcases hbc_idx with hB | hB
        · exact hno_3cycle ia.val ib.val ic.val ia.isLt ib.isLt ic.isLt hA hB h2
        · have : nextIdx (by omega) ia = nextIdx (by omega) ic := Fin.ext (hA.trans hB.symm)
          exact hne_ac ((nextIdx_bijective (by omega)).1 this)
        · exact hne_ac (Fin.ext (hA.symm.trans hB))
        · have : ib = ia := Fin.ext (hB.symm.trans h2)
          subst this
          have hlt := ib.isLt
          by_cases hlast : ib.val + 1 = C.length
          · rw [hlast, Nat.mod_self] at hA; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hA; omega
    exact hchordless ia ic hnot_close (by rwa [ha, hc])
  by_cases h1 : onC u v
  · have h2 : ¬ onC v w := fun h => hno_two u v w huw h1 h
    have h3 : ¬ onC u w := fun h => hno_two v u w hvw (Or.elim h1 Or.inr Or.inl) h
    rw [hval_zero v w h2, hval_zero u w h3]; simpa using hval_le1 u v
  · by_cases h2 : onC v w
    · have h3 : ¬ onC u w := fun h => hno_two u w v huv h (Or.elim h2 Or.inr Or.inl)
      rw [hval_zero u v h1, hval_zero u w h3]; simpa using hval_le1 v w
    · rw [hval_zero u v h1, hval_zero v w h2]; simpa using hval_le1 u w

theorem cycleIndicator_cycleSum {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {C : List (Fin n)} (hge : 3 ≤ C.length) :
    cycleSum (cycleIndicator (F := F) C) C = (C.length : F) := by
  have hpos : 0 < C.length := by omega
  unfold cycleSum
  simp only [hpos, dite_true]
  have hterm : ∀ i : Fin C.length,
      cycleIndicator (F := F) C (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) = 1 := by
    intro i; unfold cycleIndicator
    have hex : ∃ j : Fin C.length, C[j.val]'j.isLt = C[i.val]'i.isLt ∧
        C[(j.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos) := ⟨i, rfl, rfl⟩
    simp only [hex, ite_true]
  have hsum : ∑ i : Fin C.length,
      cycleIndicator (F := F) C (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) =
      ∑ _i : Fin C.length, (1 : F) :=
    Finset.sum_congr rfl (fun i _ => hterm i)
  rw [hsum]; simp

/-- Every non-chordal graph has a chordless simple cycle (`L ≥ 4`). -/
theorem exists_chordless_cycle_of_not_chordal {n : ℕ} {G : SimpleGraph (Fin n)}
    (hnc : ¬ IsChordal G) :
    ∃ C : List (Fin n), IsSimpleCycle G C ∧ 4 ≤ C.length ∧
      ∀ i j : Fin C.length, ¬ CyclicClose C.length i j → ¬ G.Adj (C[i.val]'i.isLt) (C[j.val]'j.isLt) := by
  unfold IsChordal at hnc
  push Not at hnc
  obtain ⟨C, hC, h4, hcl⟩ := hnc
  exact ⟨C, hC, h4, hcl⟩

/-- **THEOREM 5 (`nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy`)**:
    1. Every non-chordal graph `G` satisfies `HUAttainedLowerBound G 1` (hence `¬ HUUpperBound G c` for all `c < 1`);
    2. **Exact Chordality–Sub-Unity Dichotomy**: over ANY linearly ordered field `F` and ANY finite simple graph `G`,
       `IsChordal G ↔ ∃ C : F, C < 1 ∧ HUUpperBound G C`! -/
theorem nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] (G : SimpleGraph (Fin n)) :
    (¬ IsChordal G → HUAttainedLowerBound G (1 : F)) ∧
    (IsChordal G ↔ ∃ C : F, C < 1 ∧ HUUpperBound G C) := by
  have hnonchord : ¬ IsChordal G → HUAttainedLowerBound G (1 : F) := by
    intro hnc
    obtain ⟨C, hC, h4, hcl⟩ := exists_chordless_cycle_of_not_chordal hnc
    refine ⟨cycleIndicator C, cycleIndicator_skew hC.1 hC.2.1,
      cycleIndicator_defect_le_one hC h4 hcl, ?_⟩
    intro c hc hpot
    have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot C hC
    rw [cycleIndicator_cycleSum hC.1] at hbd
    have hLpos : (0 : F) < (C.length : F) := by exact_mod_cast (show 0 < C.length by omega)
    have h1 : (C.length : F) * c < (C.length : F) * 1 := mul_lt_mul_of_pos_left hc hLpos
    have h2 : (C.length : F) ≤ |(C.length : F)| := le_abs_self _
    linarith
  refine ⟨hnonchord, ?_⟩
  constructor
  · intro hch
    by_cases hfor : IsForest G
    · exact ⟨0, by norm_num, chordal_cycle_triangulation_and_upper_bound.2.1 hfor⟩
    · have hex : ∃ C : List (Fin n), IsSimpleCycle G C := by
        unfold IsForest at hfor; push Not at hfor; exact hfor
      have hmax : ∃ c : ℕ, (∃ C : List (Fin n), IsSimpleCycle G C ∧ C.length = c) ∧
          ∀ C : List (Fin n), IsSimpleCycle G C → C.length ≤ c := by
        have haux : ∀ m : ℕ, (∀ C : List (Fin n), IsSimpleCycle G C → C.length ≤ m) →
            (∃ C : List (Fin n), IsSimpleCycle G C) →
            ∃ c : ℕ, (∃ C : List (Fin n), IsSimpleCycle G C ∧ C.length = c) ∧
              ∀ C : List (Fin n), IsSimpleCycle G C → C.length ≤ c := by
          intro m; induction m with
          | zero =>
            rintro hle ⟨C, hC⟩; have := hle C hC; have := hC.1; omega
          | succ m ih =>
            intro hle hexC
            by_cases hm : ∃ C : List (Fin n), IsSimpleCycle G C ∧ C.length = m + 1
            · exact ⟨m + 1, hm, hle⟩
            · refine ih (fun C hC => ?_) hexC
              have := hle C hC
              by_contra hgt
              exact hm ⟨C, hC, by omega⟩
        exact haux n (fun C' hC' => by simpa using List.Nodup.length_le_card hC'.2.1) hex
      obtain ⟨c, ⟨C0, hC0, hlen0⟩, hle_c⟩ := hmax
      have hcirc : HasCircumference G c := ⟨by have := hC0.1; omega, ⟨C0, hC0, hlen0⟩, hle_c⟩
      have hc_pos : (0 : F) < (c : F) := by exact_mod_cast (show 0 < c by have := hC0.1; omega)
      have hlt1 : (1 : F) - 2 / (c : F) < 1 := by
        have : (0 : F) < 2 / (c : F) := div_pos (by norm_num) hc_pos
        linarith
      exact ⟨1 - 2 / (c : F), hlt1, chordal_cycle_triangulation_and_upper_bound.2.2 c hch hcirc⟩
  · rintro ⟨C, hC1, hup⟩
    by_contra hnc
    obtain ⟨f, hskew, hdef, hno⟩ := hnonchord hnc
    exact hno C hC1 (hup f hskew hdef)

/-! ============================================================================
    SECTION 6: COHOMOLOGICAL FINITENESS CRITERION `C_HU(G) < ∞ ↔ H¹(Cl(G); F) = 0`
    ============================================================================ -/

/-- The `F`-vector space of skew-symmetric 1-cochains supported on the edges of `G`. -/
def SkewSpace {n : ℕ} {F : Type*} [Field F] (G : SimpleGraph (Fin n)) :
    Submodule F (Fin n → Fin n → F) where
  carrier := { f | IsSkew f ∧ ∀ u v, ¬ G.Adj u v → f u v = 0 }
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun u v => ?_, fun u v hna => ?_⟩
    · simp [hf1 u v, hg1 u v]; ring
    · simp [hf2 u v hna, hg2 u v hna]
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun u v => ?_, fun u v hna => ?_⟩
    · simp [hf1 u v]
    · simp [hf2 u v hna]

/-- The graph 0-to-1 coboundary operator `d⁰ : C⁰(G; F) →ₗ[F] C¹(G; F)`. -/
noncomputable def cobdryMap {n : ℕ} {F : Type*} [Field F] (G : SimpleGraph (Fin n)) :
    (Fin n → F) →ₗ[F] SkewSpace (F := F) G where
  toFun φ := ⟨fun u v => if G.Adj u v then φ v - φ u else 0, by
    refine ⟨fun u v => ?_, fun u v hna => by simp [hna]⟩
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := (G.adj_comm _ _).mp h
      simp [h, h']
    · have h' : ¬ G.Adj v u := fun hba => h ((G.adj_comm _ _).mp hba)
      simp [h, h']⟩
  map_add' φ ψ := by
    ext u v; dsimp only [Submodule.coe_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c φ := by
    ext u v; dsimp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The graph 1-to-2 triad coboundary operator `d¹ : C¹(G; F) →ₗ[F] C²(Cl(G); F)`. -/
noncomputable def triadMap {n : ℕ} {F : Type*} [Field F] (G : SimpleGraph (Fin n)) :
    SkewSpace (F := F) G →ₗ[F] (Fin n × Fin n × Fin n → F) where
  toFun f := fun t =>
    if G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2 then
      f.1 t.1 t.2.1 + f.1 t.2.1 t.2.2 - f.1 t.1 t.2.2
    else 0
  map_add' f g := by
    ext ⟨u, v, w⟩; dsimp only [Submodule.coe_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c f := by
    ext ⟨u, v, w⟩; dsimp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Cochain complex identity `d¹ ∘ d⁰ = 0` (`range d⁰ ≤ ker d¹`). -/
theorem range_cobdry_le_ker_triad {n : ℕ} {F : Type*} [Field F] (G : SimpleGraph (Fin n)) :
    LinearMap.range (cobdryMap (F := F) G) ≤ LinearMap.ker (triadMap (F := F) G) := by
  rintro _ ⟨φ, rfl⟩
  rw [LinearMap.mem_ker]
  ext ⟨u, v, w⟩
  change (if G.Adj u v ∧ G.Adj v w ∧ G.Adj u w then
      (if G.Adj u v then φ v - φ u else 0) + (if G.Adj v w then φ w - φ v else 0) -
      (if G.Adj u w then φ w - φ u else 0)
    else 0) = 0
  by_cases h : G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
  · rcases h with ⟨h1, h2, h3⟩
    simp only [h1, h2, h3, and_self, ite_true]; ring
  · simp only [h, ite_false]

/-- Helper: restrict any skew function `f` to the edges of `G` as an element of `SkewSpace G`. -/
noncomputable def restrictSkew {n : ℕ} {F : Type*} [Field F] (G : SimpleGraph (Fin n))
    (f : Fin n → Fin n → F) (hskew : IsSkew f) : SkewSpace (F := F) G :=
  ⟨fun u v => if G.Adj u v then f u v else 0, by
    refine ⟨fun u v => ?_, fun u v hna => by simp [hna]⟩
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := (G.adj_comm _ _).mp h
      simp [h, h', hskew u v]
    · have h' : ¬ G.Adj v u := fun hba => h ((G.adj_comm _ _).mp hba)
      simp [h, h']⟩

/-- **THEOREM 6 (`h1_clique_complex_finiteness_iff`)**:
    Over ANY linearly ordered field `F` and ANY finite simple graph `G`:
    1. `range (cobdryMap G) ≤ ker (triadMap G)` (cochain complex property `d¹ ∘ d⁰ = 0`);
    2. **Exact Cohomological Finiteness Criterion**:
       `(∃ C : F, HUUpperBound G C) ↔ LinearMap.ker (triadMap G) = LinearMap.range (cobdryMap G)`
       (i.e. `C_HU(G) < ∞ ↔ H¹(Cl(G); F) = 0`)! -/
theorem h1_clique_complex_finiteness_iff {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] (G : SimpleGraph (Fin n)) :
    (LinearMap.range (cobdryMap (F := F) G) ≤ LinearMap.ker (triadMap (F := F) G)) ∧
    ((∃ C : F, HUUpperBound G C) ↔
      LinearMap.ker (triadMap (F := F) G) = LinearMap.range (cobdryMap (F := F) G)) := by
  refine ⟨range_cobdry_le_ker_triad G, ?_⟩
  constructor
  · rintro ⟨C, hC⟩
    apply le_antisymm _ (range_cobdry_le_ker_triad G)
    intro g hg_ker
    by_contra hg_not_range
    have hskew : IsSkew g.1 := g.2.1
    have hdef0 : HasSincovDefect G g.1 0 := by
      intro u v w huv hvw huw
      have h0 := congrFun (LinearMap.mem_ker.mp hg_ker) (u, v, w)
      simp only [triadMap, LinearMap.coe_mk, AddHom.coe_mk, huv, hvw, huw, and_self, ite_true,
        Pi.zero_apply] at h0
      rw [h0, abs_zero]
    have hnot0 : ¬ HasPotentialApprox G g.1 0 := by
      rintro ⟨φ, hφ⟩
      apply hg_not_range
      refine ⟨φ, ?_⟩
      ext u v
      change (if G.Adj u v then φ v - φ u else 0) = g.1 u v
      by_cases hadj : G.Adj u v
      · simp only [hadj, ite_true]
        have habs := hφ u v hadj
        have hzero : g.1 u v - (φ v - φ u) = 0 := abs_nonpos_iff.mp habs
        linarith
      · simp only [hadj, ite_false]
        exact (g.2.2 u v hadj).symm
    have hnot_all : ¬ ∀ cyc : List (Fin n), IsSimpleCycle G cyc → cycleSum g.1 cyc ≤ (cyc.length : F) * 0 :=
      fun hall => hnot0 ((bellman_ford_potential_duality hskew (le_refl 0)).mpr hall)
    push Not at hnot_all
    obtain ⟨cyc, hcyc, hpos_sum⟩ := hnot_all
    rw [mul_zero] at hpos_sum
    -- Scale `g` by `t := (|C| + 1) * cyc.length / cycleSum g.1 cyc > 0`
    let t : F := ((|C| + 1) * (cyc.length : F)) / cycleSum g.1 cyc
    have hLpos : (0 : F) < (cyc.length : F) := by
      have := hcyc.1; exact_mod_cast (show 0 < cyc.length by omega)
    have htf_skew : IsSkew (fun u v => t * g.1 u v) := fun u v => by dsimp only; rw [hskew u v]; ring
    have htf_def : HasSincovDefect G (fun u v => t * g.1 u v) 1 := by
      intro u v w huv hvw huw
      have h0 : g.1 u v + g.1 v w - g.1 u w = 0 := abs_nonpos_iff.mp (hdef0 u v w huv hvw huw)
      have hmul0 : t * g.1 u v + t * g.1 v w - t * g.1 u w = 0 := by
        calc t * g.1 u v + t * g.1 v w - t * g.1 u w = t * (g.1 u v + g.1 v w - g.1 u w) := by ring
          _ = t * 0 := by rw [h0]
          _ = 0 := mul_zero t
      rw [hmul0, abs_zero]; norm_num
    have hpot := hC (fun u v => t * g.1 u v) htf_skew htf_def
    have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot cyc hcyc
    have hcs_scale : cycleSum (fun u v => t * g.1 u v) cyc = t * cycleSum g.1 cyc := by
      unfold cycleSum
      have hcp : 0 < cyc.length := by have := hcyc.1; omega
      simp only [hcp, dite_true, Finset.mul_sum]
    rw [hcs_scale] at hbd
    have hcs_ne : cycleSum g.1 cyc ≠ 0 := ne_of_gt hpos_sum
    have hsimp : t * cycleSum g.1 cyc = (|C| + 1) * (cyc.length : F) := by
      dsimp only [t]; field_simp [hcs_ne]
    rw [hsimp] at hbd
    have hnonneg : (0 : F) ≤ (|C| + 1) * (cyc.length : F) :=
      mul_nonneg (by linarith [abs_nonneg C]) (le_of_lt hLpos)
    rw [abs_of_nonneg hnonneg] at hbd
    have hC_le : C ≤ |C| := le_abs_self C
    have hlt : (cyc.length : F) * C < (|C| + 1) * (cyc.length : F) := by
      have : C < |C| + 1 := by linarith
      nlinarith
    linarith
  · intro hH1
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker (triadMap (F := F) G))
    let TK : K →ₗ[F] (Fin n × Fin n × Fin n → F) := (triadMap (F := F) G).comp K.subtype
    have hTK_ker : LinearMap.ker TK = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have hsub : x - y ∈ LinearMap.ker TK := by
        rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
      have h1 : (x - y : K).1 ∈ LinearMap.ker (triadMap (F := F) G) := hsub
      have h2 : (x - y : K).1 ∈ K := (x - y).2
      have hinf : (x - y : K).1 ∈ LinearMap.ker (triadMap (F := F) G) ⊓ K := ⟨h1, h2⟩
      rw [hK.inf_eq_bot, Submodule.mem_bot] at hinf
      exact sub_eq_zero.mp (Subtype.ext hinf)
    obtain ⟨L', hL'⟩ := LinearMap.exists_leftInverse_of_injective TK hTK_ker
    let L : (Fin n × Fin n × Fin n → F) →ₗ[F] SkewSpace (F := F) G := K.subtype.comp L'
    let M : F := ∑ t : Fin n × Fin n × Fin n, ∑ e : Fin n × Fin n,
      |(L (Pi.single t 1)).1 e.1 e.2|
    refine ⟨M, fun f hskew hdef => ?_⟩
    let g : SkewSpace (F := F) G := restrictSkew G f hskew
    have hmem : g ∈ LinearMap.ker (triadMap (F := F) G) ⊔ K := by
      rw [hK.sup_eq_top]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    obtain ⟨a, ha_ker, b, hb_K, hab⟩ := hmem
    have htri_eq : triadMap (F := F) G g = TK ⟨b, hb_K⟩ := by
      rw [← hab, map_add, LinearMap.mem_ker.mp ha_ker, zero_add]; rfl
    have hLg : L (triadMap (F := F) G g) = b := by
      change K.subtype (L' (triadMap (F := F) G g)) = b
      rw [htri_eq]
      have hinv := LinearMap.congr_fun hL' ⟨b, hb_K⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinv
      rw [hinv]; rfl
    have ha_range : a ∈ LinearMap.range (cobdryMap (F := F) G) := hH1 ▸ ha_ker
    obtain ⟨φ, hφ_eq⟩ := ha_range
    refine ⟨φ, fun u v hadj => ?_⟩
    have hdiff : f u v - (φ v - φ u) = (L (triadMap (F := F) G g)).1 u v := by
      have hg_uv : g.1 u v = f u v := by simp [g, restrictSkew, hadj]
      have ha_uv : a.1 u v = φ v - φ u := by
        have := congrFun (congrFun (congrArg Subtype.val hφ_eq) u) v
        simpa [cobdryMap, hadj] using this.symm
      have hab_uv : a.1 u v + b.1 u v = g.1 u v :=
        congrFun (congrFun (congrArg Subtype.val hab) u) v
      rw [hLg, ← hg_uv, ← ha_uv, ← hab_uv]; ring
    rw [hdiff]
    have hdecomp : triadMap (F := F) G g =
        ∑ t : Fin n × Fin n × Fin n, (triadMap (F := F) G g t) • Pi.single t (1 : F) := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts.symm]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hL_eval : (L (triadMap (F := F) G g)).1 u v =
        ∑ t : Fin n × Fin n × Fin n, (triadMap (F := F) G g t) * (L (Pi.single t 1)).1 u v := by
      conv_lhs => rw [hdecomp, map_sum]
      have hsum_val : ∀ (S : Finset (Fin n × Fin n × Fin n))
          (F_ : Fin n × Fin n × Fin n → SkewSpace (F := F) G),
          (∑ t ∈ S, F_ t).1 u v = ∑ t ∈ S, (F_ t).1 u v := by
        intro S F_
        induction S using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact congrArg ((F_ x).1 u v + ·) ih
      rw [hsum_val]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [map_smul]; rfl
    rw [hL_eval]
    calc |∑ t : Fin n × Fin n × Fin n, (triadMap (F := F) G g t) * (L (Pi.single t 1)).1 u v|
        ≤ ∑ t : Fin n × Fin n × Fin n, |(triadMap (F := F) G g t) * (L (Pi.single t 1)).1 u v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin n × Fin n × Fin n, ∑ e : Fin n × Fin n, |(L (Pi.single t 1)).1 e.1 e.2| := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          rw [abs_mul]
          have ht_le1 : |triadMap (F := F) G g t| ≤ 1 := by
            simp only [triadMap, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with h
            · rcases h with ⟨h1, h2, h3⟩
              simp only [g, restrictSkew, h1, h2, h3, ite_true]
              exact hdef t.1 t.2.1 t.2.2 h1 h2 h3
            · rw [abs_zero]; norm_num
          have hmul_le : |triadMap (F := F) G g t| * |(L (Pi.single t 1)).1 u v| ≤
              |(L (Pi.single t 1)).1 u v| := by
            calc |triadMap (F := F) G g t| * |(L (Pi.single t 1)).1 u v|
                ≤ 1 * |(L (Pi.single t 1)).1 u v| :=
                  mul_le_mul_of_nonneg_right ht_le1 (abs_nonneg _)
              _ = |(L (Pi.single t 1)).1 u v| := one_mul _
          have hsingle : |(L (Pi.single t 1)).1 u v| ≤
              ∑ e : Fin n × Fin n, |(L (Pi.single t 1)).1 e.1 e.2| :=
            Finset.single_le_sum (f := fun e : Fin n × Fin n => |(L (Pi.single t 1)).1 e.1 e.2|)
              (fun e _ => abs_nonneg _) (Finset.mem_univ (u, v))
          exact le_trans hmul_le hsingle

/-! ============================================================================
    SECTION 7: UNIVERSAL-VERTEX CONE BOUND & WHEEL FAMILY THRESHOLD JUMP
    ============================================================================ -/

/-- **Universal-Vertex Cone Bound**: any graph `G` possessing a universal vertex `h`
    satisfies `HUUpperBound G 1` directly via the star potential `φ(v) = f(h, v)`. -/
theorem universal_vertex_hu_le_one {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {G : SimpleGraph (Fin n)} (huniv : ∃ h : Fin n, ∀ v : Fin n, v ≠ h → G.Adj h v) :
    HUUpperBound G (1 : F) := by
  obtain ⟨h, hh⟩ := huniv
  intro f hskew hdef
  refine ⟨fun v => f h v, fun u v huv => ?_⟩
  by_cases huh : u = h
  · subst huh
    have h0 : f u u = 0 := by have := hskew u u; linarith
    have : f u v - (f u v - f u u) = 0 := by rw [h0]; ring
    rw [this, abs_zero]; norm_num
  · by_cases hvh : v = h
    · subst hvh
      have h0 : f v v = 0 := by have := hskew v v; linarith
      have : f u v - (f v v - f v u) = 0 := by rw [h0, hskew v u]; ring
      rw [this, abs_zero]; norm_num
    · have hhu : G.Adj h u := hh u huh
      have hhv : G.Adj h v := hh v hvh
      have heq : f u v - (f h v - f h u) = f h u + f u v - f h v := by ring
      rw [heq]
      exact hdef h u v hhu huv hhv

/-- The wheel graph `W_k` on `k + 1` vertices (`Fin (k + 1)`):
    hub vertex `Fin.last k` (`val = k`) adjacent to all rim vertices `0, ..., k - 1`,
    and cyclic rim edges `(i, (i + 1) % k)` for `i < k`. -/
def wheelGraph (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v := u ≠ v ∧
    (u.val = k ∨ v.val = k ∨ (u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **THEOREM 7 (`wheel_exact_threshold_jump`)**:
    1. Universal-vertex cone bound: any graph with a universal vertex has `HUUpperBound G 1`;
    2. For `k = 3`, `wheelGraph 3 = ⊤` (`K_4`) has exact stability constant `1 / 2`;
    3. For every `k ≥ 4`, `wheelGraph k` has exact stability constant `1`
       (`IsExactHUConst (wheelGraph k) 1`), proving the sharp phase-transition jump `1/2 → 1`! -/
theorem wheel_exact_threshold_jump {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)), (∃ h : Fin n, ∀ v : Fin n, v ≠ h → G.Adj h v) →
      HUUpperBound G (1 : F)) ∧
    IsExactHUConst (wheelGraph 3) ((1 : F) / 2) ∧
    (∀ k : ℕ, 4 ≤ k → IsExactHUConst (wheelGraph k) (1 : F)) := by
  refine ⟨fun G hu => universal_vertex_hu_le_one hu, ?_, ?_⟩
  · have htop : wheelGraph 3 = (⊤ : SimpleGraph (Fin 4)) := by
      ext u v
      simp only [wheelGraph, SimpleGraph.top_adj]
      constructor
      · intro h; exact h.1
      · intro hne
        refine ⟨hne, ?_⟩
        have hu := u.isLt; have hv := v.isLt
        have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
        omega
    rw [htop]
    have hex := (universal_cycle_witness_and_chordal_exact_circumference (n := 4) (F := F)).2.2.1 (by omega)
    have heq : (((4 : ℕ) : F) - 2) / ((4 : ℕ) : F) = (1 : F) / 2 := by norm_num
    rwa [heq] at hex
  · intro k hk
    have hup : HUUpperBound (wheelGraph k) (1 : F) := by
      apply universal_vertex_hu_le_one
      refine ⟨⟨k, by omega⟩, fun v hv => ?_⟩
      exact ⟨hv.symm, Or.inl rfl⟩
    have hnot_chord : ¬ IsChordal (wheelGraph k) := by
      intro hch
      let rim : List (Fin (k + 1)) := (List.finRange k).map Fin.castSucc
      have hrim_len : rim.length = k := by simp [rim]
      have hrim_get : ∀ (i : ℕ) (hi : i < rim.length), rim[i]'hi = ⟨i, by omega⟩ := by
        intro i hi
        apply Fin.ext
        simp [rim]
      have hrim_sc : IsSimpleCycle (wheelGraph k) rim := by
        refine ⟨by omega, ?_, fun i hi => ?_⟩
        · exact (List.nodup_finRange k).map (Fin.castSucc_injective k)
        · rw [hrim_get i hi, hrim_get ((i + 1) % rim.length) (Nat.mod_lt _ (by omega))]
          have hi_k : i < k := by omega
          have hmod_eq : (i + 1) % rim.length = (i + 1) % k := by rw [hrim_len]
          refine ⟨?_, Or.inr (Or.inr (Or.inl (by simp [hmod_eq])))⟩
          intro heq
          have hv : i = (i + 1) % rim.length := congrArg Fin.val heq
          rw [hmod_eq] at hv
          by_cases hlast : i + 1 = k
          · rw [hlast, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      obtain ⟨i, j, hnotc, hadj⟩ := hch rim hrim_sc (by omega)
      have hiL := i.isLt; have hjL := j.isLt
      rw [hrim_get i.val i.isLt, hrim_get j.val j.isLt] at hadj
      dsimp only [wheelGraph] at hadj
      rcases hadj with ⟨_, h1 | h2 | h3 | h4⟩
      · omega
      · omega
      · apply hnotc; right; left
        exact (congrArg ((i.val + 1) % ·) hrim_len).trans h3
      · apply hnotc; right; right
        exact (congrArg ((j.val + 1) % ·) hrim_len).trans h4
    exact ⟨hup, (nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy (wheelGraph k)).1 hnot_chord⟩

/-! ============================================================================
    SECTION 8: EXACT OCTAHEDRON `K_{2,2,2}` BOUNDARY WITHOUT UNIVERSAL VERTEX
    ============================================================================ -/

/-- The octahedron graph `K_{2,2,2}` on `Fin 6` (three missing antipodal edges `{0,3}, {1,4}, {2,5}`). -/
def octaGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.val + 3) % 6 ≠ v.val
  symm := ⟨by
    rintro u v ⟨hne, hanti⟩
    refine ⟨hne.symm, ?_⟩
    have hu := u.isLt; have hv := v.isLt
    omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **THEOREM 8 (`octahedron_exact_one_without_universal_vertex`)**:
    1. `octaGraph` has NO universal vertex (`∀ h, ∃ v ≠ h, ¬ octaGraph.Adj h v`);
    2. `octaGraph` is non-chordal (`¬ IsChordal octaGraph`);
    3. `octaGraph` has exact Hyers–Ulam stability constant `1` (`IsExactHUConst octaGraph 1`). -/
theorem octahedron_exact_one_without_universal_vertex {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ h : Fin 6, ∃ v : Fin 6, v ≠ h ∧ ¬ octaGraph.Adj h v) ∧
    (¬ IsChordal octaGraph) ∧
    IsExactHUConst octaGraph (1 : F) := by
  have hno_univ : ∀ h : Fin 6, ∃ v : Fin 6, v ≠ h ∧ ¬ octaGraph.Adj h v := by
    intro h
    refine ⟨⟨(h.val + 3) % 6, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · intro heq
      have hv : (h.val + 3) % 6 = h.val := congrArg Fin.val heq
      have := h.isLt; omega
    · intro hadj; exact hadj.2 rfl
  have hnot_chord : ¬ IsChordal octaGraph := by
    intro hch
    let C4 : List (Fin 6) := [0, 1, 3, 4]
    have hsc : IsSimpleCycle octaGraph C4 := by
      refine ⟨by decide, by decide, fun i hi => ?_⟩
      have hi4 : i < 4 := hi
      interval_cases i <;> simp [C4, octaGraph]
    obtain ⟨i, j, hnc, hadj⟩ := hch C4 hsc (by decide)
    fin_cases i <;> fin_cases j <;> simp [C4, CyclicClose, octaGraph] at hnc hadj
  have hup : HUUpperBound octaGraph (1 : F) := by
    intro f hskew hdef
    rw [bellman_ford_potential_duality hskew (by norm_num : (0 : F) ≤ 1)]
    have htri : ∀ a b c : Fin 6, octaGraph.Adj a b → octaGraph.Adj b c → octaGraph.Adj c a →
        f a b + f b c + f c a ≤ 1 := by
      intro a b c hab hbc hca
      have h1 := le_trans (le_abs_self _) (hdef a b c hab hbc ((octaGraph.adj_comm _ _).mp hca))
      have hsk := hskew a c
      linarith
    have hquad : ∀ a b c d : Fin 6,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        octaGraph.Adj a b → octaGraph.Adj b c → octaGraph.Adj c d → octaGraph.Adj d a →
        f a b + f b c + f c d + f d a ≤ 4 := by
      intro a b c d hab' hac' had' hbc' hbd' hcd' hab hbc hcd hda
      by_cases hac : octaGraph.Adj a c
      · have h1 := htri a b c hab hbc ((octaGraph.adj_comm _ _).mp hac)
        have h2 := htri a c d hac hcd hda
        have hsk : f c a + f a c = 0 := by rw [hskew a c]; ring
        linarith
      · by_cases hbd : octaGraph.Adj b d
        · have h1 := htri b c d hbc hcd ((octaGraph.adj_comm _ _).mp hbd)
          have h2 := htri b d a hbd hda hab
          have hsk : f d b + f b d = 0 := by rw [hskew b d]; ring
          linarith
        · -- Both `(a,c)` and `(b,d)` are antipodal pairs; pick `x ∉ {a,b,c,d}` adjacent to all 4!
          have hex_x : ∃ x : Fin 6, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
            by_contra hnone
            push Not at hnone
            have hsub : (Finset.univ : Finset (Fin 6)) ⊆ {a, b, c, d} := by
              intro x _
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h1 : x = a
              · exact Or.inl h1
              · by_cases h2 : x = b
                · exact Or.inr (Or.inl h2)
                · by_cases h3 : x = c
                  · exact Or.inr (Or.inr (Or.inl h3))
                  · exact Or.inr (Or.inr (Or.inr (hnone x h1 h2 h3)))
            have hcard := Finset.card_le_card hsub
            have hcard4 : ({a, b, c, d} : Finset (Fin 6)).card ≤ 4 := by
              calc ({a, b, c, d} : Finset (Fin 6)).card
                  ≤ ({b, c, d} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({c, d} : Finset (Fin 6)).card + 1 + 1 := by linarith [Finset.card_insert_le b {c, d}]
                _ ≤ ({d} : Finset (Fin 6)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le c {d}]
                _ = 4 := by simp
            have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
            omega
          obtain ⟨x, hxa, hxb, hxc, hxd⟩ := hex_x
          have hc_anti : (a.val + 3) % 6 = c.val := by
            by_contra hne; exact hac ⟨hac', hne⟩
          have hd_anti : (b.val + 3) % 6 = d.val := by
            by_contra hne; exact hbd ⟨hbd', hne⟩
          have hax : octaGraph.Adj x a := ⟨hxa, by
            have := x.isLt; have := a.isLt; have := c.isLt
            have hxcv : x.val ≠ c.val := fun h => hxc (Fin.ext h)
            omega⟩
          have hbx : octaGraph.Adj x b := ⟨hxb, by
            have := x.isLt; have := b.isLt; have := d.isLt
            have hxdv : x.val ≠ d.val := fun h => hxd (Fin.ext h)
            omega⟩
          have hcx : octaGraph.Adj x c := ⟨hxc, by
            have := x.isLt; have := a.isLt; have := c.isLt
            have hxav : x.val ≠ a.val := fun h => hxa (Fin.ext h)
            omega⟩
          have hdx : octaGraph.Adj x d := ⟨hxd, by
            have := x.isLt; have := b.isLt; have := d.isLt
            have hxbv : x.val ≠ b.val := fun h => hxb (Fin.ext h)
            omega⟩
          have t1 := le_trans (le_abs_self _) (hdef x a b hax hab hbx)
          have t2 := le_trans (le_abs_self _) (hdef x b c hbx hbc hcx)
          have t3 := le_trans (le_abs_self _) (hdef x c d hcx hcd hdx)
          have t4 := le_trans (le_abs_self _) (hdef x d a hdx hda hax)
          linarith
    intro C hC
    have hL3 : 3 ≤ C.length := hC.1
    have hL6 : C.length ≤ 6 := by simpa using List.Nodup.length_le_card hC.2.1
    have hlen_cases : C.length = 3 ∨ C.length = 4 ∨ C.length = 5 ∨ C.length = 6 := by omega
    rcases hlen_cases with h3 | h4 | h5 | h6
    · match C, h3, hC with
      | [a, b, c], _, ⟨_, _, hadj⟩ =>
        have ha01 : octaGraph.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : octaGraph.Adj b c := by simpa using hadj 1 (by simp)
        have ha20 : octaGraph.Adj c a := by simpa using hadj 2 (by simp)
        have hcs : cycleSum f [a, b, c] = f a b + f b c + f c a := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c] (by simp)]
          simp [walkWeight, add_assoc]
        rw [hcs]; simp only [List.length_cons, List.length_nil]; norm_num
        linarith [htri a b c ha01 ha12 ha20]
    · match C, h4, hC with
      | [a, b, c, d], _, ⟨_, hnd, hadj⟩ =>
        have ha01 : octaGraph.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : octaGraph.Adj b c := by simpa using hadj 1 (by simp)
        have ha23 : octaGraph.Adj c d := by simpa using hadj 2 (by simp)
        have ha30 : octaGraph.Adj d a := by simpa using hadj 3 (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rcases hnd with ⟨⟨hab', hac', had'⟩, ⟨hbc', hbd'⟩, hcd', _⟩
        have hcs : cycleSum f [a, b, c, d] = f a b + f b c + f c d + f d a := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c, d] (by simp)]
          simp [walkWeight, add_assoc]
        rw [hcs]; simp only [List.length_cons, List.length_nil]; norm_num
        linarith [hquad a b c d hab' hac' had' hbc' hbd' hcd' ha01 ha12 ha23 ha30]
    · match C, h5, hC with
      | [a, b, c, d, e], _, ⟨_, hnd, hadj⟩ =>
        have ha01 : octaGraph.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : octaGraph.Adj b c := by simpa using hadj 1 (by simp)
        have ha23 : octaGraph.Adj c d := by simpa using hadj 2 (by simp)
        have ha34 : octaGraph.Adj d e := by simpa using hadj 3 (by simp)
        have ha40 : octaGraph.Adj e a := by simpa using hadj 4 (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rcases hnd with ⟨⟨hab', hac', had', hae'⟩, ⟨hbc', hbd', hbe'⟩, ⟨hcd', hce'⟩, hde', _⟩
        have hcs : cycleSum f [a, b, c, d, e] = f a b + f b c + f c d + f d e + f e a := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c, d, e] (by simp)]
          simp [walkWeight, add_assoc]
        rw [hcs]; simp only [List.length_cons, List.length_nil]; norm_num
        -- Either `a` has a chord to `c` or `d`, or `a` misses BOTH? Impossible: `a` has only 1 antipode!
        by_cases hac : octaGraph.Adj a c
        · have t1 := htri a b c ha01 ha12 ((octaGraph.adj_comm _ _).mp hac)
          have q1 := hquad a c d e hac' had' hae' hcd' hce' hde' hac ha23 ha34 ha40
          have hsk : f c a + f a c = 0 := by rw [hskew a c]; ring
          linarith
        · have had : octaGraph.Adj a d := by
            have hc_anti : (a.val + 3) % 6 = c.val := by by_contra hne; exact hac ⟨hac', hne⟩
            refine ⟨had', ?_⟩
            intro hd_anti
            exact hcd' (Fin.ext (hc_anti.symm.trans hd_anti))
          have q1 := hquad a b c d hab' hac' had' hbc' hbd' hcd' ha01 ha12 ha23 ((octaGraph.adj_comm _ _).mp had)
          have t1 := htri a d e had ha34 ha40
          have hsk : f d a + f a d = 0 := by rw [hskew a d]; ring
          linarith
    · match C, h6, hC with
      | [a, b, c, d, e, g], _, ⟨_, hnd, hadj⟩ =>
        have ha01 : octaGraph.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : octaGraph.Adj b c := by simpa using hadj 1 (by simp)
        have ha23 : octaGraph.Adj c d := by simpa using hadj 2 (by simp)
        have ha34 : octaGraph.Adj d e := by simpa using hadj 3 (by simp)
        have ha45 : octaGraph.Adj e g := by simpa using hadj 4 (by simp)
        have ha50 : octaGraph.Adj g a := by simpa using hadj 5 (by simp)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        rcases hnd with ⟨⟨hab', hac', had', hae', hag'⟩, ⟨hbc', hbd', hbe', hbg'⟩,
          ⟨hcd', hce', hcg'⟩, ⟨hde', hdg'⟩, heg', _⟩
        have hcs : cycleSum f [a, b, c, d, e, g] = f a b + f b c + f c d + f d e + f e g + f g a := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c, d, e, g] (by simp)]
          simp [walkWeight, add_assoc]
        rw [hcs]; simp only [List.length_cons, List.length_nil]; norm_num
        -- `a` has ONLY ONE antipode among `{c, d, e}`, so at least two of `{c, d, e}` are adjacent to `a`!
        by_cases hac : octaGraph.Adj a c
        · by_cases hae : octaGraph.Adj a e
          · have t1 := htri a b c ha01 ha12 ((octaGraph.adj_comm _ _).mp hac)
            have q1 := hquad a c d e hac' had' hae' hcd' hce' hde' hac ha23 ha34 ((octaGraph.adj_comm _ _).mp hae)
            have t2 := htri a e g hae ha45 ha50
            have hsk1 : f c a + f a c = 0 := by rw [hskew a c]; ring
            have hsk2 : f e a + f a e = 0 := by rw [hskew a e]; ring
            linarith
          · have had : octaGraph.Adj a d := by
              have he_anti : (a.val + 3) % 6 = e.val := by by_contra hne; exact hae ⟨hae', hne⟩
              exact ⟨had', fun hd_anti => hde' (Fin.ext (hd_anti.symm.trans he_anti))⟩
            have t1 := htri a b c ha01 ha12 ((octaGraph.adj_comm _ _).mp hac)
            have t2 := htri a c d hac ha23 ((octaGraph.adj_comm _ _).mp had)
            have q1 := hquad a d e g had' hae' hag' hde' hdg' heg' had ha34 ha45 ha50
            have hsk1 : f c a + f a c = 0 := by rw [hskew a c]; ring
            have hsk2 : f d a + f a d = 0 := by rw [hskew a d]; ring
            linarith
        · have hc_anti : (a.val + 3) % 6 = c.val := by by_contra hne; exact hac ⟨hac', hne⟩
          have had : octaGraph.Adj a d := ⟨had', fun hd_anti => hcd' (Fin.ext (hc_anti.symm.trans hd_anti))⟩
          have hae : octaGraph.Adj a e := ⟨hae', fun he_anti => hce' (Fin.ext (hc_anti.symm.trans he_anti))⟩
          have q1 := hquad a b c d hab' hac' had' hbc' hbd' hcd' ha01 ha12 ha23 ((octaGraph.adj_comm _ _).mp had)
          have t1 := htri a d e had ha34 ((octaGraph.adj_comm _ _).mp hae)
          have t2 := htri a e g hae ha45 ha50
          have hsk1 : f d a + f a d = 0 := by rw [hskew a d]; ring
          have hsk2 : f e a + f a e = 0 := by rw [hskew a e]; ring
          linarith
  exact ⟨hno_univ, hnot_chord, hup,
    (nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy octaGraph).1 hnot_chord⟩

/-! ============================================================================
    SECTION 9: 6-VERTEX SUPER-UNITY TRIANGULATED DISK (`C_HU = 3/2`)
    ============================================================================ -/

/-- Decidable adjacency helper for the 6-vertex triangulated disk `Disk6`:
    outer 4-cycle `0-1-2-3-0`, inner edge `4-5`, `4` adjacent to `{0,1,2}`, `5` adjacent to `{2,3,0}`. -/
def disk6Adj (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 0 && b == 3) ||
  (a == 4 && b == 5) ||
  (a == 0 && b == 4) || (a == 1 && b == 4) || (a == 2 && b == 4) ||
  (a == 0 && b == 5) || (a == 2 && b == 5) || (a == 3 && b == 5)

/-- The 6-vertex triangulated disk graph `Disk6 : SimpleGraph (Fin 6)`. -/
def disk6Graph : SimpleGraph (Fin 6) where
  Adj u v := disk6Adj u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [disk6Adj]⟩
  loopless := ⟨by intro u; fin_cases u <;> simp [disk6Adj]⟩

/-- Scaled integer table `2 * disk6Witness` for fast kernel-decidable verification on `Fin 6`. -/
def disk6Witness2 (u v : Fin 6) : ℤ :=
  match u.val, v.val with
  | 0, 1 => 3
  | 1, 0 => -3
  | 1, 2 => 3
  | 2, 1 => -3
  | 2, 3 => 3
  | 3, 2 => -3
  | 3, 0 => 3
  | 0, 3 => -3
  | 0, 4 => 1
  | 4, 0 => -1
  | 2, 4 => -1
  | 4, 2 => 1
  | 2, 5 => 1
  | 5, 2 => -1
  | 0, 5 => -1
  | 5, 0 => 1
  | _, _ => 0

/-- Explicit half-integer skew witness achieving `cycleSum = 6 = (3/2) * 4` on `Disk6`
    while saturating all 6 triangles at `|df| = 1`. -/
def disk6Witness {F : Type*} [Field F] (u v : Fin 6) : F :=
  (disk6Witness2 u v : F) / 2

/-- **THEOREM 9 (`disk6_exact_three_halves_superunity_boundary`)**:
    The 6-vertex triangulated disk `disk6Graph` has exact super-unity Hyers–Ulam stability constant
    `3 / 2` (`IsExactHUConst disk6Graph (3 / 2)`), proving that `C_HU(G)` strictly exceeds `1`. -/
theorem disk6_exact_three_halves_superunity_boundary {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsExactHUConst disk6Graph ((3 : F) / 2) := by
  have hup : HUUpperBound disk6Graph ((3 : F) / 2) := by
    intro f hskew hdef
    rw [bellman_ford_potential_duality hskew (by norm_num : (0 : F) ≤ (3 : F) / 2)]
    -- Spanning-tree potential rooted at vertex `4` (`4-0, 4-1, 4-2, 4-5, 5-3`)
    let φ₀ : Fin 6 → F := fun v =>
      match v.val with
      | 0 => f 4 0
      | 1 => f 4 1
      | 2 => f 4 2
      | 3 => f 4 5 + f 5 3
      | 4 => 0
      | _ => f 4 5
    let f₀ : Fin 6 → Fin 6 → F := fun u v => f u v - (φ₀ v - φ₀ u)
    have hf₀_skew : IsSkew f₀ := fun u v => by dsimp only [f₀]; rw [hskew u v]; ring
    -- Key edge bound: on EVERY edge of `disk6Graph`, `f₀ u v ≤ 1 + (if u = 3 ∨ v = 3 then 1 else 0)`!
    have hedge_bd : ∀ u v : Fin 6, disk6Graph.Adj u v →
        f₀ u v ≤ (1 : F) + (if u = 3 then 1 else 0) + (if v = 3 then 1 else 0) := by
      -- Triangle defects (6 triangles of `disk6Graph`)
      have d401 := hdef 4 0 1 rfl rfl rfl
      have d412 := hdef 4 1 2 rfl rfl rfl
      have d450 := hdef 4 5 0 rfl rfl rfl
      have d452 := hdef 4 5 2 rfl rfl rfl
      have d523 := hdef 5 2 3 rfl rfl rfl
      have d530 := hdef 5 3 0 rfl rfl rfl
      rw [abs_le] at d401 d412 d450 d452 d523 d530
      have s01 := hskew 0 1; have s12 := hskew 1 2; have s23 := hskew 2 3; have s30 := hskew 3 0
      have s40 := hskew 4 0; have s41 := hskew 4 1; have s42 := hskew 4 2; have s45 := hskew 4 5
      have s50 := hskew 5 0; have s52 := hskew 5 2; have s53 := hskew 5 3
      intro u v huv
      fin_cases u <;> fin_cases v <;>
        simp [disk6Graph, disk6Adj] at huv <;>
        (dsimp only [f₀, φ₀]; simp) <;>
        linarith
    intro C hC
    have hL3 : 3 ≤ C.length := hC.1
    have hpos : 0 < C.length := by omega
    by_cases h3 : C.length = 3
    · match C, h3, hC with
      | [a, b, c], _, ⟨_, _, hadj⟩ =>
        have ha01 : disk6Graph.Adj a b := by simpa using hadj 0 (by simp)
        have ha12 : disk6Graph.Adj b c := by simpa using hadj 1 (by simp)
        have ha20 : disk6Graph.Adj c a := by simpa using hadj 2 (by simp)
        have hcs : cycleSum f [a, b, c] = f a b + f b c - f a c := by
          rw [← walkWeight_closed_eq_cycleSum f [a, b, c] (by simp)]
          simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, walkWeight, add_zero]
          rw [hskew a c]; ring
        have htri := le_trans (le_abs_self _) (hdef a b c ha01 ha12 ((disk6Graph.adj_comm _ _).mp ha20))
        rw [hcs]; simp only [List.length_cons, List.length_nil]; norm_num; linarith
    · have h4 : 4 ≤ C.length := by omega
      have hshift : cycleSum f C = cycleSum f₀ C := by
        dsimp only [f₀]
        rw [cycleSum_sub, cycleSum_coboundary, sub_zero]
      rw [hshift]
      unfold cycleSum
      simp only [hpos, dite_true]
      -- Each indicator sum over a `Nodup` list is `≤ 1`!
      have hind1 : (∑ i : Fin C.length, (if C[i.val]'i.isLt = (3 : Fin 6) then (1 : F) else 0)) ≤ 1 := by
        by_cases hex : ∃ i₀ : Fin C.length, C[i₀.val]'i₀.isLt = 3
        · obtain ⟨i₀, hi₀⟩ := hex
          have hsum_eq : ∑ i : Fin C.length, (if C[i.val]'i.isLt = (3 : Fin 6) then (1 : F) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne
              have hne3 : C[i.val]'i.isLt ≠ 3 := by
                intro heq
                exact hne ((List.nodup_iff_injective_getElem.mp hC.2.1) (heq.trans hi₀.symm))
              simp [hne3]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          linarith
        · push Not at hex
          have hsum0 : ∑ i : Fin C.length, (if C[i.val]'i.isLt = (3 : Fin 6) then (1 : F) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            simp [hex i]
          linarith
      have hind2 : (∑ i : Fin C.length,
          (if C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos) = (3 : Fin 6) then (1 : F) else 0)) ≤ 1 := by
        have hbij := Fintype.sum_bijective (nextIdx hpos) (nextIdx_bijective hpos)
          (fun i => if C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos) = (3 : Fin 6) then (1 : F) else 0)
          (fun i => if C[i.val]'i.isLt = (3 : Fin 6) then (1 : F) else 0) (fun _ => rfl)
        rw [hbij]; exact hind1
      have hsum_bd : ∑ i : Fin C.length,
            f₀ (C[i.val]'i.isLt) (C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos)) ≤
          ∑ i : Fin C.length,
            ((1 : F) + (if C[i.val]'i.isLt = 3 then 1 else 0) +
              (if C[(i.val + 1) % C.length]'(Nat.mod_lt _ hpos) = 3 then 1 else 0)) :=
        Finset.sum_le_sum (fun i _ => hedge_bd _ _ (hC.2.2 i.val i.isLt))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_bd
      have h4F : (4 : F) ≤ (C.length : F) := by exact_mod_cast h4
      linarith
  have hlow : HUAttainedLowerBound disk6Graph ((3 : F) / 2) := by
    have hsk2 : ∀ u v : Fin 6, disk6Witness2 v u = - disk6Witness2 u v := by decide
    have hsk : IsSkew (disk6Witness (F := F)) := by
      intro u v
      unfold disk6Witness
      rw [hsk2 u v, Int.cast_neg, neg_div]
    have hdef2 : ∀ u v w : Fin 6, disk6Adj u v = true → disk6Adj v w = true → disk6Adj u w = true →
        -2 ≤ disk6Witness2 u v + disk6Witness2 v w - disk6Witness2 u w ∧
        disk6Witness2 u v + disk6Witness2 v w - disk6Witness2 u w ≤ 2 := by decide
    have hdef : HasSincovDefect disk6Graph (disk6Witness (F := F)) 1 := by
      intro u v w huv hvw huw
      obtain ⟨hlo, hhi⟩ := hdef2 u v w huv hvw huw
      have hloF : (-2 : F) ≤ ((disk6Witness2 u v + disk6Witness2 v w - disk6Witness2 u w : ℤ) : F) := by
        exact_mod_cast hlo
      have hhiF : ((disk6Witness2 u v + disk6Witness2 v w - disk6Witness2 u w : ℤ) : F) ≤ (2 : F) := by
        exact_mod_cast hhi
      push_cast at hloF hhiF
      rw [abs_le]
      unfold disk6Witness
      constructor <;> linarith
    refine ⟨disk6Witness, hsk, hdef, fun c hc hpot => ?_⟩
    let outer : List (Fin 6) := [0, 1, 2, 3]
    have hsc : IsSimpleCycle disk6Graph outer := by
      refine ⟨by decide, by decide, fun i hi => ?_⟩
      have hi4 : i < 4 := hi
      interval_cases i <;> simp [outer, disk6Graph, disk6Adj]
    have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot outer hsc
    have hcs : cycleSum (disk6Witness (F := F)) outer = 6 := by
      rw [← walkWeight_closed_eq_cycleSum (disk6Witness (F := F)) outer (by simp [outer])]
      simp only [outer, List.cons_append, List.nil_append, List.getElem_cons_zero, walkWeight,
        disk6Witness, disk6Witness2]
      norm_num
    rw [hcs] at hbd
    simp only [outer, List.length_cons, List.length_nil] at hbd
    norm_num at hbd
    linarith
  exact ⟨hup, hlow⟩

/-! ============================================================================
    SECTION 10: UNBOUNDED `C_4` INSTABILITY & GENUINE MATHLIB `ℝ` INSTANTIATION
    ============================================================================ -/

/-- The 4-cycle graph `C_4` on `Fin 4` (`0-1-2-3-0`, triangle-free, `H¹(Cl(C_4); F) ≠ 0`). -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by have := u.isLt; rcases h with h | h <;> omega⟩

/-- The real-valued exact Hyers–Ulam stability constant `C_HU(G) ∈ ℝ` defined via Mathlib `sInf`.
Note: when `¬ ∃ C, HUUpperBound G C`, Mathlib's `Real.sInf ∅` evaluates to `0`; `huConstReal G`
is therefore intended for graphs admitting a finite stability upper bound. -/
noncomputable def huConstReal {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧ HUUpperBound G C }

/-- If `C ≥ 0` satisfies `IsExactHUConst G C` over `ℝ`, then `huConstReal G = C`. -/
theorem huConstReal_eq_of_exact {n : ℕ} {G : SimpleGraph (Fin n)} {C : ℝ}
    (hC0 : 0 ≤ C) (hex : IsExactHUConst G C) : huConstReal G = C := by
  unfold huConstReal
  apply le_antisymm
  · exact csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hC0, hex.1⟩
  · have hne : { C : ℝ | 0 ≤ C ∧ HUUpperBound G C }.Nonempty := ⟨C, hC0, hex.1⟩
    apply le_csInf hne
    intro x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨f, hskew, hdef, hno⟩ := hex.2
    exact hno x hlt (hx.2 f hskew hdef)

/-- **THEOREM 10 (`unbounded_c4_and_real_instantiation`)**:
    1. **Unbounded `C_4` Instability**: `c4Graph` has `H¹(Cl(C_4); F) ≠ 0`
       (`ker (triadMap c4Graph) ≠ range (cobdryMap c4Graph)`) and NO finite Hyers–Ulam stability
       constant (`∀ M : F, ¬ HUUpperBound c4Graph M`);
    2. **Genuine Mathlib `ℝ` `sInf` Exact Real Constants**:
       - `∀ n ≥ 3, huConstReal (⊤ : SimpleGraph (Fin n)) = ((n : ℝ) - 2) / (n : ℝ)`
       - `huConstReal (wheelGraph 3) = 1 / 2`
       - `∀ k ≥ 4, huConstReal (wheelGraph k) = 1`
       - `huConstReal octaGraph = 1`
       - `huConstReal disk6Graph = 3 / 2`
    3. **Real Chordality–Sub-Unity Dichotomy**:
       `∀ {n} (G : SimpleGraph (Fin n)), IsChordal G ↔ (∃ C : ℝ, HUUpperBound G C) ∧ huConstReal G < 1`! -/
theorem unbounded_c4_and_real_instantiation {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (LinearMap.ker (triadMap (F := F) c4Graph) ≠ LinearMap.range (cobdryMap (F := F) c4Graph) ∧
      ∀ M : F, ¬ HUUpperBound c4Graph M) ∧
    (∀ n : ℕ, 3 ≤ n → huConstReal (⊤ : SimpleGraph (Fin n)) = ((n : ℝ) - 2) / (n : ℝ)) ∧
    huConstReal (wheelGraph 3) = 1 / 2 ∧
    (∀ k : ℕ, 4 ≤ k → huConstReal (wheelGraph k) = 1) ∧
    huConstReal octaGraph = 1 ∧
    huConstReal disk6Graph = 3 / 2 ∧
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      IsChordal G ↔ (∃ C : ℝ, HUUpperBound G C) ∧ huConstReal G < 1) := by
  have hc4 : LinearMap.ker (triadMap (F := F) c4Graph) ≠ LinearMap.range (cobdryMap (F := F) c4Graph) ∧
      ∀ M : F, ¬ HUUpperBound c4Graph M := by
    have hnot_fin : ¬ ∃ M : F, HUUpperBound c4Graph M := by
      rintro ⟨M, hM⟩
      let C : List (Fin 4) := [0, 1, 2, 3]
      have hsc : IsSimpleCycle c4Graph C := by
        refine ⟨by decide, by decide, fun i hi => ?_⟩
        have hi4 : i < 4 := hi
        interval_cases i <;> simp [C, c4Graph]
      let g : Fin 4 → Fin 4 → F := fun u v => (|M| + 1) * cycleIndicator C u v
      have hg_skew : IsSkew g := fun u v => by
        dsimp only [g]; rw [cycleIndicator_skew hsc.1 hsc.2.1]; ring
      have hg_def : HasSincovDefect c4Graph g 1 := by
        intro u v w huv hvw huw
        exfalso
        fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [c4Graph] at huv hvw huw
      have hpot := hM g hg_skew hg_def
      have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot C hsc
      have hcs : cycleSum g C = (|M| + 1) * 4 := by
        have hscale : cycleSum g C = (|M| + 1) * cycleSum (cycleIndicator (F := F) C) C := by
          unfold cycleSum; simp only [show 0 < C.length by decide, dite_true, Finset.mul_sum]; rfl
        rw [hscale, cycleIndicator_cycleSum hsc.1]
        norm_num [C]
      rw [hcs] at hbd
      have hnn : (0 : F) ≤ (|M| + 1) * 4 := by linarith [abs_nonneg M]
      rw [abs_of_nonneg hnn] at hbd
      simp only [C, List.length_cons, List.length_nil] at hbd
      norm_num at hbd
      linarith [le_abs_self M]
    refine ⟨fun hEq => hnot_fin ((h1_clique_complex_finiteness_iff c4Graph).2.mpr hEq),
      fun M hM => hnot_fin ⟨M, hM⟩⟩
  refine ⟨hc4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    apply huConstReal_eq_of_exact
    · have hnF : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (by linarith) (by linarith)
    · exact universal_cycle_witness_and_chordal_exact_circumference.2.2.1 hn
  · exact huConstReal_eq_of_exact (by norm_num) wheel_exact_threshold_jump.2.1
  · intro k hk
    exact huConstReal_eq_of_exact (by norm_num) (wheel_exact_threshold_jump.2.2 k hk)
  · exact huConstReal_eq_of_exact (by norm_num) octahedron_exact_one_without_universal_vertex.2.2
  · exact huConstReal_eq_of_exact (by norm_num) disk6_exact_three_halves_superunity_boundary
  · intro n G
    constructor
    · intro hch
      obtain ⟨C, hC1, hup⟩ :=
        (nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy (F := ℝ) G).2.mp hch
      refine ⟨⟨C, hup⟩, ?_⟩
      by_cases hC0 : 0 ≤ C
      · have hle : huConstReal G ≤ C := csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hC0, hup⟩
        linarith
      · have h0up : HUUpperBound G (0 : ℝ) := fun f hskew hdef => by
          obtain ⟨φ, hφ⟩ := hup f hskew hdef
          exact ⟨φ, fun u v hadj => le_trans (hφ u v hadj) (by linarith)⟩
        have hle : huConstReal G ≤ 0 := csInf_le ⟨0, fun x hx => hx.1⟩ ⟨le_refl 0, h0up⟩
        linarith
    · rintro ⟨⟨C₀, hC₀⟩, hlt1⟩
      by_contra hnc
      obtain ⟨f, hskew, hdef, hno⟩ :=
        (nonchordal_unit_lower_bound_and_chordality_subunity_dichotomy (F := ℝ) G).1 hnc
      have hne : { C : ℝ | 0 ≤ C ∧ HUUpperBound G C }.Nonempty := by
        by_cases h0 : 0 ≤ C₀
        · exact ⟨C₀, h0, hC₀⟩
        · exact ⟨0, le_refl 0, fun f' hs hd => by
            obtain ⟨φ, hφ⟩ := hC₀ f' hs hd
            exact ⟨φ, fun u v hadj => le_trans (hφ u v hadj) (by linarith)⟩⟩
      have hge1 : (1 : ℝ) ≤ huConstReal G := by
        apply le_csInf hne
        intro x hx
        by_contra hxlt
        push Not at hxlt
        exact hno x hxlt (hx.2 f hskew hdef)
      linarith

/-! ============================================================================
    SECTION 11 (`M11`): UNBOUNDED `C_HU` ON FINITE `H¹(Cl(G)) = 0` TRIANGULATED GRIDS
    (UNBOUNDED STABILITY CONSTANTS AMONG GRAPHS WITH `H¹(Cl(G); F) = 0`)
    ============================================================================ -/

/-- Encode grid coordinates `(x, y) ∈ {0, …, N} × {0, …, N}` into `Fin ((N + 1) * (N + 1))`. -/
def gridPt (N : ℕ) (x y : ℕ) (hx : x ≤ N) (hy : y ≤ N) : Fin ((N + 1) * (N + 1)) :=
  ⟨x * (N + 1) + y, by nlinarith⟩

/-- First (`x`) grid coordinate of `u : Fin ((N + 1) * (N + 1))`. -/
def gridX (N : ℕ) (u : Fin ((N + 1) * (N + 1))) : ℕ := u.val / (N + 1)

/-- Second (`y`) grid coordinate of `u : Fin ((N + 1) * (N + 1))`. -/
def gridY (N : ℕ) (u : Fin ((N + 1) * (N + 1))) : ℕ := u.val % (N + 1)

lemma gridX_le (N : ℕ) (u : Fin ((N + 1) * (N + 1))) : gridX N u ≤ N := by
  unfold gridX
  have hlt : u.val / (N + 1) < N + 1 := Nat.div_lt_of_lt_mul (by linarith [u.isLt])
  omega

lemma gridY_le (N : ℕ) (u : Fin ((N + 1) * (N + 1))) : gridY N u ≤ N := by
  unfold gridY
  have hlt : u.val % (N + 1) < N + 1 := Nat.mod_lt _ (Nat.succ_pos N)
  omega

lemma gridX_gridPt (N x y : ℕ) (hx : x ≤ N) (hy : y ≤ N) :
    gridX N (gridPt N x y hx hy) = x := by
  unfold gridX gridPt
  dsimp only
  rw [mul_comm, Nat.mul_add_div (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), add_zero]

lemma gridY_gridPt (N x y : ℕ) (hx : x ≤ N) (hy : y ≤ N) :
    gridY N (gridPt N x y hx hy) = y := by
  unfold gridY gridPt
  dsimp only
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

lemma gridPt_gridX_gridY (N : ℕ) (u : Fin ((N + 1) * (N + 1))) :
    gridPt N (gridX N u) (gridY N u) (gridX_le N u) (gridY_le N u) = u := by
  apply Fin.ext
  unfold gridPt gridX gridY
  dsimp only
  have h := Nat.div_add_mod u.val (N + 1)
  linarith

/-- The `N × N` triangulated square grid disk `D_N` on `(N + 1)²` vertices:
horizontal edges `(x, y)–(x + 1, y)`, vertical edges `(x, y)–(x, y + 1)`, and
SW–NE diagonals `(x, y)–(x + 1, y + 1)`. -/
def gridDisk (N : ℕ) : SimpleGraph (Fin ((N + 1) * (N + 1))) where
  Adj u v :=
    let x1 := gridX N u; let y1 := gridY N u
    let x2 := gridX N v; let y2 := gridY N v
    (x2 = x1 + 1 ∧ y2 = y1) ∨ (x1 = x2 + 1 ∧ y1 = y2) ∨
    (x2 = x1 ∧ y2 = y1 + 1) ∨ (x1 = x2 ∧ y1 = y2 + 1) ∨
    (x2 = x1 + 1 ∧ y2 = y1 + 1) ∨ (x1 = x2 + 1 ∧ y1 = y2 + 1)
  symm := ⟨fun u v h => by
    dsimp only at h ⊢
    rcases h with h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨fun u h => by
    dsimp only at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega⟩

/-- Constructive proof that `H¹(Cl(D_N); F) = 0` (`ker d¹ = range d⁰`) for every `N : ℕ`
and every field `F`: any triangle-consistent skew flow integrates via the
L-shaped path potential `(0,0) → (x,0) → (x,y)`. -/
theorem gridDisk_h1_zero {F : Type*} [Field F] (N : ℕ) :
    LinearMap.ker (triadMap (F := F) (gridDisk N)) =
      LinearMap.range (cobdryMap (F := F) (gridDisk N)) := by
  apply le_antisymm _ (range_cobdry_le_ker_triad (gridDisk N))
  intro g hg
  have hskew : IsSkew g.1 := g.2.1
  have htri : ∀ u v w, (gridDisk N).Adj u v → (gridDisk N).Adj v w → (gridDisk N).Adj u w →
      g.1 u v + g.1 v w = g.1 u w := by
    intro u v w huv hvw huw
    have h0 := congrFun (LinearMap.mem_ker.mp hg) (u, v, w)
    simp only [triadMap, LinearMap.coe_mk, AddHom.coe_mk, huv, hvw, huw, and_self, ite_true,
      Pi.zero_apply] at h0
    exact sub_eq_zero.mp h0
  let φ : Fin ((N + 1) * (N + 1)) → F := fun u =>
    (∑ i ∈ Finset.range (gridX N u),
      if h : i + 1 ≤ N then
        g.1 (gridPt N i 0 (by omega) (Nat.zero_le N)) (gridPt N (i + 1) 0 h (Nat.zero_le N))
      else 0) +
    (∑ j ∈ Finset.range (gridY N u),
      if h : j + 1 ≤ N then
        g.1 (gridPt N (gridX N u) j (gridX_le N u) (by omega))
            (gridPt N (gridX N u) (j + 1) (gridX_le N u) h)
      else 0)
  have hφ_vert : ∀ (x y : ℕ) (hx : x ≤ N) (hy : y + 1 ≤ N),
      g.1 (gridPt N x y hx (by omega)) (gridPt N x (y + 1) hx hy) =
        φ (gridPt N x (y + 1) hx hy) - φ (gridPt N x y hx (by omega)) := by
    intro x y hx hy
    simp only [φ, gridX_gridPt, gridY_gridPt, Finset.sum_range_succ, hy, dite_true]
    ring
  have hφ_horiz : ∀ (y x : ℕ) (hx : x + 1 ≤ N) (hy : y ≤ N),
      g.1 (gridPt N x y (by omega) hy) (gridPt N (x + 1) y hx hy) =
        φ (gridPt N (x + 1) y hx hy) - φ (gridPt N x y (by omega) hy) := by
    intro y
    induction y with
    | zero =>
      intro x hx _
      simp only [φ, gridX_gridPt, gridY_gridPt, Finset.range_zero, Finset.sum_empty, add_zero,
        Finset.sum_range_succ, hx, dite_true]
      ring
    | succ y ih =>
      intro x hx hy
      let p00 := gridPt N x y (by omega) (by omega)
      let p10 := gridPt N (x + 1) y hx (by omega)
      let p01 := gridPt N x (y + 1) (by omega) hy
      let p11 := gridPt N (x + 1) (y + 1) hx hy
      have hadj_00_10 : (gridDisk N).Adj p00 p10 := by
        dsimp only [gridDisk, p00, p10]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
        exact Or.inl ⟨rfl, rfl⟩
      have hadj_10_11 : (gridDisk N).Adj p10 p11 := by
        dsimp only [gridDisk, p10, p11]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hadj_00_11 : (gridDisk N).Adj p00 p11 := by
        dsimp only [gridDisk, p00, p11]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hadj_00_01 : (gridDisk N).Adj p00 p01 := by
        dsimp only [gridDisk, p00, p01]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hadj_01_11 : (gridDisk N).Adj p01 p11 := by
        dsimp only [gridDisk, p01, p11]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
        exact Or.inl ⟨rfl, rfl⟩
      have ht1 := htri p00 p10 p11 hadj_00_10 hadj_10_11 hadj_00_11
      have ht2 := htri p00 p01 p11 hadj_00_01 hadj_01_11 hadj_00_11
      have hh0 := ih x hx (by omega)
      have hv0 := hφ_vert x y (by omega) hy
      have hv1 := hφ_vert (x + 1) y hx hy
      change g.1 p01 p11 = φ p11 - φ p01
      change g.1 p00 p10 = φ p10 - φ p00 at hh0
      change g.1 p00 p01 = φ p01 - φ p00 at hv0
      change g.1 p10 p11 = φ p11 - φ p10 at hv1
      have h01 : g.1 p01 p11 = g.1 p00 p11 - g.1 p00 p01 := eq_sub_of_add_eq' ht2
      rw [h01, ← ht1, hh0, hv1, hv0]; ring
  have hφ_diag : ∀ (x y : ℕ) (hx : x + 1 ≤ N) (hy : y + 1 ≤ N),
      g.1 (gridPt N x y (by omega) (by omega)) (gridPt N (x + 1) (y + 1) hx hy) =
        φ (gridPt N (x + 1) (y + 1) hx hy) - φ (gridPt N x y (by omega) (by omega)) := by
    intro x y hx hy
    let p00 := gridPt N x y (by omega) (by omega)
    let p10 := gridPt N (x + 1) y hx (by omega)
    let p11 := gridPt N (x + 1) (y + 1) hx hy
    have hadj_00_10 : (gridDisk N).Adj p00 p10 := by
      dsimp only [gridDisk, p00, p10]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
      exact Or.inl ⟨rfl, rfl⟩
    have hadj_10_11 : (gridDisk N).Adj p10 p11 := by
      dsimp only [gridDisk, p10, p11]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hadj_00_11 : (gridDisk N).Adj p00 p11 := by
      dsimp only [gridDisk, p00, p11]; rw [gridX_gridPt, gridY_gridPt, gridX_gridPt, gridY_gridPt]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have ht := htri p00 p10 p11 hadj_00_10 hadj_10_11 hadj_00_11
    have hh := hφ_horiz y x hx (by omega)
    have hv := hφ_vert (x + 1) y hx hy
    change g.1 p00 p11 = φ p11 - φ p00
    change g.1 p00 p10 = φ p10 - φ p00 at hh
    change g.1 p10 p11 = φ p11 - φ p10 at hv
    rw [← ht, hh, hv]; ring
  refine ⟨φ, Subtype.ext (funext fun u => funext fun v => ?_)⟩
  change (if (gridDisk N).Adj u v then φ v - φ u else 0) = g.1 u v
  by_cases hadj : (gridDisk N).Adj u v
  · rw [ite_eq_left hadj]
    have hu := gridPt_gridX_gridY N u
    have hv := gridPt_gridX_gridY N v
    have hxu := gridX_le N u; have hyu := gridY_le N u
    have hxv := gridX_le N v; have hyv := gridY_le N v
    rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h := hφ_horiz (gridY N u) (gridX N u) (by omega) hyu
      have hu' : gridPt N (gridX N u) (gridY N u) (by omega) hyu = u := hu
      have hv' : gridPt N (gridX N u + 1) (gridY N u) (by omega) hyu = v :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hv
      rw [hu', hv'] at h; exact h.symm
    · have h := hφ_horiz (gridY N v) (gridX N v) (by omega) hyv
      have hv' : gridPt N (gridX N v) (gridY N v) (by omega) hyv = v := hv
      have hu' : gridPt N (gridX N v + 1) (gridY N v) (by omega) hyv = u :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hu
      rw [hv', hu'] at h
      rw [hskew v u, h]; ring
    · have h := hφ_vert (gridX N u) (gridY N u) hxu (by omega)
      have hu' : gridPt N (gridX N u) (gridY N u) hxu (by omega) = u := hu
      have hv' : gridPt N (gridX N u) (gridY N u + 1) hxu (by omega) = v :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hv
      rw [hu', hv'] at h; exact h.symm
    · have h := hφ_vert (gridX N v) (gridY N v) hxv (by omega)
      have hv' : gridPt N (gridX N v) (gridY N v) hxv (by omega) = v := hv
      have hu' : gridPt N (gridX N v) (gridY N v + 1) hxv (by omega) = u :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hu
      rw [hv', hu'] at h
      rw [hskew v u, h]; ring
    · have h := hφ_diag (gridX N u) (gridY N u) (by omega) (by omega)
      have hu' : gridPt N (gridX N u) (gridY N u) (by omega) (by omega) = u := hu
      have hv' : gridPt N (gridX N u + 1) (gridY N u + 1) (by omega) (by omega) = v :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hv
      rw [hu', hv'] at h; exact h.symm
    · have h := hφ_diag (gridX N v) (gridY N v) (by omega) (by omega)
      have hv' : gridPt N (gridX N v) (gridY N v) (by omega) (by omega) = v := hv
      have hu' : gridPt N (gridX N v + 1) (gridY N v + 1) (by omega) (by omega) = u :=
        (Fin.ext (by unfold gridPt; dsimp only; rw [hx, hy])).trans hu
      rw [hv', hu'] at h
      rw [hskew v u, h]; ring
  · rw [ite_eq_right hadj, g.2.2 u v hadj]

/-- Discrete area 1-cochain `f((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂` on `gridDisk N`. -/
def gridDiskAreaFlow {F : Type*} [Ring F] (N : ℕ) :
    Fin ((N + 1) * (N + 1)) → Fin ((N + 1) * (N + 1)) → F :=
  fun u v => (gridX N u : F) * (gridY N v : F) - (gridY N u : F) * (gridX N v : F)

lemma gridDiskAreaFlow_skew {F : Type*} [CommRing F] (N : ℕ) :
    IsSkew (gridDiskAreaFlow (F := F) N) := fun u v => by
  unfold gridDiskAreaFlow; ring

lemma gridDiskAreaFlow_defect_le_one {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (N : ℕ) : HasSincovDefect (gridDisk N) (gridDiskAreaFlow (F := F) N) 1 := by
  intro u v w huv _ huw
  let xu : ℤ := gridX N u; let yu : ℤ := gridY N u
  let xv : ℤ := gridX N v; let yv : ℤ := gridY N v
  let xw : ℤ := gridX N w; let yw : ℤ := gridY N w
  have hcast : gridDiskAreaFlow (F := F) N u v + gridDiskAreaFlow (F := F) N v w -
      gridDiskAreaFlow (F := F) N u w =
      (((xv - xu) * (yw - yu) - (yv - yu) * (xw - xu) : ℤ) : F) := by
    unfold gridDiskAreaFlow
    push_cast [xu, yu, xv, yv, xw, yw]
    ring
  have hbd_int : -1 ≤ (xv - xu) * (yw - yu) - (yv - yu) * (xw - xu) ∧
      (xv - xu) * (yw - yu) - (yv - yu) * (xw - xu) ≤ 1 := by
    have h1 : (xv - xu = 1 ∧ yv - yu = 0) ∨ (xv - xu = -1 ∧ yv - yu = 0) ∨
        (xv - xu = 0 ∧ yv - yu = 1) ∨ (xv - xu = 0 ∧ yv - yu = -1) ∨
        (xv - xu = 1 ∧ yv - yu = 1) ∨ (xv - xu = -1 ∧ yv - yu = -1) := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    have h2 : (xw - xu = 1 ∧ yw - yu = 0) ∨ (xw - xu = -1 ∧ yw - yu = 0) ∨
        (xw - xu = 0 ∧ yw - yu = 1) ∨ (xw - xu = 0 ∧ yw - yu = -1) ∨
        (xw - xu = 1 ∧ yw - yu = 1) ∨ (xw - xu = -1 ∧ yw - yu = -1) := by
      rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    · rw [a1, b1, a2, b2]; omega
  rw [hcast, abs_le]
  exact ⟨by exact_mod_cast hbd_int.1, by exact_mod_cast hbd_int.2⟩

/-- Counterclockwise outer boundary `4N`-cycle of `gridDisk N` (`N ≥ 1`). -/
def gridBoundaryPt (N : ℕ) (k : Fin (4 * N)) : Fin ((N + 1) * (N + 1)) :=
  if h1 : k.val < N then gridPt N k.val 0 (by omega) (Nat.zero_le N)
  else if h2 : k.val < 2 * N then gridPt N N (k.val - N) le_rfl (by omega)
  else if h3 : k.val < 3 * N then gridPt N (3 * N - k.val) N (by omega) le_rfl
  else gridPt N 0 (4 * N - k.val) (Nat.zero_le N) (by omega)

def gridDiskBoundary (N : ℕ) : List (Fin ((N + 1) * (N + 1))) :=
  List.ofFn (gridBoundaryPt N)

lemma gridDiskBoundary_isSimpleCycle (N : ℕ) (hN : 1 ≤ N) :
    IsSimpleCycle (gridDisk N) (gridDiskBoundary N) := by
  have hlen : (gridDiskBoundary N).length = 4 * N := List.length_ofFn
  refine ⟨by omega, ?_, ?_⟩
  · rw [gridDiskBoundary, List.nodup_ofFn]
    intro a b hab
    have hx := congrArg (gridX N) hab
    have hy := congrArg (gridY N) hab
    unfold gridBoundaryPt at hx hy
    split_ifs at hx hy <;> simp only [gridX_gridPt, gridY_gridPt] at hx hy <;>
      exact Fin.ext (by omega)
  · intro i hi
    have hi' : i < 4 * N := by omega
    have hnext : (i + 1) % (4 * N) < 4 * N := Nat.mod_lt _ (by omega)
    have hget : ∀ (j : ℕ) (hj : j < (gridDiskBoundary N).length),
        (gridDiskBoundary N)[j]'hj = gridBoundaryPt N ⟨j, by omega⟩ := by
      intro j hj; simp [gridDiskBoundary]
    rw [hget i hi, hget ((i + 1) % (gridDiskBoundary N).length) (Nat.mod_lt _ (by omega))]
    have hmod_eq : (i + 1) % (gridDiskBoundary N).length = (i + 1) % (4 * N) := by rw [hlen]
    have hpt_eq : (⟨(i + 1) % (gridDiskBoundary N).length, by omega⟩ : Fin (4 * N)) =
        ⟨(i + 1) % (4 * N), hnext⟩ := Fin.ext hmod_eq
    rw [hpt_eq]
    show (gridDisk N).Adj (gridBoundaryPt N ⟨i, hi'⟩) (gridBoundaryPt N ⟨(i + 1) % (4 * N), hnext⟩)
    by_cases hlast : i + 1 = 4 * N
    · have hfin : (⟨(i + 1) % (4 * N), hnext⟩ : Fin (4 * N)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hlast, Nat.mod_self])
      rw [hfin]
      unfold gridDisk gridBoundaryPt; dsimp only
      have h1 : ¬ (i < N) := by omega
      have h2 : ¬ (i < 2 * N) := by omega
      have h3 : ¬ (i < 3 * N) := by omega
      have h0 : 0 < N := by omega
      simp only [h1, h2, h3, h0, dite_false, dite_true, gridX_gridPt, gridY_gridPt]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)))
    · have hfin : (⟨(i + 1) % (4 * N), hnext⟩ : Fin (4 * N)) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega))
      rw [hfin]
      have hcoord : ∀ (k : ℕ) (hk : k < 4 * N),
          (gridX N (gridBoundaryPt N ⟨k, hk⟩) =
            if k < N then k else if k < 2 * N then N else if k < 3 * N then 3 * N - k else 0) ∧
          (gridY N (gridBoundaryPt N ⟨k, hk⟩) =
            if k < N then 0 else if k < 2 * N then k - N else if k < 3 * N then N else 4 * N - k) := by
        intro k hk
        unfold gridBoundaryPt; dsimp only
        split_ifs <;> simp only [gridX_gridPt, gridY_gridPt, and_self]
      have ⟨hx1, hy1⟩ := hcoord i hi'
      have ⟨hx2, hy2⟩ := hcoord (i + 1) (by omega)
      change (gridX N _ = gridX N _ + 1 ∧ gridY N _ = gridY N _) ∨
             (gridX N _ = gridX N _ + 1 ∧ gridY N _ = gridY N _) ∨
             (gridX N _ = gridX N _ ∧ gridY N _ = gridY N _ + 1) ∨
             (gridX N _ = gridX N _ ∧ gridY N _ = gridY N _ + 1) ∨
             (gridX N _ = gridX N _ + 1 ∧ gridY N _ = gridY N _ + 1) ∨
             (gridX N _ = gridX N _ + 1 ∧ gridY N _ = gridY N _ + 1)
      rw [hx1, hy1, hx2, hy2]
      by_cases h1 : i < N
      · exact Or.inl ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
      · by_cases h2 : i < 2 * N
        · exact Or.inr (Or.inr (Or.inl ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩))
        · by_cases h3 : i < 3 * N
          · exact Or.inr (Or.inl ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩)))

lemma gridDiskBoundary_area_sum {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (N : ℕ) (hN : 1 ≤ N) :
    cycleSum (gridDiskAreaFlow (F := F) N) (gridDiskBoundary N) = 2 * (N : F) * (N : F) := by
  have hlen : (gridDiskBoundary N).length = 4 * N := List.length_ofFn
  unfold cycleSum
  rw [dite_eq_left (by omega)]
  let e : Fin (gridDiskBoundary N).length ≃ Fin (4 * N) := finCongr hlen
  rw [← Equiv.sum_comp e.symm]
  have hterm : ∀ k : Fin (4 * N),
      gridDiskAreaFlow (F := F) N
        ((gridDiskBoundary N)[(e.symm k).val]'(e.symm k).isLt)
        ((gridDiskBoundary N)[((e.symm k).val + 1) % (gridDiskBoundary N).length]'(Nat.mod_lt _ (by omega))) =
      if N ≤ k.val ∧ k.val < 3 * N then (N : F) else 0 := by
    intro k
    have hval : (e.symm k).val = k.val := rfl
    have hget : ∀ (j : ℕ) (hj : j < (gridDiskBoundary N).length),
        (gridDiskBoundary N)[j]'hj = gridBoundaryPt N ⟨j, by omega⟩ := by
      intro j hj; simp [gridDiskBoundary]
    rw [hget _ _, hget _ _]
    have h1 : (⟨(e.symm k).val, by omega⟩ : Fin (4 * N)) = k := Fin.ext rfl
    have h2 : (⟨((e.symm k).val + 1) % (gridDiskBoundary N).length, by rw [hval, hlen]; exact Nat.mod_lt _ (by omega)⟩ : Fin (4 * N)) =
        ⟨(k.val + 1) % (4 * N), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; rw [hval, hlen])
    rw [h1, h2]
    by_cases hlast : k.val + 1 = 4 * N
    · have hfin : (⟨(k.val + 1) % (4 * N), Nat.mod_lt _ (by omega)⟩ : Fin (4 * N)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hlast, Nat.mod_self])
      rw [hfin]
      unfold gridDiskAreaFlow gridBoundaryPt; dsimp only
      have ha : ¬ (k.val < N) := by omega
      have hb : ¬ (k.val < 2 * N) := by omega
      have hc : ¬ (k.val < 3 * N) := by omega
      have hd : ¬ (N ≤ k.val ∧ k.val < 3 * N) := by omega
      have h0 : 0 < N := by omega
      rw [dite_eq_right ha, dite_eq_right hb, dite_eq_right hc, dite_eq_left h0, ite_eq_right hd]
      simp only [gridX_gridPt, gridY_gridPt, Nat.cast_zero]; ring
    · have hfin : (⟨(k.val + 1) % (4 * N), Nat.mod_lt _ (by omega)⟩ : Fin (4 * N)) = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt (by omega))
      rw [hfin]
      unfold gridDiskAreaFlow gridBoundaryPt; dsimp only
      by_cases hk1 : k.val < N
      · have hnot : ¬ (N ≤ k.val ∧ k.val < 3 * N) := by omega
        rw [dite_eq_left hk1, ite_eq_right hnot]
        by_cases hk1' : k.val + 1 < N
        · rw [dite_eq_left hk1']; simp only [gridX_gridPt, gridY_gridPt, Nat.cast_zero]; ring
        · have hk2' : k.val + 1 < 2 * N := by omega
          rw [dite_eq_right hk1', dite_eq_left hk2']
          simp only [gridX_gridPt, gridY_gridPt, Nat.cast_zero]
          have h0 : k.val + 1 - N = 0 := by omega
          rw [h0, Nat.cast_zero]; ring
      · by_cases hk2 : k.val < 2 * N
        · have hin : N ≤ k.val ∧ k.val < 3 * N := by omega
          have hk1' : ¬ (k.val + 1 < N) := by omega
          rw [dite_eq_right hk1, dite_eq_left hk2, dite_eq_right hk1', ite_eq_left hin]
          by_cases hk2' : k.val + 1 < 2 * N
          · rw [dite_eq_left hk2']; simp only [gridX_gridPt, gridY_gridPt]
            have hstep : k.val + 1 - N = (k.val - N) + 1 := by omega
            rw [hstep, Nat.cast_add, Nat.cast_one]; ring
          · have hk3' : k.val + 1 < 3 * N := by omega
            rw [dite_eq_right hk2', dite_eq_left hk3']; simp only [gridX_gridPt, gridY_gridPt]
            have h1' : k.val - N = N - 1 := by omega
            have h2' : 3 * N - (k.val + 1) = N := by omega
            rw [h1', h2', Nat.cast_sub (by omega), Nat.cast_one]; ring
        · by_cases hk3 : k.val < 3 * N
          · have hin : N ≤ k.val ∧ k.val < 3 * N := by omega
            have hk1' : ¬ (k.val + 1 < N) := by omega
            have hk2' : ¬ (k.val + 1 < 2 * N) := by omega
            rw [dite_eq_right hk1, dite_eq_right hk2, dite_eq_left hk3,
              dite_eq_right hk1', dite_eq_right hk2', ite_eq_left hin]
            by_cases hk3' : k.val + 1 < 3 * N
            · rw [dite_eq_left hk3']; simp only [gridX_gridPt, gridY_gridPt]
              have hstep : 3 * N - k.val = (3 * N - (k.val + 1)) + 1 := by omega
              rw [hstep, Nat.cast_add, Nat.cast_one]; ring
            · rw [dite_eq_right hk3']; simp only [gridX_gridPt, gridY_gridPt, Nat.cast_zero]
              have h1' : 3 * N - k.val = 1 := by omega
              have h2' : 4 * N - (k.val + 1) = N := by omega
              rw [h1', h2', Nat.cast_one]; ring
          · have hnot : ¬ (N ≤ k.val ∧ k.val < 3 * N) := by omega
            have hk1' : ¬ (k.val + 1 < N) := by omega
            have hk2' : ¬ (k.val + 1 < 2 * N) := by omega
            have hk3' : ¬ (k.val + 1 < 3 * N) := by omega
            rw [dite_eq_right hk1, dite_eq_right hk2, dite_eq_right hk3,
              dite_eq_right hk1', dite_eq_right hk2', dite_eq_right hk3', ite_eq_right hnot]
            simp only [gridX_gridPt, gridY_gridPt, Nat.cast_zero]; ring
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun k : Fin (4 * N) => N ≤ k.val ∧ k.val < 3 * N)).card = 2 * N := by
    have hbij : (Finset.univ.filter (fun k : Fin (4 * N) => N ≤ k.val ∧ k.val < 3 * N)) =
        (Finset.range (2 * N)).attach.image (fun j => ⟨N + j.1, by have := Finset.mem_range.mp j.2; omega⟩) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
      constructor
      · intro hk
        refine ⟨⟨k.val - N, Finset.mem_range.mpr (by omega)⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        have := Finset.mem_range.mp hj
        dsimp only; omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      apply Subtype.ext
      have := congrArg Fin.val hab
      dsimp only at this
      omega
  rw [hcard]; push_cast; ring

lemma gridDisk_h1_zero_and_lower_bound {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : ℕ) (hN : 1 ≤ N) :
    LinearMap.ker (triadMap (F := K) (gridDisk N)) =
      LinearMap.range (cobdryMap (F := K) (gridDisk N)) ∧
    (∃ C : K, HUUpperBound (gridDisk N) C) ∧
    HUAttainedLowerBound (gridDisk N) ((N : K) / 2) ∧
    (∀ C : K, HUUpperBound (gridDisk N) C → (N : K) / 2 ≤ C) := by
  have hh1 := gridDisk_h1_zero (F := K) N
  have hfin : ∃ C : K, HUUpperBound (gridDisk N) C :=
    (h1_clique_complex_finiteness_iff (F := K) (gridDisk N)).2.mpr hh1
  have hlb : HUAttainedLowerBound (gridDisk N) ((N : K) / 2) := by
    refine ⟨gridDiskAreaFlow N, gridDiskAreaFlow_skew N, gridDiskAreaFlow_defect_le_one N, ?_⟩
    intro c hc hpot
    have hsc := gridDiskBoundary_isSimpleCycle N hN
    have hbd := coboundary_cycle_sum_and_lower_bound.2 hpot (gridDiskBoundary N) hsc
    rw [gridDiskBoundary_area_sum N hN] at hbd
    have hlen : (gridDiskBoundary N).length = 4 * N := List.length_ofFn
    rw [hlen] at hbd
    have hNpos : (0 : K) < (N : K) := by exact_mod_cast (show 0 < N by omega)
    have hnn : (0 : K) ≤ 2 * (N : K) * (N : K) := by positivity
    rw [abs_of_nonneg hnn] at hbd
    push_cast at hbd
    have h2 : (N : K) / 2 ≤ c := by nlinarith
    linarith
  have hall : ∀ C : K, HUUpperBound (gridDisk N) C → (N : K) / 2 ≤ C := by
    intro C hC
    by_contra hlt; push Not at hlt
    obtain ⟨f, hs, hd, hno⟩ := hlb
    exact hno C hlt (hC f hs hd)
  exact ⟨hh1, hfin, hlb, hall⟩

/-- **THEOREM 11 (`gridDisk_h1_zero_unbounded_hu`)**:
Resolves boundedness of `C_HU(G)` across finite graphs with trivial clique-complex first
cohomology `H¹(Cl(G); F) = 0`:
1. For EVERY `N ≥ 1` and linearly ordered field `F`, the `N × N` triangulated grid disk
   `gridDisk N` satisfies `H¹(Cl(gridDisk N); F) = 0` (`ker d¹ = range d⁰`), admits a finite
   Hyers–Ulam upper bound (`∃ C, HUUpperBound (gridDisk N) C`), and attains the lower bound
   `HUAttainedLowerBound (gridDisk N) ((N : F) / 2)` (hence `∀ C, HUUpperBound (gridDisk N) C →
   (N : F) / 2 ≤ C`);
2. Over `ℝ`, `huConstReal G` is unbounded across finite graphs with `H¹(Cl(G); ℝ) = 0`:
   `∀ M : ℝ, ∃ n G, ker d¹ = range d⁰ ∧ (∃ C, HUUpperBound G C) ∧ M < huConstReal G`. -/
theorem gridDisk_h1_zero_unbounded_hu {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ N : ℕ, 1 ≤ N →
      LinearMap.ker (triadMap (F := F) (gridDisk N)) =
        LinearMap.range (cobdryMap (F := F) (gridDisk N)) ∧
      (∃ C : F, HUUpperBound (gridDisk N) C) ∧
      HUAttainedLowerBound (gridDisk N) ((N : F) / 2) ∧
      (∀ C : F, HUUpperBound (gridDisk N) C → (N : F) / 2 ≤ C)) ∧
    (∀ M : ℝ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      LinearMap.ker (triadMap (F := ℝ) G) = LinearMap.range (cobdryMap (F := ℝ) G) ∧
      (∃ C : ℝ, HUUpperBound G C) ∧ M < huConstReal G) := by
  refine ⟨fun N hN => gridDisk_h1_zero_and_lower_bound (K := F) N hN, fun M => ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * M)
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  obtain ⟨hh1, ⟨C₀, hC₀⟩, _, hall⟩ := gridDisk_h1_zero_and_lower_bound (K := ℝ) N hN1
  refine ⟨(N + 1) * (N + 1), gridDisk N, hh1, ⟨C₀, hC₀⟩, ?_⟩
  have hC₀_ge : (N : ℝ) / 2 ≤ C₀ := hall C₀ hC₀
  have hC₀_nn : (0 : ℝ) ≤ C₀ := by
    have : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
    linarith
  have hne : { C : ℝ | 0 ≤ C ∧ HUUpperBound (gridDisk N) C }.Nonempty := ⟨C₀, hC₀_nn, hC₀⟩
  have hge : (N : ℝ) / 2 ≤ huConstReal (gridDisk N) := by
    apply le_csInf hne
    intro x hx
    exact hall x hx.2
  have hNgt : 2 * M < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
  linarith

end SincovStabilityChordal

end
