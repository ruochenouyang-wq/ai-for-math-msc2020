module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
  MonomialEMergingPolytopes.lean
  Native Lean 4 (`v4.37.0-rc1`) + Mathlib formalization (complete kernel-checked proofs,
  standard Lean axioms only) for MSC2020 Route `62-1` (`62F03 → 05C69 / 52B12` —
  E-Value Hypothesis Testing → Independent Sets / Fractional Stable-Set Polytopes,
  v4.0 Redo `R09`).

  Every theorem is proved natively over Mathlib's `SimpleGraph (Fin n)` and arbitrary
  ordered fields `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, with Finner's
  generalized Hölder inequality instantiated on Mathlib's `ℝ` (`PosRootField ℝ`) and
  concrete separations instantiated on both `ℚ` and `ℝ`.

  Prior-art attribution (honest boundary):
  - Christos Pelekis, Jan Ramon, & Yuyi Wang (2017), "Hölder-type inequalities and their
    applications to concentration and correlation bounds", Indagationes Mathematicae 28(1),
    170–182 (arXiv:1511.07204).
  - Helmut Finner (1992), Ann. Probab. 20(4), 1893–1901 (generalized Hölder inequality).
  - Svante Janson (2004), Random Structures & Algorithms 24(3), 234–248 (dependency graphs).
  - Vladimir Vovk & Ruodu Wang (2021, Ann. Stat.; 2024) and Aaditya Ramdas & Ruodu Wang
    (2025, Foundations and Trends in Statistics) (e-values and e-merging functions).
  - Václav Chvátal (1975) and Chudnovsky–Robertson–Seymour–Thomas (2006, Ann. Math.)
    (STAB, QSTAB, and perfect graphs).
-/

namespace MonomialEMergingPolytopes

section OrderedFieldCore

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Section 1: Finite Probability Spaces, Cauchy AM-GM, and Root-Free `D`-Fold Hölder (`M1`) -/

/-- A finite probability space on `Fin M` over an ordered field `F`. -/
structure ProbSpace (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (M : ℕ) where
  prob : Fin M → F
  nonneg : ∀ ω : Fin M, 0 ≤ prob ω
  sum_one : ∑ ω : Fin M, prob ω = 1

/-- Expectation of a random variable `f : Fin M → F` under `μ : ProbSpace F M`. -/
def expect {M : ℕ} (μ : ProbSpace F M) (f : Fin M → F) : F :=
  ∑ ω : Fin M, μ.prob ω * f ω

theorem expect_congr {M : ℕ} (μ : ProbSpace F M) {f g : Fin M → F} (h : ∀ ω, f ω = g ω) :
    expect μ f = expect μ g :=
  Finset.sum_congr rfl fun ω _ => by rw [h ω]

theorem expect_nonneg {M : ℕ} (μ : ProbSpace F M) {f : Fin M → F} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ expect μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

theorem expect_le {M : ℕ} (μ : ProbSpace F M) {f g : Fin M → F} (h : ∀ ω, f ω ≤ g ω) :
    expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem expect_const {M : ℕ} (μ : ProbSpace F M) (c : F) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

theorem expect_add {M : ℕ} (μ : ProbSpace F M) (f g : Fin M → F) :
    expect μ (fun ω => f ω + g ω) = expect μ f + expect μ g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => mul_add _ _ _

theorem expect_mul_const {M : ℕ} (μ : ProbSpace F M) (f : Fin M → F) (c : F) :
    expect μ (fun ω => f ω * c) = expect μ f * c := by
  unfold expect
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => (mul_assoc _ _ _).symm

theorem expect_const_mul {M : ℕ} (μ : ProbSpace F M) (c : F) (f : Fin M → F) :
    expect μ (fun ω => c * f ω) = c * expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem expect_sum {M K : ℕ} (μ : ProbSpace F M) (f : Fin K → Fin M → F) :
    expect μ (fun ω => ∑ k : Fin K, f k ω) = ∑ k : Fin K, expect μ (f k) := by
  unfold expect
  trans ∑ ω : Fin M, ∑ k : Fin K, μ.prob ω * f k ω
  · exact Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
  · exact Finset.sum_comm

/-- Two-variable AM-GM over any ordered field: `4 x y ≤ (x + y)^2`. -/
theorem am_gm_two (x y : F) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  linarith [show (x + y) ^ 2 - 4 * (x * y) = (x - y) ^ 2 by ring]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Split a sum over `Fin (2 * m)` into left and right halves. -/
private theorem sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → F) :
    ∑ i : Fin (2 * m), f i =
      (∑ i : Fin m, f ⟨i.val, by omega⟩) + ∑ i : Fin m, f ⟨m + i.val, by omega⟩ := by
  have heq : (∑ i : Fin (2 * m), f i) = ∑ i : Fin (m + m), f ⟨i.val, by omega⟩ := by
    refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (m + m))) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  rw [heq, Fin.sum_univ_add]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Split a product over `Fin (2 * m)` into left and right halves. -/
private theorem prod_fin_two_mul {m : ℕ} (f : Fin (2 * m) → F) :
    ∏ i : Fin (2 * m), f i =
      (∏ i : Fin m, f ⟨i.val, by omega⟩) * ∏ i : Fin m, f ⟨m + i.val, by omega⟩ := by
  have heq : (∏ i : Fin (2 * m), f i) = ∏ i : Fin (m + m), f ⟨i.val, by omega⟩ := by
    refine Finset.prod_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (m + m))) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  rw [heq, Fin.prod_univ_add]
  rfl

/-- Cauchy's forward dyadic induction: `((2^k) : F)^(2^k) * ∏ x_i ≤ (∑ x_i)^(2^k)`. -/
theorem am_gm_pow2 : ∀ (k : ℕ) (x : Fin (2 ^ k) → F),
    (∀ i, 0 ≤ x i) →
    ((2 ^ k : ℕ) : F) ^ (2 ^ k) * (∏ i : Fin (2 ^ k), x i) ≤ (∑ i : Fin (2 ^ k), x i) ^ (2 ^ k)
  | 0, x, _ => by
    simp
  | k + 1, x, hx => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    let x' : Fin (2 * 2 ^ k) → F := fun i => x ⟨i.val, by omega⟩
    let L : Fin (2 ^ k) → F := fun i => x' ⟨i.val, by omega⟩
    let R : Fin (2 ^ k) → F := fun i => x' ⟨2 ^ k + i.val, by omega⟩
    have hL_nn : ∀ i, 0 ≤ L i := fun i => hx _
    have hR_nn : ∀ i, 0 ≤ R i := fun i => hx _
    have ihL := am_gm_pow2 k L hL_nn
    have ihR := am_gm_pow2 k R hR_nn
    have hPR_nn : 0 ≤ ∏ i, R i := Finset.prod_nonneg fun i _ => hR_nn i
    have hSL_nn : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => hL_nn i
    have hSR_nn : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => hR_nn i
    have h2k_nn : (0 : F) ≤ ((2 ^ k : ℕ) : F) ^ (2 ^ k) := by positivity
    have hmul :
        (((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, L i) * (((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, R i) ≤
        (∑ i, L i) ^ (2 ^ k) * (∑ i, R i) ^ (2 ^ k) :=
      mul_le_mul ihL ihR (mul_nonneg h2k_nn hPR_nn) (pow_nonneg hSL_nn _)
    have htwo := am_gm_two (∑ i, L i) (∑ i, R i)
    have htwo_pow : (4 * ((∑ i, L i) * (∑ i, R i))) ^ (2 ^ k) ≤ ((∑ i, L i + ∑ i, R i) ^ 2) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by positivity) htwo (2 ^ k)
    have hsum_eq : ∑ i : Fin (2 ^ (k + 1)), x i = ∑ i, L i + ∑ i, R i := by
      have hre : (∑ i : Fin (2 ^ (k + 1)), x i) = ∑ i : Fin (2 * 2 ^ k), x' i := by
        refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (2 * 2 ^ k))) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i1 _ i2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
        · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; rfl
      rw [hre]
      exact sum_fin_two_mul x'
    have hprod_eq : ∏ i : Fin (2 ^ (k + 1)), x i = (∏ i, L i) * (∏ i, R i) := by
      have hre : (∏ i : Fin (2 ^ (k + 1)), x i) = ∏ i : Fin (2 * 2 ^ k), x' i := by
        refine Finset.prod_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (2 * 2 ^ k))) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i1 _ i2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
        · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; rfl
      rw [hre]
      exact prod_fin_two_mul x'
    rw [hsum_eq, hprod_eq]
    have h4_nn : (0 : F) ≤ 4 ^ (2 ^ k) := by positivity
    have hstep1 : 4 ^ (2 ^ k) * ((((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, L i) *
        (((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, R i)) ≤
        4 ^ (2 ^ k) * ((∑ i, L i) ^ (2 ^ k) * (∑ i, R i) ^ (2 ^ k)) :=
      mul_le_mul_of_nonneg_left hmul h4_nn
    have hLHS :
        ((2 ^ (k + 1) : ℕ) : F) ^ (2 ^ (k + 1)) * ((∏ i, L i) * (∏ i, R i)) =
        4 ^ (2 ^ k) * ((((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, L i) *
        (((2 ^ k : ℕ) : F) ^ (2 ^ k) * ∏ i, R i)) := by
      have hc : ((2 ^ (k + 1) : ℕ) : F) = 2 * ((2 ^ k : ℕ) : F) := by
        push_cast; ring
      rw [hc, hpow, mul_pow, pow_mul, pow_mul]
      ring
    have hMID :
        4 ^ (2 ^ k) * ((∑ i, L i) ^ (2 ^ k) * (∑ i, R i) ^ (2 ^ k)) =
        (4 * ((∑ i, L i) * (∑ i, R i))) ^ (2 ^ k) := by
      rw [mul_pow, mul_pow]
    have hRHS :
        ((∑ i, L i + ∑ i, R i) ^ 2) ^ (2 ^ k) =
        (∑ i, L i + ∑ i, R i) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, hpow]
    linarith [hstep1, htwo_pow, hLHS, hMID, hRHS]

/-- Cauchy's backward step: AM-GM for `m + 1` implies AM-GM for `m` (`m ≥ 1`). -/
theorem am_gm_step_down {m : ℕ} (hm : 1 ≤ m)
    (hsucc : ∀ y : Fin (m + 1) → F, (∀ i, 0 ≤ y i) →
      ((m + 1 : ℕ) : F) ^ (m + 1) * (∏ i, y i) ≤ (∑ i, y i) ^ (m + 1))
    (x : Fin m → F) (hx : ∀ i, 0 ≤ x i) :
    (m : F) ^ m * (∏ i, x i) ≤ (∑ i, x i) ^ m := by
  have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
  have hS_nn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  by_cases hS0 : ∑ i, x i = 0
  · have hxi0 : ∀ i : Fin m, x i = 0 := fun i =>
      le_antisymm (by
        have hle := Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)
        linarith) (hx i)
    have hP0 : ∏ i : Fin m, x i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (hxi0 _)
    rw [hP0, hS0, mul_zero]
    exact pow_nonneg (le_refl 0) m
  · have hS_pos : 0 < ∑ i, x i := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let avg : F := (∑ i, x i) / (m : F)
    let y : Fin (m + 1) → F := Fin.snoc x avg
    have hy_nn : ∀ i : Fin (m + 1), 0 ≤ y i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [y, Fin.snoc_last, avg]; exact div_nonneg hS_nn (le_of_lt hm_pos)
      · intro j; simp only [y, Fin.snoc_castSucc]; exact hx j
    have hy_sum : ∑ i : Fin (m + 1), y i = ((m + 1 : ℕ) : F) * avg := by
      rw [Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, avg]
      push_cast
      field_simp [hm_ne]
    have hy_prod : ∏ i : Fin (m + 1), y i = (∏ i : Fin m, x i) * avg := by
      rw [Fin.prod_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
    have hmain := hsucc y hy_nn
    rw [hy_sum, hy_prod, mul_pow] at hmain
    have hm1_pos : (0 : F) < ((m + 1 : ℕ) : F) ^ (m + 1) := by positivity
    have h1 : (∏ i : Fin m, x i) * avg ≤ avg ^ (m + 1) :=
      le_of_mul_le_mul_left hmain hm1_pos
    have havg_pos : 0 < avg := div_pos hS_pos hm_pos
    rw [pow_succ] at h1
    have h2 : ∏ i : Fin m, x i ≤ avg ^ m := le_of_mul_le_mul_right h1 havg_pos
    have h3 : (m : F) ^ m * (∏ i : Fin m, x i) ≤ (m : F) ^ m * avg ^ m :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (m : F) ^ m * avg ^ m = (∑ i : Fin m, x i) ^ m := by
      rw [← mul_pow]
      dsimp only [avg]
      rw [mul_div_cancel₀ _ hm_ne]
    rwa [h4] at h3

/-- **Cauchy's 1821 AM-GM Inequality** for every `m ≥ 1` over every ordered field `F`. -/
theorem am_gm_nat {m : ℕ} (hm : 1 ≤ m) (x : Fin m → F) (hx : ∀ i, 0 ≤ x i) :
    (m : F) ^ m * (∏ i : Fin m, x i) ≤ (∑ i : Fin m, x i) ^ m := by
  have hstep : ∀ d : ℕ, ∀ m' : ℕ, 1 ≤ m' → m' + d = 2 ^ m →
      ∀ y : Fin m' → F, (∀ i, 0 ≤ y i) →
        (m' : F) ^ m' * (∏ i, y i) ≤ (∑ i, y i) ^ m' := by
    intro d
    induction d with
    | zero =>
      intro m' _ hEq y hy
      have hEq' : m' = 2 ^ m := by omega
      subst hEq'
      exact am_gm_pow2 m y hy
    | succ d ih =>
      intro m' hm' hEq y hy
      exact am_gm_step_down hm' (ih (m' + 1) (by omega) (by omega)) y hy
  have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  exact hstep (2 ^ m - m) m hm (by omega) x hx

/-- Unweighted root AM-GM: `D * ∏ z_j ≤ ∑ z_j^D`. -/
theorem am_gm_pow_sum {D : ℕ} (hD : 1 ≤ D) (z : Fin D → F) (hz : ∀ j, 0 ≤ z j) :
    (D : F) * (∏ j : Fin D, z j) ≤ ∑ j : Fin D, (z j) ^ D := by
  have h := am_gm_nat hD (fun j => (z j) ^ D) (fun j => pow_nonneg (hz j) D)
  have hprod : ∏ j : Fin D, (z j) ^ D = (∏ j : Fin D, z j) ^ D := by
    rw [Finset.prod_pow]
  rw [hprod, ← mul_pow] at h
  by_contra hlt
  push Not at hlt
  have hS_nn : 0 ≤ ∑ j : Fin D, (z j) ^ D := Finset.sum_nonneg fun j _ => pow_nonneg (hz j) D
  have hpow_lt : (∑ j : Fin D, (z j) ^ D) ^ D < ((D : F) * ∏ j : Fin D, z j) ^ D :=
    pow_lt_pow_left₀ hlt hS_nn (by omega)
  linarith

/-- Weighted root AM-GM via list flattening:
    for `∑_{l < L} w l = D` (`D ≥ 1`) and `z l ≥ 0`,
    `D * ∏ l, (z l)^(w l) ≤ ∑ l, (w l : F) * (z l)^D`. -/
theorem weighted_am_gm_root {L D : ℕ} (hD : 1 ≤ D) (z : Fin L → F) (w : Fin L → ℕ)
    (hz : ∀ l, 0 ≤ z l) (hw : ∑ l : Fin L, w l = D) :
    (D : F) * (∏ l : Fin L, (z l) ^ (w l)) ≤ ∑ l : Fin L, (w l : F) * (z l) ^ D := by
  -- Build a list of length `D` containing `w l` copies of `z l` for each `l : Fin L`
  let flat : List F := (List.finRange L).flatMap fun l => List.replicate (w l) (z l)
  have hlen : flat.length = D := by
    dsimp only [flat]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← hw]
    have hnd := List.nodup_finRange L
    have huniv : (List.finRange L).toFinset = (Finset.univ : Finset (Fin L)) := by ext x; simp
    rw [← huniv, List.sum_toFinset w hnd]
  let zvec : Fin D → F := fun j => flat[j.val]'(by omega)
  have hzvec_nn : ∀ j : Fin D, 0 ≤ zvec j := by
    intro j
    have hmem : zvec j ∈ flat := List.getElem_mem _
    dsimp only [flat] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨l, _, hl⟩
    rw [List.mem_replicate] at hl
    rw [hl.2]
    exact hz l
  have hlist_prod_eq : ∀ (xs : List F) (hxs : xs.length = D),
      (∏ j : Fin D, xs[j.val]'(by omega)) = xs.prod := by
    intro xs hxs
    subst hxs
    exact Fin.prod_univ_getElem xs
  have hlist_sum_eq : ∀ (p : ℕ) (xs : List F) (hxs : xs.length = D),
      (∑ j : Fin D, (xs[j.val]'(by omega)) ^ p) = (xs.map (· ^ p)).sum := by
    intro p xs hxs
    subst hxs
    rw [← Fin.sum_univ_getElem (xs.map (· ^ p))]
    refine Finset.sum_bij (fun j _ => (⟨j.val, by rw [List.length_map]; exact j.isLt⟩ : Fin (xs.map (· ^ p)).length)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 _ j2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
    · intro i _; exact ⟨⟨i.val, by simpa using i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [List.getElem_map]
  have hprod_flat : flat.prod = ∏ l : Fin L, (z l) ^ (w l) := by
    dsimp only [flat]
    rw [List.flatMap_def, List.prod_flatten, List.map_map]
    have hrep : (fun l : Fin L => (List.replicate (w l) (z l)).prod) = fun l => (z l) ^ (w l) := by
      funext l; exact List.prod_replicate (w l) (z l)
    change ((List.finRange L).map (fun l => (List.replicate (w l) (z l)).prod)).prod = _
    rw [hrep]
    have hnd := List.nodup_finRange L
    have huniv : (List.finRange L).toFinset = (Finset.univ : Finset (Fin L)) := by ext x; simp
    rw [← huniv, List.prod_toFinset (fun l => (z l) ^ (w l)) hnd]
  have hsum_flat : (flat.map (· ^ D)).sum = ∑ l : Fin L, (w l : F) * (z l) ^ D := by
    dsimp only [flat]
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    have hrep : ∀ l : Fin L, ((List.replicate (w l) (z l)).map (· ^ D)).sum = (w l : F) * (z l) ^ D := by
      intro l
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    change ((List.finRange L).map (fun l => ((List.replicate (w l) (z l)).map (· ^ D)).sum)).sum = _
    simp only [hrep]
    have hnd := List.nodup_finRange L
    have huniv : (List.finRange L).toFinset = (Finset.univ : Finset (Fin L)) := by ext x; simp
    rw [← huniv, List.sum_toFinset (fun l => (w l : F) * (z l) ^ D) hnd]
  have ham := am_gm_pow_sum hD zvec hzvec_nn
  rw [hlist_prod_eq flat hlen, hprod_flat, hlist_sum_eq D flat hlen, hsum_flat] at ham
  exact ham

/-! ### Recursive Tuple Expectations and Root-Free Cyclic-Shift `D`-Fold Hölder's Inequality -/

/-- Recursive `k`-fold i.i.d. product expectation under `μ : ProbSpace F M`. -/
def tupleExpect {M : ℕ} (μ : ProbSpace F M) : (k : ℕ) → ((Fin k → Fin M) → F) → F
  | 0, f => f Fin.elim0
  | k + 1, f => expect μ fun ω => tupleExpect μ k fun rest => f (Fin.cons ω rest)

theorem tupleExpect_congr {M : ℕ} (μ : ProbSpace F M) :
    ∀ {k : ℕ} {f g : (Fin k → Fin M) → F}, (∀ t, f t = g t) →
      tupleExpect μ k f = tupleExpect μ k g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => expect_congr μ fun _ => tupleExpect_congr μ fun _ => h _

theorem tupleExpect_le {M : ℕ} (μ : ProbSpace F M) :
    ∀ {k : ℕ} {f g : (Fin k → Fin M) → F}, (∀ t, f t ≤ g t) →
      tupleExpect μ k f ≤ tupleExpect μ k g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => expect_le μ fun _ => tupleExpect_le μ fun _ => h _

theorem tupleExpect_const_mul {M : ℕ} (μ : ProbSpace F M) :
    ∀ {k : ℕ} (c : F) (f : (Fin k → Fin M) → F),
      tupleExpect μ k (fun t => c * f t) = c * tupleExpect μ k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    change expect μ (fun ω => tupleExpect μ k (fun rest => c * f (Fin.cons ω rest))) =
      c * expect μ (fun ω => tupleExpect μ k (fun rest => f (Fin.cons ω rest)))
    rw [← expect_const_mul]
    exact expect_congr μ fun ω => tupleExpect_const_mul μ c _

theorem tupleExpect_sum {M K : ℕ} (μ : ProbSpace F M) :
    ∀ {k : ℕ} (f : Fin K → (Fin k → Fin M) → F),
      tupleExpect μ k (fun t => ∑ s : Fin K, f s t) = ∑ s : Fin K, tupleExpect μ k (f s)
  | 0, _ => rfl
  | k + 1, f => by
    change expect μ (fun ω => tupleExpect μ k (fun rest => ∑ s : Fin K, f s (Fin.cons ω rest))) =
      ∑ s : Fin K, expect μ (fun ω => tupleExpect μ k (fun rest => f s (Fin.cons ω rest)))
    rw [← expect_sum]
    exact expect_congr μ fun ω => tupleExpect_sum μ (fun s rest => f s (Fin.cons ω rest))

theorem tupleExpect_prod {M : ℕ} (μ : ProbSpace F M) :
    ∀ {k : ℕ} (g : Fin k → Fin M → F),
      tupleExpect μ k (fun t => ∏ i : Fin k, g i (t i)) = ∏ i : Fin k, expect μ (g i)
  | 0, _ => by simp [tupleExpect]
  | k + 1, g => by
    change expect μ (fun ω => tupleExpect μ k (fun rest => ∏ i : Fin (k + 1), g i (Fin.cons (α := fun _ => Fin M) ω rest i))) =
      ∏ i : Fin (k + 1), expect μ (g i)
    rw [Fin.prod_univ_succ]
    have hstep : ∀ ω : Fin M,
        tupleExpect μ k (fun rest => ∏ i : Fin (k + 1), g i (Fin.cons (α := fun _ => Fin M) ω rest i)) =
        g 0 ω * ∏ i : Fin k, expect μ (fun ω' => g i.succ ω') := by
      intro ω
      trans tupleExpect μ k (fun rest => g 0 ω * ∏ i : Fin k, g i.succ (rest i))
      · exact tupleExpect_congr μ fun rest => by
          rw [Fin.prod_univ_succ]; simp
      · rw [tupleExpect_const_mul, tupleExpect_prod μ (fun i ω' => g i.succ ω')]
    rw [expect_congr μ hstep, expect_mul_const]

/-- Cyclic shift bijection on `Fin D`. -/
def cycShift {D : ℕ} (s j : Fin D) : Fin D :=
  ⟨(j.val + s.val) % D, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩

/-- Inverse cyclic shift: `i ↦ (i + D - s) % D`. -/
def cycUnshift {D : ℕ} (s i : Fin D) : Fin D :=
  ⟨(i.val + D - s.val) % D, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem cycShift_cycUnshift {D : ℕ} (s i : Fin D) : cycShift s (cycUnshift s i) = i := by
  apply Fin.ext
  dsimp only [cycShift, cycUnshift]
  have hi := i.isLt; have hs := s.isLt
  have h1 : (i.val + D - s.val) % D = if s.val ≤ i.val then i.val - s.val else i.val + D - s.val := by
    split
    · have heq : i.val + D - s.val = (i.val - s.val) + D := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split
  · have heq : i.val - s.val + s.val = i.val := by omega
    rw [heq, Nat.mod_eq_of_lt hi]
  · have heq : i.val + D - s.val + s.val = i.val + D := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycUnshift_cycShift {D : ℕ} (s j : Fin D) : cycUnshift s (cycShift s j) = j := by
  apply Fin.ext
  dsimp only [cycShift, cycUnshift]
  have hj := j.isLt; have hs := s.isLt
  have h1 : (j.val + s.val) % D = if j.val + s.val < D then j.val + s.val else j.val + s.val - D := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  split
  · have heq : j.val + s.val + D - s.val = j.val + D := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have heq : j.val + s.val - D + D - s.val = j.val := by omega
    rw [heq, Nat.mod_eq_of_lt hj]

/-- **Root-Free Cyclic-Shift `D`-Fold Discrete Hölder's Inequality** over EVERY ordered field `F`:
    `(E[∏_{j < D} h_j])^D ≤ ∏_{j < D} E[h_j^D]`. -/
theorem holder_D_fold {M D : ℕ} (hD : 1 ≤ D) (μ : ProbSpace F M)
    (h : Fin D → Fin M → F) (hnn : ∀ j ω, 0 ≤ h j ω) :
    (expect μ (fun ω => ∏ j : Fin D, h j ω)) ^ D ≤
      ∏ j : Fin D, expect μ (fun ω => (h j ω) ^ D) := by
  have hLHS : (expect μ (fun ω => ∏ j : Fin D, h j ω)) ^ D =
      tupleExpect μ D (fun t => ∏ i : Fin D, ∏ j : Fin D, h j (t i)) := by
    rw [tupleExpect_prod μ (fun _ ω => ∏ j : Fin D, h j ω)]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ t : Fin D → Fin M,
      (D : F) * (∏ i : Fin D, ∏ j : Fin D, h j (t i)) ≤
      ∑ s : Fin D, ∏ j : Fin D, (h j (t (cycShift s j))) ^ D := by
    intro t
    let z : Fin D → F := fun s => ∏ j : Fin D, h j (t (cycShift s j))
    have hz_nn : ∀ s, 0 ≤ z s := fun s => Finset.prod_nonneg fun j _ => hnn j _
    have ham := am_gm_pow_sum hD z hz_nn
    have hprod_eq : ∏ s : Fin D, z s = ∏ i : Fin D, ∏ j : Fin D, h j (t i) := by
      dsimp only [z]
      rw [Finset.prod_comm]
      trans ∏ j : Fin D, ∏ i : Fin D, h j (t i)
      · refine Finset.prod_congr rfl fun j _ => ?_
        refine Finset.prod_bij (fun s _ => cycShift s j) ?_ ?_ ?_ ?_
        · intro s _; exact Finset.mem_univ _
        · intro s1 _ s2 _ h12
          have h12' : cycShift j s1 = cycShift j s2 := by
            apply Fin.ext; dsimp only [cycShift] at h12 ⊢
            rw [Nat.add_comm s1.val j.val, Nat.add_comm s2.val j.val]; exact congrArg Fin.val h12
          have := congrArg (cycUnshift j) h12'
          rwa [cycUnshift_cycShift, cycUnshift_cycShift] at this
        · intro i _
          refine ⟨cycUnshift j i, Finset.mem_univ _, ?_⟩
          have := cycShift_cycUnshift j i
          apply Fin.ext; dsimp only [cycShift] at this ⊢
          rw [Nat.add_comm j.val]; exact congrArg Fin.val this
        · intro s _; rfl
      · exact Finset.prod_comm
    have hpow_eq : ∀ s : Fin D, (z s) ^ D = ∏ j : Fin D, (h j (t (cycShift s j))) ^ D := fun s =>
      (Finset.prod_pow _ _ _).symm
    rw [hprod_eq] at ham
    simpa only [hpow_eq] using ham
  have hshift_exp : ∀ s : Fin D,
      tupleExpect μ D (fun t => ∏ j : Fin D, (h j (t (cycShift s j))) ^ D) =
      ∏ j : Fin D, expect μ (fun ω => (h j ω) ^ D) := by
    intro s
    have hre : ∀ t : Fin D → Fin M,
        (∏ j : Fin D, (h j (t (cycShift s j))) ^ D) =
        ∏ i : Fin D, (h (cycUnshift s i) (t i)) ^ D := by
      intro t
      refine Finset.prod_bij (fun j _ => cycShift s j) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ h12
        have := congrArg (cycUnshift s) h12
        rwa [cycUnshift_cycShift, cycUnshift_cycShift] at this
      · intro i _
        exact ⟨cycUnshift s i, Finset.mem_univ _, cycShift_cycUnshift s i⟩
      · intro j _
        rw [cycUnshift_cycShift]
    rw [tupleExpect_congr μ hre, tupleExpect_prod μ (fun i ω => (h (cycUnshift s i) ω) ^ D)]
    refine Finset.prod_bij (fun i _ => cycUnshift s i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h12
      have := congrArg (cycShift s) h12
      rwa [cycShift_cycUnshift, cycShift_cycUnshift] at this
    · intro j _
      exact ⟨cycShift s j, Finset.mem_univ _, cycUnshift_cycShift s j⟩
    · intro i _; rfl
  have hstep := tupleExpect_le μ hpt
  rw [tupleExpect_const_mul, tupleExpect_sum] at hstep
  have hsum_rhs : (∑ s : Fin D, tupleExpect μ D (fun t => ∏ j : Fin D, (h j (t (cycShift s j))) ^ D)) =
      (D : F) * ∏ j : Fin D, expect μ (fun ω => (h j ω) ^ D) := by
    simp only [hshift_exp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_rhs, ← hLHS] at hstep
  have hD_pos : (0 : F) < (D : F) := Nat.cast_pos.mpr (by omega)
  exact le_of_mul_le_mul_left hstep hD_pos

/-- **Theorem 1 (`am_gm_and_holder_ordField`, M1)**:
    Over EVERY ordered field `F` (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`):
    1. Cauchy's `m`-variable AM-GM (`m ≥ 1`);
    2. Weighted root AM-GM (`∑ w_l = D ≥ 1`);
    3. Root-free cyclic-shift `D`-fold discrete Hölder's inequality (`D ≥ 1`). -/
theorem am_gm_and_holder_ordField :
    (∀ (m : ℕ), 1 ≤ m → ∀ (x : Fin m → F), (∀ i, 0 ≤ x i) →
      (m : F) ^ m * (∏ i, x i) ≤ (∑ i, x i) ^ m) ∧
    (∀ (L D : ℕ), 1 ≤ D → ∀ (z : Fin L → F) (w : Fin L → ℕ),
      (∀ l, 0 ≤ z l) → (∑ l, w l) = D →
      (D : F) * (∏ l, (z l) ^ (w l)) ≤ ∑ l, (w l : F) * (z l) ^ D) ∧
    (∀ (M D : ℕ), 1 ≤ D → ∀ (μ : ProbSpace F M) (h : Fin D → Fin M → F),
      (∀ j ω, 0 ≤ h j ω) →
      (expect μ (fun ω => ∏ j, h j ω)) ^ D ≤ ∏ j, expect μ (fun ω => (h j ω) ^ D)) :=
  ⟨fun _ hm x hx => am_gm_nat hm x hx,
   fun _ _ hD z w hz hs => weighted_am_gm_root hD z w hz hs,
   fun _ _ hD μ h hnn => holder_D_fold hD μ h hnn⟩

/-! ## Section 2: Native `SimpleGraph`, Polytopes `STAB(G)` / `QSTAB(G)`, Models I–II, and `M2` -/

/-- Independent set predicate on `Fin n → Bool` for Mathlib's `SimpleGraph (Fin n)`. -/
def IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, I i = true → I j = true → ¬ G.Adj i j

/-- Clique predicate on `Fin n → Bool` for Mathlib's `SimpleGraph (Fin n)`. -/
def IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, C i = true → C j = true → i ≠ j → G.Adj i j

/-- Two vertex subsets `A, B` are disjoint and have no edges between them in `G`. -/
def NoEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, A i = true → B j = true → i ≠ j ∧ ¬ G.Adj i j

/-- Rational exponent `α_i = a_i / D` lies in `STAB(G)` (convex hull of independent-set indicators). -/
def InSTAB {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (a : Fin n → ℕ) : Prop :=
  1 ≤ D ∧ ∃ (L : ℕ) (I : Fin L → Fin n → Bool) (w : Fin L → ℕ),
    (∀ l, IsIndepSet G (I l)) ∧
    (∑ l : Fin L, w l) = D ∧
    (∀ i : Fin n, (∑ l : Fin L, if I l i then w l else 0) = a i)

/-- Rational exponent `α_i = a_i / D` lies in `QSTAB(G)` (clique inequalities `∑_{i ∈ C} a_i ≤ D`). -/
def InQSTAB {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (a : Fin n → ℕ) : Prop :=
  1 ≤ D ∧ ∀ (C : Fin n → Bool), IsClique G C →
    (∑ i : Fin n, if C i then a i else 0) ≤ D

/-- Valid nonnegative e-variables on `(Fin M, μ)` (`E_i ≥ 0` and `E[E_i] ≤ 1`). -/
def IsValidE {n M : ℕ} (μ : ProbSpace F M) (E : Fin n → Fin M → F) : Prop :=
  (∀ i ω, 0 ≤ E i ω) ∧ (∀ i, expect μ (E i) ≤ 1)

/-- **Model (I)**: Independent-set mutual independence (`P_I(G)`):
    for every independent set `I`, `E[∏_{i ∈ I} E_i] = ∏_{i ∈ I} E[E_i]`. -/
def IsModel1 {n M : ℕ} (G : SimpleGraph (Fin n)) (μ : ProbSpace F M) (E : Fin n → Fin M → F) : Prop :=
  IsValidE μ E ∧
  ∀ (I : Fin n → Bool), IsIndepSet G I →
    expect μ (fun ω => ∏ i : Fin n, if I i then E i ω else 1) =
    ∏ i : Fin n, if I i then expect μ (E i) else 1

/-- **Model (II)**: Janson strong dependency graph (`P_II(G)`):
    for every pair of disjoint non-adjacent sets `A, B` (`NoEdgesBetween G A B`) and
    arbitrary functions `f, g : Fin M → F` depending only on `E|_A` and `E|_B` respectively,
    `E[f * g] = E[f] * E[g]`. -/
def IsModel2 {n M : ℕ} (G : SimpleGraph (Fin n)) (μ : ProbSpace F M) (E : Fin n → Fin M → F) : Prop :=
  IsValidE μ E ∧
  ∀ (A B : Fin n → Bool), NoEdgesBetween G A B →
    ∀ (f g : Fin M → F),
      (∀ ω1 ω2, (∀ i, A i = true → E i ω1 = E i ω2) → f ω1 = f ω2) →
      (∀ ω1 ω2, (∀ i, B i = true → E i ω1 = E i ω2) → g ω1 = g ω2) →
      expect μ (fun ω => f ω * g ω) = expect μ f * expect μ g

/-- **Theorem 2 (`stab_subset_model1`, M2)**:
    For EVERY finite simple graph `G`, EVERY ordered field `F`, and EVERY rational exponent
    `a / D ∈ STAB(G)`, `E[∏_i r_i^{a_i}] ≤ 1` whenever `E_i = r_i^D` satisfies `IsModel1 G μ E`. -/
theorem stab_subset_model1 {n M D : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → ℕ)
    (hstab : InSTAB G D a) (μ : ProbSpace F M) (r : Fin n → Fin M → F)
    (hr_nn : ∀ i ω, 0 ≤ r i ω)
    (hm1 : IsModel1 G μ (fun i ω => (r i ω) ^ D)) :
    expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) ≤ 1 := by
  rcases hstab with ⟨hD, L, I, w, hInd, hwSum, haSum⟩
  -- For each state ω, apply weighted root AM-GM to z_l(ω) = ∏_{i ∈ I_l} r_i(ω)
  let Z : Fin L → Fin M → F := fun l ω => ∏ i : Fin n, if I l i then r i ω else 1
  have hZ_nn : ∀ l ω, 0 ≤ Z l ω := fun l ω =>
    Finset.prod_nonneg fun i _ => by cases I l i <;> simp [hr_nn]
  have hpt : ∀ ω : Fin M,
      (D : F) * (∏ i : Fin n, (r i ω) ^ (a i)) ≤
      ∑ l : Fin L, (w l : F) * (Z l ω) ^ D := by
    intro ω
    have hprod_eq : ∏ l : Fin L, (Z l ω) ^ (w l) = ∏ i : Fin n, (r i ω) ^ (a i) := by
      dsimp only [Z]
      trans ∏ l : Fin L, ∏ i : Fin n, (if I l i then r i ω else 1) ^ (w l)
      · exact Finset.prod_congr rfl fun l _ => (Finset.prod_pow _ _ _).symm
      · rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hstep : ∀ l : Fin L,
            (if I l i = true then r i ω else 1) ^ (w l) =
            (r i ω) ^ (if I l i = true then w l else 0) := by
          intro l; cases I l i <;> simp
        simp only [hstep]
        rw [Finset.prod_pow_eq_pow_sum, haSum i]
    rw [← hprod_eq]
    exact weighted_am_gm_root hD (fun l => Z l ω) w (fun l => hZ_nn l ω) hwSum
  have hZ_exp : ∀ l : Fin L, expect μ (fun ω => (Z l ω) ^ D) ≤ 1 := by
    intro l
    have hpow_eq : ∀ ω : Fin M,
        (Z l ω) ^ D = ∏ i : Fin n, if I l i then (r i ω) ^ D else 1 := by
      intro ω
      dsimp only [Z]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by cases I l i <;> simp
    rw [expect_congr μ hpow_eq, hm1.2 (I l) (hInd l)]
    have hprod_le_one : ∀ (s : Finset (Fin n)) (f : Fin n → F),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
      intro s f h0 h1
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 := h0 a (Finset.mem_insert_self a s)
        have ha1 := h1 a (Finset.mem_insert_self a s)
        have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
        have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                                          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        nlinarith
    exact hprod_le_one Finset.univ (fun i => if I l i then expect μ (fun ω => (r i ω) ^ D) else 1)
      (fun i _ => by
        cases I l i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact zero_le_one
        · simp only [↓reduceIte]; exact expect_nonneg μ fun ω => pow_nonneg (hr_nn i ω) D)
      (fun i _ => by
        cases I l i
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl 1
        · simp only [↓reduceIte]; exact hm1.1.2 i)
  have hexp := expect_le μ hpt
  rw [expect_const_mul, expect_sum] at hexp
  have hrhs : (∑ l : Fin L, expect μ (fun ω => (w l : F) * (Z l ω) ^ D)) ≤ (D : F) := by
    calc ∑ l : Fin L, expect μ (fun ω => (w l : F) * (Z l ω) ^ D)
        = ∑ l : Fin L, (w l : F) * expect μ (fun ω => (Z l ω) ^ D) := by
            exact Finset.sum_congr rfl fun l _ => expect_const_mul μ _ _
      _ ≤ ∑ l : Fin L, (w l : F) * 1 := by
            exact Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (hZ_exp l) (Nat.cast_nonneg _)
      _ = (D : F) := by
            simp only [mul_one, ← Nat.cast_sum, hwSum]
  have hle : (D : F) * expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) ≤ (D : F) * 1 := by
    linarith
  have hD_pos : (0 : F) < (D : F) := Nat.cast_pos.mpr (by omega)
  exact le_of_mul_le_mul_left hle hD_pos

/-! ## Section 3: Closed-Form Weighted Simplicial Möbius Blowup (`M3`) -/

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Boolean interval Möbius cancellation on `Finset (Fin n)`:
    `∑_{I ⊆ J ⊆ K} (-1)^{|J| - |I|} = [I = K]`. -/
theorem mobius_interval_finset {n : ℕ} (I K : Finset (Fin n)) (hIK : I ⊆ K) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => I ⊆ J ∧ J ⊆ K),
      (-1 : F) ^ (J.card - I.card)) = if I = K then 1 else 0 := by
  by_cases hEq : I = K
  · subst hEq
    have hsing : Finset.univ.filter (fun J : Finset (Fin n) => I ⊆ J ∧ J ⊆ I) = {I} := by
      ext J; simp [Finset.Subset.antisymm_iff, eq_comm]
    rw [hsing, Finset.sum_singleton, Nat.sub_self, pow_zero]; simp
  · simp only [hEq, ↓reduceIte]
    have hne : (K \ I).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hKI; exact hEq (Finset.Subset.antisymm hIK hKI)
    rcases hne with ⟨x0, hx0⟩
    rw [Finset.mem_sdiff] at hx0
    rcases hx0 with ⟨hx0K, hx0I⟩
    let ivl := Finset.univ.filter (fun J : Finset (Fin n) => I ⊆ J ∧ J ⊆ K)
    let ivl0 := ivl.filter (fun J => x0 ∉ J)
    let ivl1 := ivl.filter (fun J => x0 ∈ J)
    have hdisj : Disjoint ivl0 ivl1 := by
      rw [Finset.disjoint_left]; intro J h0 h1
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hunion : ivl0 ∪ ivl1 = ivl := by
      ext J; simp only [ivl0, ivl1, Finset.mem_union, Finset.mem_filter]
      tauto
    change (∑ J ∈ ivl, (-1 : F) ^ (J.card - I.card)) = 0
    rw [← hunion, Finset.sum_union hdisj]
    have hbij : ∑ J ∈ ivl1, (-1 : F) ^ (J.card - I.card) =
        ∑ J ∈ ivl0, -((-1 : F) ^ (J.card - I.card)) := by
      refine Finset.sum_bij (fun J _ => J.erase x0) ?_ ?_ ?_ ?_
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJivl, hx0J⟩
        rcases (Finset.mem_filter.mp hJivl).2 with ⟨hIJ, hJK⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.notMem_erase x0 J⟩
        · intro y hy; exact Finset.mem_erase.mpr ⟨fun e => hx0I (e ▸ hy), hIJ hy⟩
        · exact (Finset.erase_subset x0 J).trans hJK
      · intro J1 hJ1 J2 hJ2 heq
        have hx1 := (Finset.mem_filter.mp hJ1).2
        have hx2 := (Finset.mem_filter.mp hJ2).2
        rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
      · intro J0 hJ0
        rcases Finset.mem_filter.mp hJ0 with ⟨hJ0ivl, hx0n⟩
        rcases (Finset.mem_filter.mp hJ0ivl).2 with ⟨hIJ0, hJ0K⟩
        refine ⟨insert x0 J0, ?_, Finset.erase_insert hx0n⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_insert_self x0 J0⟩
        · exact hIJ0.trans (Finset.subset_insert x0 J0)
        · exact Finset.insert_subset hx0K hJ0K
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJivl, hx0J⟩
        rcases (Finset.mem_filter.mp hJivl).2 with ⟨hIJ, _⟩
        have hIsub : I ⊆ J.erase x0 := fun y hy => Finset.mem_erase.mpr ⟨fun e => hx0I (e ▸ hy), hIJ hy⟩
        have hle : I.card ≤ (J.erase x0).card := Finset.card_le_card hIsub
        have hcard : J.card = (J.erase x0).card + 1 := (Finset.card_erase_add_one hx0J).symm
        have hsub : J.card - I.card = ((J.erase x0).card - I.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Product-Bernoulli identity on `Finset (Fin n)`:
    `∑_{A ⊆ S} ∏_{i ∈ S} (if i ∈ A then f i else g i) = ∏_{i ∈ S} (f i + g i)`. -/
theorem sum_powerset_prod_ite {n : ℕ} (S : Finset (Fin n)) (f g : Fin n → F) :
    (∑ A ∈ S.powerset, ∏ i ∈ S, if i ∈ A then f i else g i) = ∏ i ∈ S, (f i + g i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.powerset_insert, Finset.prod_insert hx]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]; intro A hA hImg
      rw [Finset.mem_powerset] at hA
      rcases Finset.mem_image.mp hImg with ⟨B, _, rfl⟩
      exact hx (hA (Finset.mem_insert_self x B))
    rw [Finset.sum_union hdisj]
    have h1 : (∑ A ∈ S.powerset, ∏ i ∈ insert x S, if i ∈ A then f i else g i) =
        g x * ∑ A ∈ S.powerset, ∏ i ∈ S, if i ∈ A then f i else g i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.prod_insert hx]
      have hxnA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
      simp only [hxnA, ↓reduceIte]
    have h2 : (∑ A ∈ S.powerset.image (insert x), ∏ i ∈ insert x S, if i ∈ A then f i else g i) =
        f x * ∑ A ∈ S.powerset, ∏ i ∈ S, if i ∈ A then f i else g i := by
      rw [Finset.sum_image (by
        intro A hA B hB hab
        have hxnA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        have hxnB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
        have := congrArg (fun T => T.erase x) hab
        simpa [Finset.erase_insert hxnA, Finset.erase_insert hxnB] using this)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.prod_insert hx]; simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hix : i ≠ x := fun e => hx (e ▸ hi)
      simp [Finset.mem_insert, hix]
    rw [h1, h2, ih]; ring

/-- **Theorem 3 (`model1_mobius_blowup_dichotomy`, M3)**:
    Over EVERY ordered field `F`, for EVERY finite simple graph `G` on `Fin n`, EVERY rational
    exponent `a / D` (`D ≥ 1`), and EVERY separating facet weight `w : Fin n → ℕ` with
    `max_{I ∈ I(G)} w(I) ≤ Wmax` and `D * Wmax < ∑ w_i a_i`:
    for EVERY `m ≥ 2^n + 1`, there exists a closed-form distribution `μ : ProbSpace F (2 ^ n)`
    and nonnegative `r` with `E[r_i^D] = 1` and `IsModel1 G μ (r^D)` such that
    `m^(∑ w_i a_i - D * Wmax) ≤ E[∏ r_i^{a_i}]` (proving `E_mon^(I)(G) = STAB(G)` and the
    universal `1`-or-`∞` blowup dichotomy). -/
theorem model1_mobius_blowup_dichotomy {n D : ℕ} (hD : 1 ≤ D) (G : SimpleGraph (Fin n))
    (a w : Fin n → ℕ) (Wmax : ℕ)
    (hWmax : ∀ I : Fin n → Bool, IsIndepSet G I → (∑ i : Fin n, if I i then w i else 0) ≤ Wmax)
    (hsep : D * Wmax < ∑ i : Fin n, w i * a i)
    (m : ℕ) (hm : 2 ^ n + 1 ≤ m) :
    ∃ (μ : ProbSpace F (2 ^ n)) (r : Fin n → Fin (2 ^ n) → F),
      (∀ i ω, 0 ≤ r i ω) ∧
      (∀ i, expect μ (fun ω => (r i ω) ^ D) = 1) ∧
      IsModel1 G μ (fun i ω => (r i ω) ^ D) ∧
      (m : F) ^ ((∑ i : Fin n, w i * a i) - D * Wmax) ≤
        expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) := by
  classical
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
  have hmD_pos : (0 : F) < (m : F) ^ D := pow_pos hm_pos D
  have hmD_ne : (m : F) ^ D ≠ 0 := ne_of_gt hmD_pos
  let p : F := ((m : F) ^ D)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr hmD_pos
  have hp_nn : 0 ≤ p := le_of_lt hp_pos
  have hm_ge1 : (1 : F) ≤ (m : F) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmD_ge_m : (m : F) ≤ (m : F) ^ D := by
    have hpow := pow_le_pow_right₀ hm_ge1 hD
    simpa only [pow_one] using hpow
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    exact inv_le_one_of_one_le₀ (le_trans hm_ge1 hmD_ge_m)
  have h2np_le1 : ((2 ^ n : ℕ) : F) * p ≤ 1 := by
    have h2n_le_m : ((2 ^ n : ℕ) : F) ≤ (m : F) := by exact_mod_cast (by omega : 2 ^ n ≤ m)
    have h1 : ((2 ^ n : ℕ) : F) ≤ (m : F) ^ D := le_trans h2n_le_m hmD_ge_m
    have h2 := mul_le_mul_of_nonneg_right h1 hp_nn
    dsimp only [p] at h2 ⊢
    rwa [mul_inv_cancel₀ hmD_ne] at h2
  have h2np_lt1 : ((2 ^ n : ℕ) : F) * p < 1 := by
    have h2n_lt_m : ((2 ^ n : ℕ) : F) < (m : F) := by exact_mod_cast (by omega : 2 ^ n < m)
    have h1 : ((2 ^ n : ℕ) : F) < (m : F) ^ D := lt_of_lt_of_le h2n_lt_m hmD_ge_m
    have h2 := mul_lt_mul_of_pos_right h1 hp_pos
    dsimp only [p] at h2 ⊢
    rwa [mul_inv_cancel₀ hmD_ne] at h2
  -- Canonical equivalence `Fin (2^n) ≃ Finset (Fin n)`
  let e : Fin (2 ^ n) ≃ Finset (Fin n) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Finset (Fin n)) = 2 ^ n)).symm
  -- Support `S = {i | 1 ≤ w i}`
  let S : Finset (Fin n) := Finset.univ.filter fun i => 1 ≤ w i
  let wSum : Finset (Fin n) → ℕ := fun A => ∑ i ∈ A, w i
  let isIndFin : Finset (Fin n) → Prop := fun A => ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j
  have hWmax_fin : ∀ A : Finset (Fin n), isIndFin A → wSum A ≤ Wmax := by
    intro A hA
    let I : Fin n → Bool := fun i => decide (i ∈ A)
    have hI : IsIndepSet G I := by
      intro i j hi hj
      simp only [I, decide_eq_true_eq] at hi hj
      exact hA i hi j hj
    have hle := hWmax I hI
    have heq : (∑ i : Fin n, if I i = true then w i else 0) = wSum A := by
      dsimp only [I, wSum]
      simp only [decide_eq_true_eq]
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    omega
  -- Common random variable construction from any probability mass `pmf : Finset (Fin n) → F`
  -- satisfying the upper-set marginal identity `∑_{A ⊇ I} pmf A = p^{w(I)}` for all `I ∈ I(G[S])`
  -- plus `pmf S ≥ p^{Wmax}`:
  have hbuild : ∀ (pmf : Finset (Fin n) → F),
      (∀ A, 0 ≤ pmf A) →
      (∑ A : Finset (Fin n), pmf A = 1) →
      (∀ A, pmf A ≠ 0 → A ⊆ S) →
      (∀ I : Finset (Fin n), I ⊆ S → isIndFin I →
        (∑ A : Finset (Fin n), if I ⊆ A then pmf A else 0) = p ^ (wSum I)) →
      p ^ Wmax ≤ pmf S →
      ∃ (μ : ProbSpace F (2 ^ n)) (r : Fin n → Fin (2 ^ n) → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ D) = 1) ∧
        IsModel1 G μ (fun i ω => (r i ω) ^ D) ∧
        (m : F) ^ ((∑ i : Fin n, w i * a i) - D * Wmax) ≤
          expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) := by
    intro pmf hpmf_nn hpmf_sum hpmf_supp hpmf_upper hpmf_S
    let prob : Fin (2 ^ n) → F := fun ω => pmf (e ω)
    have hprob_nn : ∀ ω, 0 ≤ prob ω := fun ω => hpmf_nn (e ω)
    have hprob_sum : ∑ ω : Fin (2 ^ n), prob ω = 1 := by
      dsimp only [prob]
      rw [Equiv.sum_comp e pmf]
      exact hpmf_sum
    let μ : ProbSpace F (2 ^ n) := ⟨prob, hprob_nn, hprob_sum⟩
    let r : Fin n → Fin (2 ^ n) → F := fun i ω =>
      if w i = 0 then 1 else if i ∈ e ω then (m : F) ^ (w i) else 0
    have hr_nn : ∀ i ω, 0 ≤ r i ω := by
      intro i ω; dsimp only [r]
      split
      · exact zero_le_one
      · split
        · positivity
        · exact le_refl 0
    -- For ANY independent set `I : Fin n → Bool`, `E[∏_{i ∈ I} r_i^D] = 1`!
    have hind_one : ∀ (I : Fin n → Bool), IsIndepSet G I →
        expect μ (fun ω => ∏ i : Fin n, if I i then (r i ω) ^ D else 1) = 1 := by
      intro I hI
      let IS : Finset (Fin n) := Finset.univ.filter fun i => I i = true ∧ 1 ≤ w i
      have hIS_sub : IS ⊆ S := by
        intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
      have hIS_ind : isIndFin IS := by
        intro i hi j hj
        exact hI i j (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1
      have hprod_eval : ∀ ω : Fin (2 ^ n),
          (∏ i : Fin n, if I i then (r i ω) ^ D else 1) =
          if IS ⊆ e ω then ((m : F) ^ D) ^ (wSum IS) else 0 := by
        intro ω
        by_cases hsub : IS ⊆ e ω
        · simp only [hsub, ↓reduceIte]
          have hterm : ∀ i : Fin n,
              (if I i = true then (r i ω) ^ D else 1) =
              if i ∈ IS then ((m : F) ^ D) ^ (w i) else 1 := by
            intro i
            by_cases hIi : I i = true
            · simp only [hIi, ↓reduceIte, r]
              by_cases hw0 : w i = 0
              · have hin : i ∉ IS := by simp [IS, hw0]
                simp [hw0, hin]
              · have hin : i ∈ IS := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hIi, by omega⟩
                have hmem : i ∈ e ω := hsub hin
                simp only [hw0, ↓reduceIte, hmem, hin]
                rw [← pow_mul, mul_comm, pow_mul]
            · have hin : i ∉ IS := by simp [IS, hIi]
              simp [hIi, hin]
          simp only [hterm]
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]
        · simp only [hsub, ↓reduceIte]
          rw [Finset.not_subset] at hsub
          rcases hsub with ⟨i0, hi0IS, hi0ne⟩
          have hi0I : I i0 = true := (Finset.mem_filter.mp hi0IS).2.1
          have hi0w : 1 ≤ w i0 := (Finset.mem_filter.mp hi0IS).2.2
          refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          simp only [hi0I, ↓reduceIte, r]
          have hw0 : w i0 ≠ 0 := by omega
          simp [hw0, hi0ne, zero_pow (by omega : D ≠ 0)]
      rw [expect_congr μ hprod_eval]
      unfold expect
      dsimp only [μ, prob]
      rw [Equiv.sum_comp e (fun A => pmf A * if IS ⊆ A then ((m : F) ^ D) ^ (wSum IS) else 0)]
      trans (∑ A : Finset (Fin n), if IS ⊆ A then pmf A else 0) * ((m : F) ^ D) ^ (wSum IS)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => by split <;> ring
      · rw [hpmf_upper IS hIS_sub hIS_ind]
        dsimp only [p]
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hmD_ne)]
    have he_one : ∀ i : Fin n, expect μ (fun ω => (r i ω) ^ D) = 1 := by
      intro i
      let Is : Fin n → Bool := fun j => decide (j = i)
      have hIs : IsIndepSet G Is := by
        intro j1 j2 h1 h2
        simp only [Is, decide_eq_true_eq] at h1 h2
        subst h1; subst h2; exact fun hadj => G.ne_of_adj hadj rfl
      have h1 := hind_one Is hIs
      have heq : ∀ ω : Fin (2 ^ n),
          (∏ j : Fin n, if Is j then (r j ω) ^ D else 1) = (r i ω) ^ D := by
        intro ω
        rw [Finset.prod_eq_single i]
        · simp [Is]
        · intro j _ hji; simp [Is, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [expect_congr μ heq] at h1
    have hm1 : IsModel1 G μ (fun i ω => (r i ω) ^ D) := by
      refine ⟨⟨fun i ω => pow_nonneg (hr_nn i ω) D, fun i => le_of_eq (he_one i)⟩, fun I hI => ?_⟩
      rw [hind_one I hI]
      symm
      refine Finset.prod_eq_one fun i _ => by cases I i <;> simp [he_one i]
    have hblow : (m : F) ^ ((∑ i : Fin n, w i * a i) - D * Wmax) ≤
        expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) := by
      let ωS : Fin (2 ^ n) := e.symm S
      have hS_term : μ.prob ωS * (∏ i : Fin n, (r i ωS) ^ (a i)) ≤
          expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) :=
        Finset.single_le_sum (fun ω _ => mul_nonneg (μ.nonneg ω)
          (Finset.prod_nonneg fun i _ => pow_nonneg (hr_nn i ω) (a i))) (Finset.mem_univ ωS)
      have hprod_S : ∏ i : Fin n, (r i ωS) ^ (a i) = (m : F) ^ (∑ i : Fin n, w i * a i) := by
        have hterm : ∀ i : Fin n, (r i ωS) ^ (a i) = (m : F) ^ (w i * a i) := by
          intro i
          dsimp only [r, ωS]
          rw [Equiv.apply_symm_apply]
          by_cases hw0 : w i = 0
          · simp [hw0]
          · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
            simp only [hw0, ↓reduceIte, hiS]
            rw [← pow_mul]
        simp only [hterm]
        rw [Finset.prod_pow_eq_pow_sum]
      have hprob_S : p ^ Wmax ≤ μ.prob ωS := by
        change p ^ Wmax ≤ pmf (e (e.symm S))
        rw [Equiv.apply_symm_apply]
        exact hpmf_S
      have hmul : p ^ Wmax * (m : F) ^ (∑ i : Fin n, w i * a i) ≤
          μ.prob ωS * (∏ i : Fin n, (r i ωS) ^ (a i)) := by
        rw [hprod_S]
        exact mul_le_mul_of_nonneg_right hprob_S (by positivity)
      have hsimp : p ^ Wmax * (m : F) ^ (∑ i : Fin n, w i * a i) =
          (m : F) ^ ((∑ i : Fin n, w i * a i) - D * Wmax) := by
        have hsplit : ∑ i : Fin n, w i * a i = D * Wmax + ((∑ i : Fin n, w i * a i) - D * Wmax) :=
          (Nat.add_sub_cancel' (Nat.le_of_lt hsep)).symm
        conv_lhs => rw [hsplit, pow_add, ← mul_assoc]
        dsimp only [p]
        rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hm_ne), one_mul]
      linarith
    exact ⟨μ, r, hr_nn, he_one, hm1, hblow⟩
  -- Split into Case A (`S ∈ I(G)`) vs Case B (`S ∉ I(G)`)!
  by_cases hS_ind : isIndFin S
  · -- Case A: Product Bernoulli distribution on `S` with `P(i ∈ A) = p^{w i}`!
    let pmfA : Finset (Fin n) → F := fun A =>
      if A ⊆ S then ∏ i ∈ S, if i ∈ A then p ^ (w i) else 1 - p ^ (w i) else 0
    have hpmfA_nn : ∀ A, 0 ≤ pmfA A := by
      intro A; dsimp only [pmfA]; split
      · refine Finset.prod_nonneg fun i _ => ?_
        split
        · positivity
        · have hle : p ^ (w i) ≤ 1 := pow_le_one₀ hp_nn hp_le1
          linarith
      · exact le_refl 0
    have hpmfA_upper : ∀ I : Finset (Fin n), I ⊆ S →
        (∑ A : Finset (Fin n), if I ⊆ A then pmfA A else 0) = p ^ (wSum I) := by
      intro I hIS
      trans ∑ A ∈ S.powerset, ∏ i ∈ S,
          if i ∈ A then p ^ (w i) else (if i ∈ I then 0 else 1 - p ^ (w i))
      · trans ∑ A ∈ S.powerset, if I ⊆ A then ∏ i ∈ S, if i ∈ A then p ^ (w i) else 1 - p ^ (w i) else 0
        · rw [← Finset.sum_subset (Finset.subset_univ S.powerset)]
          · refine Finset.sum_congr rfl fun A hA => by
              dsimp only [pmfA]; simp only [Finset.mem_powerset.mp hA, ↓reduceIte]
          · intro A _ hAn
            dsimp only [pmfA]
            rw [Finset.mem_powerset] at hAn
            simp [hAn]
        · refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hIA : I ⊆ A
          · simp only [hIA, ↓reduceIte]
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hiA : i ∈ A
            · simp [hiA]
            · have hinI : i ∉ I := fun hiI => hiA (hIA hiI)
              simp [hiA, hinI]
          · simp only [hIA, ↓reduceIte]
            rw [Finset.not_subset] at hIA
            rcases hIA with ⟨i0, hi0I, hi0nA⟩
            symm
            exact Finset.prod_eq_zero (hIS hi0I) (by simp [hi0nA, hi0I])
      · rw [sum_powerset_prod_ite]
        have hterm : ∀ i ∈ S,
            p ^ (w i) + (if i ∈ I then 0 else 1 - p ^ (w i)) =
            if i ∈ I then p ^ (w i) else 1 := by
          intro i _; split <;> ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hIS,
            Finset.prod_pow_eq_pow_sum]
    have hpmfA_sum : ∑ A : Finset (Fin n), pmfA A = 1 := by
      have h0 := hpmfA_upper ∅ (Finset.empty_subset S)
      simpa [wSum] using h0
    have hpmfA_supp : ∀ A, pmfA A ≠ 0 → A ⊆ S := by
      intro A hne; dsimp only [pmfA] at hne
      by_contra hn; simp only [hn, ↓reduceIte] at hne; exact hne rfl
    have hpmfA_S : p ^ Wmax ≤ pmfA S := by
      have hEq : pmfA S = p ^ (wSum S) := by
        dsimp only [pmfA]; simp only [Finset.Subset.refl, ↓reduceIte]
        have hterm : ∀ i ∈ S, (if i ∈ S then p ^ (w i) else 1 - p ^ (w i)) = p ^ (w i) :=
          fun i hi => by simp only [hi, ↓reduceIte]
        rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
      rw [hEq]
      exact pow_le_pow_of_le_one hp_nn hp_le1 (hWmax_fin S hS_ind)
    exact hbuild pmfA hpmfA_nn hpmfA_sum hpmfA_supp (fun I hIS _ => hpmfA_upper I hIS) hpmfA_S
  · -- Case B (`S ∉ I(G)`): Closed-form weighted simplicial Möbius distribution!
    let pmfB : Finset (Fin n) → F := fun A =>
      if A = S then p ^ Wmax
      else if A ⊆ S ∧ isIndFin A then
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => J ⊆ S ∧ isIndFin J ∧ A ⊆ J),
          (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax)
      else 0
    -- Upper-set sum identity for every `I ⊆ S` with `isIndFin I`!
    have hpmfB_upper : ∀ I : Finset (Fin n), I ⊆ S → isIndFin I →
        (∑ A : Finset (Fin n), if I ⊆ A then pmfB A else 0) = p ^ (wSum I) := by
      intro I hIS hIind
      have hIS_ne : I ≠ S := fun h => hS_ind (h ▸ hIind)
      -- Separate the `A = S` atom (`p ^ Wmax`) from the independent-set atoms `A ∈ I(G[S])`
      let indF := Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ S ∧ isIndFin A)
      have hSn : S ∉ indF := by simp [indF, hS_ind]
      have hsplit : (∑ A : Finset (Fin n), if I ⊆ A then pmfB A else 0) =
          p ^ Wmax + ∑ A ∈ indF.filter (fun A => I ⊆ A),
            ∑ J ∈ indF.filter (fun J => A ⊆ J), (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax) := by
        have hS_in : S ∈ (Finset.univ : Finset (Finset (Fin n))) := Finset.mem_univ S
        rw [← Finset.add_sum_erase _ _ hS_in]
        congr 1
        · simp [pmfB, hIS]
        · trans ∑ A ∈ indF.filter (fun A => I ⊆ A), pmfB A
          · rw [← Finset.sum_subset (s₁ := indF.filter (fun A => I ⊆ A)) (s₂ := Finset.univ.erase S)]
            · refine Finset.sum_congr rfl fun A hA => ?_
              simp only [(Finset.mem_filter.mp hA).2, ↓reduceIte]
            · intro A hA
              rw [Finset.mem_erase]
              refine ⟨fun e => hSn (e ▸ (Finset.mem_filter.mp hA).1), Finset.mem_univ A⟩
            · intro A hA hAn
              rw [Finset.mem_erase] at hA
              by_cases hIA : I ⊆ A
              · simp only [hIA, ↓reduceIte]
                have hnotind : ¬ (A ⊆ S ∧ isIndFin A) := by
                  intro h; exact hAn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩, hIA⟩)
                dsimp only [pmfB]; simp only [hA.1, hnotind, ↓reduceIte]
              · simp only [hIA, ↓reduceIte]
          · refine Finset.sum_congr rfl fun A hA => ?_
            have hAind := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
            have hAneS : A ≠ S := fun e => hS_ind (e ▸ hAind.2)
            dsimp only [pmfB]; simp only [hAneS, hAind.1, hAind.2, and_self, ↓reduceIte]
            congr 1; ext J; simp [indF, and_assoc]
      rw [hsplit]
      -- Exchange order of summation `(A, J)` and apply `mobius_interval_finset`!
      have hswap :
          (∑ A ∈ indF.filter (fun A => I ⊆ A),
            ∑ J ∈ indF.filter (fun J => A ⊆ J),
              (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax)) =
          ∑ J ∈ indF.filter (fun J => I ⊆ J),
            (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => I ⊆ A ∧ A ⊆ J),
              (-1 : F) ^ (J.card - A.card)) * (p ^ (wSum J) - p ^ Wmax) := by
        trans ∑ A ∈ indF, ∑ J ∈ indF,
            if I ⊆ A ∧ A ⊆ J then (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax) else 0
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hIA : I ⊆ A
          · simp only [hIA, ↓reduceIte]; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun J _ => by simp
          · simp only [hIA, ↓reduceIte]
            symm
            exact Finset.sum_eq_zero fun J _ => by simp
        · rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun J hJ => ?_
          by_cases hIJ : I ⊆ J
          · simp only [hIJ, ↓reduceIte]
            rw [Finset.sum_mul]
            conv_rhs => rw [Finset.sum_filter]
            have hJprop := (Finset.mem_filter.mp hJ).2
            symm
            rw [← Finset.sum_subset (Finset.subset_univ indF)]
            · intro A _ hAn
              have hnot : ¬ (I ⊆ A ∧ A ⊆ J) := by
                intro ⟨_, hAJ⟩
                apply hAn
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAJ.trans hJprop.1, ?_⟩
                intro x hx y hy; exact hJprop.2 x (hAJ hx) y (hAJ hy)
              simp [hnot]
          · simp only [hIJ, ↓reduceIte]
            exact Finset.sum_eq_zero fun A _ => by
              have hnot : ¬ (I ⊆ A ∧ A ⊆ J) := fun ⟨h1, h2⟩ => hIJ (h1.trans h2)
              simp [hnot]
      rw [hswap]
      -- Note `(-1)^(J.card - A.card) = (-1)^(J.card - I.card) * (-1)^(A.card - I.card)`!
      have hterm_J : ∀ J ∈ indF.filter (fun J => I ⊆ J),
          (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => I ⊆ A ∧ A ⊆ J),
            (-1 : F) ^ (J.card - A.card)) * (p ^ (wSum J) - p ^ Wmax) =
          if I = J then p ^ (wSum I) - p ^ Wmax else 0 := by
        intro J hJ
        have hIJ : I ⊆ J := (Finset.mem_filter.mp hJ).2
        have hsign : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => I ⊆ A ∧ A ⊆ J),
            (-1 : F) ^ (J.card - A.card)) =
            (-1 : F) ^ (J.card - I.card) *
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => I ⊆ A ∧ A ⊆ J),
              (-1 : F) ^ (A.card - I.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          rcases (Finset.mem_filter.mp hA).2 with ⟨hIA, hAJ⟩
          have hc1 : I.card ≤ A.card := Finset.card_le_card hIA
          have hc2 : A.card ≤ J.card := Finset.card_le_card hAJ
          have hadd : (J.card - I.card) + (A.card - I.card) = (J.card - A.card) + 2 * (A.card - I.card) := by omega
          rw [← pow_add, hadd, pow_add, pow_mul]
          norm_num
        rw [hsign, mobius_interval_finset I J hIJ]
        by_cases hEq : I = J
        · subst hEq; simp
        · simp [hEq]
      rw [Finset.sum_congr rfl hterm_J]
      have hI_in : I ∈ indF.filter (fun J => I ⊆ J) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ I, hIS, hIind⟩, Finset.Subset.refl I⟩
      rw [Finset.sum_eq_single I]
      · simp
      · intro J _ hJI; simp [hJI.symm]
      · intro h; exact absurd hI_in h
    have hpmfB_sum : ∑ A : Finset (Fin n), pmfB A = 1 := by
      have h0 := hpmfB_upper ∅ (Finset.empty_subset S) (fun i hi => absurd hi (Finset.notMem_empty i))
      simpa [wSum] using h0
    have hpmfB_supp : ∀ A, pmfB A ≠ 0 → A ⊆ S := by
      intro A hne; dsimp only [pmfB] at hne
      split at hne
      · subst_vars; exact Finset.Subset.refl S
      · split at hne
        · rename_i h; exact h.1
        · exact absurd rfl hne
    have hpmfB_S : p ^ Wmax ≤ pmfB S := by dsimp only [pmfB]; simp only [↓reduceIte, le_refl]
    -- Nonnegativity of `pmfB A`: for `A ∈ I(G[S])`, the `J = A` term is `p^{w(A)} - p^{Wmax}`,
    -- and every strict superset `J ⊃ A` in `I(G[S])` has `w(J) ≥ w(A) + 1`, so its contribution
    -- has magnitude `≤ p^{w(A) + 1}`; since there are `< 2^n` strict supersets and `2^n * p < 1`,
    -- `pmfB A ≥ p^{w(A)} - p^{Wmax} - (2^n - 1) * p^{w(A)+1} ≥ p^{w(A)} (1 - 2^n * p) ≥ 0`!
    have hpmfB_nn : ∀ A, 0 ≤ pmfB A := by
      intro A; dsimp only [pmfB]
      split
      · positivity
      · split
        · rename_i hAneS hAprop
          rcases hAprop with ⟨hAS, hAind⟩
          let Fset := Finset.univ.filter (fun J : Finset (Fin n) => J ⊆ S ∧ isIndFin J ∧ A ⊆ J)
          have hA_in : A ∈ Fset := Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAS, hAind, Finset.Subset.refl A⟩
          rw [← Finset.add_sum_erase _ _ hA_in, Nat.sub_self, pow_zero, one_mul]
          -- Each strict superset `J ∈ Fset.erase A` has `wSum A + 1 ≤ wSum J` (since `J ⊆ S`)
          -- and `p^{wSum J} - p^{Wmax} ≥ 0`, so `(-1)^k * (p^{wSum J} - p^{Wmax}) ≥ -p^{wSum A + 1}`!
          have hterm_ge : ∀ J ∈ Fset.erase A,
              -(p ^ (wSum A + 1)) ≤ (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax) := by
            intro J hJ
            rw [Finset.mem_erase] at hJ
            rcases hJ with ⟨hJA, hJF⟩
            rcases (Finset.mem_filter.mp hJF).2 with ⟨hJS, hJind, hAJ⟩
            have hdiff_nn : 0 ≤ p ^ (wSum J) - p ^ Wmax := by
              have := pow_le_pow_of_le_one hp_nn hp_le1 (hWmax_fin J hJind)
              linarith
            have hne_sdiff : (J \ A).Nonempty := by
              rw [Finset.sdiff_nonempty]; intro h; exact hJA (Finset.Subset.antisymm h hAJ)
            rcases hne_sdiff with ⟨x0, hx0⟩
            rw [Finset.mem_sdiff] at hx0
            have hx0w : 1 ≤ w x0 := (Finset.mem_filter.mp (hJS hx0.1)).2
            have hw_gt : wSum A + 1 ≤ wSum J := by
              dsimp only [wSum]
              have hsub1 : insert x0 A ⊆ J := Finset.insert_subset hx0.1 hAJ
              have hle1 : ∑ i ∈ insert x0 A, w i ≤ ∑ i ∈ J, w i :=
                Finset.sum_le_sum_of_subset hsub1
              rw [Finset.sum_insert hx0.2] at hle1
              omega
            have hpJ_le : p ^ (wSum J) ≤ p ^ (wSum A + 1) :=
              pow_le_pow_of_le_one hp_nn hp_le1 hw_gt
            have hdiff_le : p ^ (wSum J) - p ^ Wmax ≤ p ^ (wSum A + 1) := by
              have : 0 ≤ p ^ Wmax := pow_nonneg hp_nn Wmax
              linarith
            rcases Nat.even_or_odd (J.card - A.card) with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hpos1 : (-1 : F) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
              rw [hk, hpos1]; linarith
            · have hneg1 : (-1 : F) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
              rw [hk, hneg1]; linarith
          have hsum_ge : -(((Fset.erase A).card : F) * p ^ (wSum A + 1)) ≤
              ∑ J ∈ Fset.erase A, (-1 : F) ^ (J.card - A.card) * (p ^ (wSum J) - p ^ Wmax) := by
            have h1 := Finset.sum_le_sum hterm_ge
            simpa only [Finset.sum_const, nsmul_eq_mul, mul_neg, neg_mul] using h1
          have hcard_le : (Fset.erase A).card + 1 ≤ 2 ^ n := by
            have h1 : (Fset.erase A).card + 1 = Fset.card := Finset.card_erase_add_one hA_in
            have h2 : Fset.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ Fset
            simp only [Fintype.card_finset, Fintype.card_fin] at h2
            omega
          -- Case split: `wSum A = Wmax` vs `wSum A + 1 ≤ Wmax`!
          have hwA_le : wSum A ≤ Wmax := hWmax_fin A hAind
          by_cases hEqW : wSum A = Wmax
          · -- Every `J ∈ Fset.erase A` would have `wSum J ≥ wSum A + 1 = Wmax + 1`, impossible!
            have hempty : Fset.erase A = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro J hJ
              rw [Finset.mem_erase] at hJ
              rcases hJ with ⟨hJA, hJF⟩
              rcases (Finset.mem_filter.mp hJF).2 with ⟨hJS, hJind, hAJ⟩
              have hne_sdiff : (J \ A).Nonempty := by
                rw [Finset.sdiff_nonempty]; intro h; exact hJA (Finset.Subset.antisymm h hAJ)
              rcases hne_sdiff with ⟨x0, hx0⟩
              rw [Finset.mem_sdiff] at hx0
              have hx0w : 1 ≤ w x0 := (Finset.mem_filter.mp (hJS hx0.1)).2
              have hle1 : ∑ i ∈ insert x0 A, w i ≤ ∑ i ∈ J, w i :=
                Finset.sum_le_sum_of_subset (Finset.insert_subset hx0.1 hAJ)
              rw [Finset.sum_insert hx0.2] at hle1
              have hJW : wSum J ≤ Wmax := hWmax_fin J hJind
              dsimp only [wSum] at hJW hEqW
              omega
            rw [hempty, Finset.sum_empty, hEqW, sub_self, add_zero]
          · -- `wSum A + 1 ≤ Wmax`, so `p ^ Wmax ≤ p ^ (wSum A + 1)`!
            have hpW_le : p ^ Wmax ≤ p ^ (wSum A + 1) :=
              pow_le_pow_of_le_one hp_nn hp_le1 (by omega)
            have hcardF : ((Fset.erase A).card : F) + 1 ≤ ((2 ^ n : ℕ) : F) := by
              exact_mod_cast hcard_le
            have hbound : (((Fset.erase A).card : F) + 1) * p ^ (wSum A + 1) ≤ p ^ (wSum A) := by
              calc (((Fset.erase A).card : F) + 1) * p ^ (wSum A + 1)
                  ≤ ((2 ^ n : ℕ) : F) * (p ^ (wSum A) * p) := by
                      rw [pow_succ]
                      exact mul_le_mul_of_nonneg_right hcardF (by positivity)
                _ = p ^ (wSum A) * (((2 ^ n : ℕ) : F) * p) := by ring
                _ ≤ p ^ (wSum A) * 1 := mul_le_mul_of_nonneg_left h2np_le1 (by positivity)
                _ = p ^ (wSum A) := mul_one _
            linarith
        · exact le_refl 0
    exact hbuild pmfB hpmfB_nn hpmfB_sum hpmfB_supp hpmfB_upper hpmfB_S

/-! ## Section 4: Model III (`CliqueFactorModel`), Finner's Inequality, & Three-Model Hierarchy (`M4`, `M5`) -/

/-- Recursive product sample space `∏_c Fin d_c` for independent clique latent variables. -/
def ProdSample : List ℕ → Type
  | [] => Unit
  | d :: ds => Fin d × ProdSample ds

/-- Recursive product probability distribution over independent latent spaces. -/
inductive ProdProb (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : List ℕ → Type _ where
  | nil : ProdProb F []
  | cons : {d : ℕ} → {ds : List ℕ} → ProbSpace F d → ProdProb F ds → ProdProb F (d :: ds)

/-- Recursive product expectation (Fubini by definition). -/
def prodExpect : {dims : List ℕ} → ProdProb F dims → (ProdSample dims → F) → F
  | [], .nil, f => f ()
  | _ :: _, .cons μ μs, f => expect μ fun a => prodExpect μs fun rest => f (a, rest)

theorem prodExpect_congr : ∀ {dims : List ℕ} (P : ProdProb F dims) {f g : ProdSample dims → F},
    (∀ u, f u = g u) → prodExpect P f = prodExpect P g
  | [], .nil, _, _, h => h ()
  | _ :: _, .cons μ μs, _, _, h => expect_congr μ fun a => prodExpect_congr μs fun rest => h (a, rest)

theorem prodExpect_nonneg : ∀ {dims : List ℕ} (P : ProdProb F dims) {f : ProdSample dims → F},
    (∀ u, 0 ≤ f u) → 0 ≤ prodExpect P f
  | [], .nil, _, h => h ()
  | _ :: _, .cons μ μs, _, h => expect_nonneg μ fun a => prodExpect_nonneg μs fun rest => h (a, rest)

theorem prodExpect_le : ∀ {dims : List ℕ} (P : ProdProb F dims) {f g : ProdSample dims → F},
    (∀ u, f u ≤ g u) → prodExpect P f ≤ prodExpect P g
  | [], .nil, _, _, h => h ()
  | _ :: _, .cons μ μs, _, _, h => expect_le μ fun a => prodExpect_le μs fun rest => h (a, rest)

theorem prodExpect_const_mul : ∀ {dims : List ℕ} (P : ProdProb F dims) (c : F) (f : ProdSample dims → F),
    prodExpect P (fun u => c * f u) = c * prodExpect P f
  | [], .nil, _, _ => rfl
  | _ :: _, .cons μ μs, c, f => by
    change expect μ (fun a => prodExpect μs (fun rest => c * f (a, rest))) =
      c * expect μ (fun a => prodExpect μs (fun rest => f (a, rest)))
    rw [← expect_const_mul]
    exact expect_congr μ fun a => prodExpect_const_mul μs c (fun rest => f (a, rest))

theorem prodExpect_mul_const : ∀ {dims : List ℕ} (P : ProdProb F dims) (f : ProdSample dims → F) (c : F),
    prodExpect P (fun u => f u * c) = prodExpect P f * c
  | [], .nil, _, _ => rfl
  | _ :: _, .cons μ μs, f, c => by
    change expect μ (fun a => prodExpect μs (fun rest => f (a, rest) * c)) =
      expect μ (fun a => prodExpect μs (fun rest => f (a, rest))) * c
    rw [← expect_mul_const]
    exact expect_congr μ fun a => prodExpect_mul_const μs (fun rest => f (a, rest)) c

/-- **Model (III)**: Clique-cover latent factor model on a product space `ProdSample dims`:
    each latent coordinate is indexed by a clique `C` of `G`, and `E i` depends ONLY on
    latent coordinates whose clique `C` contains `i`. -/
def CliqueFactorModel {n : ℕ} (G : SimpleGraph (Fin n)) :
    {dims : List ℕ} → (cliques : List (Fin n → Bool)) →
    (E : Fin n → ProdSample dims → F) → Prop
  | [], [], _ => True
  | _ :: _, C :: Cs, E =>
    IsClique G C ∧
    (∀ i : Fin n, C i = false → ∀ a1 a2 rest, E i (a1, rest) = E i (a2, rest)) ∧
    (∀ a, CliqueFactorModel G Cs (fun i rest => E i (a, rest)))
  | _, _, _ => False

/-- Ordered field equipped with nonnegative `d`-th roots (satisfied natively by Mathlib's `ℝ`). -/
class PosRootField (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  nthRoot : (d : ℕ) → 1 ≤ d → F → F
  nthRoot_nonneg : ∀ (d : ℕ) (hd : 1 ≤ d) (x : F), 0 ≤ x → 0 ≤ nthRoot d hd x
  nthRoot_pow : ∀ (d : ℕ) (hd : 1 ≤ d) (x : F), 0 ≤ x → (nthRoot d hd x) ^ d = x

/-- Native Mathlib `PosRootField ℝ` instance via `Real.rpow`. -/
noncomputable instance : PosRootField ℝ where
  nthRoot d _ x := x ^ ((1 : ℝ) / d)
  nthRoot_nonneg _ _ _ hx := Real.rpow_nonneg hx _
  nthRoot_pow d hd x hx := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hd0, Real.rpow_one]

/-- Uniqueness of nonnegative `D`-th roots in any `PosRootField`: `nthRoot D hD (x^D) = x`. -/
theorem nthRoot_pow_self [PosRootField F] {D : ℕ} (hD : 1 ≤ D) {x : F} (hx : 0 ≤ x) :
    PosRootField.nthRoot D hD (x ^ D) = x := by
  have hr_nn := PosRootField.nthRoot_nonneg D hD (x ^ D) (pow_nonneg hx D)
  have hpow := PosRootField.nthRoot_pow D hD (x ^ D) (pow_nonneg hx D)
  rcases lt_trichotomy (PosRootField.nthRoot D hD (x ^ D)) x with hlt | heq | hgt
  · have := pow_lt_pow_left₀ hlt hr_nn (by omega : D ≠ 0); linarith
  · exact heq
  · have := pow_lt_pow_left₀ hgt hx (by omega : D ≠ 0); linarith

/-- Monotonicity of `nthRoot`: `x ≤ y → nthRoot D hD x ≤ nthRoot D hD y`. -/
theorem nthRoot_le_one [PosRootField F] {D : ℕ} (hD : 1 ≤ D) {x : F} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    PosRootField.nthRoot D hD x ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hpow := pow_lt_pow_left₀ hgt zero_le_one (by omega : D ≠ 0)
  rw [one_pow, PosRootField.nthRoot_pow D hD x hx0] at hpow
  linarith

/-- Single-space generalized Hölder step over any `[PosRootField F]`:
    if `∑_{i ∈ C} a_i ≤ D`, then
    `E[∏_{i ∈ C} f_i^{a_i}] ≤ ∏_{i ∈ C} (nthRoot D hD (E[f_i^D]))^{a_i}`. -/
theorem single_space_finner_step [PosRootField F] {n M D : ℕ} (hD : 1 ≤ D)
    (μ : ProbSpace F M) (C : Fin n → Bool) (a : Fin n → ℕ)
    (hsum : (∑ i : Fin n, if C i then a i else 0) ≤ D)
    (f : Fin n → Fin M → F) (hf_nn : ∀ i ω, 0 ≤ f i ω) :
    expect μ (fun ω => ∏ i : Fin n, if C i then (f i ω) ^ (a i) else 1) ≤
      ∏ i : Fin n, if C i then (PosRootField.nthRoot D hD (expect μ fun ω => (f i ω) ^ D)) ^ (a i) else 1 := by
  let S : ℕ := ∑ i : Fin n, if C i then a i else 0
  let flat : List (Fin M → F) :=
    ((List.finRange n).flatMap fun i => List.replicate (if C i then a i else 0) (f i)) ++
    List.replicate (D - S) (fun _ => 1)
  have hlen : flat.length = D := by
    dsimp only [flat]
    rw [List.length_append, List.length_flatMap, List.length_replicate]
    simp only [List.length_replicate]
    have hnd := List.nodup_finRange n
    have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext x; simp
    have hs : ((List.finRange n).map fun i => if C i = true then a i else 0).sum = S := by
      rw [← List.sum_toFinset _ hnd, huniv]
    rw [hs]; omega
  let hvec : Fin D → Fin M → F := fun j => flat[j.val]'(by omega)
  have hh_nn : ∀ j ω, 0 ≤ hvec j ω := by
    intro j ω
    have hmem : hvec j ∈ flat := List.getElem_mem _
    dsimp only [flat] at hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · rw [List.mem_flatMap] at h1
      rcases h1 with ⟨i, _, hi⟩
      rw [List.mem_replicate] at hi
      rw [hi.2]; exact hf_nn i ω
    · rw [List.mem_replicate] at h2
      rw [h2.2]; exact zero_le_one
  have hprod_eval : ∀ ω : Fin M,
      (∏ j : Fin D, hvec j ω) = ∏ i : Fin n, if C i then (f i ω) ^ (a i) else 1 := by
    intro ω
    have h1 : ∀ (xs : List (Fin M → F)) (hxs : xs.length = D),
        (∏ j : Fin D, (xs[j.val]'(by omega)) ω) = (xs.map (fun g => g ω)).prod := by
      intro xs hxs; subst hxs
      rw [← Fin.prod_univ_getElem (xs.map (fun g => g ω))]
      refine Finset.prod_bij (fun j _ => (⟨j.val, by rw [List.length_map]; exact j.isLt⟩ : Fin (xs.map (fun g => g ω)).length)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
      · intro i _; exact ⟨⟨i.val, by simpa using i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; simp [List.getElem_map]
    rw [h1 flat hlen]
    dsimp only [flat]
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, one_pow, mul_one]
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    have hrep : (fun i : Fin n => ((List.replicate (if C i = true then a i else 0) (f i)).map (fun g => g ω)).prod) =
        fun i => if C i = true then (f i ω) ^ (a i) else 1 := by
      funext i
      rw [List.map_replicate, List.prod_replicate]
      cases C i <;> simp
    change ((List.finRange n).map (fun i => ((List.replicate (if C i = true then a i else 0) (f i)).map (fun g => g ω)).prod)).prod = _
    rw [hrep]
    have hnd := List.nodup_finRange n
    have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext x; simp
    rw [← huniv, List.prod_toFinset _ hnd]
  have hrhs_eval :
      (∏ j : Fin D, expect μ (fun ω => (hvec j ω) ^ D)) =
      ∏ i : Fin n, if C i then (expect μ fun ω => (f i ω) ^ D) ^ (a i) else 1 := by
    have h1 : ∀ (q : ℕ) (xs : List (Fin M → F)) (hxs : xs.length = D),
        (∏ j : Fin D, expect μ (fun ω => ((xs[j.val]'(by omega)) ω) ^ q)) =
        (xs.map (fun g => expect μ (fun ω => (g ω) ^ q))).prod := by
      intro q xs hxs; subst hxs
      rw [← Fin.prod_univ_getElem (xs.map (fun g => expect μ (fun ω => (g ω) ^ q)))]
      refine Finset.prod_bij (fun j _ => (⟨j.val, by rw [List.length_map]; exact j.isLt⟩ : Fin (xs.map (fun g => expect μ (fun ω => (g ω) ^ q))).length)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ h; have hv := congrArg Fin.val h; exact Fin.ext hv
      · intro i _; exact ⟨⟨i.val, by simpa using i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; simp [List.getElem_map]
    rw [h1 D flat hlen]
    dsimp only [flat]
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    have h1exp : expect μ (fun _ => (1 : F) ^ D) = 1 := by simp [expect_const]
    rw [h1exp, one_pow, mul_one]
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    have hrep : (fun i : Fin n => ((List.replicate (if C i = true then a i else 0) (f i)).map (fun g => expect μ (fun ω => (g ω) ^ D))).prod) =
        fun i => if C i = true then (expect μ fun ω => (f i ω) ^ D) ^ (a i) else 1 := by
      funext i
      rw [List.map_replicate, List.prod_replicate]
      cases C i <;> simp
    change ((List.finRange n).map (fun i => ((List.replicate (if C i = true then a i else 0) (f i)).map (fun g => expect μ (fun ω => (g ω) ^ D))).prod)).prod = _
    rw [hrep]
    have hnd := List.nodup_finRange n
    have huniv : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext x; simp
    rw [← huniv, List.prod_toFinset _ hnd]
  have hhol := holder_D_fold hD μ hvec hh_nn
  rw [expect_congr μ hprod_eval, hrhs_eval] at hhol
  have hrhs_pow :
      (∏ i : Fin n, if C i then (PosRootField.nthRoot D hD (expect μ fun ω => (f i ω) ^ D)) ^ (a i) else 1) ^ D =
      ∏ i : Fin n, if C i then (expect μ fun ω => (f i ω) ^ D) ^ (a i) else 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases C i
    · simp
    · simp only [↓reduceIte]
      rw [← pow_mul, mul_comm, pow_mul,
          PosRootField.nthRoot_pow D hD _ (expect_nonneg μ fun ω => pow_nonneg (hf_nn i ω) D)]
  rw [← hrhs_pow] at hhol
  by_contra hlt
  push Not at hlt
  have hrhs_nn : 0 ≤ ∏ i : Fin n, if C i then (PosRootField.nthRoot D hD (expect μ fun ω => (f i ω) ^ D)) ^ (a i) else 1 :=
    Finset.prod_nonneg fun i _ => by
      cases C i
      · simp
      · simp only [↓reduceIte]
        exact pow_nonneg (PosRootField.nthRoot_nonneg D hD _ (expect_nonneg μ fun ω => pow_nonneg (hf_nn i ω) D)) _
  have hpow_lt := pow_lt_pow_left₀ hlt hrhs_nn (by omega : D ≠ 0)
  linarith

/-- Unnormalized full Finner generalized Hölder inequality on arbitrary product clique-factor spaces. -/
theorem finner_generalized_holder_unnorm [PosRootField F] {n D : ℕ} (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) (a : Fin n → ℕ) (hq : InQSTAB G D a) :
    ∀ {dims : List ℕ} (P : ProdProb F dims) (cliques : List (Fin n → Bool))
      (r : Fin n → ProdSample dims → F),
      CliqueFactorModel G cliques r →
      (∀ i u, 0 ≤ r i u) →
      prodExpect P (fun u => ∏ i : Fin n, (r i u) ^ (a i)) ≤
        ∏ i : Fin n, (PosRootField.nthRoot D hD (prodExpect P fun u => (r i u) ^ D)) ^ (a i)
  | [], .nil, [], r, _, hr_nn => by
    change (∏ i : Fin n, (r i ()) ^ (a i)) ≤
      ∏ i : Fin n, (PosRootField.nthRoot D hD ((r i ()) ^ D)) ^ (a i)
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [nthRoot_pow_self hD (hr_nn i ())]
  | [], .nil, _ :: _, _, hcf, _ => False.elim hcf
  | _ :: _, .cons _ _, [], _, hcf, _ => False.elim hcf
  | d :: ds, .cons μ μs, C :: Cs, r, hcf, hr_nn => by
    rcases hcf with ⟨hC, hindep, hrest⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have h0 : ∑ ω : Fin 0, μ.prob ω = 0 := by simp
      linarith [μ.sum_one]
    let a0 : Fin d := ⟨0, hd_pos⟩
    let S : Fin n → Fin d → F := fun i a' =>
      PosRootField.nthRoot D hD (prodExpect μs fun rest => (r i (a', rest)) ^ D)
    have hS_nn : ∀ i a', 0 ≤ S i a' := fun i a' =>
      PosRootField.nthRoot_nonneg D hD _ (prodExpect_nonneg μs fun rest => pow_nonneg (hr_nn i (a', rest)) D)
    have hS_const : ∀ i : Fin n, C i = false → ∀ a' : Fin d, S i a' = S i a0 := by
      intro i hCi a'
      dsimp only [S]
      congr 1
      exact prodExpect_congr μs fun rest => by rw [hindep i hCi a' a0 rest]
    -- Step 1: Apply IH pointwise in `a'`
    have h1 : prodExpect (ProdProb.cons μ μs) (fun u => ∏ i : Fin n, (r i u) ^ (a i)) ≤
        expect μ fun a' => ∏ i : Fin n, (S i a') ^ (a i) :=
      expect_le μ fun a' =>
        finner_generalized_holder_unnorm hD G a hq μs Cs (fun i rest => r i (a', rest))
          (hrest a') (fun i rest => hr_nn i (a', rest))
    -- Step 2: Factor out `i` with `C i = false` (independent of `a'`)
    have hsplit : ∀ a' : Fin d,
        (∏ i : Fin n, (S i a') ^ (a i)) =
        (∏ i : Fin n, if C i then (S i a') ^ (a i) else 1) *
        (∏ i : Fin n, if C i then 1 else (S i a0) ^ (a i)) := by
      intro a'
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hCi : C i
      · simp [hS_const i hCi a']
      · simp
    rw [expect_congr μ hsplit, expect_mul_const] at h1
    -- Step 3: Apply `single_space_finner_step` to the `C`-factor
    have hstep := single_space_finner_step hD μ C a (hq.2 C hC) S hS_nn
    have hconst_nn : 0 ≤ ∏ i : Fin n, if C i then 1 else (S i a0) ^ (a i) :=
      Finset.prod_nonneg fun i _ => by cases C i <;> simp [pow_nonneg (hS_nn i a0) _]
    have h2 : expect μ (fun a' => ∏ i : Fin n, if C i then (S i a') ^ (a i) else 1) *
        (∏ i : Fin n, if C i then 1 else (S i a0) ^ (a i)) ≤
        (∏ i : Fin n, if C i then (PosRootField.nthRoot D hD (expect μ fun a' => (S i a') ^ D)) ^ (a i) else 1) *
        (∏ i : Fin n, if C i then 1 else (S i a0) ^ (a i)) :=
      mul_le_mul_of_nonneg_right hstep hconst_nn
    -- Step 4: Recombine into the full product over `Fin n`
    have hcomb :
        (∏ i : Fin n, if C i then (PosRootField.nthRoot D hD (expect μ fun a' => (S i a') ^ D)) ^ (a i) else 1) *
        (∏ i : Fin n, if C i then 1 else (S i a0) ^ (a i)) =
        ∏ i : Fin n, (PosRootField.nthRoot D hD (prodExpect (ProdProb.cons μ μs) fun u => (r i u) ^ D)) ^ (a i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hCi : C i
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        congr 2
        dsimp only [S]
        congr 1
        change prodExpect μs (fun rest => (r i (a0, rest)) ^ D) =
          expect μ fun a' => prodExpect μs (fun rest => (r i (a', rest)) ^ D)
        rw [← expect_const μ (prodExpect μs fun rest => (r i (a0, rest)) ^ D)]
        exact expect_congr μ fun a' => prodExpect_congr μs fun rest => by rw [hindep i hCi a0 a' rest]
      · simp only [↓reduceIte, mul_one]
        congr 2
        dsimp only [S]
        exact expect_congr μ fun a' =>
          PosRootField.nthRoot_pow D hD _ (prodExpect_nonneg μs fun rest => pow_nonneg (hr_nn i (a', rest)) D)
    linarith

/-- Normalized Finner generalized Hölder inequality (`QSTAB(G) ⊆ E_mon^(III)(G)`). -/
theorem finner_generalized_holder [PosRootField F] {n D : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin n → ℕ) (hq : InQSTAB G D a)
    {dims : List ℕ} (P : ProdProb F dims) (cliques : List (Fin n → Bool))
    (r : Fin n → ProdSample dims → F)
    (hcf : CliqueFactorModel G cliques r) (hr_nn : ∀ i u, 0 ≤ r i u)
    (he : ∀ i, prodExpect P (fun u => (r i u) ^ D) ≤ 1) :
    prodExpect P (fun u => ∏ i : Fin n, (r i u) ^ (a i)) ≤ 1 := by
  have hun := finner_generalized_holder_unnorm hq.1 G a hq P cliques r hcf hr_nn
  have hprod_le_one : ∀ (s : Finset (Fin n)) (f : Fin n → F),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
    intro s f h0 h1
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      have hx0 := h0 x (Finset.mem_insert_self x s)
      have hx1 := h1 x (Finset.mem_insert_self x s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
                                        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith
  have hle1 : (∏ i : Fin n, (PosRootField.nthRoot D hq.1 (prodExpect P fun u => (r i u) ^ D)) ^ (a i)) ≤ 1 :=
    hprod_le_one Finset.univ _
      (fun i _ => pow_nonneg (PosRootField.nthRoot_nonneg D hq.1 _
        (prodExpect_nonneg P fun u => pow_nonneg (hr_nn i u) D)) _)
      (fun i _ => pow_le_one₀
        (PosRootField.nthRoot_nonneg D hq.1 _ (prodExpect_nonneg P fun u => pow_nonneg (hr_nn i u) D))
        (nthRoot_le_one hq.1 (prodExpect_nonneg P fun u => pow_nonneg (hr_nn i u) D) (he i)))
  linarith

/-- **Theorem 4 (`finner_qstab_model3_characterization`, M4)**:
    Exact characterization `E_mon^(III)(G) = QSTAB(G)`:
    1. Forward (`QSTAB(G) ⊆ E_mon^(III)(G)`): over EVERY `[PosRootField F']` (in particular Mathlib's `ℝ`),
       every clique-factor latent model and every `a / D ∈ QSTAB(G)` satisfies `E[∏ r_i^{a_i}] ≤ 1`;
    2. Converse (`E_mon^(III)(G) ⊆ QSTAB(G)` + `1`-or-`∞` blowup): over EVERY ordered field `F`,
       if any clique `C` violates `∑_{i ∈ C} a_i ≤ D`, then for every `m ≥ 2` an explicit 2-state
       single-clique Model (III) family with `E[r_i^D] = 1` attains `E[∏ r_i^{a_i}] = m^(∑_{i ∈ C} a_i - D)`. -/
theorem finner_qstab_model3_characterization {n D : ℕ} (hD : 1 ≤ D) (G : SimpleGraph (Fin n))
    (a : Fin n → ℕ) :
    (∀ (F' : Type*) [Field F'] [LinearOrder F'] [IsStrictOrderedRing F'] [PosRootField F'],
      InQSTAB G D a →
      ∀ {dims : List ℕ} (P : ProdProb F' dims) (cliques : List (Fin n → Bool))
        (r : Fin n → ProdSample dims → F'),
        CliqueFactorModel G cliques r →
        (∀ i u, 0 ≤ r i u) →
        (∀ i, prodExpect P (fun u => (r i u) ^ D) ≤ 1) →
        prodExpect P (fun u => ∏ i : Fin n, (r i u) ^ (a i)) ≤ 1) ∧
    (∀ (C : Fin n → Bool), IsClique G C → D < (∑ i : Fin n, if C i then a i else 0) →
      ∀ (m : ℕ), 2 ≤ m →
        ∃ (P : ProdProb F [2]) (r : Fin n → ProdSample [2] → F),
          CliqueFactorModel G [C] r ∧
          (∀ i u, 0 ≤ r i u) ∧
          (∀ i, prodExpect P (fun u => (r i u) ^ D) = 1) ∧
          prodExpect P (fun u => ∏ i : Fin n, (r i u) ^ (a i)) =
            (m : F) ^ ((∑ i : Fin n, if C i then a i else 0) - D)) := by
  refine ⟨fun _ _ _ _ _ hq _ P cliques r hcf hnn he => finner_generalized_holder G a hq P cliques r hcf hnn he, ?_⟩
  intro C hC hgt m hm
  have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
  have hmD_pos : (0 : F) < (m : F) ^ D := pow_pos hm_pos D
  have hmD_ne : (m : F) ^ D ≠ 0 := ne_of_gt hmD_pos
  let p : F := ((m : F) ^ D)⁻¹
  have hp_nn : 0 ≤ p := le_of_lt (inv_pos.mpr hmD_pos)
  have hm_ge1 : (1 : F) ≤ (m : F) := by exact_mod_cast (by omega : 1 ≤ m)
  have hp_le1 : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm_ge1)
  let prob2 : Fin 2 → F := fun b => if b.val = 1 then p else 1 - p
  have hprob2_nn : ∀ b : Fin 2, 0 ≤ prob2 b := fun b => by
    dsimp only [prob2]; split <;> linarith
  have hprob2_sum : ∑ b : Fin 2, prob2 b = 1 := by
    rw [Fin.sum_univ_two]; dsimp only [prob2]; simp
  let μ : ProbSpace F 2 := ⟨prob2, hprob2_nn, hprob2_sum⟩
  let P : ProdProb F [2] := ProdProb.cons μ ProdProb.nil
  let r : Fin n → ProdSample [2] → F := fun i u =>
    if C i then (if u.1.val = 1 then (m : F) else 0) else 1
  refine ⟨P, r, ?_, ?_, ?_, ?_⟩
  · refine ⟨hC, fun i hCi _ _ _ => by dsimp only [r]; simp [hCi], fun _ => trivial⟩
  · intro i u; dsimp only [r]; cases C i
    · simp
    · simp only [↓reduceIte]; split
      · positivity
      · exact le_refl 0
  · intro i
    change expect μ (fun b => (r i (b, ())) ^ D) = 1
    unfold expect; rw [Fin.sum_univ_two]
    dsimp only [μ, prob2, r]
    cases C i
    · simp
    · simp only [↓reduceIte, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, zero_pow (by omega : D ≠ 0),
        mul_zero, zero_add]
      dsimp only [p]; exact inv_mul_cancel₀ hmD_ne
  · change expect μ (fun b => ∏ i : Fin n, (r i (b, ())) ^ (a i)) = _
    unfold expect; rw [Fin.sum_univ_two]
    dsimp only [μ, prob2, r]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one, ↓reduceIte]
    have hex_pos : ∃ i0 : Fin n, C i0 = true ∧ 1 ≤ a i0 := by
      by_contra h
      push Not at h
      have h0 : (∑ i : Fin n, if C i = true then a i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          cases hCi : C i
          · simp
          · simp only [↓reduceIte]; have := h i hCi; omega
      omega
    rcases hex_pos with ⟨i0, hCi0, hai0⟩
    have hprod0 : (∏ i : Fin n, (if C i = true then (0 : F) else 1) ^ (a i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hCi0, zero_pow (by omega : a i0 ≠ 0)])
    have hprod1 : (∏ i : Fin n, (if C i = true then (m : F) else 1) ^ (a i)) =
        (m : F) ^ (∑ i : Fin n, if C i = true then a i else 0) := by
      have hterm : ∀ i : Fin n,
          (if C i = true then (m : F) else 1) ^ (a i) =
          (m : F) ^ (if C i = true then a i else 0) := fun i => by cases C i <;> simp
      simp only [hterm]
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod0, hprod1, mul_zero, zero_add]
    have hsplit : (∑ i : Fin n, if C i = true then a i else 0) =
        D + ((∑ i : Fin n, if C i = true then a i else 0) - D) :=
      (Nat.add_sub_cancel' (Nat.le_of_lt hgt)).symm
    conv_lhs => rw [hsplit, pow_add, ← mul_assoc]
    dsimp only [p]
    rw [inv_mul_cancel₀ hmD_ne, one_mul]

/-- **Theorem 5 (`three_model_hierarchy_and_perfect_collapse`, M5)**:
    Over EVERY ordered field `F` and EVERY finite simple graph `G`:
    1. Model (III) → Model (II): on product clique-factor spaces, any `f, g` depending only on
       `E|_A` and `E|_B` with `NoEdgesBetween G A B` satisfy `prodExpect (f * g) = prodExpect f * prodExpect g`;
    2. Model (II) → Model (I): every Janson dependency-graph Model (II) distribution satisfies Model (I);
    3. Universal Three-Model Collapse on `STAB(G)`: for every `a / D ∈ STAB(G)` (hence every
       `a / D ∈ QSTAB(G)` on any perfect graph), `E[∏ r_i^{a_i}] ≤ 1` holds uniformly under Model (II). -/
theorem three_model_hierarchy_and_perfect_collapse {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ {dims : List ℕ} (P : ProdProb F dims) (cliques : List (Fin n → Bool))
      (E : Fin n → ProdSample dims → F),
      CliqueFactorModel G cliques E →
      ∀ (A B : Fin n → Bool), NoEdgesBetween G A B →
        ∀ (f g : ProdSample dims → F),
          (∀ u1 u2, (∀ i, A i = true → E i u1 = E i u2) → f u1 = f u2) →
          (∀ u1 u2, (∀ i, B i = true → E i u1 = E i u2) → g u1 = g u2) →
          prodExpect P (fun u => f u * g u) = prodExpect P f * prodExpect P g) ∧
    (∀ {M : ℕ} (μ : ProbSpace F M) (E : Fin n → Fin M → F),
      IsModel2 G μ E → IsModel1 G μ E) ∧
    (∀ {M D : ℕ} (a : Fin n → ℕ), InSTAB G D a →
      ∀ (μ : ProbSpace F M) (r : Fin n → Fin M → F),
        (∀ i ω, 0 ≤ r i ω) →
        IsModel2 G μ (fun i ω => (r i ω) ^ D) →
        expect μ (fun ω => ∏ i : Fin n, (r i ω) ^ (a i)) ≤ 1) := by
  have hm3_m2 : ∀ {dims : List ℕ} (P : ProdProb F dims) (cliques : List (Fin n → Bool))
      (E : Fin n → ProdSample dims → F),
      CliqueFactorModel G cliques E →
      ∀ (A B : Fin n → Bool), NoEdgesBetween G A B →
        ∀ (f g : ProdSample dims → F),
          (∀ u1 u2, (∀ i, A i = true → E i u1 = E i u2) → f u1 = f u2) →
          (∀ u1 u2, (∀ i, B i = true → E i u1 = E i u2) → g u1 = g u2) →
          prodExpect P (fun u => f u * g u) = prodExpect P f * prodExpect P g := by
    intro dims P
    induction P with
    | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
    | @cons d ds μ μs ih =>
      intro cliques E hcf A B hno f g hf hg
      cases cliques with
      | nil => exact False.elim hcf
      | cons C Cs =>
        rcases hcf with ⟨hC, hindep, hrest⟩
        have hd_pos : 0 < d := by
          cases d with
          | zero => exfalso; have h0 := μ.sum_one; simp at h0
          | succ _ => omega
        let a0 : Fin d := ⟨0, hd_pos⟩
        -- Because `C` is a clique and `NoEdgesBetween G A B`, `C` cannot intersect BOTH `A` and `B`!
        have hnot_both : (∀ i, A i = true → C i = false) ∨ (∀ j, B j = true → C j = false) := by
          by_cases hA : ∃ i, A i = true ∧ C i = true
          · right
            rcases hA with ⟨i, hiA, hiC⟩
            intro j hjB
            by_cases hjC : C j = true
            · exfalso
              have ⟨hne, hnadj⟩ := hno i j hiA hjB
              exact hnadj (hC i j hiC hjC hne)
            · exact Bool.eq_false_iff.mpr hjC
          · left
            intro i hiA
            by_cases hiC : C i = true
            · exact absurd ⟨i, hiA, hiC⟩ hA
            · exact Bool.eq_false_iff.mpr hiC
        -- Apply IH for each fixed `a : Fin d`
        have hstep : ∀ a : Fin d,
            prodExpect μs (fun rest => f (a, rest) * g (a, rest)) =
            prodExpect μs (fun rest => f (a, rest)) * prodExpect μs (fun rest => g (a, rest)) :=
          fun a => ih Cs (fun i rest => E i (a, rest)) (hrest a) A B hno
            (fun rest => f (a, rest)) (fun rest => g (a, rest))
            (fun r1 r2 h => hf (a, r1) (a, r2) h)
            (fun r1 r2 h => hg (a, r1) (a, r2) h)
        change expect μ (fun a => prodExpect μs (fun rest => f (a, rest) * g (a, rest))) =
          expect μ (fun a => prodExpect μs (fun rest => f (a, rest))) *
          expect μ (fun a => prodExpect μs (fun rest => g (a, rest)))
        rw [expect_congr μ hstep]
        rcases hnot_both with hAC | hBC
        · have hf_const : ∀ a : Fin d, prodExpect μs (fun rest => f (a, rest)) =
              prodExpect μs (fun rest => f (a0, rest)) := fun a =>
            prodExpect_congr μs fun rest => hf (a, rest) (a0, rest) fun i hiA => hindep i (hAC i hiA) a a0 rest
          rw [expect_congr μ (fun a => by rw [hf_const a]), expect_const_mul]
          congr 1
          rw [expect_congr μ hf_const, expect_const]
        · have hg_const : ∀ a : Fin d, prodExpect μs (fun rest => g (a, rest)) =
              prodExpect μs (fun rest => g (a0, rest)) := fun a =>
            prodExpect_congr μs fun rest => hg (a, rest) (a0, rest) fun j hjB => hindep j (hBC j hjB) a a0 rest
          rw [expect_congr μ (fun a => by rw [hg_const a]), expect_mul_const]
          congr 1
          rw [expect_congr μ hg_const, expect_const]
  have hm2_m1 : ∀ {M : ℕ} (μ : ProbSpace F M) (E : Fin n → Fin M → F),
      IsModel2 G μ E → IsModel1 G μ E := by
    intro M μ E hm2
    refine ⟨hm2.1, fun I hI => ?_⟩
    -- Prove by induction on subsets `s : Finset (Fin n)` of `I`!
    have hind : ∀ s : Finset (Fin n), (∀ i ∈ s, I i = true) →
        expect μ (fun ω => ∏ i ∈ s, E i ω) = ∏ i ∈ s, expect μ (E i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [expect_const]
      | @insert x s hx ih =>
        intro hsI
        have hxI : I x = true := hsI x (Finset.mem_insert_self x s)
        have hsI' : ∀ i ∈ s, I i = true := fun i hi => hsI i (Finset.mem_insert_of_mem hi)
        let A : Fin n → Bool := fun i => decide (i = x)
        let B : Fin n → Bool := fun i => decide (i ∈ s)
        have hno : NoEdgesBetween G A B := by
          intro i j hi hj
          simp only [A, B, decide_eq_true_eq] at hi hj
          subst hi
          refine ⟨fun e => hx (e ▸ hj), hI i j hxI (hsI' j hj)⟩
        have hfac := hm2.2 A B hno (fun ω => E x ω) (fun ω => ∏ i ∈ s, E i ω)
          (fun ω1 ω2 h => h x (by simp [A]))
          (fun ω1 ω2 h => Finset.prod_congr rfl fun i hi => h i (by simp [B, hi]))
        have heq : ∀ ω : Fin M, (∏ i ∈ insert x s, E i ω) = E x ω * ∏ i ∈ s, E i ω :=
          fun ω => Finset.prod_insert hx
        rw [expect_congr μ heq, hfac, ih hsI', Finset.prod_insert hx]
    let SI : Finset (Fin n) := Finset.univ.filter fun i => I i = true
    have hL : ∀ ω : Fin M, (∏ i : Fin n, if I i = true then E i ω else 1) = ∏ i ∈ SI, E i ω := by
      intro ω; dsimp only [SI]; rw [Finset.prod_filter]
    have hR : (∏ i : Fin n, if I i = true then expect μ (E i) else 1) = ∏ i ∈ SI, expect μ (E i) := by
      dsimp only [SI]; rw [Finset.prod_filter]
    rw [expect_congr μ hL, hR]
    exact hind SI fun i hi => (Finset.mem_filter.mp hi).2
  exact ⟨hm3_m2, hm2_m1, fun a hstab μ r hr_nn hm2 =>
    stab_subset_model1 G a hstab μ r hr_nn (hm2_m1 μ _ hm2)⟩

end OrderedFieldCore

/-! ## Section 5: Concrete Graphs (`C_5`, `W_5`, `C_4`), 32-State Janson Model (II) Family, & Separations (`M6–M9`) -/

/-- Decidable adjacency predicate for the 5-cycle `C_5` on `Fin 5`. -/
def c5Adj (i j : Fin 5) : Bool :=
  ((i.val + 1) % 5 == j.val) || ((j.val + 1) % 5 == i.val)

/-- The 5-cycle `C_5` as a native Mathlib `SimpleGraph (Fin 5)`. -/
def c5Graph : SimpleGraph (Fin 5) where
  Adj i j := c5Adj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency predicate for the 5-wheel `W_5` on `Fin 6` (hub `0`, rim `1..5`). -/
def w5Adj (i j : Fin 6) : Bool :=
  if i.val == j.val then false
  else if i.val == 0 || j.val == 0 then true
  else ((i.val - 1 + 1) % 5 == j.val - 1) || ((j.val - 1 + 1) % 5 == i.val - 1)

/-- The 5-wheel `W_5` as a native Mathlib `SimpleGraph (Fin 6)`. -/
def w5Graph : SimpleGraph (Fin 6) where
  Adj i j := w5Adj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem w5Adj_rim (u v : Fin 5) :
    w5Adj ⟨u.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ = c5Adj u v := by
  revert u v; decide

/-- Decidable adjacency predicate for the 4-cycle `C_4` on `Fin 4`. -/
def c4Adj (i j : Fin 4) : Bool :=
  ((i.val + 1) % 4 == j.val) || ((j.val + 1) % 4 == i.val)

/-- The 4-cycle `C_4` as a native Mathlib `SimpleGraph (Fin 4)`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj i j := c4Adj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable bit membership on 5-bit states `ω : Fin 32`. -/
def bit5 (ω : Fin 32) (i : Fin 5) : Bool :=
  (ω.val / 2 ^ i.val) % 2 == 1

/-- Computable bit membership on 6-bit masks `S : Fin 64`. -/
def bit6 (S : Fin 64) (i : Fin 6) : Bool :=
  (S.val / 2 ^ i.val) % 2 == 1

/-- Computable subset test on 6-bit masks `I, S : Fin 64`. -/
def isSubMask6 (I S : Fin 64) : Bool :=
  (List.finRange 6).all fun i => !bit6 I i || bit6 S i

/-- Computable independent-set test for `W_5` on `Fin 64`. -/
def isIndepMaskW5 (I : Fin 64) : Bool :=
  (List.finRange 6).all fun i =>
    (List.finRange 6).all fun j =>
      !(bit6 I i && bit6 I j && w5Adj i j)

/-- Computable cardinality of a 6-bit mask `S : Fin 64`. -/
def maskCard6 (S : Fin 64) : ℕ :=
  ((List.finRange 6).filter (bit6 S)).length

/-- Computable weighted sum of a 6-bit mask `I : Fin 64` for the `W_5` wheel facet `2 a_0 + ∑_{i=1}^5 a_i`. -/
def w5WheelWeight (I : Fin 64) : ℕ :=
  ((List.finRange 6).map fun i => if bit6 I i then (if i.val = 0 then 2 else 1) else 0).sum

/-- Computable independent-set witness for every nonempty subset `S` of `W_5` certifying `|S| ≤ 3 |I|`. -/
def w5RankWitness (S : Fin 64) : Fin 64 :=
  if isSubMask6 ⟨10, by omega⟩ S then ⟨10, by omega⟩
  else if isSubMask6 ⟨20, by omega⟩ S then ⟨20, by omega⟩
  else if isSubMask6 ⟨40, by omega⟩ S then ⟨40, by omega⟩
  else if isSubMask6 ⟨18, by omega⟩ S then ⟨18, by omega⟩
  else if isSubMask6 ⟨36, by omega⟩ S then ⟨36, by omega⟩
  else if isSubMask6 ⟨1, by omega⟩ S then ⟨1, by omega⟩
  else if isSubMask6 ⟨2, by omega⟩ S then ⟨2, by omega⟩
  else if isSubMask6 ⟨4, by omega⟩ S then ⟨4, by omega⟩
  else if isSubMask6 ⟨8, by omega⟩ S then ⟨8, by omega⟩
  else if isSubMask6 ⟨16, by omega⟩ S then ⟨16, by omega⟩
  else ⟨32, by omega⟩

theorem w5RankWitness_spec (S : Fin 64) (hS : S.val ≠ 0) :
    isSubMask6 (w5RankWitness S) S = true ∧
    isIndepMaskW5 (w5RankWitness S) = true ∧
    maskCard6 S ≤ 3 * maskCard6 (w5RankWitness S) := by
  revert S hS; decide

/-- Cyclic-symmetric orbit index of a 5-bit state `ω : Fin 32`:
    `0` = `∅`, `1` = singletons, `2` = adjacent edges, `3` = non-adjacent pairs,
    `4` = all-ones `31`, `5` = zero-mass states (weights 3 and 4). -/
def c5Orbit (ω : Fin 32) : ℕ :=
  match ω.val with
  | 0 => 0
  | 1 | 2 | 4 | 8 | 16 => 1
  | 3 | 6 | 12 | 24 | 17 => 2
  | 5 | 10 | 20 | 9 | 18 => 3
  | 31 => 4
  | _ => 5

/-- Kernel-computable count of states in orbit `k` satisfying predicate `P : Fin 32 → Bool`. -/
def c5Count (P : Fin 32 → Bool) (k : ℕ) : ℕ :=
  ((List.finRange 32).filter fun ω => P ω && (c5Orbit ω == k)).length

/-- Helper constructing a 5-bit state with prescribed bits `(b1, b2)` at `((i+2)%5, (i+3)%5)`. -/
def c5MkSt (i : Fin 5) (b1 b2 : Bool) : Fin 32 :=
  ⟨(if b1 then 2 ^ ((i.val + 2) % 5) else 0) + (if b2 then 2 ^ ((i.val + 3) % 5) else 0),
   by revert i b1 b2; decide⟩

theorem c5MkSt_bits (i : Fin 5) (b1 b2 : Bool) :
    bit5 (c5MkSt i b1 b2) ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ = b1 ∧
    bit5 (c5MkSt i b1 b2) ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ = b2 := by
  revert i b1 b2; decide

theorem c5_bit0_all (i : Fin 5) : bit5 (0 : Fin 32) i = false := by revert i; decide
theorem c5_bit31_all (i : Fin 5) : bit5 (31 : Fin 32) i = true := by revert i; decide

/-- Orbit counts for full sum, single marginal, and all 4 Janson `(i, i+2, i+3)` patterns. -/
theorem c5Count_all :
    c5Count (fun _ => true) 0 = 1 ∧ c5Count (fun _ => true) 1 = 5 ∧
    c5Count (fun _ => true) 2 = 5 ∧ c5Count (fun _ => true) 3 = 5 ∧
    c5Count (fun _ => true) 4 = 1 := by decide

theorem c5Count_marginal (i : Fin 5) :
    c5Count (fun ω => bit5 ω i) 0 = 0 ∧ c5Count (fun ω => bit5 ω i) 1 = 1 ∧
    c5Count (fun ω => bit5 ω i) 2 = 2 ∧ c5Count (fun ω => bit5 ω i) 3 = 2 ∧
    c5Count (fun ω => bit5 ω i) 4 = 1 := by revert i; decide

theorem c5Count_janson_ff (i : Fin 5) :
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    (c5Count (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2) 1 = 1 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2) 2 = 2 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2) 3 = 0 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2) 4 = 0) ∧
    (c5Count (fun ω => !bit5 ω j1 && !bit5 ω j2) 0 = 1 ∧
     c5Count (fun ω => !bit5 ω j1 && !bit5 ω j2) 1 = 3 ∧
     c5Count (fun ω => !bit5 ω j1 && !bit5 ω j2) 2 = 2 ∧
     c5Count (fun ω => !bit5 ω j1 && !bit5 ω j2) 3 = 1 ∧
     c5Count (fun ω => !bit5 ω j1 && !bit5 ω j2) 4 = 0) := by revert i; decide

theorem c5Count_janson_ft (i : Fin 5) :
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    (c5Count (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2) 1 = 0 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2) 2 = 0 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2) 3 = 1 ∧
     c5Count (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2) 4 = 0) ∧
    (c5Count (fun ω => !bit5 ω j1 && bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => !bit5 ω j1 && bit5 ω j2) 1 = 1 ∧
     c5Count (fun ω => !bit5 ω j1 && bit5 ω j2) 2 = 1 ∧
     c5Count (fun ω => !bit5 ω j1 && bit5 ω j2) 3 = 2 ∧
     c5Count (fun ω => !bit5 ω j1 && bit5 ω j2) 4 = 0) := by revert i; decide

theorem c5Count_janson_tf (i : Fin 5) :
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    (c5Count (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2) 1 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2) 2 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2) 3 = 1 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2) 4 = 0) ∧
    (c5Count (fun ω => bit5 ω j1 && !bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω j1 && !bit5 ω j2) 1 = 1 ∧
     c5Count (fun ω => bit5 ω j1 && !bit5 ω j2) 2 = 1 ∧
     c5Count (fun ω => bit5 ω j1 && !bit5 ω j2) 3 = 2 ∧
     c5Count (fun ω => bit5 ω j1 && !bit5 ω j2) 4 = 0) := by revert i; decide

theorem c5Count_janson_tt (i : Fin 5) :
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    (c5Count (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2) 1 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2) 2 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2) 3 = 0 ∧
     c5Count (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2) 4 = 1) ∧
    (c5Count (fun ω => bit5 ω j1 && bit5 ω j2) 0 = 0 ∧
     c5Count (fun ω => bit5 ω j1 && bit5 ω j2) 1 = 0 ∧
     c5Count (fun ω => bit5 ω j1 && bit5 ω j2) 2 = 1 ∧
     c5Count (fun ω => bit5 ω j1 && bit5 ω j2) 3 = 0 ∧
     c5Count (fun ω => bit5 ω j1 && bit5 ω j2) 4 = 1) := by revert i; decide

section ConcreteSeparations

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- 32-state probability value determined by the 5 cyclic-symmetric orbit masses on `C_5`. -/
def c5ProbVal (x0 x1 x2a x2n x5 : F) (ω : Fin 32) : F :=
  match c5Orbit ω with
  | 0 => x0
  | 1 => x1
  | 2 => x2a
  | 3 => x2n
  | 4 => x5
  | _ => 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Exact orbit-count decomposition of any filtered sum over `c5ProbVal`. -/
theorem sum_c5Prob_filter (x0 x1 x2a x2n x5 : F) (P : Fin 32 → Bool) :
    (∑ ω : Fin 32, if P ω then c5ProbVal x0 x1 x2a x2n x5 ω else 0) =
    (c5Count P 0 : F) * x0 + (c5Count P 1 : F) * x1 +
    (c5Count P 2 : F) * x2a + (c5Count P 3 : F) * x2n +
    (c5Count P 4 : F) * x5 := by
  have hcnt : ∀ k : ℕ, (c5Count P k : F) =
      ∑ ω : Fin 32, if P ω && (c5Orbit ω == k) then (1 : F) else 0 := by
    intro k
    dsimp only [c5Count]
    have hnd := List.nodup_finRange 32
    have hndf : ((List.finRange 32).filter fun ω => P ω && (c5Orbit ω == k)).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hndf]
    have hset : ((List.finRange 32).filter fun ω => P ω && (c5Orbit ω == k)).toFinset =
        Finset.univ.filter fun ω : Fin 32 => P ω && (c5Orbit ω == k) := by
      ext ω; simp
    rw [hset, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  rw [hcnt 0, hcnt 1, hcnt 2, hcnt 3, hcnt 4]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only [c5ProbVal]
  cases hP : P ω
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    rcases h : c5Orbit ω with _ | _ | _ | _ | _ | n <;> simp

/-- Universal 2-parameter `(p, q)` orbit masses for the cyclic-symmetric Janson Model (II)
    distribution on `C_5` over EVERY ordered field `F`. -/
def c5_x5 (p q : F) : F := p * q
def c5_x2n (p q : F) : F := p * p - p * q
def c5_x2a (p q : F) : F := q - p * q
def c5_x1 (p q : F) : F := p - (2 * c5_x2a p q + 2 * c5_x2n p q + c5_x5 p q)
def c5_x0 (p q : F) : F := 1 - (5 * c5_x1 p q + 5 * c5_x2a p q + 5 * c5_x2n p q + c5_x5 p q)

def c5Prob (p q : F) (ω : Fin 32) : F :=
  c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem c5Prob_sum_one (p q : F) : ∑ ω : Fin 32, c5Prob p q ω = 1 := by
  have h := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) (fun _ => true)
  simp only [↓reduceIte] at h
  rcases c5Count_all with ⟨h0, h1, h2, h3, h4⟩
  rw [h0, h1, h2, h3, h4] at h
  change ∑ ω : Fin 32, c5ProbVal _ _ _ _ _ ω = 1
  rw [h]; dsimp only [c5_x0]; norm_num; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem c5Prob_marginal (p q : F) (i : Fin 5) :
    (∑ ω : Fin 32, if bit5 ω i then c5Prob p q ω else 0) = p := by
  have h := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) (fun ω => bit5 ω i)
  rcases c5Count_marginal i with ⟨h0, h1, h2, h3, h4⟩
  rw [h0, h1, h2, h3, h4] at h
  change (∑ ω : Fin 32, if bit5 ω i = true then c5ProbVal _ _ _ _ _ ω else 0) = p
  rw [h]; dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5]; norm_num; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem c5Prob_janson_pattern (p q : F) (i : Fin 5) (b1 b2 : Bool) :
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    (∑ ω : Fin 32, if bit5 ω i && (bit5 ω j1 == b1) && (bit5 ω j2 == b2) then c5Prob p q ω else 0) =
    p * (∑ ω : Fin 32, if (bit5 ω j1 == b1) && (bit5 ω j2 == b2) then c5Prob p q ω else 0) := by
  intro j1 j2
  cases b1 <;> cases b2
  · have hL := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω i && !bit5 ω j1 && !bit5 ω j2)
    have hR := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => !bit5 ω j1 && !bit5 ω j2)
    rcases c5Count_janson_ff i with ⟨⟨l0, l1, l2, l3, l4⟩, ⟨r0, r1, r2, r3, r4⟩⟩
    rw [l0, l1, l2, l3, l4] at hL; rw [r0, r1, r2, r3, r4] at hR
    have hEqL : (fun ω : Fin 32 => if (bit5 ω i && (bit5 ω j1 == false) && (bit5 ω j2 == false)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω i && !bit5 ω j1 && !bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    have hEqR : (fun ω : Fin 32 => if ((bit5 ω j1 == false) && (bit5 ω j2 == false)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (!bit5 ω j1 && !bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    rw [hEqL, hEqR, hL, hR]
    dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5]; ring
  · have hL := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω i && !bit5 ω j1 && bit5 ω j2)
    have hR := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => !bit5 ω j1 && bit5 ω j2)
    rcases c5Count_janson_ft i with ⟨⟨l0, l1, l2, l3, l4⟩, ⟨r0, r1, r2, r3, r4⟩⟩
    rw [l0, l1, l2, l3, l4] at hL; rw [r0, r1, r2, r3, r4] at hR
    have hEqL : (fun ω : Fin 32 => if (bit5 ω i && (bit5 ω j1 == false) && (bit5 ω j2 == true)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω i && !bit5 ω j1 && bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    have hEqR : (fun ω : Fin 32 => if ((bit5 ω j1 == false) && (bit5 ω j2 == true)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (!bit5 ω j1 && bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    rw [hEqL, hEqR, hL, hR]
    dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5]; ring
  · have hL := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω i && bit5 ω j1 && !bit5 ω j2)
    have hR := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω j1 && !bit5 ω j2)
    rcases c5Count_janson_tf i with ⟨⟨l0, l1, l2, l3, l4⟩, ⟨r0, r1, r2, r3, r4⟩⟩
    rw [l0, l1, l2, l3, l4] at hL; rw [r0, r1, r2, r3, r4] at hR
    have hEqL : (fun ω : Fin 32 => if (bit5 ω i && (bit5 ω j1 == true) && (bit5 ω j2 == false)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω i && bit5 ω j1 && !bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    have hEqR : (fun ω : Fin 32 => if ((bit5 ω j1 == true) && (bit5 ω j2 == false)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω j1 && !bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    rw [hEqL, hEqR, hL, hR]
    dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5]; ring
  · have hL := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω i && bit5 ω j1 && bit5 ω j2)
    have hR := sum_c5Prob_filter (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q)
      (fun ω => bit5 ω j1 && bit5 ω j2)
    rcases c5Count_janson_tt i with ⟨⟨l0, l1, l2, l3, l4⟩, ⟨r0, r1, r2, r3, r4⟩⟩
    rw [l0, l1, l2, l3, l4] at hL; rw [r0, r1, r2, r3, r4] at hR
    have hEqL : (fun ω : Fin 32 => if (bit5 ω i && (bit5 ω j1 == true) && (bit5 ω j2 == true)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω i && bit5 ω j1 && bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    have hEqR : (fun ω : Fin 32 => if ((bit5 ω j1 == true) && (bit5 ω j2 == true)) = true
        then c5Prob p q ω else 0) =
        fun ω => if (bit5 ω j1 && bit5 ω j2) = true
        then c5ProbVal (c5_x0 p q) (c5_x1 p q) (c5_x2a p q) (c5_x2n p q) (c5_x5 p q) ω else 0 := by
      funext ω; simp [c5Prob]
    rw [hEqL, hEqR, hL, hR]
    dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5]; ring

/-- Construct the 32-state `ProbSpace F 32` from nonnegative orbit masses on `C_5`. -/
def mkC5ProbSpace (p q : F)
    (hx0 : 0 ≤ c5_x0 p q) (hx1 : 0 ≤ c5_x1 p q)
    (hx2a : 0 ≤ c5_x2a p q) (hx2n : 0 ≤ c5_x2n p q)
    (hx5 : 0 ≤ c5_x5 p q) : ProbSpace F 32 where
  prob := c5Prob p q
  nonneg ω := by
    dsimp only [c5Prob, c5ProbVal]
    rcases c5Orbit ω with _ | _ | _ | _ | _ | n
    · exact hx0
    · exact hx1
    · exact hx2a
    · exact hx2n
    · exact hx5
    · exact le_refl 0
  sum_one := c5Prob_sum_one p q

/-- **Full functional Janson Model (II) theorem for `c5Prob p q`** over EVERY ordered field `F`. -/
theorem c5Prob_isModel2_func (p q : F)
    (hx0 : 0 ≤ c5_x0 p q) (hx1 : 0 ≤ c5_x1 p q)
    (hx2a : 0 ≤ c5_x2a p q) (hx2n : 0 ≤ c5_x2n p q)
    (hx5 : 0 ≤ c5_x5 p q)
    (E : Fin 5 → Fin 32 → F)
    (hbin : ∀ (i : Fin 5) (ω1 ω2 : Fin 32), bit5 ω1 i = bit5 ω2 i → E i ω1 = E i ω2) :
    ∀ (A B : Fin 5 → Bool), NoEdgesBetween c5Graph A B →
      ∀ (f g : Fin 32 → F),
        (∀ ω1 ω2, (∀ i, A i = true → E i ω1 = E i ω2) → f ω1 = f ω2) →
        (∀ ω1 ω2, (∀ i, B i = true → E i ω1 = E i ω2) → g ω1 = g ω2) →
        expect (mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5) (fun ω => f ω * g ω) =
        expect (mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5) f *
        expect (mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5) g := by
  let μ := mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5
  -- Key step: if `f` depends only on `bit5 ω i` and `g` depends only on `(bit5 ω (i+2), bit5 ω (i+3))`, then `E[fg] = E[f]E[g]`!
  have hsingle_pair : ∀ (i : Fin 5) (f g : Fin 32 → F),
      (∀ ω1 ω2 : Fin 32, bit5 ω1 i = bit5 ω2 i → f ω1 = f ω2) →
      (∀ ω1 ω2 : Fin 32,
        bit5 ω1 ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ =
          bit5 ω2 ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ →
        bit5 ω1 ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ =
          bit5 ω2 ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ → g ω1 = g ω2) →
      expect μ (fun ω => f ω * g ω) = expect μ f * expect μ g := by
    intro i f g hf hg
    let j1 : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    let f0 := f (0 : Fin 32)
    let f1 := f (31 : Fin 32)
    let indI : Fin 32 → F := fun ω => if bit5 ω i then 1 else 0
    have hf_exp : ∀ ω : Fin 32, f ω = f0 + (f1 - f0) * indI ω := by
      intro ω; dsimp only [indI]
      cases hb : bit5 ω i
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        exact hf ω (0 : Fin 32) (by rw [hb, c5_bit0_all i])
      · simp only [↓reduceIte, mul_one, add_sub_cancel]
        exact hf ω (31 : Fin 32) (by rw [hb, c5_bit31_all i])
    let patInd (b1 b2 : Bool) (ω : Fin 32) : F :=
      if (bit5 ω j1 == b1) && (bit5 ω j2 == b2) then 1 else 0
    have hg_exp : ∀ ω : Fin 32,
        g ω = g (c5MkSt i false false) * patInd false false ω +
              g (c5MkSt i false true)  * patInd false true ω +
              g (c5MkSt i true false)  * patInd true false ω +
              g (c5MkSt i true true)   * patInd true true ω := by
      intro ω
      cases h1 : bit5 ω j1 <;> cases h2 : bit5 ω j2
      · have heq := hg ω (c5MkSt i false false) (by rw [h1, (c5MkSt_bits i false false).1]) (by rw [h2, (c5MkSt_bits i false false).2])
        dsimp only [patInd]; simp [h1, h2, heq]
      · have heq := hg ω (c5MkSt i false true) (by rw [h1, (c5MkSt_bits i false true).1]) (by rw [h2, (c5MkSt_bits i false true).2])
        dsimp only [patInd]; simp [h1, h2, heq]
      · have heq := hg ω (c5MkSt i true false) (by rw [h1, (c5MkSt_bits i true false).1]) (by rw [h2, (c5MkSt_bits i true false).2])
        dsimp only [patInd]; simp [h1, h2, heq]
      · have heq := hg ω (c5MkSt i true true) (by rw [h1, (c5MkSt_bits i true true).1]) (by rw [h2, (c5MkSt_bits i true true).2])
        dsimp only [patInd]; simp [h1, h2, heq]
    have hindI_exp : expect μ indI = p := by
      unfold expect; dsimp only [μ, mkC5ProbSpace, indI]
      have hL : (fun ω : Fin 32 => c5Prob p q ω * if bit5 ω i = true then 1 else 0) =
          fun ω => if bit5 ω i = true then c5Prob p q ω else 0 := by
        funext ω; cases bit5 ω i <;> simp
      rw [hL]; exact c5Prob_marginal p q i
    have hpat : ∀ b1 b2 : Bool,
        expect μ (fun ω => indI ω * patInd b1 b2 ω) = p * expect μ (patInd b1 b2) := by
      intro b1 b2; unfold expect; dsimp only [μ, mkC5ProbSpace, indI, patInd]
      have hL : (fun ω : Fin 32 => c5Prob p q ω * ((if bit5 ω i = true then 1 else 0) *
          if ((bit5 ω j1 == b1) && (bit5 ω j2 == b2)) = true then 1 else 0)) =
          fun ω => if (bit5 ω i && (bit5 ω j1 == b1) && (bit5 ω j2 == b2)) = true then c5Prob p q ω else 0 := by
        funext ω; cases bit5 ω i <;> cases (bit5 ω j1 == b1) <;> cases (bit5 ω j2 == b2) <;> simp
      have hR : (fun ω : Fin 32 => c5Prob p q ω *
          if ((bit5 ω j1 == b1) && (bit5 ω j2 == b2)) = true then 1 else 0) =
          fun ω => if ((bit5 ω j1 == b1) && (bit5 ω j2 == b2)) = true then c5Prob p q ω else 0 := by
        funext ω; cases (bit5 ω j1 == b1) <;> cases (bit5 ω j2 == b2) <;> simp
      rw [hL, hR]; exact c5Prob_janson_pattern p q i b1 b2
    have hindI_g : expect μ (fun ω => indI ω * g ω) = p * expect μ g := by
      have hmul : ∀ ω : Fin 32,
          indI ω * g ω =
            g (c5MkSt i false false) * (indI ω * patInd false false ω) +
            g (c5MkSt i false true)  * (indI ω * patInd false true ω) +
            g (c5MkSt i true false)  * (indI ω * patInd true false ω) +
            g (c5MkSt i true true)   * (indI ω * patInd true true ω) := fun ω => by
        rw [hg_exp ω]; ring
      rw [expect_congr μ hmul, expect_add, expect_add, expect_add,
          expect_const_mul, expect_const_mul, expect_const_mul, expect_const_mul,
          hpat false false, hpat false true, hpat true false, hpat true true]
      rw [expect_congr μ hg_exp, expect_add, expect_add, expect_add,
          expect_const_mul, expect_const_mul, expect_const_mul, expect_const_mul]
      ring
    have hf_e : expect μ f = f0 + (f1 - f0) * p := by
      rw [expect_congr μ hf_exp, expect_add, expect_const, expect_const_mul, hindI_exp]
    have hfg : ∀ ω : Fin 32, f ω * g ω = f0 * g ω + (f1 - f0) * (indI ω * g ω) := fun ω => by
      rw [hf_exp ω]; ring
    rw [expect_congr μ hfg, expect_add, expect_const_mul, expect_const_mul, hindI_g, hf_e]
    ring
  -- Combinatorial trichotomy on `C_5`: any `NoEdgesBetween c5Graph A B` has either `A = ∅`, `B = ∅`,
  -- `A = {i}` & `B ⊆ {i+2, i+3}`, or `B = {i}` & `A ⊆ {i+2, i+3}`!
  have hc5_decomp : ∀ (A B : Fin 5 → Bool), NoEdgesBetween c5Graph A B →
      (∀ i, A i = false) ∨
      (∀ j, B j = false) ∨
      (∃ i : Fin 5, (∀ k, A k = true → k = i) ∧
        (∀ k, B k = true → k = ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ ∨
                           k = ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
      (∃ i : Fin 5, (∀ k, B k = true → k = i) ∧
        (∀ k, A k = true → k = ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ ∨
                           k = ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)) := by
    have hdec : ∀ (A B : Fin 5 → Bool),
        (∀ i j : Fin 5, A i = true → B j = true → i ≠ j ∧ c5Adj i j = false) →
        (∀ i, A i = false) ∨
        (∀ j, B j = false) ∨
        (∃ i : Fin 5, (∀ k, A k = true → k = i) ∧
          (∀ k, B k = true → k = ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ ∨
                             k = ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)) ∨
        (∃ i : Fin 5, (∀ k, B k = true → k = i) ∧
          (∀ k, A k = true → k = ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ ∨
                             k = ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩)) := by decide
    intro A B hno
    exact hdec A B fun i j hi hj => by
      have ⟨hne, hnadj⟩ := hno i j hi hj
      exact ⟨hne, Bool.eq_false_iff.mpr hnadj⟩
  intro A B hno f g hf hg
  rcases hc5_decomp A B hno with hA0 | hB0 | ⟨i, hAi, hBi⟩ | ⟨i, hBi, hAi⟩
  · have hf_const : ∀ ω : Fin 32, f ω = f ⟨0, by omega⟩ := fun ω =>
      hf ω ⟨0, by omega⟩ fun k hk => by rw [hA0 k] at hk; exact absurd hk (by decide)
    rw [expect_congr μ (fun ω => by rw [hf_const ω]), expect_const_mul,
        expect_congr μ hf_const, expect_const]
  · have hg_const : ∀ ω : Fin 32, g ω = g ⟨0, by omega⟩ := fun ω =>
      hg ω ⟨0, by omega⟩ fun k hk => by rw [hB0 k] at hk; exact absurd hk (by decide)
    rw [expect_congr μ (fun ω => by rw [hg_const ω]), expect_mul_const,
        expect_congr μ hg_const, expect_const]
  · exact hsingle_pair i f g
      (fun ω1 ω2 h => hf ω1 ω2 fun k hk => by rw [hAi k hk]; exact hbin i ω1 ω2 h)
      (fun ω1 ω2 h1 h2 => hg ω1 ω2 fun k hk => by
        rcases hBi k hk with rfl | rfl
        · exact hbin _ ω1 ω2 h1
        · exact hbin _ ω1 ω2 h2)
  · have hswap := hsingle_pair i g f
      (fun ω1 ω2 h => hg ω1 ω2 fun k hk => by rw [hBi k hk]; exact hbin i ω1 ω2 h)
      (fun ω1 ω2 h1 h2 => hf ω1 ω2 fun k hk => by
        rcases hAi k hk with rfl | rfl
        · exact hbin _ ω1 ω2 h1
        · exact hbin _ ω1 ω2 h2)
    rw [expect_congr μ (fun ω => mul_comm (f ω) (g ω)), hswap, mul_comm]

/-- Nonnegativity of all 5 orbit masses on `C_5` at `q = p / 3` whenever `0 ≤ p` and `3 p ≤ 1`. -/
theorem c5_q3_nonneg (p : F) (hp_nn : 0 ≤ p) (h3p : 3 * p ≤ 1) :
    let q := p * (3 : F)⁻¹
    0 ≤ c5_x0 p q ∧ 0 ≤ c5_x1 p q ∧ 0 ≤ c5_x2a p q ∧ 0 ≤ c5_x2n p q ∧ 0 ≤ c5_x5 p q := by
  intro q
  have h3_ne : (3 : F) ≠ 0 := by norm_num
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hp_le1 : p ≤ 1 := by linarith
  have hx5 : 0 ≤ c5_x5 p q := mul_nonneg hp_nn hq_nn
  have hx2n : 0 ≤ c5_x2n p q := by
    have heq : c5_x2n p q = p * (p - q) := by dsimp only [c5_x2n]; ring
    have hge : 0 ≤ p - q := by
      dsimp only [q]
      have h1 : 3 * (p - p * (3 : F)⁻¹) = 2 * p := by field_simp [h3_ne]; ring
      linarith
    rw [heq]; exact mul_nonneg hp_nn hge
  have hx2a : 0 ≤ c5_x2a p q := by
    have heq : c5_x2a p q = q * (1 - p) := by dsimp only [c5_x2a]; ring
    rw [heq]; exact mul_nonneg hq_nn (by linarith)
  have hx1 : 0 ≤ c5_x1 p q := by
    have h3 : 3 * c5_x1 p q = p * (1 - 3 * p) := by
      dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5, q]; field_simp [h3_ne]; ring
    have hnn : 0 ≤ p * (1 - 3 * p) := mul_nonneg hp_nn (by linarith)
    linarith
  have hx0 : 0 ≤ c5_x0 p q := by
    have h3 : 3 * c5_x0 p q = (1 - 3 * p) * (3 - 3 * p) + 2 * p := by
      dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5, q]; field_simp [h3_ne]; ring
    have hnn : 0 ≤ (1 - 3 * p) * (3 - 3 * p) + 2 * p := by
      have h1 : 0 ≤ (1 - 3 * p) * (3 - 3 * p) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  exact ⟨hx0, hx1, hx2a, hx2n, hx5⟩

/-- **Theorem 6 (`c5_model2_exact_separation_and_equality`, M6)**:
    Over EVERY ordered field `F`:
    1. At `α = (1/2, …, 1/2) ∈ QSTAB(C_5) \ STAB(C_5)`, for every `m ≥ 4` the 32-state Janson
       Model (II) family satisfies full functional `IsModel2 c5Graph` and attains exact
       `E[∏_{i < 5} r_i] = m / 3` (achieving `4 / 3 > 1` at `m = 4`);
    2. For EVERY rational `a / D` (`D ≥ 1`) violating the odd-hole facet `∑ a_i ≤ 2 D`,
       for every `m ≥ 4` the 32-state Model (II) family satisfies `E[∏ r_i^{a_i}] ≥ (1/3) m^(∑ a_i - 2D)`
       (proving exact facet equality `E_mon^(II)(C_5) = STAB(C_5)`). -/
theorem c5_model2_exact_separation_and_equality :
    (∀ (m : ℕ), 4 ≤ m →
      ∃ (μ : ProbSpace F 32) (r : Fin 5 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 2) = 1) ∧
        IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 2) ∧
        expect μ (fun ω => ∏ i : Fin 5, r i ω) = (m : F) * (3 : F)⁻¹) ∧
    (1 : F) < 4 * (3 : F)⁻¹ ∧
    (∀ (D : ℕ), 1 ≤ D → ∀ (a : Fin 5 → ℕ), 2 * D < ∑ i : Fin 5, a i →
      ∀ (m : ℕ), 4 ≤ m →
        ∃ (μ : ProbSpace F 32) (r : Fin 5 → Fin 32 → F),
          (∀ i ω, 0 ≤ r i ω) ∧
          (∀ i, expect μ (fun ω => (r i ω) ^ D) = 1) ∧
          IsModel2 c5Graph μ (fun i ω => (r i ω) ^ D) ∧
          (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D) ≤
            expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ (a i))) := by
  have hgen : ∀ (D : ℕ) (hD : 1 ≤ D) (a : Fin 5 → ℕ) (hsep : 2 * D < ∑ i : Fin 5, a i)
      (m : ℕ) (hm : 4 ≤ m),
      ∃ (μ : ProbSpace F 32) (r : Fin 5 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ D) = 1) ∧
        IsModel2 c5Graph μ (fun i ω => (r i ω) ^ D) ∧
        ((∀ i, 1 ≤ a i) →
          expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ (a i)) =
          (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D)) ∧
        (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D) ≤
          expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ (a i)) := by
    intro D hD a hsep m hm
    have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
    have hmD_pos : (0 : F) < (m : F) ^ D := pow_pos hm_pos D
    have hmD_ne : (m : F) ^ D ≠ 0 := ne_of_gt hmD_pos
    let p : F := ((m : F) ^ D)⁻¹
    let q : F := p * (3 : F)⁻¹
    have hp_nn : 0 ≤ p := le_of_lt (inv_pos.mpr hmD_pos)
    have hm_ge1 : (1 : F) ≤ (m : F) := by exact_mod_cast (by omega : 1 ≤ m)
    have hmD_ge_m : (m : F) ≤ (m : F) ^ D := by
      simpa only [pow_one] using pow_le_pow_right₀ hm_ge1 hD
    have h3p : 3 * p ≤ 1 := by
      have h3_le_m : (3 : F) ≤ (m : F) := by exact_mod_cast (by omega : 3 ≤ m)
      have h1 : (3 : F) ≤ (m : F) ^ D := le_trans h3_le_m hmD_ge_m
      have h2 := mul_le_mul_of_nonneg_right h1 hp_nn
      dsimp only [p] at h2 ⊢
      rwa [mul_inv_cancel₀ hmD_ne] at h2
    obtain ⟨hx0, hx1, hx2a, hx2n, hx5⟩ := c5_q3_nonneg p hp_nn h3p
    let μ : ProbSpace F 32 := mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5
    let r : Fin 5 → Fin 32 → F := fun i ω => if bit5 ω i then (m : F) else 0
    have hr_nn : ∀ i ω, 0 ≤ r i ω := fun i ω => by dsimp only [r]; split <;> positivity
    have he_one : ∀ i : Fin 5, expect μ (fun ω => (r i ω) ^ D) = 1 := by
      intro i; unfold expect; dsimp only [μ, mkC5ProbSpace, r]
      have hterm : (fun ω : Fin 32 => c5Prob p q ω * (if bit5 ω i = true then (m : F) else 0) ^ D) =
          fun ω => (if bit5 ω i = true then c5Prob p q ω else 0) * (m : F) ^ D := by
        funext ω; cases bit5 ω i <;> simp [zero_pow (by omega : D ≠ 0)]
      rw [hterm, ← Finset.sum_mul, c5Prob_marginal p q i]
      dsimp only [p]; exact inv_mul_cancel₀ hmD_ne
    have hm2 : IsModel2 c5Graph μ (fun i ω => (r i ω) ^ D) :=
      ⟨⟨fun i ω => pow_nonneg (hr_nn i ω) D, fun i => le_of_eq (he_one i)⟩,
       c5Prob_isModel2_func p q hx0 hx1 hx2a hx2n hx5 (fun i ω => (r i ω) ^ D)
         (fun i ω1 ω2 h => by dsimp only [r]; rw [h])⟩
    have hprod31 : (∏ i : Fin 5, (r i (31 : Fin 32)) ^ (a i)) = (m : F) ^ (∑ i : Fin 5, a i) := by
      have hterm : ∀ i : Fin 5, (r i (31 : Fin 32)) ^ (a i) = (m : F) ^ (a i) := fun i => by
        dsimp only [r]; rw [c5_bit31_all i]; simp
      simp only [hterm]; rw [Finset.prod_pow_eq_pow_sum]
    have h31_val : μ.prob (31 : Fin 32) * (∏ i : Fin 5, (r i (31 : Fin 32)) ^ (a i)) =
        (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D) := by
      rw [hprod31]
      have hprob31 : μ.prob (31 : Fin 32) = p * q := rfl
      rw [hprob31]
      have hsplit : ∑ i : Fin 5, a i = 2 * D + ((∑ i : Fin 5, a i) - 2 * D) :=
        (Nat.add_sub_cancel' (Nat.le_of_lt hsep)).symm
      conv_lhs => rw [hsplit, pow_add]
      dsimp only [q, p]
      have h2D : (m : F) ^ (2 * D) = (m : F) ^ D * (m : F) ^ D := by rw [two_mul, pow_add]
      rw [h2D]
      field_simp [hmD_ne]
    have hge : (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D) ≤
        expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ (a i)) := by
      rw [← h31_val]
      exact Finset.single_le_sum (fun ω _ => mul_nonneg (μ.nonneg ω)
        (Finset.prod_nonneg fun i _ => pow_nonneg (hr_nn i ω) (a i))) (Finset.mem_univ _)
    have heq_pos : (∀ i, 1 ≤ a i) →
        expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ (a i)) =
        (3 : F)⁻¹ * (m : F) ^ ((∑ i : Fin 5, a i) - 2 * D) := by
      intro hpos
      rw [← h31_val]; unfold expect
      refine Finset.sum_eq_single (31 : Fin 32) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro ω _ hne
      have hex0 : ∃ i : Fin 5, bit5 ω i = false := by
        have hdec : ∀ w : Fin 32, w ≠ (31 : Fin 32) → ∃ i : Fin 5, bit5 w i = false := by decide
        exact hdec ω hne
      rcases hex0 with ⟨i0, hi0⟩
      have hprod0 : (∏ i : Fin 5, (r i ω) ^ (a i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0)
          (by dsimp only [r]; rw [hi0]; simp [zero_pow (by have := hpos i0; omega : a i0 ≠ 0)])
      dsimp only; rw [hprod0, mul_zero]
    exact ⟨μ, r, hr_nn, he_one, hm2, heq_pos, hge⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨μ, r, hr_nn, he_one, hm2, heq_pos, _⟩ :=
      hgen 2 (by omega) (fun _ => 1) (by decide) m hm
    have hsum1 : expect μ (fun ω => ∏ i : Fin 5, r i ω) = (m : F) * (3 : F)⁻¹ := by
      have h1 := heq_pos (fun _ => le_refl 1)
      simp only [pow_one] at h1
      have h5 : (∑ _ : Fin 5, (1 : ℕ)) - 2 * 2 = 1 := by decide
      rw [h5, pow_one] at h1
      rw [h1, mul_comm]
    exact ⟨μ, r, hr_nn, he_one, hm2, hsum1⟩
  · have h3_pos : (0 : F) < 3 := by norm_num
    have h3_ne : (3 : F) ≠ 0 := ne_of_gt h3_pos
    have h1 : (1 : F) * 3 < (4 * (3 : F)⁻¹) * 3 := by
      rw [mul_assoc, inv_mul_cancel₀ h3_ne, mul_one]; norm_num
    exact lt_of_mul_lt_mul_right h1 (le_of_lt h3_pos)
  · intro D hD a hsep m hm
    obtain ⟨μ, r, hr_nn, he_one, hm2, _, hge⟩ := hgen D hD a hsep m hm
    exact ⟨μ, r, hr_nn, he_one, hm2, hge⟩

/-- Nonnegativity of all 5 orbit masses on `C_5` at `q = p / 8` whenever `0 ≤ p` and `5 p ≤ 1`. -/
theorem c5_q8_nonneg (p : F) (hp_nn : 0 ≤ p) (h5p : 5 * p ≤ 1) :
    let q := p * (8 : F)⁻¹
    0 ≤ c5_x0 p q ∧ 0 ≤ c5_x1 p q ∧ 0 ≤ c5_x2a p q ∧ 0 ≤ c5_x2n p q ∧ 0 ≤ c5_x5 p q := by
  intro q
  have h8_ne : (8 : F) ≠ 0 := by norm_num
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hp_le1 : p ≤ 1 := by linarith
  have hx5 : 0 ≤ c5_x5 p q := mul_nonneg hp_nn hq_nn
  have hx2n : 0 ≤ c5_x2n p q := by
    have heq : c5_x2n p q = p * (p - q) := by dsimp only [c5_x2n]; ring
    have hge : 0 ≤ p - q := by
      dsimp only [q]
      have h1 : 8 * (p - p * (8 : F)⁻¹) = 7 * p := by field_simp [h8_ne]; ring
      linarith
    rw [heq]; exact mul_nonneg hp_nn hge
  have hx2a : 0 ≤ c5_x2a p q := by
    have heq : c5_x2a p q = q * (1 - p) := by dsimp only [c5_x2a]; ring
    rw [heq]; exact mul_nonneg hq_nn (by linarith)
  have hx1 : 0 ≤ c5_x1 p q := by
    have h8 : 8 * c5_x1 p q = p * (6 - 13 * p) := by
      dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5, q]; field_simp [h8_ne]; ring
    have hnn : 0 ≤ p * (6 - 13 * p) := mul_nonneg hp_nn (by linarith)
    linarith
  have hx0 : 0 ≤ c5_x0 p q := by
    have h8 : 8 * c5_x0 p q = 8 - 35 * p + 34 * p * p := by
      dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5, q]; field_simp [h8_ne]; ring
    have hnn : 0 ≤ 8 - 35 * p + 34 * p * p := by nlinarith
    linarith
  exact ⟨hx0, hx1, hx2a, hx2n, hx5⟩

/-- **Theorem 7 (`w5_nonrank_facet_model1_and_model2_separation`, M7)**:
    On the 5-wheel `W_5` at `α = (1/3, …, 1/3)` over EVERY ordered field `F`:
    1. All 63 nonempty subset rank inequalities `|S| ≤ 3 α(W_5[S])` hold (`w5RankWitness_spec`);
    2. The non-rank wheel facet `2 α_0 + ∑_{i=1}^5 α_i ≤ 2` is valid on all independent sets of `W_5`
       (and violated by `α = (1/3, …, 1/3)` since `7 / 3 > 2`);
    3. An explicit 7-state Model (I) family (`m ≥ 2`) attains exact `E[∏_{i=0}^5 r_i] = m`;
    4. An explicit 32-state full functional Janson Model (II) family (`m ≥ 5`, attaching
       `r_0 = 2 m^2 ∏_{i=1}^5 X_i` to the `C_5` rim with `p = m^{-3}, q = p / 8`) satisfies
       `IsModel2 w5Graph` and attains exact `E[∏_{i=0}^5 r_i] = m / 4` (`5 / 4 > 1` at `m = 5`). -/
theorem w5_nonrank_facet_model1_and_model2_separation :
    (∀ S : Fin 64, S.val ≠ 0 →
      ∃ I : Fin 64, isSubMask6 I S = true ∧ isIndepMaskW5 I = true ∧
        maskCard6 S ≤ 3 * maskCard6 I) ∧
    (∀ I : Fin 64, isIndepMaskW5 I = true → w5WheelWeight I ≤ 2) ∧
    (∀ (m : ℕ), 2 ≤ m →
      ∃ (μ : ProbSpace F 7) (r : Fin 6 → Fin 7 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 3) = 1) ∧
        IsModel1 w5Graph μ (fun i ω => (r i ω) ^ 3) ∧
        expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F)) ∧
    (∀ (m : ℕ), 5 ≤ m →
      ∃ (μ : ProbSpace F 32) (r : Fin 6 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 3) = 1) ∧
        IsModel2 w5Graph μ (fun i ω => (r i ω) ^ 3) ∧
        expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F) * (4 : F)⁻¹) ∧
    (1 : F) < 5 * (4 : F)⁻¹ := by
  have hrank : ∀ S : Fin 64, S.val ≠ 0 →
      ∃ I : Fin 64, isSubMask6 I S = true ∧ isIndepMaskW5 I = true ∧
        maskCard6 S ≤ 3 * maskCard6 I :=
    fun S hS => ⟨w5RankWitness S, w5RankWitness_spec S hS⟩
  have hwheel : ∀ I : Fin 64, isIndepMaskW5 I = true → w5WheelWeight I ≤ 2 := by decide
  -- Part 3: Explicit 7-state Model (I) family on `W_5` (`m ≥ 2`)!
  -- States `0..6`: `prob 6 = m^{-6}`, `prob k = m^{-3} - m^{-6}` (`k = 1..5`), `prob 0 = 1 - 5 m^{-3} + 4 m^{-6}`;
  -- Wait: for `m = 2`, `5 m^{-3} = 5/8 ≤ 1`! Check `r_0 = m^2 1_{ω=6}`, `r_i = m 1_{ω ∈ {i, 6}}` (`i = 1..5`)!
  -- Wait: for non-adjacent rim pairs `{i, j}`, `E[E_i E_j] = prob 6 * m^6 = 1 = E[E_i] E[E_j]`!!
  have hm1_w5 : ∀ (m : ℕ), 2 ≤ m →
      ∃ (μ : ProbSpace F 7) (r : Fin 6 → Fin 7 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 3) = 1) ∧
        IsModel1 w5Graph μ (fun i ω => (r i ω) ^ 3) ∧
        expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F) := by
    intro m hm
    have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
    have hm3_pos : (0 : F) < (m : F) ^ 3 := pow_pos hm_pos 3
    have hm3_ne : (m : F) ^ 3 ≠ 0 := ne_of_gt hm3_pos
    let p : F := ((m : F) ^ 3)⁻¹
    have hp_pos : 0 < p := inv_pos.mpr hm3_pos
    have hp_nn : 0 ≤ p := le_of_lt hp_pos
    have h8p : 8 * p ≤ 1 := by
      have hm_ge2 : (2 : F) ≤ (m : F) := by exact_mod_cast hm
      have h8_le : (8 : F) ≤ (m : F) ^ 3 := by nlinarith [sq_nonneg ((m : F) - 2)]
      have h1 := mul_le_mul_of_nonneg_right h8_le hp_nn
      dsimp only [p] at h1 ⊢
      rwa [mul_inv_cancel₀ hm3_ne] at h1
    let prob7 : Fin 7 → F := fun ω =>
      if ω.val = 6 then p * p
      else if ω.val = 0 then 1 - 5 * p + 4 * p * p
      else p - p * p
    have hprob7_nn : ∀ ω : Fin 7, 0 ≤ prob7 ω := by
      intro ω; dsimp only [prob7]
      split
      · positivity
      · split
        · nlinarith
        · nlinarith
    have hprob7_sum : ∑ ω : Fin 7, prob7 ω = 1 := by
      rw [Fin.sum_univ_seven]; simp [prob7]; ring
    let μ : ProbSpace F 7 := ⟨prob7, hprob7_nn, hprob7_sum⟩
    let r : Fin 6 → Fin 7 → F := fun i ω =>
      if i.val = 0 then (if ω.val = 6 then (m : F) ^ 2 else 0)
      else (if ω.val = i.val ∨ ω.val = 6 then (m : F) else 0)
    have hr_nn : ∀ i ω, 0 ≤ r i ω := fun i ω => by
      dsimp only [r]; split <;> (split <;> positivity)
    have he_one : ∀ i : Fin 6, expect μ (fun ω => (r i ω) ^ 3) = 1 := by
      intro i; unfold expect; rw [Fin.sum_univ_seven]
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        simp only [μ, prob7, r, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, p]
        norm_num
        field_simp [hm_ne]
      | 1 | 2 | 3 | 4 | 5 =>
        simp only [μ, prob7, r, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, p]
        norm_num
        field_simp [hm_ne]; ring
    -- Any independent set `I` of `W_5` has size `≤ 2`; if `I = ∅` or `{i}` or `{i, j}` (`1 ≤ i < j ≤ 5`), `E[∏_{i ∈ I} r_i^3] = 1`!
    have hm1 : IsModel1 w5Graph μ (fun i ω => (r i ω) ^ 3) := by
      refine ⟨⟨fun i ω => pow_nonneg (hr_nn i ω) 3, fun i => le_of_eq (he_one i)⟩, fun I hI => ?_⟩
      have hRHS : (∏ i : Fin 6, if I i = true then expect μ (fun ω => (r i ω) ^ 3) else 1) = 1 :=
        Finset.prod_eq_one fun i _ => by cases I i <;> simp [he_one i]
      rw [hRHS]
      -- Classify independent sets of `W_5`: `I = ∅`, `I = {i}`, or `I = {i, j}` (`i ≠ j`, `i ≥ 1, j ≥ 1`)!
      have hclass : (∀ i : Fin 6, I i = false) ∨
          (∃ i : Fin 6, ∀ k : Fin 6, I k = true ↔ k = i) ∨
          (∃ i j : Fin 6, i ≠ j ∧ 1 ≤ i.val ∧ 1 ≤ j.val ∧
            ∀ k : Fin 6, I k = true ↔ k = i ∨ k = j) := by
        have hdec : ∀ (J : Fin 6 → Bool),
            (∀ a b : Fin 6, J a = true → J b = true → w5Adj a b = false) →
            (∀ i : Fin 6, J i = false) ∨
            (∃ i : Fin 6, ∀ k : Fin 6, J k = true ↔ k = i) ∨
            (∃ i j : Fin 6, i ≠ j ∧ 1 ≤ i.val ∧ 1 ≤ j.val ∧
              ∀ k : Fin 6, J k = true ↔ k = i ∨ k = j) := by decide
        exact hdec I fun a b ha hb => Bool.eq_false_iff.mpr (hI a b ha hb)
      rcases hclass with h0 | ⟨i, h1⟩ | ⟨i, j, hij, hi1, hj1, h2⟩
      · have hprod1 : ∀ ω : Fin 7, (∏ k : Fin 6, if I k = true then (r k ω) ^ 3 else 1) = 1 :=
          fun ω => Finset.prod_eq_one fun k _ => by rw [h0 k]; simp
        rw [expect_congr μ hprod1, expect_const]
      · have hprod1 : ∀ ω : Fin 7, (∏ k : Fin 6, if I k = true then (r k ω) ^ 3 else 1) = (r i ω) ^ 3 := by
          intro ω
          rw [Finset.prod_eq_single i]
          · simp [(h1 i).mpr rfl]
          · intro k _ hki
            have hkf : I k = false := Bool.eq_false_iff.mpr fun ht => hki ((h1 k).mp ht)
            simp [hkf]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [expect_congr μ hprod1, he_one i]
      · have hprod2 : ∀ ω : Fin 7,
            (∏ k : Fin 6, if I k = true then (r k ω) ^ 3 else 1) =
            if ω.val = 6 then (m : F) ^ 6 else 0 := by
          intro ω
          have hpair : (∏ k : Fin 6, if I k = true then (r k ω) ^ 3 else 1) = (r i ω) ^ 3 * (r j ω) ^ 3 := by
            have hset : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.prod_subset hset]
            · rw [Finset.prod_pair hij]
              simp only [(h2 i).mpr (Or.inl rfl), (h2 j).mpr (Or.inr rfl), ↓reduceIte]
            · intro k _ hkn
              have hkf : I k = false := Bool.eq_false_iff.mpr fun ht => by
                rcases (h2 k).mp ht with rfl | rfl <;> simp at hkn
              simp [hkf]
          rw [hpair]
          dsimp only [r]
          have hi0 : i.val ≠ 0 := by omega
          have hj0 : j.val ≠ 0 := by omega
          simp only [hi0, hj0, ↓reduceIte]
          by_cases h6 : ω.val = 6
          · simp only [h6, or_true, ↓reduceIte]; ring
          · simp only [h6, or_false, ↓reduceIte]
            by_cases hwi : ω.val = i.val
            · have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
              simp [hwi, hijv]
            · simp [hwi]
        rw [expect_congr μ hprod2]
        unfold expect; rw [Fin.sum_univ_seven]
        simp only [μ, prob7, Fin.isValue, p]
        norm_num
        field_simp [hm_ne]
    have hprod_exp : expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F) := by
      have hterm : ∀ ω : Fin 7, (∏ i : Fin 6, r i ω) = if ω.val = 6 then (m : F) ^ 7 else 0 := by
        intro ω
        by_cases h6 : ω.val = 6
        · simp only [h6, ↓reduceIte]
          rw [Fin.prod_univ_six]
          simp [r, h6]; ring
        · simp only [h6, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6)) (by simp [r, h6])
      rw [expect_congr μ hterm]
      unfold expect; rw [Fin.sum_univ_seven]
      simp only [μ, prob7, Fin.isValue, p]
      norm_num
      field_simp [hm_ne]
    exact ⟨μ, r, hr_nn, he_one, hm1, hprod_exp⟩
  -- Part 4: Explicit 32-state full functional Janson Model (II) family on `W_5` (`m ≥ 5`)!
  have hm2_w5 : ∀ (m : ℕ), 5 ≤ m →
      ∃ (μ : ProbSpace F 32) (r : Fin 6 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 3) = 1) ∧
        IsModel2 w5Graph μ (fun i ω => (r i ω) ^ 3) ∧
        expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F) * (4 : F)⁻¹ := by
    intro m hm
    have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
    have hm3_pos : (0 : F) < (m : F) ^ 3 := pow_pos hm_pos 3
    have hm3_ne : (m : F) ^ 3 ≠ 0 := ne_of_gt hm3_pos
    let p : F := ((m : F) ^ 3)⁻¹
    let q : F := p * (8 : F)⁻¹
    have hp_nn : 0 ≤ p := le_of_lt (inv_pos.mpr hm3_pos)
    have h5p : 5 * p ≤ 1 := by
      have hm_ge5 : (5 : F) ≤ (m : F) := by exact_mod_cast hm
      have h5_le : (5 : F) ≤ (m : F) ^ 3 := by nlinarith [sq_nonneg ((m : F) - 1)]
      have h1 := mul_le_mul_of_nonneg_right h5_le hp_nn
      dsimp only [p] at h1 ⊢
      rwa [mul_inv_cancel₀ hm3_ne] at h1
    obtain ⟨hx0, hx1, hx2a, hx2n, hx5⟩ := c5_q8_nonneg p hp_nn h5p
    let μ : ProbSpace F 32 := mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5
    let r : Fin 6 → Fin 32 → F := fun i ω =>
      if h0 : i.val = 0 then (if ω.val = 31 then 2 * (m : F) ^ 2 else 0)
      else (if bit5 ω ⟨i.val - 1, by omega⟩ then (m : F) else 0)
    have hr_nn : ∀ i ω, 0 ≤ r i ω := fun i ω => by
      dsimp only [r]; split <;> (split <;> positivity)
    have he_one : ∀ i : Fin 6, expect μ (fun ω => (r i ω) ^ 3) = 1 := by
      intro i
      by_cases h0 : i.val = 0
      · unfold expect; dsimp only [μ, mkC5ProbSpace, r]
        rw [Finset.sum_eq_single ⟨31, by omega⟩]
        · simp only [h0, ↓reduceDIte, ↓reduceIte]
          have hprob31 : c5Prob p q ⟨31, by omega⟩ = p * q := rfl
          rw [hprob31]; dsimp only [q, p]; field_simp [hm_ne]; ring
        · intro ω _ hne
          have hv : ω.val ≠ 31 := fun e => hne (Fin.ext e)
          simp [h0, hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · unfold expect; dsimp only [μ, mkC5ProbSpace, r]
        let j : Fin 5 := ⟨i.val - 1, by omega⟩
        have hterm : (fun ω : Fin 32 => c5Prob p q ω *
            (if h0' : i.val = 0 then if ω.val = 31 then 2 * (m : F) ^ 2 else 0
             else if bit5 ω ⟨i.val - 1, by omega⟩ = true then (m : F) else 0) ^ 3) =
            fun ω => (if bit5 ω j = true then c5Prob p q ω else 0) * (m : F) ^ 3 := by
          funext ω; simp only [h0, ↓reduceDIte]; cases bit5 ω j <;> simp
        rw [hterm, ← Finset.sum_mul, c5Prob_marginal p q j]
        dsimp only [p]; exact inv_mul_cancel₀ hm3_ne
    -- Full functional `IsModel2 w5Graph`: if `A` and `B` are both nonempty with `NoEdgesBetween w5Graph A B`,
    -- then NEITHER contains hub `0`, so `A, B` restrict to `C_5` and inherit `c5Prob_isModel2_func`!
    have hm2 : IsModel2 w5Graph μ (fun i ω => (r i ω) ^ 3) := by
      refine ⟨⟨fun i ω => pow_nonneg (hr_nn i ω) 3, fun i => le_of_eq (he_one i)⟩, ?_⟩
      intro A B hno f g hf hg
      by_cases hA0 : ∀ i : Fin 6, A i = false
      · have hf_const : ∀ ω : Fin 32, f ω = f ⟨0, by omega⟩ := fun ω =>
          hf ω ⟨0, by omega⟩ fun k hk => by rw [hA0 k] at hk; exact absurd hk (by decide)
        rw [expect_congr μ (fun ω => by rw [hf_const ω]), expect_const_mul,
            expect_congr μ hf_const, expect_const]
      · by_cases hB0 : ∀ j : Fin 6, B j = false
        · have hg_const : ∀ ω : Fin 32, g ω = g ⟨0, by omega⟩ := fun ω =>
            hg ω ⟨0, by omega⟩ fun k hk => by rw [hB0 k] at hk; exact absurd hk (by decide)
          rw [expect_congr μ (fun ω => by rw [hg_const ω]), expect_mul_const,
              expect_congr μ hg_const, expect_const]
        · push Not at hA0 hB0
          rcases hA0 with ⟨iA, hiA⟩; rcases hB0 with ⟨jB, hjB⟩
          have hiAt : A iA = true := Bool.eq_true_of_not_eq_false hiA
          have hjBt : B jB = true := Bool.eq_true_of_not_eq_false hjB
          -- Hub `0` cannot belong to `A` (since `jB ∈ B` would either equal `0` or be adjacent to `0`) nor to `B`!
          have hA_no0 : A (0 : Fin 6) = false := by
            by_contra h0t
            have h0 : A (0 : Fin 6) = true := Bool.eq_true_of_not_eq_false h0t
            have ⟨hne, hnadj⟩ := hno (0 : Fin 6) jB h0 hjBt
            have hadj : w5Graph.Adj (0 : Fin 6) jB := by
              change w5Adj (0 : Fin 6) jB = true
              have hdec : ∀ j : Fin 6, j ≠ (0 : Fin 6) → w5Adj (0 : Fin 6) j = true := by decide
              exact hdec jB hne.symm
            exact hnadj hadj
          have hB_no0 : B (0 : Fin 6) = false := by
            by_contra h0t
            have h0 : B (0 : Fin 6) = true := Bool.eq_true_of_not_eq_false h0t
            have ⟨hne, hnadj⟩ := hno iA (0 : Fin 6) hiAt h0
            have hadj : w5Graph.Adj iA (0 : Fin 6) := by
              change w5Adj iA (0 : Fin 6) = true
              have hdec : ∀ i : Fin 6, i ≠ (0 : Fin 6) → w5Adj i (0 : Fin 6) = true := by decide
              exact hdec iA hne
            exact hnadj hadj
          let A5 : Fin 5 → Bool := fun u => A ⟨u.val + 1, by omega⟩
          let B5 : Fin 5 → Bool := fun v => B ⟨v.val + 1, by omega⟩
          have hno5 : NoEdgesBetween c5Graph A5 B5 := by
            intro u v hu hv
            have ⟨hne, hnadj⟩ := hno ⟨u.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ hu hv
            refine ⟨fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp at this ⊢; omega)), ?_⟩
            intro hadj
            apply hnadj
            change w5Adj ⟨u.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ = true
            rw [w5Adj_rim u v]; exact hadj
          let E5 : Fin 5 → Fin 32 → F := fun u ω => (r ⟨u.val + 1, by omega⟩ ω) ^ 3
          exact c5Prob_isModel2_func p q hx0 hx1 hx2a hx2n hx5 E5
            (fun u ω1 ω2 h => by
              dsimp only [E5, r]
              have hne0 : u.val + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceDIte]
              have hsub : (⟨u.val + 1 - 1, by omega⟩ : Fin 5) = u := Fin.ext (by simp)
              rw [hsub, h])
            A5 B5 hno5 f g
            (fun ω1 ω2 h => hf ω1 ω2 fun k hk => by
              by_cases hk0 : k.val = 0
              · have hk_eq : k = (0 : Fin 6) := Fin.ext hk0
                rw [hk_eq, hA_no0] at hk; exact absurd hk (by decide)
              · let u : Fin 5 := ⟨k.val - 1, by omega⟩
                have hk_eq : k = ⟨u.val + 1, by omega⟩ := Fin.ext (by dsimp [u]; omega)
                rw [hk_eq] at hk ⊢
                exact h u hk)
            (fun ω1 ω2 h => hg ω1 ω2 fun k hk => by
              by_cases hk0 : k.val = 0
              · have hk_eq : k = (0 : Fin 6) := Fin.ext hk0
                rw [hk_eq, hB_no0] at hk; exact absurd hk (by decide)
              · let v : Fin 5 := ⟨k.val - 1, by omega⟩
                have hk_eq : k = ⟨v.val + 1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
                rw [hk_eq] at hk ⊢
                exact h v hk)
    have hprod_exp : expect μ (fun ω => ∏ i : Fin 6, r i ω) = (m : F) * (4 : F)⁻¹ := by
      unfold expect; dsimp only [μ, mkC5ProbSpace]
      rw [Finset.sum_eq_single (31 : Fin 32)]
      · have hprob31 : c5Prob p q (31 : Fin 32) = p * q := rfl
        rw [hprob31, Fin.prod_univ_six]
        have hbits : ∀ k : Fin 5, bit5 (31 : Fin 32) k = true := c5_bit31_all
        simp only [r, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, ↓reduceDIte, ↓reduceIte, hbits]
        norm_num
        dsimp only [q, p]; field_simp [hm_ne]; ring
      · intro ω _ hne
        have hv : ω.val ≠ 31 := fun e => hne (Fin.ext e)
        have h0 : (∏ i : Fin 6, r i ω) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 6)) (by simp [r, hv])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨μ, r, hr_nn, he_one, hm2, hprod_exp⟩
  have h54 : (1 : F) < 5 * (4 : F)⁻¹ := by
    have h4_pos : (0 : F) < 4 := by norm_num
    have h4_ne : (4 : F) ≠ 0 := ne_of_gt h4_pos
    have h1 : (1 : F) * 4 < (5 * (4 : F)⁻¹) * 4 := by
      rw [mul_assoc, inv_mul_cancel₀ h4_ne, mul_one]; norm_num
    exact lt_of_mul_lt_mul_right h1 (le_of_lt h4_pos)
  exact ⟨hrank, hwheel, hm1_w5, hm2_w5, h54⟩

/-- **Theorem 8 (`c4_perfect_collapse_and_c5_stab_boundary`, M8)**:
    Over EVERY ordered field `F`:
    1. On the perfect graph `C_4`, `(1/2, 1/2, 1/2, 1/2) ∈ STAB(C_4)`, so `E[∏_{i<4} r_i] ≤ 1`
       holds even under the weakest Model (I) (three-model perfect collapse);
    2. On `C_5`, `(2/5, …, 2/5) ∈ STAB(C_5)`, and for every `m ≥ 2` the 32-state Janson Model (II)
       family at `D = 5, p = m^{-5}, q = p / 3` stays bounded at exact constant `1 / 3 ≤ 1`. -/
theorem c4_perfect_collapse_and_c5_stab_boundary :
    InSTAB c4Graph 2 (fun _ => 1) ∧
    (∀ {M : ℕ} (μ : ProbSpace F M) (r : Fin 4 → Fin M → F),
      (∀ i ω, 0 ≤ r i ω) →
      IsModel1 c4Graph μ (fun i ω => (r i ω) ^ 2) →
      expect μ (fun ω => ∏ i : Fin 4, r i ω) ≤ 1) ∧
    InSTAB c5Graph 5 (fun _ => 2) ∧
    (∀ (m : ℕ), 2 ≤ m →
      ∃ (μ : ProbSpace F 32) (r : Fin 5 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 5) = 1) ∧
        IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 5) ∧
        expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ 2) = (3 : F)⁻¹ ∧
        (3 : F)⁻¹ ≤ 1) := by
  have hc4_stab : InSTAB c4Graph 2 (fun _ => 1) := by
    refine ⟨by omega, 2, fun l i => (i.val % 2 == l.val), fun _ => 1, ?_, by decide, ?_⟩
    · intro l i j hi hj hadj
      change c4Adj i j = true at hadj
      revert l i j hi hj hadj; decide
    · intro i; revert i; decide
  have hc4_bound : ∀ {M : ℕ} (μ : ProbSpace F M) (r : Fin 4 → Fin M → F),
      (∀ i ω, 0 ≤ r i ω) →
      IsModel1 c4Graph μ (fun i ω => (r i ω) ^ 2) →
      expect μ (fun ω => ∏ i : Fin 4, r i ω) ≤ 1 := by
    intro M μ r hr_nn hm1
    have h := stab_subset_model1 c4Graph (fun _ => 1) hc4_stab μ r hr_nn hm1
    simpa only [pow_one] using h
  have hc5_stab : InSTAB c5Graph 5 (fun _ => 2) := by
    refine ⟨by omega, 5, fun l i => (i.val == l.val) || (i.val == (l.val + 2) % 5), fun _ => 1, ?_, by decide, ?_⟩
    · intro l i j hi hj hadj
      change c5Adj i j = true at hadj
      revert l i j hi hj hadj; decide
    · intro i; revert i; decide
  have hc5_bdy : ∀ (m : ℕ), 2 ≤ m →
      ∃ (μ : ProbSpace F 32) (r : Fin 5 → Fin 32 → F),
        (∀ i ω, 0 ≤ r i ω) ∧
        (∀ i, expect μ (fun ω => (r i ω) ^ 5) = 1) ∧
        IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 5) ∧
        expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ 2) = (3 : F)⁻¹ ∧
        (3 : F)⁻¹ ≤ 1 := by
    intro m hm
    have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
    have hm_ne : (m : F) ≠ 0 := ne_of_gt hm_pos
    have hm5_pos : (0 : F) < (m : F) ^ 5 := pow_pos hm_pos 5
    have hm5_ne : (m : F) ^ 5 ≠ 0 := ne_of_gt hm5_pos
    let p : F := ((m : F) ^ 5)⁻¹
    let q : F := p * (3 : F)⁻¹
    have hp_nn : 0 ≤ p := le_of_lt (inv_pos.mpr hm5_pos)
    have h3p : 3 * p ≤ 1 := by
      have hm_ge2 : (2 : F) ≤ (m : F) := by exact_mod_cast hm
      have h3_le : (3 : F) ≤ (m : F) ^ 5 := by
        have h2 : (2 : F) ^ 5 ≤ (m : F) ^ 5 := pow_le_pow_left₀ (by norm_num) hm_ge2 5
        norm_num at h2; linarith
      have h1 := mul_le_mul_of_nonneg_right h3_le hp_nn
      dsimp only [p] at h1 ⊢
      rwa [mul_inv_cancel₀ hm5_ne] at h1
    obtain ⟨hx0, hx1, hx2a, hx2n, hx5⟩ := c5_q3_nonneg p hp_nn h3p
    let μ : ProbSpace F 32 := mkC5ProbSpace p q hx0 hx1 hx2a hx2n hx5
    let r : Fin 5 → Fin 32 → F := fun i ω => if bit5 ω i then (m : F) else 0
    have hr_nn : ∀ i ω, 0 ≤ r i ω := fun i ω => by dsimp only [r]; split <;> positivity
    have he_one : ∀ i : Fin 5, expect μ (fun ω => (r i ω) ^ 5) = 1 := by
      intro i; unfold expect; dsimp only [μ, mkC5ProbSpace, r]
      have hterm : (fun ω : Fin 32 => c5Prob p q ω * (if bit5 ω i = true then (m : F) else 0) ^ 5) =
          fun ω => (if bit5 ω i = true then c5Prob p q ω else 0) * (m : F) ^ 5 := by
        funext ω; cases bit5 ω i <;> simp
      rw [hterm, ← Finset.sum_mul, c5Prob_marginal p q i]
      dsimp only [p]; exact inv_mul_cancel₀ hm5_ne
    have hm2 : IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 5) :=
      ⟨⟨fun i ω => pow_nonneg (hr_nn i ω) 5, fun i => le_of_eq (he_one i)⟩,
       c5Prob_isModel2_func p q hx0 hx1 hx2a hx2n hx5 (fun i ω => (r i ω) ^ 5)
         (fun i ω1 ω2 h => by dsimp only [r]; rw [h])⟩
    have hprod_val : expect μ (fun ω => ∏ i : Fin 5, (r i ω) ^ 2) = (3 : F)⁻¹ := by
      unfold expect; dsimp only [μ, mkC5ProbSpace]
      rw [Finset.sum_eq_single (31 : Fin 32)]
      · have hprob31 : c5Prob p q (31 : Fin 32) = p * q := rfl
        have hterm : ∀ i : Fin 5, (r i (31 : Fin 32)) ^ 2 = (m : F) ^ 2 := fun i => by
          dsimp only [r]; rw [c5_bit31_all i]; simp
        simp only [hterm, hprob31, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [q, p]; field_simp [hm_ne]
      · intro ω _ hne
        have hex0 : ∃ i : Fin 5, bit5 ω i = false := by
          have hdec : ∀ w : Fin 32, w ≠ (31 : Fin 32) → ∃ i : Fin 5, bit5 w i = false := by decide
          exact hdec ω hne
        rcases hex0 with ⟨i0, hi0⟩
        have hprod0 : (∏ i : Fin 5, (r i ω) ^ 2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by dsimp only [r]; rw [hi0]; simp)
        rw [hprod0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h3_le1 : (3 : F)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
    exact ⟨μ, r, hr_nn, he_one, hm2, hprod_val, h3_le1⟩
  exact ⟨hc4_stab, hc4_bound, hc5_stab, hc5_bdy⟩

/-- **Theorem 9 (`c5_finner_tightness_and_sparsity_threshold`, M9)**:
    Over EVERY ordered field `F`:
    1. **Model (III) Finner Tightness on `C_5`**: 5 independent edge Bernoulli(`1/4`) latent
       variables define a `CliqueFactorModel c5Graph` attaining `E[r_i^2] = 1` and exact
       `E[∏_{i<5} r_i] = 1` (proving Finner's `QSTAB(C_5)` bound is sharp at `(1/2,…,1/2)`);
    2. **Exact Model (II) Sparsity Threshold**: under `q = p / 3` (`p > 0`),
       `0 ≤ c5_x1 p (p / 3) ↔ 3 * p ≤ 1`;
    3. **Boundary & Infeasibility Witness**: at `p = 1/3, q = 1/9` we hit the exact boundary
       `x_1 = 0, x_0 = 2/9`, whereas at `p = 1/2, q = 1/6` we have `x_1 = -1/12 < 0`. -/
theorem c5_finner_tightness_and_sparsity_threshold :
    (∃ (P : ProdProb F [2, 2, 2, 2, 2]) (cliques : List (Fin 5 → Bool))
       (r : Fin 5 → ProdSample [2, 2, 2, 2, 2] → F),
      CliqueFactorModel c5Graph cliques r ∧
      (∀ i u, 0 ≤ r i u) ∧
      (∀ i, prodExpect P (fun u => (r i u) ^ 2) = 1) ∧
      prodExpect P (fun u => ∏ i : Fin 5, r i u) = 1) ∧
    (∀ p : F, 0 < p →
      (0 ≤ c5_x1 p (p * (3 : F)⁻¹) ↔ 3 * p ≤ 1)) ∧
    (c5_x1 (3 : F)⁻¹ (9 : F)⁻¹ = 0 ∧
     c5_x0 (3 : F)⁻¹ (9 : F)⁻¹ = 2 * (9 : F)⁻¹ ∧
     c5_x1 (2 : F)⁻¹ (6 : F)⁻¹ < 0) := by
  -- Part 1: 5-edge independent Bernoulli(1/4) clique-factor witness on `C_5`!
  have htight : ∃ (P : ProdProb F [2, 2, 2, 2, 2]) (cliques : List (Fin 5 → Bool))
       (r : Fin 5 → ProdSample [2, 2, 2, 2, 2] → F),
      CliqueFactorModel c5Graph cliques r ∧
      (∀ i u, 0 ≤ r i u) ∧
      (∀ i, prodExpect P (fun u => (r i u) ^ 2) = 1) ∧
      prodExpect P (fun u => ∏ i : Fin 5, r i u) = 1 := by
    let p4 : F := (4 : F)⁻¹
    let prob4 : Fin 2 → F := fun b => if b.val = 1 then p4 else 1 - p4
    have hprob4_nn : ∀ b : Fin 2, 0 ≤ prob4 b := fun b => by
      dsimp only [prob4, p4]; split
      · positivity
      · have hle : (4 : F)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num); linarith
    have hprob4_sum : ∑ b : Fin 2, prob4 b = 1 := by
      rw [Fin.sum_univ_two]; dsimp only [prob4]; simp
    let μ : ProbSpace F 2 := ⟨prob4, hprob4_nn, hprob4_sum⟩
    let P : ProdProb F [2, 2, 2, 2, 2] :=
      ProdProb.cons μ (ProdProb.cons μ (ProdProb.cons μ (ProdProb.cons μ (ProdProb.cons μ ProdProb.nil))))
    let eCl (k : ℕ) : Fin 5 → Bool := fun i => (i.val == k) || (i.val == (k + 1) % 5)
    let cliques : List (Fin 5 → Bool) := [eCl 0, eCl 1, eCl 2, eCl 3, eCl 4]
    have hcl_edge : ∀ k : Fin 5, IsClique c5Graph (eCl k.val) := by
      intro k i j hi hj hne
      change c5Adj i j = true
      dsimp only [eCl] at hi hj
      revert k i j hi hj hne; decide
    -- `X_e = 2 * 1_{b_e = 1}` has `E[X_e^2] = (1/4) * 4 = 1`, `E[X_e] = (1/4) * 2 = 1/2`?
    -- Wait: with `r_i = X_{e_{i-1}} * X_{e_i}` where `X_e = 2 * 1_{b_e = 1}`:
    -- `E[r_i^2] = E[X_{e_{i-1}}^2] * E[X_{e_i}^2] = 1 * 1 = 1`!
    -- `∏_{i<5} r_i = ∏_{e<5} X_e^2`, so `E[∏ r_i] = ∏_{e<5} E[X_e^2] = 1^5 = 1`!!
    let X : Fin 2 → F := fun b => if b.val = 1 then 2 else 0
    have hX_nn : ∀ b, 0 ≤ X b := fun b => by dsimp only [X]; split <;> positivity
    have hX2_exp : expect μ (fun b => (X b) ^ 2) = 1 := by
      unfold expect; rw [Fin.sum_univ_two]; dsimp only [μ, prob4, X, p4]
      norm_num
    let r : Fin 5 → ProdSample [2, 2, 2, 2, 2] → F := fun i u =>
      match i.val with
      | 0 => X u.2.2.2.2.1 * X u.1
      | 1 => X u.1 * X u.2.1
      | 2 => X u.2.1 * X u.2.2.1
      | 3 => X u.2.2.1 * X u.2.2.2.1
      | _ => X u.2.2.2.1 * X u.2.2.2.2.1
    have hcf : CliqueFactorModel c5Graph cliques r := by
      refine ⟨hcl_edge ⟨0, by omega⟩, ?_, fun a0 =>
        ⟨hcl_edge ⟨1, by omega⟩, ?_, fun a1 =>
          ⟨hcl_edge ⟨2, by omega⟩, ?_, fun a2 =>
            ⟨hcl_edge ⟨3, by omega⟩, ?_, fun a3 =>
              ⟨hcl_edge ⟨4, by omega⟩, ?_, fun _ => trivial⟩⟩⟩⟩⟩
      · intro i hi a1 a2 rest; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 | 1 => simp [eCl] at hi
        | 2 | 3 | 4 => rfl
      · intro i hi a1 a2 rest; rcases i with ⟨iv, hiv⟩
        match iv with
        | 1 | 2 => simp [eCl] at hi
        | 0 | 3 | 4 => rfl
      · intro i hi a1 a2 rest; rcases i with ⟨iv, hiv⟩
        match iv with
        | 2 | 3 => simp [eCl] at hi
        | 0 | 1 | 4 => rfl
      · intro i hi a1 a2 rest; rcases i with ⟨iv, hiv⟩
        match iv with
        | 3 | 4 => simp [eCl] at hi
        | 0 | 1 | 2 => rfl
      · intro i hi a1 a2 rest; rcases i with ⟨iv, hiv⟩
        match iv with
        | 4 | 0 => simp [eCl] at hi
        | 1 | 2 | 3 => rfl
    have hr_nn : ∀ i u, 0 ≤ r i u := by
      intro i u; rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 => exact mul_nonneg (hX_nn _) (hX_nn _)
    have hr_exp : ∀ i : Fin 5, prodExpect P (fun u => (r i u) ^ 2) = 1 := by
      intro i; rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 =>
        change expect μ (fun b0 => expect μ (fun _ => expect μ (fun _ => expect μ (fun _ =>
          expect μ (fun b4 => (X b4 * X b0) ^ 2))))) = 1
        have hstep : ∀ b0 : Fin 2, expect μ (fun b4 => (X b4 * X b0) ^ 2) = (X b0) ^ 2 := fun b0 => by
          rw [expect_congr μ (fun b4 => mul_pow (X b4) (X b0) 2), expect_mul_const, hX2_exp, one_mul]
        simp only [hstep, expect_const, hX2_exp]
      | 1 =>
        change expect μ (fun b0 => expect μ (fun b1 => expect μ (fun _ => expect μ (fun _ =>
          expect μ (fun _ => (X b0 * X b1) ^ 2))))) = 1
        simp only [expect_const]
        have hstep : ∀ b0 : Fin 2, expect μ (fun b1 => (X b0 * X b1) ^ 2) = (X b0) ^ 2 := fun b0 => by
          rw [expect_congr μ (fun b1 => mul_pow (X b0) (X b1) 2), expect_const_mul, hX2_exp, mul_one]
        simp only [hstep, hX2_exp]
      | 2 =>
        change expect μ (fun _ => expect μ (fun b1 => expect μ (fun b2 => expect μ (fun _ =>
          expect μ (fun _ => (X b1 * X b2) ^ 2))))) = 1
        simp only [expect_const]
        have hstep : ∀ b1 : Fin 2, expect μ (fun b2 => (X b1 * X b2) ^ 2) = (X b1) ^ 2 := fun b1 => by
          rw [expect_congr μ (fun b2 => mul_pow (X b1) (X b2) 2), expect_const_mul, hX2_exp, mul_one]
        simp only [hstep, hX2_exp]
      | 3 =>
        change expect μ (fun _ => expect μ (fun _ => expect μ (fun b2 => expect μ (fun b3 =>
          expect μ (fun _ => (X b2 * X b3) ^ 2))))) = 1
        simp only [expect_const]
        have hstep : ∀ b2 : Fin 2, expect μ (fun b3 => (X b2 * X b3) ^ 2) = (X b2) ^ 2 := fun b2 => by
          rw [expect_congr μ (fun b3 => mul_pow (X b2) (X b3) 2), expect_const_mul, hX2_exp, mul_one]
        simp only [hstep, hX2_exp]
      | 4 =>
        change expect μ (fun _ => expect μ (fun _ => expect μ (fun _ => expect μ (fun b3 =>
          expect μ (fun b4 => (X b3 * X b4) ^ 2))))) = 1
        simp only [expect_const]
        have hstep : ∀ b3 : Fin 2, expect μ (fun b4 => (X b3 * X b4) ^ 2) = (X b3) ^ 2 := fun b3 => by
          rw [expect_congr μ (fun b4 => mul_pow (X b3) (X b4) 2), expect_const_mul, hX2_exp, mul_one]
        simp only [hstep, hX2_exp]
    have hprod_one : prodExpect P (fun u => ∏ i : Fin 5, r i u) = 1 := by
      have hfin5 : (Finset.univ : Finset (Fin 5)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by decide
      have hprod_eq : ∀ u : ProdSample [2, 2, 2, 2, 2],
          (∏ i : Fin 5, r i u) =
          (X u.1) ^ 2 * (X u.2.1) ^ 2 * (X u.2.2.1) ^ 2 * (X u.2.2.2.1) ^ 2 * (X u.2.2.2.2.1) ^ 2 := by
        intro u; rw [hfin5]; simp [r]; ring
      rw [prodExpect_congr P hprod_eq]
      change expect μ (fun b0 => expect μ (fun b1 => expect μ (fun b2 => expect μ (fun b3 =>
        expect μ (fun b4 => (X b0) ^ 2 * (X b1) ^ 2 * (X b2) ^ 2 * (X b3) ^ 2 * (X b4) ^ 2))))) = 1
      simp only [expect_const_mul, hX2_exp, mul_one]
    exact ⟨P, cliques, r, hcf, hr_nn, hr_exp, hprod_one⟩
  -- Part 2: Exact Model (II) sparsity threshold `0 ≤ c5_x1 p (p / 3) ↔ 3 * p ≤ 1` (`p > 0`)!
  have hthresh : ∀ p : F, 0 < p → (0 ≤ c5_x1 p (p * (3 : F)⁻¹) ↔ 3 * p ≤ 1) := by
    intro p hp
    have h3_ne : (3 : F) ≠ 0 := by norm_num
    have h3id : 3 * c5_x1 p (p * (3 : F)⁻¹) = p * (1 - 3 * p) := by
      dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5]; field_simp [h3_ne]; ring
    constructor
    · intro hnn
      have hprod : 0 ≤ p * (1 - 3 * p) := by linarith
      have h1 : 0 ≤ 1 - 3 * p := nonneg_of_mul_nonneg_right hprod hp
      linarith
    · intro hle
      have hprod : 0 ≤ p * (1 - 3 * p) := mul_nonneg (le_of_lt hp) (by linarith)
      linarith
  -- Part 3: Concrete boundary `p = 1/3, q = 1/9` and infeasibility `p = 1/2, q = 1/6`!
  have hbdy : c5_x1 (3 : F)⁻¹ (9 : F)⁻¹ = 0 ∧
      c5_x0 (3 : F)⁻¹ (9 : F)⁻¹ = 2 * (9 : F)⁻¹ ∧
      c5_x1 (2 : F)⁻¹ (6 : F)⁻¹ < 0 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5]; norm_num
    · dsimp only [c5_x0, c5_x1, c5_x2a, c5_x2n, c5_x5]; norm_num
    · dsimp only [c5_x1, c5_x2a, c5_x2n, c5_x5]; norm_num
  exact ⟨htight, hthresh, hbdy⟩

end ConcreteSeparations

/-! ## Section 6: Concrete Native Mathlib `ℚ` and `ℝ` Instantiations (`M10`) -/

section ConcreteQR

/-- **Theorem 10 (`concrete_q_r_instantiations`, M10)**:
    Direct instantiations on native Mathlib ordered fields `ℚ` and `ℝ` (including `PosRootField ℝ`):
    1. Over `ℚ`: `C_5` 32-state Model (II) separation attaining `4 / 3 > 1` (`m = 4`) and
       `W_5` 32-state Model (II) non-rank facet separation attaining `5 / 4 > 1` (`m = 5`);
    2. Over `ℝ` (using the native `PosRootField ℝ` instance via `Real.rpow`): Finner's general
       `QSTAB(G) ⊆ E_mon^(III)(G)` bound holds for EVERY finite simple graph `G` and EVERY
       clique-factor latent model, alongside the `C_5` (`4 / 3 > 1`) and `W_5` (`5 / 4 > 1`)
       Model (II) separations. -/
theorem concrete_q_r_instantiations :
    (∃ (μ : ProbSpace ℚ 32) (r : Fin 5 → Fin 32 → ℚ),
      (∀ i ω, 0 ≤ r i ω) ∧
      (∀ i, expect μ (fun ω => (r i ω) ^ 2) = 1) ∧
      IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 2) ∧
      expect μ (fun ω => ∏ i : Fin 5, r i ω) = 4 / 3 ∧
      (1 : ℚ) < 4 / 3) ∧
    (∃ (μ : ProbSpace ℚ 32) (r : Fin 6 → Fin 32 → ℚ),
      (∀ i ω, 0 ≤ r i ω) ∧
      (∀ i, expect μ (fun ω => (r i ω) ^ 3) = 1) ∧
      IsModel2 w5Graph μ (fun i ω => (r i ω) ^ 3) ∧
      expect μ (fun ω => ∏ i : Fin 6, r i ω) = 5 / 4 ∧
      (1 : ℚ) < 5 / 4) ∧
    (∀ {n D : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → ℕ), InQSTAB G D a →
      ∀ {dims : List ℕ} (P : ProdProb ℝ dims) (cliques : List (Fin n → Bool))
        (r : Fin n → ProdSample dims → ℝ),
        CliqueFactorModel G cliques r →
        (∀ i u, 0 ≤ r i u) →
        (∀ i, prodExpect P (fun u => (r i u) ^ D) ≤ 1) →
        prodExpect P (fun u => ∏ i : Fin n, (r i u) ^ (a i)) ≤ 1) ∧
    (∃ (μ : ProbSpace ℝ 32) (r : Fin 5 → Fin 32 → ℝ),
      (∀ i ω, 0 ≤ r i ω) ∧
      (∀ i, expect μ (fun ω => (r i ω) ^ 2) = 1) ∧
      IsModel2 c5Graph μ (fun i ω => (r i ω) ^ 2) ∧
      expect μ (fun ω => ∏ i : Fin 5, r i ω) = 4 / 3 ∧
      (1 : ℝ) < 4 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨μ, r, hnn, h1, hm2, heq⟩ := (c5_model2_exact_separation_and_equality (F := ℚ)).1 4 (le_refl 4)
    refine ⟨μ, r, hnn, h1, hm2, ?_, by norm_num⟩
    simpa [div_eq_mul_inv] using heq
  · obtain ⟨μ, r, hnn, h1, hm2, heq⟩ := (w5_nonrank_facet_model1_and_model2_separation (F := ℚ)).2.2.2.1 5 (le_refl 5)
    refine ⟨μ, r, hnn, h1, hm2, ?_, by norm_num⟩
    simpa [div_eq_mul_inv] using heq
  · intro n D G a hq dims P cliques r hcf hnn he
    exact finner_generalized_holder (F := ℝ) G a hq P cliques r hcf hnn he
  · obtain ⟨μ, r, hnn, h1, hm2, heq⟩ := (c5_model2_exact_separation_and_equality (F := ℝ)).1 4 (le_refl 4)
    refine ⟨μ, r, hnn, h1, hm2, ?_, by norm_num⟩
    simpa [div_eq_mul_inv] using heq

end ConcreteQR

end MonomialEMergingPolytopes
