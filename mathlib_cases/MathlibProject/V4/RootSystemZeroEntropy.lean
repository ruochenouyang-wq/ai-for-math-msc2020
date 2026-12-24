module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Root-System Reflection Representations, Langlands Duality, and Combinatorial Zero-Entropy Consolidation

This file provides a Lean 4 + Mathlib expository consolidation and formalization linking
1D interval-dynamics connect-the-dots transition matrices (`37E15`, Misiurewicz–Nitecki 1991),
Weyl group reflection representations (`20F55`), and classical Frobenius SCC / nonnegative integer
matrix zero-entropy corollaries (`15B36`, Berman–Plemmons 1994; Lind–Marcus 1995).

## Main Theorems

1. `connect_the_dots_equals_abs_an_rep` (**M1**): The connect-the-dots transition matrix of any
   permutation `π ∈ S_{m+1}` equals the entrywise absolute value of its `A_m` simple-root
   reflection representation matrix `R_π`, with sign factorization `R_π = Σ_π |R_π|`,
   anti-homomorphism `R_{σ ∘ π} = R_π R_σ`, and inverse identity `R_π R_{π⁻¹} = I`.
2. `entrywise_submultiplicativity_and_equality_char` (**M2**): Entrywise submultiplicativity
   `|AB| ≤ |A| |B|` and `|A^k| ≤ |A|^k` on `Matrix (Fin r) (Fin r) ℤ`, general pairwise
   sign-coherence equality characterization, Weyl row-sign-coherence equality characterization,
   and exact `A_m` connect-the-dots specialization.
3. `gl_r_z_zero_entropy_rigidity` (**M4**): For all `r` and all `R, S ∈ GL_r(ℤ)` (`R * S = 1`,
   `S * R = 1`), `CombZeroEntropy (matAbs R) ↔ IsBlockUpperSignedPerm R ↔ CombZeroEntropy (matAbs S)`.
4. `langlands_dual_isospectrality` (**M3**): For arbitrary rank `r`, Cartan matrix `C` with
   `C k k = 2`, and positive integer diagonal symmetrizer `D * C = Cᵀ * D`, all-power trace
   isospectrality `tr(|R_{Cᵀ}(w)|^k) = tr(|R_C(w)|^k)` and exact zero-entropy duality.
5. `parabolic_permutation_normal_form_and_trace_bound` (**M5**): Explicit sorting permutation
   `perm : Equiv.Perm (Fin r)` conjugating any zero-entropy `R ∈ GL_r(ℤ)` into block-upper-triangular
   signed-permutation normal form, plus `∀ k i, (|R|^k) i i ≤ 1` and `∀ k, tr(|R|^k) ≤ r`.
6. `a3_s4_full_census_and_asymmetries` (**M6**): Verified 24-element `A_3 = S_4` census,
   positive-entropy inverse spectral asymmetry with `Matrix.charpoly`, parabolic flag `(3,4,1,2)`,
   and conjugation non-invariance.
7. `b3_c3_langlands_duality_and_census` (**M7**): Verified 48-element `B_3 / C_3` Langlands duality
   and census with `Matrix.charpoly` witnesses and semantic submultiplicativity bridges for both `B_3` and `C_3`.
8. `g2_and_b2_exact_root_entropy_census` (**M8**): Verified rank-2 `B_2` (`8`) and exceptional `G_2`
   (`12`) censuses with `Matrix.charpoly` witnesses.
9. `rational_and_nonunimodular_failure_boundaries` (**M9a**): Native `Matrix (Fin 2) (Fin 2) ℚ`
   integrality counterexample (`R = (1/2) [[1,1],[-1,1]]`) and `det = 2` non-unimodular counterexample.
10. `pattern_containment_nonclosure_and_layered_class` (**M9b**): Pattern-containment non-closure
    (`(3,4,1,2) ∈ Z_4` containing `(2,3,1) ∉ Z_3`) versus universal 2-level characterization of all `2^m`
    layered permutations (with injectivity and `Fintype.card (Fin m → Bool) = 2 ^ m`).
-/

@[expose] public section

namespace RootSystemZeroEntropy

open scoped BigOperators
open Matrix Polynomial

/-! ## Section 1: Core Matrix Definitions & Connect-the-Dots / `A_m` Reflection Bridge (M1) -/

/-- Entrywise absolute value `|A| : Matrix (Fin r) (Fin r) ℕ` of an integer matrix `A`. -/
def matAbs {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℕ :=
  fun i j => (A i j).natAbs

@[simp]
lemma matAbs_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    matAbs A i j = (A i j).natAbs := rfl

/-- Entrywise cast of a nonnegative integer matrix into `Matrix (Fin r) (Fin r) ℤ`. -/
def matCastInt {r : ℕ} (M : Matrix (Fin r) (Fin r) ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => (M i j : ℤ)

/-- Entrywise absolute value `|A| : Matrix (Fin r) (Fin r) ℚ` of a rational matrix `A`. -/
def matAbsRat {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => |A i j|

/-- Indicator of the half-open interval `[a, b)` for `j : ℕ`. -/
def halfOpenInd (a b j : ℕ) : ℤ :=
  if a ≤ j ∧ j < b then 1 else 0

/-- Telescoping indicator of `π` on interval `i ∈ Fin m` and interval `j ∈ Fin m`:
`(R_π)_{i,j} = 1_{[0, π(i+1))}(j) - 1_{[0, π(i))}(j) ∈ {-1, 0, 1}`. -/
def anRepMatrix {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => halfOpenInd 0 (π i.succ).val j.val - halfOpenInd 0 (π i.castSucc).val j.val

/-- Connect-the-dots transition matrix `M_π : Matrix (Fin m) (Fin m) ℕ` of the piecewise-linear
connect-the-dots map induced by `π : Fin (m + 1) → Fin (m + 1)`:
`(M_π)_{i,j} = 1` iff interval `j` lies between `π(i)` and `π(i + 1)`. -/
def connectTheDotsMatrix {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) : Matrix (Fin m) (Fin m) ℕ :=
  fun i j =>
    let a := (π i.castSucc).val
    let b := (π i.succ).val
    if min a b ≤ j.val ∧ j.val < max a b then 1 else 0

/-- Descent sign `ε_π(i) = +1` if `π(i) ≤ π(i + 1)` and `-1` otherwise. -/
def descentSign {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) (i : Fin m) : ℤ :=
  if (π i.castSucc).val ≤ (π i.succ).val then 1 else -1

/-- Row-sign coherence: every row `i` of `A` has entries matching sign `ε i ∈ {+1, -1}`
(`A i j = ε i * |A i j|`). -/
def HasRowSigns {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (ε : Fin r → ℤ) : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧
  ∀ i j, A i j = ε i * ((A i j).natAbs : ℤ)

/-- Every row of `A` has at least one nonzero entry. -/
def HasNonzeroRows {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ i : Fin r, ∃ j : Fin r, A i j ≠ 0

lemma descentSign_pm1 {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) (i : Fin m) :
    descentSign π i = 1 ∨ descentSign π i = -1 := by
  unfold descentSign
  split_ifs <;> simp

lemma anRepMatrix_entry_eq {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) (i j : Fin m) :
    anRepMatrix π i j = descentSign π i * (connectTheDotsMatrix π i j : ℤ) := by
  unfold anRepMatrix halfOpenInd descentSign connectTheDotsMatrix
  set a := (π i.castSucc).val
  set b := (π i.succ).val
  by_cases hab : a ≤ b
  · have hmin : min a b = a := Nat.min_eq_left hab
    have hmax : max a b = b := Nat.max_eq_right hab
    simp only [hab, ↓reduceIte, hmin, hmax, Nat.zero_le, true_and, Int.one_mul]
    by_cases hj1 : j.val < a
    · have hj2 : j.val < b := Nat.lt_of_lt_of_le hj1 hab
      simp [hj1, hj2]
    · by_cases hj2 : j.val < b
      · have hcond : a ≤ j.val ∧ j.val < b := by omega
        simp [hj1, hj2, hcond]
      · simp [hj1, hj2]
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    have hmin : min a b = b := Nat.min_eq_right hba
    have hmax : max a b = a := Nat.max_eq_left hba
    simp only [hab, ↓reduceIte, hmin, hmax, Nat.zero_le, true_and]
    by_cases hj1 : j.val < b
    · have hj2 : j.val < a := Nat.lt_of_lt_of_le hj1 hba
      simp [hj1, hj2]
    · by_cases hj2 : j.val < a
      · have hcond : b ≤ j.val ∧ j.val < a := by omega
        simp [hj1, hj2, hcond]
      · simp [hj1, hj2]

lemma connectTheDotsMatrix_eq_matAbs {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) :
    connectTheDotsMatrix π = matAbs (anRepMatrix π) := by
  ext i j
  rw [matAbs_apply, anRepMatrix_entry_eq]
  rcases descentSign_pm1 π i with h | h <;> simp [h]

lemma anRepMatrix_hasRowSigns {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) :
    HasRowSigns (anRepMatrix π) (descentSign π) := by
  refine ⟨descentSign_pm1 π, fun i j => ?_⟩
  rw [← matAbs_apply, ← connectTheDotsMatrix_eq_matAbs, anRepMatrix_entry_eq]

/-- Telescoping identity over `Fin m`: for any `f : Fin (m + 1) → ℤ` and `a : Fin (m + 1)`,
`∑_{l : Fin m} 1_{[0, a)}(l) * (f(l+1) - f(l)) = f(a) - f(0)`. -/
lemma sum_halfOpen_telescope {m : ℕ} (f : Fin (m + 1) → ℤ) (a : Fin (m + 1)) :
    (∑ l : Fin m, halfOpenInd 0 a.val l.val * (f l.succ - f l.castSucc)) =
      f a - f ⟨0, Nat.zero_lt_succ m⟩ := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      (∑ l : Fin m, (if l.val < k then f l.succ - f l.castSucc else 0)) =
        f ⟨k, Nat.lt_succ_of_le hk⟩ - f ⟨0, Nat.zero_lt_succ m⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      let tFin : Fin m := ⟨t, ht⟩
      have hsplit :
          (∑ l : Fin m, (if l.val < t + 1 then f l.succ - f l.castSucc else 0)) =
          (∑ l : Fin m, (if l.val < t then f l.succ - f l.castSucc else 0)) +
          (∑ l : Fin m, (if l = tFin then f l.succ - f l.castSucc else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hlt : l.val < t
        · have hne : l ≠ tFin := fun h => by subst h; exact Nat.lt_irrefl t hlt
          have hlt1 : l.val < t + 1 := by omega
          simp [hlt, hlt1, hne]
        · by_cases heq : l = tFin
          · subst heq
            simp [tFin]
          · have hne_val : l.val ≠ t := fun hv => heq (Fin.ext hv)
            have hnot1 : ¬ (l.val < t + 1) := by omega
            simp [hlt, hnot1, heq]
      rw [hsplit, ih (Nat.le_of_lt ht), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have h1 : tFin.castSucc = ⟨t, Nat.lt_succ_of_le (Nat.le_of_lt ht)⟩ := rfl
      have h2 : tFin.succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := rfl
      rw [h1, h2]
      ring
  have hcongr :
      (∑ l : Fin m, halfOpenInd 0 a.val l.val * (f l.succ - f l.castSucc)) =
      (∑ l : Fin m, if l.val < a.val then f l.succ - f l.castSucc else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold halfOpenInd
    by_cases h : l.val < a.val <;> simp [h]
  rw [hcongr, hgen a.val (Nat.le_of_lt_succ a.isLt)]

lemma anRepMatrix_mul_comp {m : ℕ} (σ π : Fin (m + 1) → Fin (m + 1)) :
    anRepMatrix (σ ∘ π) = anRepMatrix π * anRepMatrix σ := by
  ext i j
  rw [Matrix.mul_apply]
  let f : Fin (m + 1) → ℤ := fun x => halfOpenInd 0 (σ x).val j.val
  have hrow :
      (∑ l : Fin m, anRepMatrix π i l * anRepMatrix σ l j) =
      (∑ l : Fin m, halfOpenInd 0 (π i.succ).val l.val * (f l.succ - f l.castSucc)) -
      (∑ l : Fin m, halfOpenInd 0 (π i.castSucc).val l.val * (f l.succ - f l.castSucc)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold anRepMatrix f
    ring
  rw [hrow, sum_halfOpen_telescope f (π i.succ), sum_halfOpen_telescope f (π i.castSucc)]
  unfold anRepMatrix f
  simp only [Function.comp_apply]
  ring

lemma anRepMatrix_id {m : ℕ} :
    anRepMatrix (id : Fin (m + 1) → Fin (m + 1)) = (1 : Matrix (Fin m) (Fin m) ℤ) := by
  ext i j
  unfold anRepMatrix halfOpenInd
  simp only [id_eq, Fin.val_succ, Fin.val_castSucc, Nat.zero_le, true_and, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : i.val < i.val + 1 := Nat.lt_succ_self i.val
    simp [h1]
  · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    by_cases hlt : j.val < i.val
    · have hlt1 : j.val < i.val + 1 := by omega
      simp [hij, hlt, hlt1]
    · have hnot1 : ¬ (j.val < i.val + 1) := by omega
      simp [hij, hlt, hnot1]

/-- **Main Theorem 1 (`connect_the_dots_equals_abs_an_rep`, M1)**:
Exact bridge between the `37E15` connect-the-dots transition matrix `M_π` and the `20F55` `A_m`
simple-root reflection representation `R_π` on native Mathlib `Matrix (Fin m) (Fin m) ℤ` and
`Equiv.Perm (Fin (m + 1))`:
1. Anti-homomorphism: `R_{σ ∘ π} = R_π * R_σ` (and `R_{σ * π} = R_π * R_σ` in `Equiv.Perm`);
2. Identity: `R_1 = 1`;
3. Inverse identity: `R_π * R_{π⁻¹} = 1` and `R_{π⁻¹} * R_π = 1`;
4. Sign factorization: `R_π = diag(ε_π) * M_π` and `HasRowSigns R_π ε_π`;
5. Entrywise absolute-value identity: `M_π = |R_π|`. -/
theorem connect_the_dots_equals_abs_an_rep {m : ℕ} :
    (∀ σ π : Fin (m + 1) → Fin (m + 1), anRepMatrix (σ ∘ π) = anRepMatrix π * anRepMatrix σ) ∧
    (∀ σ π : Equiv.Perm (Fin (m + 1)),
      anRepMatrix (σ * π : Equiv.Perm (Fin (m + 1))) = anRepMatrix π * anRepMatrix σ) ∧
    (anRepMatrix (1 : Equiv.Perm (Fin (m + 1))) = (1 : Matrix (Fin m) (Fin m) ℤ)) ∧
    (∀ π : Equiv.Perm (Fin (m + 1)),
      anRepMatrix π * anRepMatrix (π⁻¹ : Equiv.Perm (Fin (m + 1))) = 1 ∧
      anRepMatrix (π⁻¹ : Equiv.Perm (Fin (m + 1))) * anRepMatrix π = 1) ∧
    (∀ π : Fin (m + 1) → Fin (m + 1),
      anRepMatrix π = Matrix.diagonal (descentSign π) * matCastInt (connectTheDotsMatrix π) ∧
      HasRowSigns (anRepMatrix π) (descentSign π)) ∧
    (∀ π : Fin (m + 1) → Fin (m + 1),
      connectTheDotsMatrix π = matAbs (anRepMatrix π)) := by
  refine ⟨anRepMatrix_mul_comp, ?_, ?_, ?_, ?_, connectTheDotsMatrix_eq_matAbs⟩
  · intro σ π
    exact anRepMatrix_mul_comp σ π
  · exact anRepMatrix_id
  · intro π
    constructor
    · rw [← anRepMatrix_mul_comp]
      have hcomp : (⇑π⁻¹ ∘ ⇑π) = id := by funext x; exact π.symm_apply_apply x
      rw [hcomp, anRepMatrix_id]
    · rw [← anRepMatrix_mul_comp]
      have hcomp : (⇑π ∘ ⇑π⁻¹) = id := by funext x; exact π.apply_symm_apply x
      rw [hcomp, anRepMatrix_id]
  · intro π
    refine ⟨?_, anRepMatrix_hasRowSigns π⟩
    ext i j
    rw [Matrix.diagonal_mul, anRepMatrix_entry_eq]
    rfl

/-! ## Section 2: Entrywise Submultiplicativity & Sign-Coherence Characterization (M2) -/

/-- Pairwise sign coherence of a finite family of integers `f : Fin r → ℤ`:
no two terms have opposite signs (`f l₁ * f l₂ ≥ 0` for all `l₁, l₂`). -/
def PairwiseSignCoherent {r : ℕ} (f : Fin r → ℤ) : Prop :=
  ∀ l₁ l₂ : Fin r, 0 ≤ f l₁ * f l₂

lemma sum_natAbs_le {r : ℕ} (f : Fin r → ℤ) :
    (∑ l : Fin r, f l).natAbs ≤ ∑ l : Fin r, (f l).natAbs := by
  have hgen : ∀ (s : Finset (Fin r)),
      (∑ l ∈ s, f l).natAbs ≤ ∑ l ∈ s, (f l).natAbs := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  exact hgen Finset.univ

lemma sum_natAbs_eq_iff_signCoherent {r : ℕ} (f : Fin r → ℤ) :
    (∑ l : Fin r, f l).natAbs = ∑ l : Fin r, (f l).natAbs ↔ PairwiseSignCoherent f := by
  have hgen : ∀ (s : Finset (Fin r)),
      (∑ l ∈ s, f l).natAbs = ∑ l ∈ s, (f l).natAbs ↔
      (∀ l₁ ∈ s, ∀ l₂ ∈ s, 0 ≤ f l₁ * f l₂) := by
    intro s
    constructor
    · intro heq
      by_cases hpos : 0 ≤ ∑ l ∈ s, f l
      · have hsum_nonneg : ∑ l ∈ s, ((f l).natAbs : ℤ) = ∑ l ∈ s, f l := by
          have h1 : ((∑ l ∈ s, f l).natAbs : ℤ) = ∑ l ∈ s, f l := Int.natAbs_of_nonneg hpos
          rw [← h1, heq, Nat.cast_sum]
        have hall : ∀ l ∈ s, 0 ≤ f l := by
          intro l hl
          by_contra hlt
          push Not at hlt
          have hlt_abs : f l < ((f l).natAbs : ℤ) := by omega
          have hle_all : ∀ x ∈ s, f x ≤ ((f x).natAbs : ℤ) := fun x _ => by omega
          have hstrict := Finset.sum_lt_sum hle_all ⟨l, hl, hlt_abs⟩
          omega
        intro l₁ h1 l₂ h2
        exact Int.mul_nonneg (hall l₁ h1) (hall l₂ h2)
      · push Not at hpos
        have hsum_nonpos : ∑ l ∈ s, ((f l).natAbs : ℤ) = -(∑ l ∈ s, f l) := by
          have h1 : ((∑ l ∈ s, f l).natAbs : ℤ) = -(∑ l ∈ s, f l) := by omega
          rw [← h1, heq, Nat.cast_sum]
        have hall : ∀ l ∈ s, f l ≤ 0 := by
          intro l hl
          by_contra hgt
          push Not at hgt
          have hlt_abs : -f l < ((f l).natAbs : ℤ) := by omega
          have hle_all : ∀ x ∈ s, -f x ≤ ((f x).natAbs : ℤ) := fun x _ => by omega
          have hstrict := Finset.sum_lt_sum hle_all ⟨l, hl, hlt_abs⟩
          rw [Finset.sum_neg_distrib] at hstrict
          omega
        intro l₁ h1 l₂ h2
        exact Int.mul_nonneg_of_nonpos_of_nonpos (hall l₁ h1) (hall l₂ h2)
    · intro hcoh
      by_cases hex_pos : ∃ l₀ ∈ s, 0 < f l₀
      · rcases hex_pos with ⟨l₀, hl₀, hpos0⟩
        have hall : ∀ l ∈ s, 0 ≤ f l := by
          intro l hl
          have hmul := hcoh l₀ hl₀ l hl
          nlinarith
        have hsum_nn : 0 ≤ ∑ l ∈ s, f l := Finset.sum_nonneg hall
        exact Int.ofNat.inj (by
          change ((∑ l ∈ s, f l).natAbs : ℤ) = ((∑ l ∈ s, (f l).natAbs : ℕ) : ℤ)
          rw [Int.natAbs_of_nonneg hsum_nn, Nat.cast_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          exact (Int.natAbs_of_nonneg (hall l hl)).symm)
      · push Not at hex_pos
        have hsum_np : ∑ l ∈ s, f l ≤ 0 := Finset.sum_nonpos hex_pos
        exact Int.ofNat.inj (by
          change ((∑ l ∈ s, f l).natAbs : ℤ) = ((∑ l ∈ s, (f l).natAbs : ℕ) : ℤ)
          have hL : ((∑ l ∈ s, f l).natAbs : ℤ) = -(∑ l ∈ s, f l) := by omega
          rw [hL, Nat.cast_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hle := hex_pos l hl
          omega)
  simpa [PairwiseSignCoherent] using hgen Finset.univ

lemma matAbs_mul_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    matAbs (A * B) i j ≤ (matAbs A * matAbs B) i j := by
  rw [matAbs_apply, Matrix.mul_apply, Matrix.mul_apply]
  calc (∑ l : Fin r, A i l * B l j).natAbs
      ≤ ∑ l : Fin r, (A i l * B l j).natAbs := sum_natAbs_le _
    _ = ∑ l : Fin r, matAbs A i l * matAbs B l j := by
        refine Finset.sum_congr rfl fun l _ => Int.natAbs_mul _ _

lemma matAbs_pow_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (i j : Fin r) :
    matAbs (A ^ k) i j ≤ (matAbs A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [matAbs_apply, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', pow_succ']
    calc matAbs (A * A ^ m) i j
        ≤ (matAbs A * matAbs (A ^ m)) i j := matAbs_mul_le A (A ^ m) i j
      _ ≤ (matAbs A * matAbs A ^ m) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (ih l j)

/-- **Main Theorem 2 (`entrywise_submultiplicativity_and_equality_char`, M2)**:
Universal entrywise submultiplicativity on `Matrix (Fin r) (Fin r) ℤ`, general sign-coherence
equality characterization, Weyl row-sign-coherence criterion, and exact `A_m` specialization. -/
theorem entrywise_submultiplicativity_and_equality_char :
    (∀ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r),
      matAbs (A * B) i j ≤ (matAbs A * matAbs B) i j) ∧
    (∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (i j : Fin r),
      matAbs (A ^ k) i j ≤ (matAbs A ^ k) i j) ∧
    (∀ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ),
      matAbs (A * B) = matAbs A * matAbs B ↔
      ∀ i j : Fin r, PairwiseSignCoherent (fun l => A i l * B l j)) ∧
    (∀ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) (εA εB εAB : Fin r → ℤ),
      HasRowSigns A εA → HasRowSigns B εB → HasRowSigns (A * B) εAB → HasNonzeroRows B →
      (matAbs (A * B) = matAbs A * matAbs B ↔
        ∀ i l : Fin r, A i l ≠ 0 → εA i * εB l = εAB i)) ∧
    (∀ {m : ℕ} (π σ : Equiv.Perm (Fin (m + 1))),
      connectTheDotsMatrix (σ * π : Equiv.Perm (Fin (m + 1))) =
        connectTheDotsMatrix π * connectTheDotsMatrix σ ↔
      ∀ i l : Fin m, anRepMatrix π i l ≠ 0 →
        descentSign π i * descentSign σ l = descentSign (σ * π : Equiv.Perm (Fin (m + 1))) i) := by
  have hgen_iff : ∀ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ),
      matAbs (A * B) = matAbs A * matAbs B ↔
      ∀ i j : Fin r, PairwiseSignCoherent (fun l => A i l * B l j) := by
    intro r A B
    constructor
    · intro h i j
      have hij := congrFun (congrFun h i) j
      rw [matAbs_apply, Matrix.mul_apply, Matrix.mul_apply] at hij
      have hcast : (∑ l : Fin r, (A i l * B l j).natAbs) =
          ∑ l : Fin r, matAbs A i l * matAbs B l j :=
        Finset.sum_congr rfl fun l _ => Int.natAbs_mul _ _
      rw [← hcast] at hij
      exact (sum_natAbs_eq_iff_signCoherent (fun l => A i l * B l j)).mp hij
    · intro h
      ext i j
      rw [matAbs_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hij := (sum_natAbs_eq_iff_signCoherent (fun l => A i l * B l j)).mpr (h i j)
      rw [hij]
      exact Finset.sum_congr rfl fun l _ => Int.natAbs_mul _ _
  have hweyl_iff : ∀ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) (εA εB εAB : Fin r → ℤ),
      HasRowSigns A εA → HasRowSigns B εB → HasRowSigns (A * B) εAB → HasNonzeroRows B →
      (matAbs (A * B) = matAbs A * matAbs B ↔
        ∀ i l : Fin r, A i l ≠ 0 → εA i * εB l = εAB i) := by
    intro r A B εA εB εAB hA hB hAB hBnz
    constructor
    · intro heq i l hAil
      rcases hBnz l with ⟨j, hBlj⟩
      have hij := congrFun (congrFun heq i) j
      have hAB_entry : (A * B) i j = εAB i * ((matAbs (A * B) i j : ℕ) : ℤ) := hAB.2 i j
      rw [hij] at hAB_entry
      have hL : (A * B) i j =
          ∑ k : Fin r, (εA i * εB k) * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [hA.2 i k, hB.2 k j]
        rw [Nat.cast_mul]
        ring
      have hR : εAB i * (((matAbs A * matAbs B) i j : ℕ) : ℤ) =
          ∑ k : Fin r, εAB i * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) := by
        rw [Matrix.mul_apply, Nat.cast_sum, Finset.mul_sum]
        rfl
      have hsum_eq :
          ∑ k : Fin r, (εA i * εB k) * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) =
          ∑ k : Fin r, εAB i * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) := by
        rw [← hL, ← hR, hAB_entry]
      have hdiff0 :
          ∑ k : Fin r, (εAB i * (εAB i - εA i * εB k)) *
            (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) = 0 := by
        have hrewrite :
            ∑ k : Fin r, (εAB i * (εAB i - εA i * εB k)) *
              (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) =
            εAB i * (∑ k : Fin r, εAB i * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) -
              ∑ k : Fin r, (εA i * εB k) * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrewrite, hsum_eq, sub_self, mul_zero]
      have hterm_nn : ∀ k : Fin r,
          0 ≤ (εAB i * (εAB i - εA i * εB k)) * (((A i k).natAbs * (B k j).natAbs : ℕ) : ℤ) := by
        intro k
        have hc_nn : 0 ≤ εAB i * (εAB i - εA i * εB k) := by
          rcases hAB.1 i with h1 | h1 <;> rcases hA.1 i with h2 | h2 <;>
            rcases hB.1 k with h3 | h3 <;> simp [h1, h2, h3]
        exact Int.mul_nonneg hc_nn (Nat.cast_nonneg _)
      have hl0 : (εAB i * (εAB i - εA i * εB l)) *
          (((A i l).natAbs * (B l j).natAbs : ℕ) : ℤ) = 0 := by
        have hle := Finset.single_le_sum (fun k _ => hterm_nn k) (Finset.mem_univ l)
        have hnn := hterm_nn l
        omega
      have hpos_ab : (0 : ℤ) < (((A i l).natAbs * (B l j).natAbs : ℕ) : ℤ) := by
        have h1 : 0 < (A i l).natAbs := Int.natAbs_pos.mpr hAil
        have h2 : 0 < (B l j).natAbs := Int.natAbs_pos.mpr hBlj
        exact_mod_cast Nat.mul_pos h1 h2
      rcases Int.mul_eq_zero.mp hl0 with hc0 | hab0
      · rcases hAB.1 i with h1 | h1 <;> rcases hA.1 i with h2 | h2 <;>
          rcases hB.1 l with h3 | h3 <;> simp_all
      · omega
    · intro hsign
      rw [hgen_iff]
      intro i j l₁ l₂
      dsimp only
      by_cases h1 : A i l₁ = 0
      · simp [h1]
      · by_cases h2 : A i l₂ = 0
        · simp [h2]
        · have hs1 := hsign i l₁ h1
          have hs2 := hsign i l₂ h2
          rw [hA.2 i l₁, hB.2 l₁ j, hA.2 i l₂, hB.2 l₂ j]
          have hrearr :
              (εA i * ((A i l₁).natAbs : ℤ) * (εB l₁ * ((B l₁ j).natAbs : ℤ))) *
              (εA i * ((A i l₂).natAbs : ℤ) * (εB l₂ * ((B l₂ j).natAbs : ℤ))) =
              ((εA i * εB l₁) * (εA i * εB l₂)) *
                (((A i l₁).natAbs : ℤ) * ((B l₁ j).natAbs : ℤ) *
                 ((A i l₂).natAbs : ℤ) * ((B l₂ j).natAbs : ℤ)) := by ring
          rw [hrearr, hs1, hs2]
          have hsq : εAB i * εAB i = 1 := by rcases hAB.1 i with h | h <;> simp [h]
          rw [hsq, one_mul]
          positivity
  refine ⟨fun A B i j => matAbs_mul_le A B i j, fun A k i j => matAbs_pow_le A k i j,
          hgen_iff, hweyl_iff, ?_⟩
  intro m π σ
  have hbridge := connect_the_dots_equals_abs_an_rep (m := m)
  rw [hbridge.2.2.2.2.2 (σ * π : Equiv.Perm (Fin (m + 1))),
      hbridge.2.2.2.2.2 π, hbridge.2.2.2.2.2 σ, hbridge.2.1 σ π]
  have hnzσ : HasNonzeroRows (anRepMatrix σ) := by
    intro i
    have hmul := (hbridge.2.2.2.1 σ).1
    have hdiag := congrFun (congrFun hmul i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    by_contra hnone
    push Not at hnone
    have h0 : (∑ l : Fin m, anRepMatrix σ i l * anRepMatrix (σ⁻¹ : Equiv.Perm (Fin (m + 1))) l i) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [hnone l, zero_mul]
    omega
  exact hweyl_iff (anRepMatrix π) (anRepMatrix σ) (descentSign π) (descentSign σ)
    (descentSign (σ * π : Equiv.Perm (Fin (m + 1))))
    (anRepMatrix_hasRowSigns π) (anRepMatrix_hasRowSigns σ)
    (by rw [← hbridge.2.1 σ π]; exact anRepMatrix_hasRowSigns _) hnzσ

/-! ## Section 3: Discrete $\mathrm{GL}_r(\mathbb{Z})$ Combinatorial Zero-Entropy Characterization (M4) -/

/-- Directed reachability in the support graph of `M : Matrix (Fin r) (Fin r) ℕ`
(edge `u → v` iff `0 < M u v`). -/
inductive SupportReach {r : ℕ} (M : Matrix (Fin r) (Fin r) ℕ) : Fin r → Fin r → Prop
  | refl (u : Fin r) : SupportReach M u u
  | step {u v w : Fin r} : 0 < M u v → SupportReach M v w → SupportReach M u w

/-- Two vertices lie in the same strongly connected component (SCC) of the support graph of `M`. -/
def SameSCC {r : ℕ} (M : Matrix (Fin r) (Fin r) ℕ) (u v : Fin r) : Prop :=
  SupportReach M u v ∧ SupportReach M v u

/-- **Combinatorial Zero Entropy** of a nonnegative integer matrix `M`:
for every vertex `i` and every subset `S` of vertices in the same SCC as `i`,
the internal row sum `∑_{j ∈ S} M i j` is at most `1`. -/
def CombZeroEntropy {r : ℕ} (M : Matrix (Fin r) (Fin r) ℕ) : Prop :=
  ∀ (i : Fin r) (S : Finset (Fin r)),
    (∀ j ∈ S, SameSCC M i j) → (∑ j ∈ S, M i j) ≤ 1

/-- **Block Upper-Triangular Signed-Permutation Normal Form**:
there exist a level assignment `lvl : Fin r → ℕ`, a permutation `σ : Equiv.Perm (Fin r)`,
and signs `ε : Fin r → ℤ` (`ε i ∈ {+1, -1}`) such that:
- `R i j ≠ 0 → lvl i ≤ lvl j` (block upper-triangular with respect to `lvl`),
- `lvl (σ i) = lvl i` (`σ` preserves every level), and
- on every diagonal block `lvl i = lvl j`, `R i j = if j = σ i then ε i else 0`. -/
def IsBlockUpperSignedPerm {r : ℕ} (R : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (lvl : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (ε : Fin r → ℤ),
    (∀ i j : Fin r, R i j ≠ 0 → lvl i ≤ lvl j) ∧
    (∀ i : Fin r, lvl (σ i) = lvl i) ∧
    (∀ i : Fin r, ε i = 1 ∨ ε i = -1) ∧
    (∀ i j : Fin r, lvl i = lvl j → R i j = if j = σ i then ε i else 0)

/-- Top-layer peeling induction: given a subset `U : Finset (Fin r)` on which `R|_U * S|_U = I_U`,
`R|_U` is upper-triangular wrt `lvl`, and each same-level row of `|R|_U|` has sum `≤ 1`,
every row `i ∈ U` has a unique same-level column `j ∈ U` with `R i j ∈ {±1}`, and `S|_U`
is also upper-triangular wrt `lvl`. -/
lemma peel_signed_perm_levels {r : ℕ} (R S : Matrix (Fin r) (Fin r) ℤ) (lvl : Fin r → ℕ) :
    ∀ (n : ℕ) (U : Finset (Fin r)),
      U.card ≤ n →
      (∀ i ∈ U, ∀ j ∈ U, (∑ l ∈ U, R i l * S l j) = if i = j then 1 else 0) →
      (∀ i ∈ U, ∀ j ∈ U, R i j ≠ 0 → lvl i ≤ lvl j) →
      (∀ i ∈ U, (∑ j ∈ U.filter (fun j => lvl j = lvl i), (R i j).natAbs) ≤ 1) →
      (∀ i ∈ U, ∃ j ∈ U, lvl j = lvl i ∧ (R i j = 1 ∨ R i j = -1) ∧
        ∀ l ∈ U, lvl l = lvl i → l ≠ j → R i l = 0) ∧
      (∀ i ∈ U, ∀ j ∈ U, S i j ≠ 0 → lvl i ≤ lvl j) := by
  intro n
  induction n with
  | zero =>
    intro U hcard _ _ _
    have hEmpty : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hEmpty
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ m ih =>
    intro U hcard hRS hup hrow1
    by_cases hne : U.Nonempty
    · obtain ⟨w, hwU, hwmax⟩ := U.exists_max_image lvl hne
      set ℓ := lvl w
      set L := U.filter (fun i => lvl i = ℓ)
      set U' := U.filter (fun i => lvl i ≠ ℓ)
      have hL_sub : L ⊆ U := Finset.filter_subset _ _
      have hU'_sub : U' ⊆ U := Finset.filter_subset _ _
      have hwL : w ∈ L := Finset.mem_filter.mpr ⟨hwU, rfl⟩
      -- For `i ∈ L` and `j ∈ U`, `R i l ≠ 0` forces `lvl l = ℓ`, so the `U`-sum restricts to `L`.
      have hRS_L : ∀ i ∈ L, ∀ j ∈ U, (∑ l ∈ L, R i l * S l j) = if i = j then 1 else 0 := by
        intro i hiL j hjU
        have hiU : i ∈ U := hL_sub hiL
        have hil : lvl i = ℓ := (Finset.mem_filter.mp hiL).2
        rw [← hRS i hiU j hjU]
        refine Finset.sum_subset hL_sub fun l hlU hlnotL => ?_
        have hll_ne : lvl l ≠ ℓ := fun h => hlnotL (Finset.mem_filter.mpr ⟨hlU, h⟩)
        have hR0 : R i l = 0 := by
          by_contra hnz
          have h1 := hup i hiU l hlU hnz
          have h2 := hwmax l hlU
          omega
        simp [hR0]
      -- Each `i ∈ L` has a unique `j ∈ L` with `R i j ∈ {±1}` and all other `L`-entries `0`.
      have huniq_L : ∀ i ∈ L, ∃ j ∈ L, (R i j = 1 ∨ R i j = -1) ∧
          ∀ l ∈ L, l ≠ j → R i l = 0 := by
        intro i hiL
        have hiU : i ∈ U := hL_sub hiL
        have hil : lvl i = ℓ := (Finset.mem_filter.mp hiL).2
        have hsum_le1 : (∑ l ∈ L, (R i l).natAbs) ≤ 1 := by
          have hEqL : L = U.filter (fun j => lvl j = lvl i) := by
            ext x; simp [L, hil]
          rw [hEqL]
          exact hrow1 i hiU
        have hex_nz : ∃ j ∈ L, R i j ≠ 0 := by
          by_contra hnone
          push Not at hnone
          have h0 : (∑ l ∈ L, R i l * S l i) = 0 :=
            Finset.sum_eq_zero fun l hl => by rw [hnone l hl, zero_mul]
          have h1 := hRS_L i hiL i hiU
          simp only [↓reduceIte] at h1
          omega
        rcases hex_nz with ⟨j, hjL, hnz⟩
        have hj_le : (R i j).natAbs ≤ 1 :=
          Nat.le_trans (Finset.single_le_sum (f := fun l => (R i l).natAbs) (fun _ _ => Nat.zero_le _) hjL) hsum_le1
        have hj_pos : 0 < (R i j).natAbs := Int.natAbs_pos.mpr hnz
        have hj_pm1 : R i j = 1 ∨ R i j = -1 := by omega
        refine ⟨j, hjL, hj_pm1, fun l hlL hlj => ?_⟩
        by_contra hlnz
        have hpair : (R i j).natAbs + (R i l).natAbs ≤ ∑ x ∈ L, (R i x).natAbs := by
          have hsub : ({j, l} : Finset (Fin r)) ⊆ L := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc (R i j).natAbs + (R i l).natAbs
              = ∑ x ∈ ({j, l} : Finset (Fin r)), (R i x).natAbs := by
                  rw [Finset.sum_pair hlj.symm]
            _ ≤ ∑ x ∈ L, (R i x).natAbs :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
        have hpos_l : 0 < (R i l).natAbs := Int.natAbs_pos.mpr hlnz
        omega
      -- Extend the unique column map `σL` on `L` by identity outside `L`.
      classical
      let σL : Fin r → Fin r := fun i =>
        if hi : i ∈ L then Classical.choose (huniq_L i hi) else i
      have hσL_spec : ∀ i (hi : i ∈ L),
          σL i ∈ L ∧ (R i (σL i) = 1 ∨ R i (σL i) = -1) ∧
          ∀ l ∈ L, l ≠ σL i → R i l = 0 := by
        intro i hi
        have hdef : σL i = Classical.choose (huniq_L i hi) := by simp [σL, hi]
        rw [hdef]
        exact Classical.choose_spec (huniq_L i hi)
      have hS_eq : ∀ i (hi : i ∈ L) (j : Fin r), j ∈ U →
          R i (σL i) * S (σL i) j = if i = j then 1 else 0 := by
        intro i hi j hjU
        have hspec := hσL_spec i hi
        rw [← hRS_L i hi j hjU]
        rw [Finset.sum_eq_single (σL i)]
        · intro l hlL hne
          rw [hspec.2.2 l hlL hne, zero_mul]
        · intro hnot
          exact False.elim (hnot hspec.1)
      have hσL_inj : Function.Injective σL := by
        intro i₁ i₂ heq
        by_cases h1 : i₁ ∈ L
        · by_cases h2 : i₂ ∈ L
          · by_contra hne
            have eq1 := hS_eq i₁ h1 i₁ (hL_sub h1)
            have eq2 := hS_eq i₂ h2 i₁ (hL_sub h1)
            simp only [↓reduceIte] at eq1
            simp only [Ne.symm hne, ↓reduceIte] at eq2
            rcases (hσL_spec i₁ h1).2.1 with ha | ha <;>
              rcases (hσL_spec i₂ h2).2.1 with hb | hb
            · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
            · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
            · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
            · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
          · have hspec1 := (hσL_spec i₁ h1).1
            have hdef2 : σL i₂ = i₂ := by simp [σL, h2]
            rw [heq, hdef2] at hspec1
            exact False.elim (h2 hspec1)
        · by_cases h2 : i₂ ∈ L
          · have hspec2 := (hσL_spec i₂ h2).1
            have hdef1 : σL i₁ = i₁ := by simp [σL, h1]
            rw [← heq, hdef1] at hspec2
            exact False.elim (h1 hspec2)
          · simp only [σL, h1, h2, ↓reduceDIte] at heq
            exact heq
      have hσL_surj : Function.Surjective σL := Finite.injective_iff_surjective.mp hσL_inj
      -- Therefore `S m j = 0` for all `m ∈ L` and `j ∈ U'`.
      have hS_L_out : ∀ m ∈ L, ∀ j ∈ U', S m j = 0 := by
        intro m hmL j hjU'
        rcases hσL_surj m with ⟨i, rfl⟩
        have hiL : i ∈ L := by
          by_contra hni
          simp only [σL, hni, ↓reduceDIte] at hmL
        have hne : i ≠ j := by
          intro hc; subst hc
          exact (Finset.mem_filter.mp hjU').2 (Finset.mem_filter.mp hiL).2
        have eq := hS_eq i hiL j (hU'_sub hjU')
        simp only [hne, ↓reduceIte] at eq
        rcases (hσL_spec i hiL).2.1 with h1 | h1 <;> rw [h1] at eq <;> omega
      -- Strict cardinality drop `U'.card < U.card`.
      have hcard_lt : U'.card < U.card := by
        refine Finset.card_lt_card ⟨hU'_sub, ?_⟩
        intro hsub
        have hwU' := hsub hwU
        exact (Finset.mem_filter.mp hwU').2 rfl
      -- Invariants descend to `U'`.
      have hRS' : ∀ i ∈ U', ∀ j ∈ U',
          (∑ l ∈ U', R i l * S l j) = if i = j then 1 else 0 := by
        intro i hiU' j hjU'
        rw [← hRS i (hU'_sub hiU') j (hU'_sub hjU')]
        refine Finset.sum_subset hU'_sub fun l hlU hlnotU' => ?_
        have hll : lvl l = ℓ := by
          by_contra hne_l
          exact hlnotU' (Finset.mem_filter.mpr ⟨hlU, hne_l⟩)
        have hlL : l ∈ L := Finset.mem_filter.mpr ⟨hlU, hll⟩
        rw [hS_L_out l hlL j hjU', mul_zero]
      have hup' : ∀ i ∈ U', ∀ j ∈ U', R i j ≠ 0 → lvl i ≤ lvl j :=
        fun i hi j hj hnz => hup i (hU'_sub hi) j (hU'_sub hj) hnz
      have hrow1' : ∀ i ∈ U',
          (∑ j ∈ U'.filter (fun j => lvl j = lvl i), (R i j).natAbs) ≤ 1 := by
        intro i hiU'
        refine Nat.le_trans ?_ (hrow1 i (hU'_sub hiU'))
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxU', hxl⟩
        exact Finset.mem_filter.mpr ⟨hU'_sub hxU', hxl⟩
      rcases ih U' (by omega) hRS' hup' hrow1' with ⟨ih_R, ih_S⟩
      constructor
      · intro i hiU
        by_cases hil : lvl i = ℓ
        · have hiL : i ∈ L := Finset.mem_filter.mpr ⟨hiU, hil⟩
          have hspec := hσL_spec i hiL
          refine ⟨σL i, hL_sub hspec.1, ?_, hspec.2.1, fun l hlU hll hne => ?_⟩
          · rw [(Finset.mem_filter.mp hspec.1).2, hil]
          · exact hspec.2.2 l (Finset.mem_filter.mpr ⟨hlU, by omega⟩) hne
        · have hiU' : i ∈ U' := Finset.mem_filter.mpr ⟨hiU, hil⟩
          rcases ih_R i hiU' with ⟨j, hjU', hjl, hpm1, hzero⟩
          refine ⟨j, hU'_sub hjU', hjl, hpm1, fun l hlU hll hne => ?_⟩
          exact hzero l (Finset.mem_filter.mpr ⟨hlU, by omega⟩) hll hne
      · intro i hiU j hjU hSnz
        by_cases hil : lvl i = ℓ
        · have hiL : i ∈ L := Finset.mem_filter.mpr ⟨hiU, hil⟩
          by_cases hjl : lvl j = ℓ
          · omega
          · exact False.elim (hSnz (hS_L_out i hiL j (Finset.mem_filter.mpr ⟨hjU, hjl⟩)))
        · by_cases hjl : lvl j = ℓ
          · have := hwmax i hiU; omega
          · exact ih_S i (Finset.mem_filter.mpr ⟨hiU, hil⟩) j
              (Finset.mem_filter.mpr ⟨hjU, hjl⟩) hSnz
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Inversion stability: if `IsBlockUpperSignedPerm R` and `R * S = 1`, then
`IsBlockUpperSignedPerm S` (with the same level map `lvl` and inverse permutation `σ⁻¹`). -/
lemma blockUpperSignedPerm_inv {r : ℕ} {R S : Matrix (Fin r) (Fin r) ℤ}
    (hRS : R * S = 1) (hB : IsBlockUpperSignedPerm R) :
    IsBlockUpperSignedPerm S := by
  rcases hB with ⟨lvl, σ, ε, hup, hσlvl, hε, hdiag⟩
  have hrow1 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (∑ j ∈ Finset.univ.filter (fun j => lvl j = lvl i), (R i j).natAbs) ≤ 1 := by
    intro i _
    have hmem : σ i ∈ Finset.univ.filter (fun j => lvl j = lvl i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσlvl i⟩
    rw [Finset.sum_eq_single (σ i)]
    · have hd := hdiag i (σ i) (hσlvl i).symm
      simp only [↓reduceIte] at hd
      rw [hd]
      rcases hε i with h1 | h1 <;> simp [h1]
    · intro j hj hne
      have hjl : lvl j = lvl i := (Finset.mem_filter.mp hj).2
      rw [hdiag i j hjl.symm]
      simp [hne]
    · intro hnot
      exact False.elim (hnot hmem)
  have hpeel := peel_signed_perm_levels R S lvl r Finset.univ (by simp)
    (fun i _ j _ => by
      have h := congrFun (congrFun hRS i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h)
    (fun i _ j _ hnz => hup i j hnz)
    hrow1
  have hSup : ∀ i j, S i j ≠ 0 → lvl i ≤ lvl j :=
    fun i j hnz => hpeel.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hnz
  let τ : Equiv.Perm (Fin r) := σ⁻¹
  have hτlvl : ∀ k, lvl (τ k) = lvl k := fun k => by
    rw [← hσlvl (τ k)]
    exact congrArg lvl (σ.apply_symm_apply k)
  refine ⟨lvl, τ, fun k => ε (τ k), hSup, hτlvl, fun k => hε (τ k), ?_⟩
  intro k j hkj
  let i := τ k
  have hσi : σ i = k := Equiv.apply_symm_apply σ k
  have hi_lvl : lvl i = lvl k := hτlvl k
  have hRSij := congrFun (congrFun hRS i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hRSij
  rw [Finset.sum_eq_single k] at hRSij
  · have hd := hdiag i k hi_lvl
    rw [hσi] at hd
    simp only [↓reduceIte] at hd
    rw [hd] at hRSij
    have he2 : ε i * ε i = 1 := by rcases hε i with h1 | h1 <;> simp [h1]
    have hmul := congrArg (ε i * ·) hRSij
    rw [← mul_assoc, he2, one_mul] at hmul
    rw [hmul]
    by_cases hij : j = i
    · subst hij; simp [i]
    · have hne : i ≠ j := fun h => hij h.symm
      simp [i, hne, hij]
  · intro l _ hlk
    by_cases hR0 : R i l = 0
    · simp [hR0]
    · by_cases hS0 : S l j = 0
      · simp [hS0]
      · have h1 := hup i l hR0
        have h2 := hSup l j hS0
        have hll : lvl i = lvl l := by omega
        have hd := hdiag i l hll
        rw [hσi] at hd
        simp [hd, hlk]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ k))

/-- **Main Theorem 4 (`gl_r_z_zero_entropy_rigidity`, M4)**:
Discrete `GL_r(ℤ)` Frobenius-SCC / block-upper-triangular corollary:
for every dimension `r` and every `R, S : Matrix (Fin r) (Fin r) ℤ` with `R * S = 1` and
`S * R = 1`, the following three conditions are pairwise equivalent:
- (a) `CombZeroEntropy (matAbs R)`,
- (b) `IsBlockUpperSignedPerm R`,
- (c) `CombZeroEntropy (matAbs S)` (inverse invariance). -/
theorem gl_r_z_zero_entropy_rigidity {r : ℕ} (R S : Matrix (Fin r) (Fin r) ℤ)
    (hRS : R * S = 1) (hSR : S * R = 1) :
    (CombZeroEntropy (matAbs R) ↔ IsBlockUpperSignedPerm R) ∧
    (CombZeroEntropy (matAbs R) ↔ CombZeroEntropy (matAbs S)) := by
  have hb_imp_a : ∀ {A : Matrix (Fin r) (Fin r) ℤ},
      IsBlockUpperSignedPerm A → CombZeroEntropy (matAbs A) := by
    intro A ⟨lvl, σ, ε, hup, hσlvl, hε, hdiag⟩ i T hT
    have hreach_le : ∀ {u v : Fin r}, SupportReach (matAbs A) u v → lvl u ≤ lvl v := by
      intro u v hr
      induction hr with
      | refl => exact Nat.le_refl _
      | step hed _ ih =>
        have hnz : A _ _ ≠ 0 := Int.natAbs_pos.mp hed
        exact Nat.le_trans (hup _ _ hnz) ih
    have hle : (∑ j ∈ T, matAbs A i j) ≤ ∑ j ∈ T, (if j = σ i then 1 else 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hscc := hT j hj
      have hlv : lvl i = lvl j := by
        have h1 := hreach_le hscc.1
        have h2 := hreach_le hscc.2
        omega
      unfold matAbs
      rw [hdiag i j hlv]
      by_cases hjσ : j = σ i
      · subst hjσ
        rcases hε i with h1 | h1 <;> simp [h1]
      · simp [hjσ]
    refine Nat.le_trans hle ?_
    by_cases hmem : σ i ∈ T
    · rw [Finset.sum_ite_eq' T (σ i) (fun _ => 1)]
      simp [hmem]
    · rw [Finset.sum_ite_eq' T (σ i) (fun _ => 1)]
      simp [hmem]
  have ha_imp_b : ∀ {A B : Matrix (Fin r) (Fin r) ℤ},
      A * B = 1 → CombZeroEntropy (matAbs A) → IsBlockUpperSignedPerm A := by
    intro A B hAB hze
    classical
    let outSet (i : Fin r) : Finset (Fin r) :=
      Finset.univ.filter (fun k => SupportReach (matAbs A) i k)
    let lvl (i : Fin r) : ℕ := r - (outSet i).card
    have hout_le : ∀ i, (outSet i).card ≤ r := fun i => by
      simpa using Finset.card_le_univ (outSet i)
    have hout_sub : ∀ i j, A i j ≠ 0 → outSet j ⊆ outSet i := by
      intro i j hnz k hk
      have hed : 0 < matAbs A i j := Int.natAbs_pos.mpr hnz
      have hjk : SupportReach (matAbs A) j k := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, SupportReach.step hed hjk⟩
    have hup : ∀ i j, A i j ≠ 0 → lvl i ≤ lvl j := by
      intro i j hnz
      have hcard := Finset.card_le_card (hout_sub i j hnz)
      have hi := hout_le i
      have hj := hout_le j
      dsimp [lvl]; omega
    have hsame_of_eq_lvl : ∀ i j, A i j ≠ 0 → lvl i = lvl j → SameSCC (matAbs A) i j := by
      intro i j hnz hlv
      have hed : 0 < matAbs A i j := Int.natAbs_pos.mpr hnz
      have hrij : SupportReach (matAbs A) i j := SupportReach.step hed (SupportReach.refl j)
      have hcard_eq : (outSet j).card = (outSet i).card := by
        have hi := hout_le i; have hj := hout_le j
        dsimp [lvl] at hlv; omega
      have hout_eq : outSet j = outSet i :=
        Finset.eq_of_subset_of_card_le (hout_sub i j hnz) (Nat.le_of_eq hcard_eq.symm)
      have hi_mem : i ∈ outSet i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, SupportReach.refl i⟩
      rw [← hout_eq] at hi_mem
      exact ⟨hrij, (Finset.mem_filter.mp hi_mem).2⟩
    have hrow1 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        (∑ j ∈ Finset.univ.filter (fun j => lvl j = lvl i), (A i j).natAbs) ≤ 1 := by
      intro i _
      let T := Finset.univ.filter (fun j => lvl j = lvl i ∧ A i j ≠ 0)
      have hT_scc : ∀ j ∈ T, SameSCC (matAbs A) i j := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hlv, hnz⟩
        exact hsame_of_eq_lvl i j hnz hlv.symm
      have hsum_eq :
          (∑ j ∈ Finset.univ.filter (fun j => lvl j = lvl i), (A i j).natAbs) =
          (∑ j ∈ T, matAbs A i j) := by
        symm
        refine Finset.sum_subset ?_ fun j hj hjnotT => ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
        · have hlv := (Finset.mem_filter.mp hj).2
          have hA0 : A i j = 0 := by
            by_contra hnz
            exact hjnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlv, hnz⟩)
          simp [matAbs_apply, hA0]
      rw [hsum_eq]
      exact hze i T hT_scc
    have hpeel := peel_signed_perm_levels A B lvl r Finset.univ (by simp)
      (fun i _ j _ => by
        have h := congrFun (congrFun hAB i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using h)
      (fun i _ j _ hnz => hup i j hnz)
      hrow1
    let σFun : Fin r → Fin r := fun i => Classical.choose (hpeel.1 i (Finset.mem_univ _))
    have hσ_spec : ∀ i, lvl (σFun i) = lvl i ∧ (A i (σFun i) = 1 ∨ A i (σFun i) = -1) ∧
        ∀ l, lvl l = lvl i → l ≠ σFun i → A i l = 0 := by
      intro i
      have hs := Classical.choose_spec (hpeel.1 i (Finset.mem_univ _))
      exact ⟨hs.2.1, hs.2.2.1, fun l hl hne => hs.2.2.2 l (Finset.mem_univ _) hl hne⟩
    have hBup : ∀ i j, B i j ≠ 0 → lvl i ≤ lvl j :=
      fun i j hnz => hpeel.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hnz
    have hσ_inj : Function.Injective σFun := by
      intro i₁ i₂ heq
      have hlv : lvl i₁ = lvl i₂ := by rw [← (hσ_spec i₁).1, ← (hσ_spec i₂).1, heq]
      have hrow_eq : ∀ (x j : Fin r), lvl j = lvl x →
          A x (σFun x) * B (σFun x) j = if x = j then 1 else 0 := by
        intro x j hjl
        have h1 := congrFun (congrFun hAB x) j
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        rw [Finset.sum_eq_single (σFun x)] at h1
        · exact h1
        · intro l _ hl
          by_cases hA0 : A x l = 0
          · simp [hA0]
          · by_cases hB0 : B l j = 0
            · simp [hB0]
            · have h1' := hup x l hA0
              have h2' := hBup l j hB0
              have hll : lvl l = lvl x := by omega
              simp [(hσ_spec x).2.2 l hll hl]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      have eq1 := hrow_eq i₁ i₁ rfl
      have eq2 := hrow_eq i₂ i₁ hlv
      simp only [↓reduceIte] at eq1
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at eq2
      rcases (hσ_spec i₁).2.1 with ha | ha <;> rcases (hσ_spec i₂).2.1 with hb | hb
      · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
      · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
      · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
      · rw [ha] at eq1; rw [hb, ← heq] at eq2; omega
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σFun ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
    refine ⟨lvl, σ, fun i => A i (σ i), hup, fun i => (hσ_spec i).1,
            fun i => (hσ_spec i).2.1, ?_⟩
    intro i j hlv
    by_cases hj : j = σ i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      exact (hσ_spec i).2.2 j hlv.symm hj
  refine ⟨⟨ha_imp_b hRS, hb_imp_a⟩, ?_⟩
  constructor
  · intro hR
    exact hb_imp_a (blockUpperSignedPerm_inv hRS (ha_imp_b hRS hR))
  · intro hS
    exact hb_imp_a (blockUpperSignedPerm_inv hSR (ha_imp_b hSR hS))

/-! ## Section 4: Langlands-Dual Isospectrality (M3) & Parabolic Normal Form + Trace Bound (M5) -/

/-- Simple reflection matrix `S_k^{(C)}` under Bourbaki row convention:
`s_k(α_i) = α_i - C_{k,i} α_k`, i.e., `(S_k)_{i,j} = δ_{i,j} - δ_{j,k} C_{k,i}`. -/
def simpleReflMat {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (k : Fin r) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => (if i = j then 1 else 0) - (if j = k then C k i else 0)

/-- Row-convention Weyl word representation `R_C(w)`:
`R_C([]) = 1`, `R_C(k :: ks) = R_C(ks) * S_k^{(C)}`. -/
def weylWordMat {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) : List (Fin r) → Matrix (Fin r) (Fin r) ℤ
  | [] => 1
  | k :: ks => weylWordMat C ks * simpleReflMat C k

lemma simpleReflMat_invol {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (k : Fin r) (hdiag : C k k = 2) :
    simpleReflMat C k * simpleReflMat C k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsplit :
      (∑ l : Fin r, simpleReflMat C k i l * simpleReflMat C k l j) =
      (∑ l : Fin r, if l = i then simpleReflMat C k l j else 0) -
      (∑ l : Fin r, if l = k then C k i * simpleReflMat C k l j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold simpleReflMat
    by_cases hli : l = i
    · subst hli
      by_cases hlk : l = k
      · subst hlk; simp [sub_mul]
      · simp [hlk]
    · have hil : i ≠ l := fun h => hli h.symm
      by_cases hlk : l = k
      · subst hlk; simp [hli, hil]
      · simp [hli, hil, hlk]
  rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold simpleReflMat
  rw [hdiag]
  by_cases hjk : j = k
  · subst hjk
    by_cases hij : i = j <;> simp [hij]
  · have hkj : k ≠ j := fun h => hjk h.symm
    simp [hjk, hkj]

lemma weylWordMat_append {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (u v : List (Fin r)) :
    weylWordMat C (u ++ v) = weylWordMat C v * weylWordMat C u := by
  induction u with
  | nil => simp [weylWordMat]
  | cons k ks ih =>
    simp only [List.cons_append, weylWordMat, ih, Matrix.mul_assoc]

lemma weylWordMat_inv {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (hdiag : ∀ k, C k k = 2)
    (w : List (Fin r)) :
    weylWordMat C w * weylWordMat C w.reverse = 1 ∧
    weylWordMat C w.reverse * weylWordMat C w = 1 := by
  induction w with
  | nil => simp [weylWordMat]
  | cons k ks ih =>
    simp only [List.reverse_cons, weylWordMat, weylWordMat_append, one_mul]
    have hk := simpleReflMat_invol C k (hdiag k)
    constructor
    · calc weylWordMat C ks * simpleReflMat C k * (simpleReflMat C k * weylWordMat C ks.reverse)
          = weylWordMat C ks * (simpleReflMat C k * simpleReflMat C k) * weylWordMat C ks.reverse := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hk, mul_one, ih.1]
    · calc simpleReflMat C k * weylWordMat C ks.reverse * (weylWordMat C ks * simpleReflMat C k)
          = simpleReflMat C k * (weylWordMat C ks.reverse * weylWordMat C ks) * simpleReflMat C k := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih.2, mul_one, hk]

/-- **Main Theorem 3 (`langlands_dual_isospectrality`, M3)**:
For every rank `r`, generalized Cartan matrix `C` with `∀ k, C k k = 2`, and positive integer
diagonal symmetrizer `d : Fin r → ℕ` (`∀ i, 0 < d i`) satisfying `D * C = Cᵀ * D`:
1. `D * S_k^{(Cᵀ)} = S_k^{(C)} * D` for every simple generator `k`;
2. `D * R_{Cᵀ}(w) = R_C(w) * D` and `D * |R_{Cᵀ}(w)| = |R_C(w)| * D` for every Weyl word `w`;
3. **All-power trace isospectrality**: `∀ w k, tr(|R_{Cᵀ}(w)|^k) = tr(|R_C(w)|^k)`;
4. **Exact zero-entropy duality**: `∀ w, CombZeroEntropy |R_{Cᵀ}(w)| ↔ CombZeroEntropy |R_C(w)|`. -/
theorem langlands_dual_isospectrality {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ)
    (hdiag : ∀ k, C k k = 2) (d : Fin r → ℕ) (hd_pos : ∀ i, 0 < d i)
    (hdual : Matrix.diagonal (fun i => (d i : ℤ)) * C =
      Cᵀ * Matrix.diagonal (fun i => (d i : ℤ))) :
    let DInt : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal (fun i => (d i : ℤ))
    let DNat : Matrix (Fin r) (Fin r) ℕ := Matrix.diagonal d
    (∀ k, DInt * simpleReflMat Cᵀ k = simpleReflMat C k * DInt) ∧
    (∀ w, DInt * weylWordMat Cᵀ w = weylWordMat C w * DInt) ∧
    (∀ w, DNat * matAbs (weylWordMat Cᵀ w) = matAbs (weylWordMat C w) * DNat) ∧
    (∀ w k, Matrix.trace (matAbs (weylWordMat Cᵀ w) ^ k) =
            Matrix.trace (matAbs (weylWordMat C w) ^ k)) ∧
    (∀ w, CombZeroEntropy (matAbs (weylWordMat Cᵀ w)) ↔
          CombZeroEntropy (matAbs (weylWordMat C w))) := by
  let DInt : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal (fun i => (d i : ℤ))
  let DNat : Matrix (Fin r) (Fin r) ℕ := Matrix.diagonal d
  have hdual_ij : ∀ i j : Fin r, (d i : ℤ) * C i j = C j i * (d j : ℤ) := by
    intro i j
    have h := congrFun (congrFun hdual i) j
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] using h
  have hrefl : ∀ k, DInt * simpleReflMat Cᵀ k = simpleReflMat C k * DInt := by
    intro k
    ext i j
    simp only [DInt, Matrix.diagonal_mul, Matrix.mul_diagonal, simpleReflMat, Matrix.transpose_apply]
    by_cases hjk : j = k
    · subst hjk
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte, zero_sub, mul_neg, neg_mul]
        exact congrArg (-·) (hdual_ij i j)
    · by_cases hij : i = j
      · subst hij; simp [hjk]
      · simp [hij, hjk]
  have hword : ∀ w, DInt * weylWordMat Cᵀ w = weylWordMat C w * DInt := by
    intro w
    induction w with
    | nil => simp [weylWordMat]
    | cons k ks ih =>
      simp only [weylWordMat]
      calc DInt * (weylWordMat Cᵀ ks * simpleReflMat Cᵀ k)
          = (DInt * weylWordMat Cᵀ ks) * simpleReflMat Cᵀ k := (Matrix.mul_assoc _ _ _).symm
        _ = (weylWordMat C ks * DInt) * simpleReflMat Cᵀ k := by rw [ih]
        _ = weylWordMat C ks * (DInt * simpleReflMat Cᵀ k) := Matrix.mul_assoc _ _ _
        _ = weylWordMat C ks * (simpleReflMat C k * DInt) := by rw [hrefl k]
        _ = (weylWordMat C ks * simpleReflMat C k) * DInt := (Matrix.mul_assoc _ _ _).symm
  have habs_word : ∀ w, DNat * matAbs (weylWordMat Cᵀ w) = matAbs (weylWordMat C w) * DNat := by
    intro w
    ext i j
    simp only [DNat, Matrix.diagonal_mul, Matrix.mul_diagonal, matAbs]
    have h := congrFun (congrFun (hword w) i) j
    simp only [DInt, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hab := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using hab
  have hpow_sim : ∀ w k,
      DNat * (matAbs (weylWordMat Cᵀ w) ^ k) = (matAbs (weylWordMat C w) ^ k) * DNat := by
    intro w k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      calc DNat * (matAbs (weylWordMat Cᵀ w) * matAbs (weylWordMat Cᵀ w) ^ m)
          = (DNat * matAbs (weylWordMat Cᵀ w)) * matAbs (weylWordMat Cᵀ w) ^ m :=
              (Matrix.mul_assoc _ _ _).symm
        _ = (matAbs (weylWordMat C w) * DNat) * matAbs (weylWordMat Cᵀ w) ^ m := by rw [habs_word w]
        _ = matAbs (weylWordMat C w) * (DNat * matAbs (weylWordMat Cᵀ w) ^ m) :=
              Matrix.mul_assoc _ _ _
        _ = matAbs (weylWordMat C w) * ((matAbs (weylWordMat C w) ^ m) * DNat) := by rw [ih]
        _ = (matAbs (weylWordMat C w) * matAbs (weylWordMat C w) ^ m) * DNat :=
              (Matrix.mul_assoc _ _ _).symm
  have htrace : ∀ w k,
      Matrix.trace (matAbs (weylWordMat Cᵀ w) ^ k) =
      Matrix.trace (matAbs (weylWordMat C w) ^ k) := by
    intro w k
    unfold Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun (congrFun (hpow_sim w k) i) i
    simp only [DNat, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    rw [Nat.mul_comm _ (d i)] at h
    exact Nat.eq_of_mul_eq_mul_left (hd_pos i) h
  have hze_dual : ∀ w, CombZeroEntropy (matAbs (weylWordMat Cᵀ w)) ↔
      CombZeroEntropy (matAbs (weylWordMat C w)) := by
    have hone_dir : ∀ (A Ainv B Binv : Matrix (Fin r) (Fin r) ℤ) (e : Fin r → ℕ),
        (∀ i, 0 < e i) →
        A * Ainv = 1 → Ainv * A = 1 → B * Binv = 1 → Binv * B = 1 →
        (∀ i j, (e i : ℤ) * B i j = A i j * (e j : ℤ)) →
        CombZeroEntropy (matAbs A) → CombZeroEntropy (matAbs B) := by
      intro A Ainv B Binv e hepos hAAi hAiA hBBi hBiB hsim hzeA
      rcases (gl_r_z_zero_entropy_rigidity A Ainv hAAi hAiA).1.mp hzeA with
        ⟨lvl, σ, ε, hup, hσlvl, hε, hdiagA⟩
      have hnz_iff : ∀ i j, B i j ≠ 0 ↔ A i j ≠ 0 := by
        intro i j
        have hs := hsim i j
        have hi := hepos i; have hj := hepos j
        constructor
        · intro hB0 hA0
          rw [hA0, zero_mul] at hs
          rcases Int.mul_eq_zero.mp hs with h1 | h2
          · omega
          · exact hB0 h2
        · intro hA0 hB0
          rw [hB0, mul_zero] at hs
          rcases Int.mul_eq_zero.mp hs.symm with h1 | h2
          · exact hA0 h1
          · omega
      have he_le : ∀ i, e i ≤ e (σ i) := by
        intro i
        have hs := hsim i (σ i)
        have hAi : A i (σ i) = ε i := by
          have := hdiagA i (σ i) (hσlvl i).symm; simpa using this
        rw [hAi] at hs
        have hab := congrArg Int.natAbs hs
        have hε1 : (ε i).natAbs = 1 := by rcases hε i with h1 | h1 <;> simp [h1]
        rw [Int.natAbs_mul, Int.natAbs_mul, hε1, one_mul] at hab
        have hBnz : B i (σ i) ≠ 0 :=
          (hnz_iff i (σ i)).mpr (by rw [hAi]; rcases hε i with h1 | h1 <;> simp [h1])
        have hBpos : 1 ≤ (B i (σ i)).natAbs := Int.natAbs_pos.mpr hBnz
        simp only [Int.natAbs_natCast] at hab
        calc e i = e i * 1 := (Nat.mul_one _).symm
          _ ≤ e i * (B i (σ i)).natAbs := Nat.mul_le_mul_left _ hBpos
          _ = e (σ i) := hab
      have hsum_σ : (∑ i : Fin r, e (σ i)) = ∑ i : Fin r, e i :=
        Equiv.sum_comp σ e
      have he_eq : ∀ i, e i = e (σ i) := by
        intro i
        by_contra hne
        have hlt : e i < e (σ i) := Nat.lt_of_le_of_ne (he_le i) hne
        have hstrict := Finset.sum_lt_sum (fun j _ => he_le j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      have hB_block : IsBlockUpperSignedPerm B := by
        refine ⟨lvl, σ, ε, fun i j hnz => hup i j ((hnz_iff i j).mp hnz), hσlvl, hε, ?_⟩
        intro i j hlv
        by_cases hj : j = σ i
        · subst hj
          have hs := hsim i (σ i)
          have hAi : A i (σ i) = ε i := by
            have := hdiagA i (σ i) hlv; simpa using this
          rw [hAi, ← he_eq i, mul_comm (ε i)] at hs
          have hpos : (e i : ℤ) ≠ 0 := by have := hepos i; omega
          have hB_eq : B i (σ i) = ε i := mul_left_cancel₀ hpos hs
          simp [hB_eq]
        · have hA0 : A i j = 0 := by have := hdiagA i j hlv; simpa [hj] using this
          have hB0 : B i j = 0 := by
            by_contra hnz
            exact ((hnz_iff i j).mp hnz) hA0
          simp [hj, hB0]
      exact (gl_r_z_zero_entropy_rigidity B Binv hBBi hBiB).1.mpr hB_block
    intro w
    have hdiagT : ∀ k, Cᵀ k k = 2 := hdiag
    have hwC := weylWordMat_inv C hdiag w
    have hwCT := weylWordMat_inv Cᵀ hdiagT w
    have hsim1 : ∀ i j, (d i : ℤ) * weylWordMat Cᵀ w i j = weylWordMat C w i j * (d j : ℤ) := by
      intro i j
      have h := congrFun (congrFun (hword w) i) j
      simpa [DInt, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
    let P : ℕ := ∏ i : Fin r, d i
    have hPpos : 0 < P :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.ne_of_gt (hd_pos i))
    have hPdvd : ∀ i : Fin r, d i ∣ P := fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    let e : Fin r → ℕ := fun i => P / d i
    have he_mul : ∀ i, e i * d i = P := fun i => Nat.div_mul_cancel (hPdvd i)
    have he_pos : ∀ i, 0 < e i := fun i => by
      have hm := he_mul i
      by_contra h0
      have : e i = 0 := by omega
      rw [this, zero_mul] at hm; omega
    have hsim2 : ∀ i j, (e i : ℤ) * weylWordMat C w i j = weylWordMat Cᵀ w i j * (e j : ℤ) := by
      intro i j
      have h1 := congrArg (fun z : ℤ => (e i : ℤ) * z * (e j : ℤ)) (hsim1 i j)
      have hPei : (e i : ℤ) * (d i : ℤ) = (P : ℤ) := by exact_mod_cast he_mul i
      have hPej : (d j : ℤ) * (e j : ℤ) = (P : ℤ) := by
        rw [mul_comm]; exact_mod_cast he_mul j
      have hL : (e i : ℤ) * ((d i : ℤ) * weylWordMat Cᵀ w i j) * (e j : ℤ) =
          (P : ℤ) * (weylWordMat Cᵀ w i j * (e j : ℤ)) := by
        rw [← mul_assoc (e i : ℤ), hPei, mul_assoc]
      have hR : (e i : ℤ) * (weylWordMat C w i j * (d j : ℤ)) * (e j : ℤ) =
          (P : ℤ) * ((e i : ℤ) * weylWordMat C w i j) := by
        calc (e i : ℤ) * (weylWordMat C w i j * (d j : ℤ)) * (e j : ℤ)
            = ((e i : ℤ) * weylWordMat C w i j) * ((d j : ℤ) * (e j : ℤ)) := by ring
          _ = ((e i : ℤ) * weylWordMat C w i j) * (P : ℤ) := by rw [hPej]
          _ = (P : ℤ) * ((e i : ℤ) * weylWordMat C w i j) := mul_comm _ _
      rw [hL, hR] at h1
      have hPne : (P : ℤ) ≠ 0 := by omega
      exact (mul_left_cancel₀ hPne h1).symm
    exact ⟨hone_dir _ _ _ _ e he_pos hwCT.1 hwCT.2 hwC.1 hwC.2 hsim2,
           hone_dir _ _ _ _ d hd_pos hwC.1 hwC.2 hwCT.1 hwCT.2 hsim1⟩
  exact ⟨hrefl, hword, habs_word, htrace, hze_dual⟩

/-- Existence of a sorting permutation `perm : Equiv.Perm (Fin r)` putting any `lvl : Fin r → ℕ`
into non-decreasing order. -/
lemma exists_sorting_perm {r : ℕ} (lvl : Fin r → ℕ) :
    ∃ perm : Equiv.Perm (Fin r), ∀ i j : Fin r, i.val ≤ j.val → lvl (perm i) ≤ lvl (perm j) := by
  induction r with
  | zero =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨w, _, hwmax⟩ := Finset.univ.exists_max_image lvl Finset.univ_nonempty
    let dropW : Fin m → Fin (m + 1) := fun i =>
      if i.val < w.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    have hdrop_ne : ∀ i : Fin m, dropW i ≠ w := by
      intro i hc
      have hv := congrArg Fin.val hc
      simp only [dropW] at hv
      split_ifs at hv <;> simp at hv <;> omega
    have hdrop_inj : Function.Injective dropW := by
      intro a b h
      have hv := congrArg Fin.val h
      simp only [dropW] at hv
      split_ifs at hv <;> simp at hv <;> apply Fin.ext <;> omega
    rcases ih (fun i => lvl (dropW i)) with ⟨p', hp'mono⟩
    let permFun : Fin (m + 1) → Fin (m + 1) := fun i =>
      if h : i.val < m then dropW (p' ⟨i.val, h⟩) else w
    have hperm_inj : Function.Injective permFun := by
      intro a b h
      dsimp only [permFun] at h
      split_ifs at h with ha hb hb
      · have hp := p'.injective (hdrop_inj h)
        have hv := congrArg Fin.val hp
        exact Fin.ext hv
      · exact False.elim (hdrop_ne _ h)
      · exact False.elim (hdrop_ne _ h.symm)
      · apply Fin.ext; omega
    let perm : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective permFun ⟨hperm_inj, Finite.injective_iff_surjective.mp hperm_inj⟩
    refine ⟨perm, fun i j hij => ?_⟩
    change lvl (permFun i) ≤ lvl (permFun j)
    dsimp only [permFun]
    split_ifs with hi hj hj
    · exact hp'mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · exact hwmax _ (Finset.mem_univ _)
    · omega
    · exact Nat.le_refl _

/-- **Main Theorem 5 (`parabolic_permutation_normal_form_and_trace_bound`, M5)**:
For every `R, S : Matrix (Fin r) (Fin r) ℤ` with `R * S = 1`, `S * R = 1`, and
`CombZeroEntropy (matAbs R)`:
1. There exists a sorting permutation `perm : Equiv.Perm (Fin r)` and non-decreasing block levels
   `blvl : Fin r → ℕ` such that the conjugated matrix `R.submatrix perm perm` (`fun i j => R (perm i) (perm j)`)
   is strictly block upper-triangular with signed-permutation diagonal blocks (`σ' : Equiv.Perm (Fin r)`, `ε' : Fin r → ℤ`);
2. For every `k : ℕ` and every `i : Fin r`, `(matAbs R ^ k) i i ≤ 1`;
3. **Universal pure-integer zero-entropy trace bound**: for every `k : ℕ`,
   `Matrix.trace (matAbs R ^ k) ≤ r`. -/
theorem parabolic_permutation_normal_form_and_trace_bound {r : ℕ}
    (R S : Matrix (Fin r) (Fin r) ℤ) (hRS : R * S = 1) (hSR : S * R = 1)
    (hze : CombZeroEntropy (matAbs R)) :
    (∃ (perm : Equiv.Perm (Fin r)) (blvl : Fin r → ℕ) (σ' : Equiv.Perm (Fin r)) (ε' : Fin r → ℤ),
      (∀ i j : Fin r, i.val ≤ j.val → blvl i ≤ blvl j) ∧
      (∀ i j : Fin r, R (perm i) (perm j) ≠ 0 → blvl i ≤ blvl j) ∧
      (∀ i : Fin r, blvl (σ' i) = blvl i) ∧
      (∀ i : Fin r, ε' i = 1 ∨ ε' i = -1) ∧
      (∀ i j : Fin r, blvl i = blvl j → R (perm i) (perm j) = if j = σ' i then ε' i else 0)) ∧
    (∀ (k : ℕ) (i : Fin r), (matAbs R ^ k) i i ≤ 1) ∧
    (∀ k : ℕ, Matrix.trace (matAbs R ^ k) ≤ r) := by
  rcases (gl_r_z_zero_entropy_rigidity R S hRS hSR).1.mp hze with
    ⟨lvl, σ, ε, hup, hσlvl, hε, hdiag⟩
  rcases exists_sorting_perm lvl with ⟨perm, hpmono⟩
  let blvl : Fin r → ℕ := fun i => lvl (perm i)
  let σConj : Equiv.Perm (Fin r) := perm.trans (σ.trans perm.symm)
  let ε' : Fin r → ℤ := fun i => ε (perm i)
  have hpow_struct : ∀ k : ℕ,
      (∀ i j : Fin r, 0 < (matAbs R ^ k) i j → lvl i ≤ lvl j) ∧
      (∀ i j : Fin r, lvl i = lvl j → (matAbs R ^ k) i j = if j = (σ ^ k) i then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i j h => ?_, fun i j _ => ?_⟩
      · simp only [pow_zero, Matrix.one_apply] at h
        by_cases hij : i = j
        · subst hij; exact Nat.le_refl _
        · simp [hij] at h
      · simp only [pow_zero, Matrix.one_apply, Equiv.Perm.one_apply]
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := fun hc => h hc.symm
          simp [h, h']
    | succ m ih =>
      have hσpow_lvl : ∀ (t : ℕ) (x : Fin r), lvl ((σ ^ t) x) = lvl x := by
        intro t
        induction t with
        | zero => intro x; rfl
        | succ s ihs =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply, hσlvl, ihs]
      refine ⟨fun i j hpos => ?_, fun i j hlv => ?_⟩
      · rw [pow_succ', Matrix.mul_apply] at hpos
        obtain ⟨l, _, hlpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        have h1 : 0 < matAbs R i l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hlpos)
        have h2 : 0 < (matAbs R ^ m) l j := Nat.pos_of_ne_zero (right_ne_zero_of_mul hlpos)
        exact Nat.le_trans (hup i l (Int.natAbs_pos.mp h1)) (ih.1 l j h2)
      · rw [pow_succ', Matrix.mul_apply]
        have hstep : (matAbs R * matAbs R ^ m) i j =
            ∑ l : Fin r, matAbs R i l * (matAbs R ^ m) l j := rfl
        rw [Finset.sum_eq_single (σ i)]
        · have hd := hdiag i (σ i) (hσlvl i).symm
          simp only [↓reduceIte] at hd
          have habs1 : matAbs R i (σ i) = 1 := by
            unfold matAbs; rw [hd]; rcases hε i with h | h <;> simp [h]
          rw [habs1, one_mul, ih.2 (σ i) j (by rw [hσlvl i, hlv])]
          rw [pow_succ, Equiv.Perm.mul_apply]
        · intro l _ hl
          by_cases h1 : matAbs R i l = 0
          · rw [h1, zero_mul]
          · by_cases h2 : (matAbs R ^ m) l j = 0
            · rw [h2, mul_zero]
            · have hle1 := hup i l (Int.natAbs_pos.mp (Nat.pos_of_ne_zero h1))
              have hle2 := ih.1 l j (Nat.pos_of_ne_zero h2)
              have hll : lvl i = lvl l := by omega
              have hd := hdiag i l hll
              simp [matAbs_apply, hd, hl]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
  have hdiag_le1 : ∀ (k : ℕ) (i : Fin r), (matAbs R ^ k) i i ≤ 1 := by
    intro k i
    rw [(hpow_struct k).2 i i rfl]
    split_ifs <;> omega
  have htr_le : ∀ k : ℕ, Matrix.trace (matAbs R ^ k) ≤ r := by
    intro k
    unfold Matrix.trace Matrix.diag
    calc (∑ i : Fin r, (matAbs R ^ k) i i)
        ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => hdiag_le1 k i
      _ = r := by simp
  refine ⟨⟨perm, blvl, σConj, ε', hpmono, fun i j hnz => hup (perm i) (perm j) hnz,
           fun i => ?_, fun i => hε (perm i), fun i j hlv => ?_⟩, hdiag_le1, htr_le⟩
  · simp [blvl, σConj, hσlvl]
  · rw [hdiag (perm i) (perm j) hlv]
    by_cases hj : j = σConj i
    · subst hj
      simp [σConj, ε']
    · have hne : perm j ≠ σ (perm i) := by
        intro hc
        apply hj
        apply perm.injective
        simpa [σConj] using hc
      simp [hj, hne, ε']

/-! ## Section 5: Decidable 2×2 & 3×3 Bridges, `Matrix.charpoly`, and Full $A_3 = S_4$ Census (M6) -/

/-- Exact characteristic polynomial expansion for `Matrix (Fin 2) (Fin 2) ℤ` via native
`Matrix.charpoly` and `Matrix.det_fin_two`. -/
lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.charpoly =
      X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne M 0 1 (by decide),
    Matrix.charmatrix_apply_ne M 1 0 (by decide),
    map_add, map_sub, map_mul]
  ring

/-- Exact characteristic polynomial expansion for `Matrix (Fin 3) (Fin 3) ℤ` via native
`Matrix.charpoly` and `Matrix.det_fin_three`. -/
lemma charpoly_fin_three_eq (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.charpoly =
      X ^ 3
      - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2
      + C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2
           - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1) * X
      - C (M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1
           - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 - M 0 2 * M 1 1 * M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne M 0 1 (by decide),
    Matrix.charmatrix_apply_ne M 0 2 (by decide),
    Matrix.charmatrix_apply_ne M 1 0 (by decide),
    Matrix.charmatrix_apply_ne M 1 2 (by decide),
    Matrix.charmatrix_apply_ne M 2 0 (by decide),
    Matrix.charmatrix_apply_ne M 2 1 (by decide),
    map_add, map_sub, map_mul]
  ring

/-- Decidable 2-vertex support reachability (`≤ 1` step suffices on `Fin 2`). -/
def reach2 (M : Matrix (Fin 2) (Fin 2) ℕ) (i j : Fin 2) : Bool :=
  decide (i = j) || decide (0 < M i j)

lemma reach2_iff (M : Matrix (Fin 2) (Fin 2) ℕ) (i j : Fin 2) :
    reach2 M i j = true ↔ SupportReach M i j := by
  constructor
  · intro h
    unfold reach2 at h
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with rfl | hed
    · exact SupportReach.refl _
    · exact SupportReach.step hed (SupportReach.refl _)
  · intro h
    induction h with
    | refl u => simp [reach2]
    | @step u v w hed _ ih =>
      unfold reach2 at ih ⊢
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ih ⊢
      rcases ih with rfl | hvw
      · exact Or.inr hed
      · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- Decidable combinatorial zero-entropy check for `2 × 2` nonnegative integer matrices. -/
def isCombZeroEntropy2 (M : Matrix (Fin 2) (Fin 2) ℕ) : Bool :=
  decide (∀ i : Fin 2, (∑ j : Fin 2, if reach2 M i j && reach2 M j i then M i j else 0) ≤ 1)

lemma isCombZeroEntropy2_iff (M : Matrix (Fin 2) (Fin 2) ℕ) :
    isCombZeroEntropy2 M = true ↔ CombZeroEntropy M := by
  unfold isCombZeroEntropy2 CombZeroEntropy
  rw [decide_eq_true_eq]
  constructor
  · intro h i S hS
    refine Nat.le_trans ?_ (h i)
    calc (∑ j ∈ S, M i j)
        = ∑ j ∈ S, (if reach2 M i j && reach2 M j i then M i j else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have h1 : reach2 M i j = true := (reach2_iff M i j).mpr (hS j hj).1
            have h2 : reach2 M j i = true := (reach2_iff M j i).mpr (hS j hj).2
            simp [h1, h2]
      _ ≤ ∑ j : Fin 2, (if reach2 M i j && reach2 M j i then M i j else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => Nat.zero_le _
  · intro h i
    let S := Finset.univ.filter (fun j : Fin 2 => reach2 M i j && reach2 M j i)
    have hS : ∀ j ∈ S, SameSCC M i j := by
      intro j hj
      have hb := (Finset.mem_filter.mp hj).2
      rw [Bool.and_eq_true] at hb
      exact ⟨(reach2_iff M i j).mp hb.1, (reach2_iff M j i).mp hb.2⟩
    have hEq : (∑ j : Fin 2, if reach2 M i j && reach2 M j i then M i j else 0) = ∑ j ∈ S, M i j := by
      rw [Finset.sum_filter]
    rw [hEq]
    exact h i S hS

/-- Decidable 3-vertex support reachability (`≤ 2` steps suffice on `Fin 3`). -/
def reach3 (M : Matrix (Fin 3) (Fin 3) ℕ) (i j : Fin 3) : Bool :=
  decide (i = j) || decide (0 < M i j) ||
    decide (∃ k : Fin 3, 0 < M i k ∧ 0 < M k j)

lemma reach3_iff (M : Matrix (Fin 3) (Fin 3) ℕ) (i j : Fin 3) :
    reach3 M i j = true ↔ SupportReach M i j := by
  constructor
  · intro h
    unfold reach3 at h
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
    rcases h with (rfl | hed) | ⟨k, h1, h2⟩
    · exact SupportReach.refl _
    · exact SupportReach.step hed (SupportReach.refl _)
    · exact SupportReach.step h1 (SupportReach.step h2 (SupportReach.refl _))
  · intro h
    induction h with
    | refl u => simp [reach3]
    | @step u v w hed _ ih =>
      unfold reach3 at ih ⊢
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at ih ⊢
      rcases ih with (rfl | hvw) | ⟨k, hvk, hkw⟩
      · exact Or.inl (Or.inr hed)
      · exact Or.inr ⟨v, hed, hvw⟩
      · by_cases huw : u = w
        · exact Or.inl (Or.inl huw)
        · by_cases huv : u = v
          · subst huv; exact Or.inr ⟨k, hvk, hkw⟩
          · by_cases hvk_eq : v = k
            · subst hvk_eq; exact Or.inr ⟨v, hed, hkw⟩
            · by_cases hkw_eq : k = w
              · subst hkw_eq; exact Or.inr ⟨v, hed, hvk⟩
              · by_cases huk : u = k
                · subst huk; exact Or.inl (Or.inr hkw)
                · by_cases hvw_eq : v = w
                  · subst hvw_eq; exact Or.inl (Or.inr hed)
                  · exfalso
                    fin_cases u <;> fin_cases v <;> fin_cases k <;> fin_cases w <;> simp_all

/-- Decidable combinatorial zero-entropy check for `3 × 3` nonnegative integer matrices. -/
def isCombZeroEntropy3 (M : Matrix (Fin 3) (Fin 3) ℕ) : Bool :=
  decide (∀ i : Fin 3, (∑ j : Fin 3, if reach3 M i j && reach3 M j i then M i j else 0) ≤ 1)

lemma isCombZeroEntropy3_iff (M : Matrix (Fin 3) (Fin 3) ℕ) :
    isCombZeroEntropy3 M = true ↔ CombZeroEntropy M := by
  unfold isCombZeroEntropy3 CombZeroEntropy
  rw [decide_eq_true_eq]
  constructor
  · intro h i S hS
    refine Nat.le_trans ?_ (h i)
    calc (∑ j ∈ S, M i j)
        = ∑ j ∈ S, (if reach3 M i j && reach3 M j i then M i j else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have h1 : reach3 M i j = true := (reach3_iff M i j).mpr (hS j hj).1
            have h2 : reach3 M j i = true := (reach3_iff M j i).mpr (hS j hj).2
            simp [h1, h2]
      _ ≤ ∑ j : Fin 3, (if reach3 M i j && reach3 M j i then M i j else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => Nat.zero_le _
  · intro h i
    let S := Finset.univ.filter (fun j : Fin 3 => reach3 M i j && reach3 M j i)
    have hS : ∀ j ∈ S, SameSCC M i j := by
      intro j hj
      have hb := (Finset.mem_filter.mp hj).2
      rw [Bool.and_eq_true] at hb
      exact ⟨(reach3_iff M i j).mp hb.1, (reach3_iff M j i).mp hb.2⟩
    have hEq : (∑ j : Fin 3, if reach3 M i j && reach3 M j i then M i j else 0) = ∑ j ∈ S, M i j := by
      rw [Finset.sum_filter]
    rw [hEq]
    exact h i S hS

/-- Flat `2 × 2` integer matrix record for fast kernel-decidable rank-2 Weyl group enumeration. -/
structure M2 where
  a00 : ℤ
  a01 : ℤ
  a10 : ℤ
  a11 : ℤ
  deriving DecidableEq, Repr

/-- Flat `3 × 3` integer matrix record for fast kernel-decidable rank-3 Weyl group enumeration. -/
structure M3 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  deriving DecidableEq, Repr

def m2ToMat (M : M2) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M.a00, M.a01; M.a10, M.a11]

def matToM2 (M : Matrix (Fin 2) (Fin 2) ℤ) : M2 :=
  ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩

def m2Mul (A B : M2) : M2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

lemma m2ToMat_matToM2 (M : Matrix (Fin 2) (Fin 2) ℤ) : m2ToMat (matToM2 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma m2ToMat_mul (A B : M2) : m2ToMat (m2Mul A B) = m2ToMat A * m2ToMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m2ToMat, m2Mul, Matrix.mul_apply, Fin.sum_univ_two]

def m3ToMat (M : M3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![M.a00, M.a01, M.a02; M.a10, M.a11, M.a12; M.a20, M.a21, M.a22]

def matToM3 (M : Matrix (Fin 3) (Fin 3) ℤ) : M3 :=
  ⟨M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2, M 2 0, M 2 1, M 2 2⟩

def m3Mul (A B : M3) : M3 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

lemma m3ToMat_matToM3 (M : Matrix (Fin 3) (Fin 3) ℤ) : m3ToMat (matToM3 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma m3ToMat_mul (A B : M3) : m3ToMat (m3Mul A B) = m3ToMat A * m3ToMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [m3ToMat, m3Mul, Matrix.mul_apply, Fin.sum_univ_three]

lemma m3ToMat_inj {A B : M3} (h : m3ToMat A = m3ToMat B) : A = B := by
  have h00 : A.a00 = B.a00 := congrFun (congrFun h 0) 0
  have h01 : A.a01 = B.a01 := congrFun (congrFun h 0) 1
  have h02 : A.a02 = B.a02 := congrFun (congrFun h 0) 2
  have h10 : A.a10 = B.a10 := congrFun (congrFun h 1) 0
  have h11 : A.a11 = B.a11 := congrFun (congrFun h 1) 1
  have h12 : A.a12 = B.a12 := congrFun (congrFun h 1) 2
  have h20 : A.a20 = B.a20 := congrFun (congrFun h 2) 0
  have h21 : A.a21 = B.a21 := congrFun (congrFun h 2) 1
  have h22 : A.a22 = B.a22 := congrFun (congrFun h 2) 2
  cases A; cases B; simp_all

/-- Row-sign extraction and decidable row-sign-coherence checks for `M2` and `M3`. -/
def rowSign2 (a b : ℤ) : ℤ := if a < 0 || b < 0 then -1 else 1

def m2RowSignFn (M : M2) : Fin 2 → ℤ
  | ⟨0, _⟩ => rowSign2 M.a00 M.a01
  | ⟨1, _⟩ => rowSign2 M.a10 M.a11

def m2HasRowSigns (M : M2) : Bool :=
  decide (M.a00 = rowSign2 M.a00 M.a01 * M.a00.natAbs) &&
  decide (M.a01 = rowSign2 M.a00 M.a01 * M.a01.natAbs) &&
  decide (M.a10 = rowSign2 M.a10 M.a11 * M.a10.natAbs) &&
  decide (M.a11 = rowSign2 M.a10 M.a11 * M.a11.natAbs)

lemma m2HasRowSigns_sound (M : M2) (h : m2HasRowSigns M = true) :
    HasRowSigns (m2ToMat M) (m2RowSignFn M) := by
  unfold m2HasRowSigns at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> unfold m2RowSignFn rowSign2 <;> split_ifs <;> simp
  · fin_cases i <;> fin_cases j
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2

def rowSign3 (a b c : ℤ) : ℤ := if a < 0 || b < 0 || c < 0 then -1 else 1

def m3RowSignFn (M : M3) : Fin 3 → ℤ
  | ⟨0, _⟩ => rowSign3 M.a00 M.a01 M.a02
  | ⟨1, _⟩ => rowSign3 M.a10 M.a11 M.a12
  | ⟨2, _⟩ => rowSign3 M.a20 M.a21 M.a22

def m3HasRowSigns (M : M3) : Bool :=
  decide (M.a00 = rowSign3 M.a00 M.a01 M.a02 * M.a00.natAbs) &&
  decide (M.a01 = rowSign3 M.a00 M.a01 M.a02 * M.a01.natAbs) &&
  decide (M.a02 = rowSign3 M.a00 M.a01 M.a02 * M.a02.natAbs) &&
  decide (M.a10 = rowSign3 M.a10 M.a11 M.a12 * M.a10.natAbs) &&
  decide (M.a11 = rowSign3 M.a10 M.a11 M.a12 * M.a11.natAbs) &&
  decide (M.a12 = rowSign3 M.a10 M.a11 M.a12 * M.a12.natAbs) &&
  decide (M.a20 = rowSign3 M.a20 M.a21 M.a22 * M.a20.natAbs) &&
  decide (M.a21 = rowSign3 M.a20 M.a21 M.a22 * M.a21.natAbs) &&
  decide (M.a22 = rowSign3 M.a20 M.a21 M.a22 * M.a22.natAbs)

def m3HasNonzeroRows (M : M3) : Bool :=
  (decide (M.a00 ≠ 0) || decide (M.a01 ≠ 0) || decide (M.a02 ≠ 0)) &&
  (decide (M.a10 ≠ 0) || decide (M.a11 ≠ 0) || decide (M.a12 ≠ 0)) &&
  (decide (M.a20 ≠ 0) || decide (M.a21 ≠ 0) || decide (M.a22 ≠ 0))

lemma m3HasRowSigns_sound (M : M3) (h : m3HasRowSigns M = true) :
    HasRowSigns (m3ToMat M) (m3RowSignFn M) := by
  unfold m3HasRowSigns at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> unfold m3RowSignFn rowSign3 <;> split_ifs <;> simp
  · fin_cases i <;> fin_cases j
    · exact h.1.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2

lemma m3HasNonzeroRows_sound (M : M3) (h : m3HasNonzeroRows M = true) :
    HasNonzeroRows (m3ToMat M) := by
  unfold m3HasNonzeroRows at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro i
  fin_cases i
  · rcases h.1.1 with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rcases h.1.2 with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rcases h.2 with (h0 | h1) | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- Fast decidable submultiplicativity equality test for row-sign-coherent `3 × 3` matrices. -/
def m3SubmultEqBool (A B : M3) : Bool :=
  let AB := m3Mul A B
  let eA := m3RowSignFn A
  let eB := m3RowSignFn B
  let eAB := m3RowSignFn AB
  (decide (A.a00 = 0) || decide (eA 0 * eB 0 = eAB 0)) &&
  (decide (A.a01 = 0) || decide (eA 0 * eB 1 = eAB 0)) &&
  (decide (A.a02 = 0) || decide (eA 0 * eB 2 = eAB 0)) &&
  (decide (A.a10 = 0) || decide (eA 1 * eB 0 = eAB 1)) &&
  (decide (A.a11 = 0) || decide (eA 1 * eB 1 = eAB 1)) &&
  (decide (A.a12 = 0) || decide (eA 1 * eB 2 = eAB 1)) &&
  (decide (A.a20 = 0) || decide (eA 2 * eB 0 = eAB 2)) &&
  (decide (A.a21 = 0) || decide (eA 2 * eB 1 = eAB 2)) &&
  (decide (A.a22 = 0) || decide (eA 2 * eB 2 = eAB 2))

lemma m3SubmultEqBool_iff (A B : M3)
    (hA : m3HasRowSigns A = true) (hB : m3HasRowSigns B = true)
    (hAB : m3HasRowSigns (m3Mul A B) = true) (hBnz : m3HasNonzeroRows B = true) :
    m3SubmultEqBool A B = true ↔
      matAbs (m3ToMat A * m3ToMat B) = matAbs (m3ToMat A) * matAbs (m3ToMat B) := by
  have hchar := entrywise_submultiplicativity_and_equality_char.2.2.2.1
    (m3ToMat A) (m3ToMat B) (m3RowSignFn A) (m3RowSignFn B) (m3RowSignFn (m3Mul A B))
    (m3HasRowSigns_sound A hA) (m3HasRowSigns_sound B hB)
    (by rw [← m3ToMat_mul]; exact m3HasRowSigns_sound (m3Mul A B) hAB)
    (m3HasNonzeroRows_sound B hBnz)
  rw [hchar]
  unfold m3SubmultEqBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h i l hnz
    fin_cases i <;> fin_cases l <;> simp_all [m3ToMat]
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hz : A.a00 = 0
      · exact Or.inl hz
      · exact Or.inr (h 0 0 hz)
    · by_cases hz : A.a01 = 0
      · exact Or.inl hz
      · exact Or.inr (h 0 1 hz)
    · by_cases hz : A.a02 = 0
      · exact Or.inl hz
      · exact Or.inr (h 0 2 hz)
    · by_cases hz : A.a10 = 0
      · exact Or.inl hz
      · exact Or.inr (h 1 0 hz)
    · by_cases hz : A.a11 = 0
      · exact Or.inl hz
      · exact Or.inr (h 1 1 hz)
    · by_cases hz : A.a12 = 0
      · exact Or.inl hz
      · exact Or.inr (h 1 2 hz)
    · by_cases hz : A.a20 = 0
      · exact Or.inl hz
      · exact Or.inr (h 2 0 hz)
    · by_cases hz : A.a21 = 0
      · exact Or.inl hz
      · exact Or.inr (h 2 1 hz)
    · by_cases hz : A.a22 = 0
      · exact Or.inl hz
      · exact Or.inr (h 2 2 hz)

/-- Count pairs `(a, b) ∈ xs × ys` satisfying a decidable predicate `p`. -/
def countPairs {α : Type} (xs ys : List α) (p : α → α → Bool) : ℕ :=
  xs.foldl (fun acc a => acc + (ys.filter (fun b => p a b)).length) 0

/-- All 24 elements of `S_4` encoded as 0-indexed tuples `(a, b, c, d) : Fin 4 × Fin 4 × Fin 4 × Fin 4`. -/
def s4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) := [
  (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
  (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
  (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
  (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)
]

def perm4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2

def invPerm4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  let f : Fin 4 → Fin 4 := fun y =>
    if p.1 = y then 0
    else if p.2.1 = y then 1
    else if p.2.2.1 = y then 2
    else 3
  (f 0, f 1, f 2, f 3)

def s4ToM3 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : M3 :=
  matToM3 (anRepMatrix (perm4 p))

/-- Precomputed 24 `M3` reflection matrices of `A_3 = S_4` (verified equal to `s4List.map s4ToM3`). -/
def s4Mats : List M3 := [
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩,
  ⟨1, 0, 0, 0, 1, 1, 0, 0, -1⟩,
  ⟨1, 1, 0, 0, -1, 0, 0, 1, 1⟩,
  ⟨1, 1, 0, 0, 0, 1, 0, -1, -1⟩,
  ⟨1, 1, 1, 0, -1, -1, 0, 1, 0⟩,
  ⟨1, 1, 1, 0, 0, -1, 0, -1, 0⟩,
  ⟨-1, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨-1, 0, 0, 1, 1, 1, 0, 0, -1⟩,
  ⟨0, 1, 0, -1, -1, 0, 1, 1, 1⟩,
  ⟨0, 1, 0, 0, 0, 1, -1, -1, -1⟩,
  ⟨0, 1, 1, -1, -1, -1, 1, 1, 0⟩,
  ⟨0, 1, 1, 0, 0, -1, -1, -1, 0⟩,
  ⟨-1, -1, 0, 1, 0, 0, 0, 1, 1⟩,
  ⟨-1, -1, 0, 1, 1, 1, 0, -1, -1⟩,
  ⟨0, -1, 0, -1, 0, 0, 1, 1, 1⟩,
  ⟨0, -1, 0, 0, 1, 1, -1, -1, -1⟩,
  ⟨0, 0, 1, -1, -1, -1, 1, 0, 0⟩,
  ⟨0, 0, 1, 0, -1, -1, -1, 0, 0⟩,
  ⟨-1, -1, -1, 1, 0, 0, 0, 1, 0⟩,
  ⟨-1, -1, -1, 1, 1, 0, 0, -1, 0⟩,
  ⟨0, -1, -1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, -1, 0, 1, 0, -1, -1, 0⟩,
  ⟨0, 0, -1, -1, -1, 0, 1, 0, 0⟩,
  ⟨0, 0, -1, 0, -1, 0, -1, 0, 0⟩
]

/-- **Main Theorem 6 (`a3_s4_full_census_and_asymmetries`, M6)**:
Verified census of `A_3 = S_4` (`24` permutations, `576` pairs) with native
`Matrix.charpoly` witnesses:
1. All `24` elements are distinct with exact inverses `invPerm4`;
2. Exactly `12 / 24` satisfy `CombZeroEntropy`, with `0` inverse mismatches;
3. Exactly `116 / 576` ordered pairs `(π, σ)` satisfy `M_{σ ∘ π} = M_π * M_σ`;
4. **Positive-entropy inverse spectral asymmetry**: `π = (2,4,3,1)` and `π⁻¹ = (4,1,3,2)` both
   fail `CombZeroEntropy`, yet have distinct native `Matrix.charpoly`:
   `X^3 - 2*X - 1` (`trace = 0`) vs `X^3 - 2*X^2 - 1` (`trace = 2`);
5. **Non-trivial parabolic flag**: `(3,4,1,2)` satisfies `CombZeroEntropy` and
   `IsBlockUpperSignedPerm` with `Matrix.charpoly` `X^3 - X^2 - X + 1`;
6. **Conjugation non-invariance**: `(3,4,2,1)` satisfies `CombZeroEntropy`, while its conjugate
   by `s_2 = (1,3,2,4)` is `(2,3,4,1)`, which fails `CombZeroEntropy` with
   `Matrix.charpoly` `X^3 - X^2 - X - 1`. -/
theorem a3_s4_full_census_and_asymmetries :
    (s4List.length = 24 ∧ s4List.Nodup ∧
      ∀ p ∈ s4List, ∀ x : Fin 4,
        perm4 (invPerm4 p) (perm4 p x) = x ∧ perm4 p (perm4 (invPerm4 p) x) = x) ∧
    ((s4List.filter (fun p => isCombZeroEntropy3 (connectTheDotsMatrix (perm4 p)))).length = 12 ∧
      ∀ p ∈ s4List, CombZeroEntropy (connectTheDotsMatrix (perm4 p)) ↔
        CombZeroEntropy (connectTheDotsMatrix (perm4 (invPerm4 p)))) ∧
    (s4List.map s4ToM3 = s4Mats ∧ countPairs s4Mats s4Mats m3SubmultEqBool = 116 ∧
      ∀ p ∈ s4List, ∀ q ∈ s4List,
        m3SubmultEqBool (s4ToM3 p) (s4ToM3 q) = true ↔
        connectTheDotsMatrix (perm4 q ∘ perm4 p) =
          connectTheDotsMatrix (perm4 p) * connectTheDotsMatrix (perm4 q)) ∧
    (¬ CombZeroEntropy (connectTheDotsMatrix (perm4 (1,3,2,0))) ∧
      ¬ CombZeroEntropy (connectTheDotsMatrix (perm4 (3,0,2,1))) ∧
      (∀ x : Fin 4, perm4 (3,0,2,1) (perm4 (1,3,2,0) x) = x) ∧
      (matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0)))).charpoly = X ^ 3 - 2 * X - 1 ∧
      (matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1)))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 ∧
      Matrix.trace (connectTheDotsMatrix (perm4 (1,3,2,0))) = 0 ∧
      Matrix.trace (connectTheDotsMatrix (perm4 (3,0,2,1))) = 2) ∧
    (CombZeroEntropy (connectTheDotsMatrix (perm4 (2,3,0,1))) ∧
      IsBlockUpperSignedPerm (anRepMatrix (perm4 (2,3,0,1))) ∧
      (matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1)))).charpoly = X ^ 3 - X ^ 2 - X + 1) ∧
    (CombZeroEntropy (connectTheDotsMatrix (perm4 (2,3,1,0))) ∧
      (∀ x : Fin 4, perm4 (0,2,1,3) (perm4 (2,3,1,0) (perm4 (0,2,1,3) x)) = perm4 (1,2,3,0) x) ∧
      ¬ CombZeroEntropy (connectTheDotsMatrix (perm4 (1,2,3,0))) ∧
      (matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0)))).charpoly = X ^ 3 - X ^ 2 - X - 1) := by
  have hinv : ∀ p ∈ s4List, ∀ x : Fin 4,
      perm4 (invPerm4 p) (perm4 p x) = x ∧ perm4 p (perm4 (invPerm4 p) x) = x := by
    have hdec : s4List.all (fun p =>
        ([0, 1, 2, 3] : List (Fin 4)).all (fun x =>
          decide (perm4 (invPerm4 p) (perm4 p x) = x) &&
          decide (perm4 p (perm4 (invPerm4 p) x) = x))) = true := by decide
    intro p hp x
    have hp' := List.all_eq_true.mp hdec p hp
    have hx' := List.all_eq_true.mp hp' x (by fin_cases x <;> simp)
    simpa [Bool.and_eq_true] using hx'
  have hze_inv : ∀ p ∈ s4List, CombZeroEntropy (connectTheDotsMatrix (perm4 p)) ↔
      CombZeroEntropy (connectTheDotsMatrix (perm4 (invPerm4 p))) := by
    intro p hp
    let e : Equiv.Perm (Fin 4) :=
      ⟨perm4 p, perm4 (invPerm4 p), fun x => (hinv p hp x).1, fun x => (hinv p hp x).2⟩
    have hbridge := connect_the_dots_equals_abs_an_rep (m := 3)
    have hmul := hbridge.2.2.2.1 e
    rw [hbridge.2.2.2.2.2 (perm4 p), hbridge.2.2.2.2.2 (perm4 (invPerm4 p))]
    exact (gl_r_z_zero_entropy_rigidity _ _ hmul.1 hmul.2).2
  have hmap : s4List.map s4ToM3 = s4Mats := by decide
  have hsub_iff : ∀ p ∈ s4List, ∀ q ∈ s4List,
      m3SubmultEqBool (s4ToM3 p) (s4ToM3 q) = true ↔
      connectTheDotsMatrix (perm4 q ∘ perm4 p) =
        connectTheDotsMatrix (perm4 p) * connectTheDotsMatrix (perm4 q) := by
    have hrs_all : s4Mats.all (fun M => m3HasRowSigns M && m3HasNonzeroRows M) = true := by decide
    have hprod_rs : s4Mats.all (fun A => s4Mats.all (fun B => m3HasRowSigns (m3Mul A B))) = true := by decide
    intro p hp q hq
    have hpM : s4ToM3 p ∈ s4Mats := by rw [← hmap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hqM : s4ToM3 q ∈ s4Mats := by rw [← hmap]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hp_ok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrs_all _ hpM)
    have hq_ok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrs_all _ hqM)
    have hpq_ok := List.all_eq_true.mp (List.all_eq_true.mp hprod_rs _ hpM) _ hqM
    have heq := m3SubmultEqBool_iff (s4ToM3 p) (s4ToM3 q) hp_ok.1 hq_ok.1 hpq_ok hq_ok.2
    have hmp : m3ToMat (s4ToM3 p) = anRepMatrix (perm4 p) := m3ToMat_matToM3 _
    have hmq : m3ToMat (s4ToM3 q) = anRepMatrix (perm4 q) := m3ToMat_matToM3 _
    rw [hmp, hmq] at heq
    have hbridge := connect_the_dots_equals_abs_an_rep (m := 3)
    rw [hbridge.2.2.2.2.2 (perm4 q ∘ perm4 p), hbridge.2.2.2.2.2 (perm4 p),
        hbridge.2.2.2.2.2 (perm4 q), hbridge.1 (perm4 q) (perm4 p)]
    exact heq
  have hcp_2431 :
      (matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0)))).charpoly = X ^ 3 - 2 * X - 1 := by
    rw [charpoly_fin_three_eq]
    have h00 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 0 0 = 0 := by decide
    have h01 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 0 1 = 1 := by decide
    have h02 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 0 2 = 1 := by decide
    have h10 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 1 0 = 0 := by decide
    have h11 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 1 1 = 0 := by decide
    have h12 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 1 2 = 1 := by decide
    have h20 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 2 0 = 1 := by decide
    have h21 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 2 1 = 1 := by decide
    have h22 : matCastInt (connectTheDotsMatrix (perm4 (1,3,2,0))) 2 2 = 0 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_zero, map_one, map_ofNat, map_neg]
    ring
  have hcp_4132 :
      (matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1)))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 := by
    rw [charpoly_fin_three_eq]
    have h00 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 0 0 = 1 := by decide
    have h01 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 0 1 = 1 := by decide
    have h02 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 0 2 = 1 := by decide
    have h10 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 1 0 = 1 := by decide
    have h11 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 1 1 = 1 := by decide
    have h12 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 1 2 = 0 := by decide
    have h20 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 2 0 = 0 := by decide
    have h21 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 2 1 = 1 := by decide
    have h22 : matCastInt (connectTheDotsMatrix (perm4 (3,0,2,1))) 2 2 = 0 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_zero, map_one, map_ofNat]
    ring
  have hcp_3412 :
      (matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1)))).charpoly = X ^ 3 - X ^ 2 - X + 1 := by
    rw [charpoly_fin_three_eq]
    have h00 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 0 0 = 0 := by decide
    have h01 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 0 1 = 0 := by decide
    have h02 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 0 2 = 1 := by decide
    have h10 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 1 0 = 1 := by decide
    have h11 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 1 1 = 1 := by decide
    have h12 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 1 2 = 1 := by decide
    have h20 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 2 0 = 1 := by decide
    have h21 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 2 1 = 0 := by decide
    have h22 : matCastInt (connectTheDotsMatrix (perm4 (2,3,0,1))) 2 2 = 0 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_neg]
    ring
  have hcp_2341 :
      (matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0)))).charpoly = X ^ 3 - X ^ 2 - X - 1 := by
    rw [charpoly_fin_three_eq]
    have h00 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 0 0 = 0 := by decide
    have h01 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 0 1 = 1 := by decide
    have h02 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 0 2 = 0 := by decide
    have h10 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 1 0 = 0 := by decide
    have h11 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 1 1 = 0 := by decide
    have h12 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 1 2 = 1 := by decide
    have h20 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 2 0 = 1 := by decide
    have h21 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 2 1 = 1 := by decide
    have h22 : matCastInt (connectTheDotsMatrix (perm4 (1,2,3,0))) 2 2 = 1 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_neg]
    ring
  refine ⟨⟨by decide, by decide, hinv⟩, ⟨by decide, hze_inv⟩, ⟨hmap, by decide, hsub_iff⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, hcp_2431, hcp_4132, by decide, by decide⟩
    · rw [← isCombZeroEntropy3_iff]; decide
    · rw [← isCombZeroEntropy3_iff]; decide
  · have hze3412 : CombZeroEntropy (connectTheDotsMatrix (perm4 (2,3,0,1))) :=
      (isCombZeroEntropy3_iff _).mp (by decide)
    let e3412 : Equiv.Perm (Fin 4) := ⟨perm4 (2,3,0,1), perm4 (2,3,0,1), by decide, by decide⟩
    have hbridge := connect_the_dots_equals_abs_an_rep (m := 3)
    have hmul := hbridge.2.2.2.1 e3412
    have hblock : IsBlockUpperSignedPerm (anRepMatrix (perm4 (2,3,0,1))) := by
      rw [hbridge.2.2.2.2.2] at hze3412
      exact (gl_r_z_zero_entropy_rigidity _ _ hmul.1 hmul.2).1.mp hze3412
    exact ⟨hze3412, hblock, hcp_3412⟩
  · refine ⟨(isCombZeroEntropy3_iff _).mp (by decide), by decide, ?_, hcp_2341⟩
    rw [← isCombZeroEntropy3_iff]; decide

/-! ## Section 6: Exact $B_3 / C_3$ Langlands Duality Census (M7) & $B_2 / G_2$ Censuses (M8) -/

/-- Cartan matrix for `B_3`: `[[2,-2,0],[-1,2,-1],[0,-1,2]]` (orders the short root at index `0`,
reversed relative to Bourbaki Plate II numbering). -/
def m3CartanB3 : M3 := ⟨2, -2, 0, -1, 2, -1, 0, -1, 2⟩

/-- Cartan matrix for `C_3`: transpose of `B_3`, `[[2,-1,0],[-2,2,-1],[0,-1,2]]` (orders the long root at index `0`,
reversed relative to Bourbaki Plate II numbering). -/
def m3CartanC3 : M3 := ⟨2, -1, 0, -2, 2, -1, 0, -1, 2⟩

def cartanB3 : Matrix (Fin 3) (Fin 3) ℤ := m3ToMat m3CartanB3
def cartanC3 : Matrix (Fin 3) (Fin 3) ℤ := m3ToMat m3CartanC3

/-- Langlands symmetrizer `d = [1, 2, 2]` satisfying `D * C_{B_3} = C_{C_3} * D`. -/
def symB3 : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2

def m3One : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def m3SimpleReflB3 : Fin 3 → M3
  | ⟨0, _⟩ => ⟨-1, 0, 0, 2, 1, 0, 0, 0, 1⟩
  | ⟨1, _⟩ => ⟨1, 1, 0, 0, -1, 0, 0, 1, 1⟩
  | ⟨2, _⟩ => ⟨1, 0, 0, 0, 1, 1, 0, 0, -1⟩

def m3SimpleReflC3 : Fin 3 → M3
  | ⟨0, _⟩ => ⟨-1, 0, 0, 1, 1, 0, 0, 0, 1⟩
  | ⟨1, _⟩ => ⟨1, 2, 0, 0, -1, 0, 0, 1, 1⟩
  | ⟨2, _⟩ => ⟨1, 0, 0, 0, 1, 1, 0, 0, -1⟩

def m3WordB3 : List (Fin 3) → M3
  | [] => m3One
  | k :: ks => m3Mul (m3WordB3 ks) (m3SimpleReflB3 k)

def m3WordC3 : List (Fin 3) → M3
  | [] => m3One
  | k :: ks => m3Mul (m3WordC3 ks) (m3SimpleReflC3 k)

lemma m3ToMat_wordB3 (w : List (Fin 3)) : m3ToMat (m3WordB3 w) = weylWordMat cartanB3 w := by
  induction w with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons k ks ih =>
    simp only [m3WordB3, weylWordMat, m3ToMat_mul, ih]
    have hEq : m3ToMat (m3SimpleReflB3 k) = simpleReflMat cartanB3 k := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
    rw [hEq]

lemma m3ToMat_wordC3 (w : List (Fin 3)) : m3ToMat (m3WordC3 w) = weylWordMat cartanC3 w := by
  induction w with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons k ks ih =>
    simp only [m3WordC3, weylWordMat, m3ToMat_mul, ih]
    have hEq : m3ToMat (m3SimpleReflC3 k) = simpleReflMat cartanC3 k := by
      ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
    rw [hEq]

/-- Canonical 48 reduced words enumerating the Weyl group `W(B_3) ≅ W(C_3)`. -/
def b3Words : List (List (Fin 3)) := [
  [], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [1, 2],
  [0, 1, 0], [2, 1, 0], [1, 2, 0], [1, 0, 1], [2, 0, 1], [1, 2, 1], [0, 1, 2],
  [1, 0, 1, 0], [2, 0, 1, 0], [1, 2, 1, 0], [0, 1, 2, 0], [2, 1, 0, 1], [1, 2, 0, 1], [0, 1, 2, 1], [1, 0, 1, 2],
  [2, 1, 0, 1, 0], [1, 2, 0, 1, 0], [0, 1, 2, 1, 0], [1, 0, 1, 2, 0], [1, 2, 1, 0, 1], [0, 1, 2, 0, 1], [1, 0, 1, 2, 1], [2, 1, 0, 1, 2],
  [1, 2, 1, 0, 1, 0], [0, 1, 2, 0, 1, 0], [1, 0, 1, 2, 1, 0], [2, 1, 0, 1, 2, 0], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [2, 1, 0, 1, 2, 1],
  [0, 1, 2, 1, 0, 1, 0], [1, 0, 1, 2, 0, 1, 0], [2, 1, 0, 1, 2, 1, 0], [1, 0, 1, 2, 1, 0, 1], [2, 1, 0, 1, 2, 0, 1],
  [1, 0, 1, 2, 1, 0, 1, 0], [2, 1, 0, 1, 2, 0, 1, 0], [2, 1, 0, 1, 2, 1, 0, 1], [2, 1, 0, 1, 2, 1, 0, 1, 0]
]

/-- Precomputed 48 reflection matrices of `W(B_3)` (verified equal to `b3Words.map m3WordB3`). -/
def b3Mats : List M3 := [
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨-1, 0, 0, 2, 1, 0, 0, 0, 1⟩,
  ⟨1, 1, 0, 0, -1, 0, 0, 1, 1⟩, ⟨1, 0, 0, 0, 1, 1, 0, 0, -1⟩,
  ⟨-1, -1, 0, 2, 1, 0, 0, 1, 1⟩, ⟨-1, 0, 0, 2, 1, 1, 0, 0, -1⟩,
  ⟨1, 1, 0, -2, -1, 0, 2, 1, 1⟩, ⟨1, 1, 1, 0, -1, -1, 0, 1, 0⟩,
  ⟨1, 1, 0, 0, 0, 1, 0, -1, -1⟩, ⟨-1, -1, 0, 0, 1, 0, 2, 1, 1⟩,
  ⟨-1, -1, -1, 2, 1, 1, 0, 1, 0⟩, ⟨-1, -1, 0, 2, 2, 1, 0, -1, -1⟩,
  ⟨1, 0, 0, -2, -1, 0, 2, 2, 1⟩, ⟨1, 1, 1, -2, -1, -1, 2, 1, 0⟩,
  ⟨1, 1, 1, 0, 0, -1, 0, -1, 0⟩, ⟨1, 1, 0, 0, 0, 1, -2, -1, -1⟩,
  ⟨-1, 0, 0, 0, -1, 0, 2, 2, 1⟩, ⟨-1, -1, -1, 0, 1, 1, 2, 1, 0⟩,
  ⟨-1, -1, -1, 2, 2, 1, 0, -1, 0⟩, ⟨-1, -1, 0, 2, 2, 1, -2, -1, -1⟩,
  ⟨1, 0, 0, -2, -1, -1, 2, 2, 1⟩, ⟨1, 1, 1, -2, -2, -1, 2, 1, 0⟩,
  ⟨1, 1, 1, 0, 0, -1, -2, -1, 0⟩, ⟨1, 0, 0, 0, 1, 1, -2, -2, -1⟩,
  ⟨-1, 0, 0, 0, -1, -1, 2, 2, 1⟩, ⟨-1, -1, -1, 0, 0, 1, 2, 1, 0⟩,
  ⟨-1, -1, -1, 2, 2, 1, -2, -1, 0⟩, ⟨-1, 0, 0, 2, 1, 1, -2, -2, -1⟩,
  ⟨1, 1, 0, -2, -2, -1, 2, 1, 1⟩, ⟨1, 1, 1, -2, -2, -1, 0, 1, 0⟩,
  ⟨1, 1, 1, 0, -1, -1, -2, -1, 0⟩, ⟨1, 0, 0, 0, 1, 0, -2, -2, -1⟩,
  ⟨-1, -1, 0, 0, 0, -1, 2, 1, 1⟩, ⟨-1, -1, -1, 0, 0, 1, 0, 1, 0⟩,
  ⟨-1, -1, -1, 2, 1, 1, -2, -1, 0⟩, ⟨-1, 0, 0, 2, 1, 0, -2, -2, -1⟩,
  ⟨1, 1, 0, -2, -2, -1, 0, 1, 1⟩, ⟨1, 1, 1, -2, -1, -1, 0, -1, 0⟩,
  ⟨1, 1, 0, 0, -1, 0, -2, -1, -1⟩, ⟨-1, -1, 0, 0, 0, -1, 0, 1, 1⟩,
  ⟨-1, -1, -1, 0, 1, 1, 0, -1, 0⟩, ⟨-1, -1, 0, 2, 1, 0, -2, -1, -1⟩,
  ⟨1, 0, 0, -2, -1, -1, 0, 0, 1⟩, ⟨1, 1, 0, -2, -1, 0, 0, -1, -1⟩,
  ⟨-1, 0, 0, 0, -1, -1, 0, 0, 1⟩, ⟨-1, -1, 0, 0, 1, 0, 0, -1, -1⟩,
  ⟨1, 0, 0, -2, -1, 0, 0, 0, -1⟩, ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩
]

/-- Precomputed 48 reflection matrices of `W(C_3)` (verified equal to `b3Words.map m3WordC3`). -/
def c3Mats : List M3 := [
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨-1, 0, 0, 1, 1, 0, 0, 0, 1⟩,
  ⟨1, 2, 0, 0, -1, 0, 0, 1, 1⟩, ⟨1, 0, 0, 0, 1, 1, 0, 0, -1⟩,
  ⟨-1, -2, 0, 1, 1, 0, 0, 1, 1⟩, ⟨-1, 0, 0, 1, 1, 1, 0, 0, -1⟩,
  ⟨1, 2, 0, -1, -1, 0, 1, 1, 1⟩, ⟨1, 2, 2, 0, -1, -1, 0, 1, 0⟩,
  ⟨1, 2, 0, 0, 0, 1, 0, -1, -1⟩, ⟨-1, -2, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨-1, -2, -2, 1, 1, 1, 0, 1, 0⟩, ⟨-1, -2, 0, 1, 2, 1, 0, -1, -1⟩,
  ⟨1, 0, 0, -1, -1, 0, 1, 2, 1⟩, ⟨1, 2, 2, -1, -1, -1, 1, 1, 0⟩,
  ⟨1, 2, 2, 0, 0, -1, 0, -1, 0⟩, ⟨1, 2, 0, 0, 0, 1, -1, -1, -1⟩,
  ⟨-1, 0, 0, 0, -1, 0, 1, 2, 1⟩, ⟨-1, -2, -2, 0, 1, 1, 1, 1, 0⟩,
  ⟨-1, -2, -2, 1, 2, 1, 0, -1, 0⟩, ⟨-1, -2, 0, 1, 2, 1, -1, -1, -1⟩,
  ⟨1, 0, 0, -1, -1, -1, 1, 2, 1⟩, ⟨1, 2, 2, -1, -2, -1, 1, 1, 0⟩,
  ⟨1, 2, 2, 0, 0, -1, -1, -1, 0⟩, ⟨1, 0, 0, 0, 1, 1, -1, -2, -1⟩,
  ⟨-1, 0, 0, 0, -1, -1, 1, 2, 1⟩, ⟨-1, -2, -2, 0, 0, 1, 1, 1, 0⟩,
  ⟨-1, -2, -2, 1, 2, 1, -1, -1, 0⟩, ⟨-1, 0, 0, 1, 1, 1, -1, -2, -1⟩,
  ⟨1, 2, 0, -1, -2, -1, 1, 1, 1⟩, ⟨1, 2, 2, -1, -2, -1, 0, 1, 0⟩,
  ⟨1, 2, 2, 0, -1, -1, -1, -1, 0⟩, ⟨1, 0, 0, 0, 1, 0, -1, -2, -1⟩,
  ⟨-1, -2, 0, 0, 0, -1, 1, 1, 1⟩, ⟨-1, -2, -2, 0, 0, 1, 0, 1, 0⟩,
  ⟨-1, -2, -2, 1, 1, 1, -1, -1, 0⟩, ⟨-1, 0, 0, 1, 1, 0, -1, -2, -1⟩,
  ⟨1, 2, 0, -1, -2, -1, 0, 1, 1⟩, ⟨1, 2, 2, -1, -1, -1, 0, -1, 0⟩,
  ⟨1, 2, 0, 0, -1, 0, -1, -1, -1⟩, ⟨-1, -2, 0, 0, 0, -1, 0, 1, 1⟩,
  ⟨-1, -2, -2, 0, 1, 1, 0, -1, 0⟩, ⟨-1, -2, 0, 1, 1, 0, -1, -1, -1⟩,
  ⟨1, 0, 0, -1, -1, -1, 0, 0, 1⟩, ⟨1, 2, 0, -1, -1, 0, 0, -1, -1⟩,
  ⟨-1, 0, 0, 0, -1, -1, 0, 0, 1⟩, ⟨-1, -2, 0, 0, 1, 0, 0, -1, -1⟩,
  ⟨1, 0, 0, -1, -1, 0, 0, 0, -1⟩, ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩
]

/-- **Main Theorem 7 (`b3_c3_langlands_duality_and_census`, M7)**:
Verified `B_3 / C_3` Langlands duality and 48-element Weyl group census with native
`Matrix.charpoly` witnesses:
1. `cartanC3 = cartanB3ᵀ`, `D * cartanB3 = cartanB3ᵀ * D`, all-power trace isospectrality,
   and exact zero-entropy duality across all Weyl words `w`;
2. Closed 48-element reflection-matrix lists and universal row-sign coherence for both `W(B_3)` and `W(C_3)`;
3. Exactly `18 / 48` zero-entropy elements in both `B_3` and `C_3`, with `0` inverse mismatches;
4. Exactly `236 / 2304` submultiplicativity equality pairs in both `B_3` and `C_3`, with semantic bridges for both `b3Mats` and `c3Mats`;
5. Explicit Coxeter word `[0, 1, 2]` vs inverse `[2, 1, 0]` native `Matrix.charpoly`:
   `X^3 - 2*X^2 - 1` for both `|R_{B_3}([0,1,2])|` and `|R_{C_3}([0,1,2])|`,
   versus `X^3 - 2*X^2 - 2*X - 1` for `|R_{B_3}([2,1,0])|`. -/
theorem b3_c3_langlands_duality_and_census :
    (cartanC3 = cartanB3ᵀ ∧
      Matrix.diagonal (fun i => (symB3 i : ℤ)) * cartanB3 =
        cartanB3ᵀ * Matrix.diagonal (fun i => (symB3 i : ℤ)) ∧
      (∀ w k, Matrix.trace (matAbs (weylWordMat cartanC3 w) ^ k) =
              Matrix.trace (matAbs (weylWordMat cartanB3 w) ^ k)) ∧
      (∀ w, CombZeroEntropy (matAbs (weylWordMat cartanC3 w)) ↔
            CombZeroEntropy (matAbs (weylWordMat cartanB3 w)))) ∧
    (b3Words.map m3WordB3 = b3Mats ∧ b3Words.map m3WordC3 = c3Mats ∧
      b3Mats.length = 48 ∧ b3Mats.Nodup ∧ c3Mats.length = 48 ∧ c3Mats.Nodup ∧
      (∀ M ∈ b3Mats, ∀ k : Fin 3, m3Mul M (m3SimpleReflB3 k) ∈ b3Mats) ∧
      (∀ M ∈ c3Mats, ∀ k : Fin 3, m3Mul M (m3SimpleReflC3 k) ∈ c3Mats) ∧
      (∀ M ∈ b3Mats, HasRowSigns (m3ToMat M) (m3RowSignFn M) ∧ HasNonzeroRows (m3ToMat M)) ∧
      (∀ M ∈ c3Mats, HasRowSigns (m3ToMat M) (m3RowSignFn M) ∧ HasNonzeroRows (m3ToMat M))) ∧
    ((b3Mats.filter (fun M => isCombZeroEntropy3 (matAbs (m3ToMat M)))).length = 18 ∧
      (c3Mats.filter (fun M => isCombZeroEntropy3 (matAbs (m3ToMat M)))).length = 18 ∧
      ∀ w ∈ b3Words, CombZeroEntropy (matAbs (weylWordMat cartanB3 w)) ↔
        CombZeroEntropy (matAbs (weylWordMat cartanB3 w.reverse))) ∧
    (countPairs b3Mats b3Mats m3SubmultEqBool = 236 ∧
      countPairs c3Mats c3Mats m3SubmultEqBool = 236 ∧
      (∀ A ∈ b3Mats, ∀ B ∈ b3Mats,
        m3SubmultEqBool A B = true ↔
        matAbs (m3ToMat A * m3ToMat B) = matAbs (m3ToMat A) * matAbs (m3ToMat B)) ∧
      (∀ A ∈ c3Mats, ∀ B ∈ c3Mats,
        m3SubmultEqBool A B = true ↔
        matAbs (m3ToMat A * m3ToMat B) = matAbs (m3ToMat A) * matAbs (m3ToMat B))) ∧
    (m3WordB3 [0, 1, 2] = ⟨1, 1, 0, 0, 0, 1, -2, -1, -1⟩ ∧
      m3WordC3 [0, 1, 2] = ⟨1, 2, 0, 0, 0, 1, -1, -1, -1⟩ ∧
      (matCastInt (matAbs (weylWordMat cartanB3 [0, 1, 2]))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 ∧
      (matCastInt (matAbs (weylWordMat cartanC3 [0, 1, 2]))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 ∧
      (matCastInt (matAbs (weylWordMat cartanB3 [2, 1, 0]))).charpoly = X ^ 3 - 2 * X ^ 2 - 2 * X - 1) := by
  have htrans : cartanC3 = cartanB3ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ k : Fin 3, cartanB3 k k = 2 := by decide
  have hdpos : ∀ i : Fin 3, 0 < symB3 i := by decide
  have hdual : Matrix.diagonal (fun i => (symB3 i : ℤ)) * cartanB3 =
      cartanB3ᵀ * Matrix.diagonal (fun i => (symB3 i : ℤ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hlang := langlands_dual_isospectrality cartanB3 hdiag symB3 hdpos hdual
  have hmapB : b3Words.map m3WordB3 = b3Mats := by decide
  have hmapC : b3Words.map m3WordC3 = c3Mats := by decide
  have hcloseB : ∀ M ∈ b3Mats, ∀ k : Fin 3, m3Mul M (m3SimpleReflB3 k) ∈ b3Mats := by
    have hdec : b3Mats.all (fun M =>
        ([0, 1, 2] : List (Fin 3)).all (fun k => decide (m3Mul M (m3SimpleReflB3 k) ∈ b3Mats))) = true := by decide
    intro M hM k
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec M hM) k (by fin_cases k <;> simp))
  have hcloseC : ∀ M ∈ c3Mats, ∀ k : Fin 3, m3Mul M (m3SimpleReflC3 k) ∈ c3Mats := by
    have hdec : c3Mats.all (fun M =>
        ([0, 1, 2] : List (Fin 3)).all (fun k => decide (m3Mul M (m3SimpleReflC3 k) ∈ c3Mats))) = true := by decide
    intro M hM k
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec M hM) k (by fin_cases k <;> simp))
  have hrsB : b3Mats.all (fun M => m3HasRowSigns M && m3HasNonzeroRows M) = true := by decide
  have hrsC : c3Mats.all (fun M => m3HasRowSigns M && m3HasNonzeroRows M) = true := by decide
  have hmul_closedB : ∀ A ∈ b3Mats, ∀ B ∈ b3Mats, m3Mul A B ∈ b3Mats := by
    have hmul_word : ∀ (w : List (Fin 3)) (A : M3), A ∈ b3Mats → m3Mul A (m3WordB3 w) ∈ b3Mats := by
      intro w
      induction w with
      | nil =>
        intro A hA
        have h1 : m3Mul A m3One = A := by
          apply m3ToMat_inj
          have hI : m3ToMat m3One = 1 := m3ToMat_wordB3 []
          rw [m3ToMat_mul, hI, mul_one]
        simpa [m3WordB3, h1] using hA
      | cons k ks ih =>
        intro A hA
        have hassoc : m3Mul A (m3Mul (m3WordB3 ks) (m3SimpleReflB3 k)) =
            m3Mul (m3Mul A (m3WordB3 ks)) (m3SimpleReflB3 k) := by
          apply m3ToMat_inj
          simp only [m3ToMat_mul, Matrix.mul_assoc]
        simp only [m3WordB3, hassoc]
        exact hcloseB _ (ih A hA) k
    intro A hA B hB
    rw [← hmapB] at hB
    rcases List.mem_map.mp hB with ⟨w, _, rfl⟩
    exact hmul_word w A hA
  have hsubB_iff : ∀ A ∈ b3Mats, ∀ B ∈ b3Mats,
      m3SubmultEqBool A B = true ↔
      matAbs (m3ToMat A * m3ToMat B) = matAbs (m3ToMat A) * matAbs (m3ToMat B) := by
    intro A hA B hB
    have hAok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsB A hA)
    have hBok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsB B hB)
    have hABok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsB (m3Mul A B) (hmul_closedB A hA B hB))
    exact m3SubmultEqBool_iff A B hAok.1 hBok.1 hABok.1 hBok.2
  have hmul_closedC : ∀ A ∈ c3Mats, ∀ B ∈ c3Mats, m3Mul A B ∈ c3Mats := by
    have hmul_word : ∀ (w : List (Fin 3)) (A : M3), A ∈ c3Mats → m3Mul A (m3WordC3 w) ∈ c3Mats := by
      intro w
      induction w with
      | nil =>
        intro A hA
        have h1 : m3Mul A m3One = A := by
          apply m3ToMat_inj
          have hI : m3ToMat m3One = 1 := m3ToMat_wordC3 []
          rw [m3ToMat_mul, hI, mul_one]
        simpa [m3WordC3, h1] using hA
      | cons k ks ih =>
        intro A hA
        have hassoc : m3Mul A (m3Mul (m3WordC3 ks) (m3SimpleReflC3 k)) =
            m3Mul (m3Mul A (m3WordC3 ks)) (m3SimpleReflC3 k) := by
          apply m3ToMat_inj
          simp only [m3ToMat_mul, Matrix.mul_assoc]
        simp only [m3WordC3, hassoc]
        exact hcloseC _ (ih A hA) k
    intro A hA B hB
    rw [← hmapC] at hB
    rcases List.mem_map.mp hB with ⟨w, _, rfl⟩
    exact hmul_word w A hA
  have hsubC_iff : ∀ A ∈ c3Mats, ∀ B ∈ c3Mats,
      m3SubmultEqBool A B = true ↔
      matAbs (m3ToMat A * m3ToMat B) = matAbs (m3ToMat A) * matAbs (m3ToMat B) := by
    intro A hA B hB
    have hAok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsC A hA)
    have hBok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsC B hB)
    have hABok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsC (m3Mul A B) (hmul_closedC A hA B hB))
    exact m3SubmultEqBool_iff A B hAok.1 hBok.1 hABok.1 hBok.2
  have hcpB012 :
      (matCastInt (matAbs (weylWordMat cartanB3 [0, 1, 2]))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 := by
    rw [← m3ToMat_wordB3, charpoly_fin_three_eq]
    have h00 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 0 0 = 1 := by decide
    have h01 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 0 1 = 1 := by decide
    have h02 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 0 2 = 0 := by decide
    have h10 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 1 0 = 0 := by decide
    have h11 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 1 1 = 0 := by decide
    have h12 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 1 2 = 1 := by decide
    have h20 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 2 0 = 2 := by decide
    have h21 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 2 1 = 1 := by decide
    have h22 : matCastInt (matAbs (m3ToMat (m3WordB3 [0, 1, 2]))) 2 2 = 1 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_zero, map_one, map_ofNat]
    ring
  have hcpC012 :
      (matCastInt (matAbs (weylWordMat cartanC3 [0, 1, 2]))).charpoly = X ^ 3 - 2 * X ^ 2 - 1 := by
    rw [← m3ToMat_wordC3, charpoly_fin_three_eq]
    have h00 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 0 0 = 1 := by decide
    have h01 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 0 1 = 2 := by decide
    have h02 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 0 2 = 0 := by decide
    have h10 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 1 0 = 0 := by decide
    have h11 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 1 1 = 0 := by decide
    have h12 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 1 2 = 1 := by decide
    have h20 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 2 0 = 1 := by decide
    have h21 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 2 1 = 1 := by decide
    have h22 : matCastInt (matAbs (m3ToMat (m3WordC3 [0, 1, 2]))) 2 2 = 1 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_zero, map_one, map_ofNat]
    ring
  have hcpB210 :
      (matCastInt (matAbs (weylWordMat cartanB3 [2, 1, 0]))).charpoly =
        X ^ 3 - 2 * X ^ 2 - 2 * X - 1 := by
    rw [← m3ToMat_wordB3, charpoly_fin_three_eq]
    have h00 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 0 0 = 1 := by decide
    have h01 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 0 1 = 1 := by decide
    have h02 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 0 2 = 1 := by decide
    have h10 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 1 0 = 2 := by decide
    have h11 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 1 1 = 1 := by decide
    have h12 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 1 2 = 1 := by decide
    have h20 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 2 0 = 0 := by decide
    have h21 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 2 1 = 1 := by decide
    have h22 : matCastInt (matAbs (m3ToMat (m3WordB3 [2, 1, 0]))) 2 2 = 0 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_ofNat, map_neg]
    ring
  refine ⟨⟨htrans, hdual, fun w k => by rw [htrans]; exact hlang.2.2.2.1 w k,
           fun w => by rw [htrans]; exact hlang.2.2.2.2 w⟩,
          ⟨hmapB, hmapC, by decide, by decide, by decide, by decide, hcloseB, hcloseC,
           fun M hM => by
             have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsB M hM)
             exact ⟨m3HasRowSigns_sound M h.1, m3HasNonzeroRows_sound M h.2⟩,
           fun M hM => by
             have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hrsC M hM)
             exact ⟨m3HasRowSigns_sound M h.1, m3HasNonzeroRows_sound M h.2⟩⟩,
          ⟨by decide, by decide, fun w _ => by
             have hinv := weylWordMat_inv cartanB3 hdiag w
             exact (gl_r_z_zero_entropy_rigidity _ _ hinv.1 hinv.2).2⟩,
          ⟨by decide, by decide, hsubB_iff, hsubC_iff⟩,
          ⟨by decide, by decide, hcpB012, hcpC012, hcpB210⟩⟩

/-- Rank-2 Cartan matrices for `B_2` and exceptional `G_2`. -/
def cartanB2 : Matrix (Fin 2) (Fin 2) ℤ := m2ToMat ⟨2, -2, -1, 2⟩
def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ := m2ToMat ⟨2, -3, -1, 2⟩

def m2One : M2 := ⟨1, 0, 0, 1⟩

def m2SimpleReflB2 : Fin 2 → M2
  | ⟨0, _⟩ => matToM2 (simpleReflMat cartanB2 0)
  | ⟨1, _⟩ => matToM2 (simpleReflMat cartanB2 1)

def m2SimpleReflG2 : Fin 2 → M2
  | ⟨0, _⟩ => matToM2 (simpleReflMat cartanG2 0)
  | ⟨1, _⟩ => matToM2 (simpleReflMat cartanG2 1)

def m2WordB2 : List (Fin 2) → M2
  | [] => m2One
  | k :: ks => m2Mul (m2WordB2 ks) (m2SimpleReflB2 k)

def m2WordG2 : List (Fin 2) → M2
  | [] => m2One
  | k :: ks => m2Mul (m2WordG2 ks) (m2SimpleReflG2 k)

lemma m2ToMat_wordB2 (w : List (Fin 2)) : m2ToMat (m2WordB2 w) = weylWordMat cartanB2 w := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons k ks ih =>
    simp only [m2WordB2, weylWordMat, m2ToMat_mul, ih]
    have hEq : m2ToMat (m2SimpleReflB2 k) = simpleReflMat cartanB2 k := by
      fin_cases k <;> exact m2ToMat_matToM2 _
    rw [hEq]

lemma m2ToMat_wordG2 (w : List (Fin 2)) : m2ToMat (m2WordG2 w) = weylWordMat cartanG2 w := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons k ks ih =>
    simp only [m2WordG2, weylWordMat, m2ToMat_mul, ih]
    have hEq : m2ToMat (m2SimpleReflG2 k) = simpleReflMat cartanG2 k := by
      fin_cases k <;> exact m2ToMat_matToM2 _
    rw [hEq]

def b2Words : List (List (Fin 2)) := [
  [], [0], [1], [1, 0], [0, 1], [0, 1, 0], [1, 0, 1], [1, 0, 1, 0]
]

def g2Words : List (List (Fin 2)) := [
  [], [0], [1], [1, 0], [0, 1], [0, 1, 0], [1, 0, 1],
  [1, 0, 1, 0], [0, 1, 0, 1], [0, 1, 0, 1, 0], [1, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0]
]

def b2Mats : List M2 := b2Words.map m2WordB2
def g2Mats : List M2 := g2Words.map m2WordG2

/-- **Main Theorem 8 (`g2_and_b2_exact_root_entropy_census`, M8)**:
Verified rank-2 root-system censuses for `B_2` (`|W| = 8`) and exceptional `G_2`
(`|W| = 12`) with native `Matrix.charpoly` witnesses:
1. Closed reflection-matrix lists (`8` distinct elements for `B_2`, `12` distinct elements for `G_2`), all row-sign-coherent;
2. Exact zero-entropy counts: `6 / 8` in `W(B_2)` and `6 / 12` in `W(G_2)`, with `0` inverse mismatches;
3. Positive-entropy Coxeter elements `[1, 0]`:
   - `B_2`: `R_{B_2}([1,0]) = [[-1,-1],[2,1]]`, `charpoly = X^2 - 2*X - 1`, failing `CombZeroEntropy`;
   - `G_2`: `R_{G_2}([1,0]) = [[-1,-1],[3,2]]`, `charpoly = X^2 - 3*X - 1`, failing `CombZeroEntropy`. -/
theorem g2_and_b2_exact_root_entropy_census :
    (b2Mats.length = 8 ∧ b2Mats.Nodup ∧
      (∀ M ∈ b2Mats, ∀ k : Fin 2, m2Mul M (m2SimpleReflB2 k) ∈ b2Mats) ∧
      (∀ M ∈ b2Mats, HasRowSigns (m2ToMat M) (m2RowSignFn M)) ∧
      (b2Mats.filter (fun M => isCombZeroEntropy2 (matAbs (m2ToMat M)))).length = 6 ∧
      ∀ w ∈ b2Words, CombZeroEntropy (matAbs (weylWordMat cartanB2 w)) ↔
        CombZeroEntropy (matAbs (weylWordMat cartanB2 w.reverse))) ∧
    (g2Mats.length = 12 ∧ g2Mats.Nodup ∧
      (∀ M ∈ g2Mats, ∀ k : Fin 2, m2Mul M (m2SimpleReflG2 k) ∈ g2Mats) ∧
      (∀ M ∈ g2Mats, HasRowSigns (m2ToMat M) (m2RowSignFn M)) ∧
      (g2Mats.filter (fun M => isCombZeroEntropy2 (matAbs (m2ToMat M)))).length = 6 ∧
      ∀ w ∈ g2Words, CombZeroEntropy (matAbs (weylWordMat cartanG2 w)) ↔
        CombZeroEntropy (matAbs (weylWordMat cartanG2 w.reverse))) ∧
    (m2WordB2 [1, 0] = ⟨-1, -1, 2, 1⟩ ∧
      (matCastInt (matAbs (weylWordMat cartanB2 [1, 0]))).charpoly = X ^ 2 - 2 * X - 1 ∧
      ¬ CombZeroEntropy (matAbs (weylWordMat cartanB2 [1, 0])) ∧
      m2WordG2 [1, 0] = ⟨-1, -1, 3, 2⟩ ∧
      (matCastInt (matAbs (weylWordMat cartanG2 [1, 0]))).charpoly = X ^ 2 - 3 * X - 1 ∧
      ¬ CombZeroEntropy (matAbs (weylWordMat cartanG2 [1, 0]))) := by
  have hcloseB2 : ∀ M ∈ b2Mats, ∀ k : Fin 2, m2Mul M (m2SimpleReflB2 k) ∈ b2Mats := by
    have hdec : b2Mats.all (fun M =>
        ([0, 1] : List (Fin 2)).all (fun k => decide (m2Mul M (m2SimpleReflB2 k) ∈ b2Mats))) = true := by decide
    intro M hM k
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec M hM) k (by fin_cases k <;> simp))
  have hcloseG2 : ∀ M ∈ g2Mats, ∀ k : Fin 2, m2Mul M (m2SimpleReflG2 k) ∈ g2Mats := by
    have hdec : g2Mats.all (fun M =>
        ([0, 1] : List (Fin 2)).all (fun k => decide (m2Mul M (m2SimpleReflG2 k) ∈ g2Mats))) = true := by decide
    intro M hM k
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hdec M hM) k (by fin_cases k <;> simp))
  have hrsB2 : b2Mats.all m2HasRowSigns = true := by decide
  have hrsG2 : g2Mats.all m2HasRowSigns = true := by decide
  have hdiagB2 : ∀ k : Fin 2, cartanB2 k k = 2 := by decide
  have hdiagG2 : ∀ k : Fin 2, cartanG2 k k = 2 := by decide
  have hcpB2 :
      (matCastInt (matAbs (weylWordMat cartanB2 [1, 0]))).charpoly = X ^ 2 - 2 * X - 1 := by
    rw [← m2ToMat_wordB2, charpoly_fin_two_eq]
    have h00 : matCastInt (matAbs (m2ToMat (m2WordB2 [1, 0]))) 0 0 = 1 := by decide
    have h01 : matCastInt (matAbs (m2ToMat (m2WordB2 [1, 0]))) 0 1 = 1 := by decide
    have h10 : matCastInt (matAbs (m2ToMat (m2WordB2 [1, 0]))) 1 0 = 2 := by decide
    have h11 : matCastInt (matAbs (m2ToMat (m2WordB2 [1, 0]))) 1 1 = 1 := by decide
    rw [h00, h01, h10, h11]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_ofNat, map_neg]
    ring
  have hcpG2 :
      (matCastInt (matAbs (weylWordMat cartanG2 [1, 0]))).charpoly = X ^ 2 - 3 * X - 1 := by
    rw [← m2ToMat_wordG2, charpoly_fin_two_eq]
    have h00 : matCastInt (matAbs (m2ToMat (m2WordG2 [1, 0]))) 0 0 = 1 := by decide
    have h01 : matCastInt (matAbs (m2ToMat (m2WordG2 [1, 0]))) 0 1 = 1 := by decide
    have h10 : matCastInt (matAbs (m2ToMat (m2WordG2 [1, 0]))) 1 0 = 3 := by decide
    have h11 : matCastInt (matAbs (m2ToMat (m2WordG2 [1, 0]))) 1 1 = 2 := by decide
    rw [h00, h01, h10, h11]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_ofNat, map_neg]
    ring
  refine ⟨⟨by decide, by decide, hcloseB2,
           fun M hM => m2HasRowSigns_sound M (List.all_eq_true.mp hrsB2 M hM),
           by decide,
           fun w _ => by
             have hinv := weylWordMat_inv cartanB2 hdiagB2 w
             exact (gl_r_z_zero_entropy_rigidity _ _ hinv.1 hinv.2).2⟩,
          ⟨by decide, by decide, hcloseG2,
           fun M hM => m2HasRowSigns_sound M (List.all_eq_true.mp hrsG2 M hM),
           by decide,
           fun w _ => by
             have hinv := weylWordMat_inv cartanG2 hdiagG2 w
             exact (gl_r_z_zero_entropy_rigidity _ _ hinv.1 hinv.2).2⟩,
          ⟨by decide, hcpB2,
           by rw [← m2ToMat_wordB2, ← isCombZeroEntropy2_iff]; decide,
           by decide, hcpG2,
           by rw [← m2ToMat_wordG2, ← isCombZeroEntropy2_iff]; decide⟩⟩

/-! ## Section 7: Necessity Counterexamples on Native `Matrix (Fin 2) (Fin 2) ℚ` (M9a) -/

/-- **Main Theorem 9 (`rational_and_nonunimodular_failure_boundaries`, M9a)**:
Both integrality and unimodularity (`R, R⁻¹ ∈ GL_r(ℤ)`) are necessary in Theorem 4, verified
directly on native `Matrix (Fin 2) (Fin 2) ℚ` and `Matrix (Fin 2) (Fin 2) ℤ`:
1. **Integrality counterexample (`GL_2(ℚ) \ GL_2(ℤ)`)**: Take
   `R = !![(1/2 : ℚ), 1/2; -1/2, 1/2]` and `Rinv = !![(1 : ℚ), -1; 1, 1]`:
   - `R * Rinv = 1` and `Rinv * R = 1` in `Matrix (Fin 2) (Fin 2) ℚ`,
   - For every `k : ℕ`, `(|R|^{k+1}) i j = 1 / 2` (constant bounded powers),
   - Yet `(|Rinv|^{k+1}) i j = 2^k` (exponential blowup), and its integer
     matrix `!![1, -1; 1, 1]` fails `CombZeroEntropy`.
2. **Unimodularity counterexample (`DInt.det = 2`, `D ∈ ℤ^{2×2}` with `D⁻¹ ∉ ℤ^{2×2}`)**: Take
   `D = !![(2 : ℤ), 0; 0, 1]`, `DQ = !![(2 : ℚ), 0; 0, 1]`, `DQinv = !![(1/2 : ℚ), 0; 0, 1]`:
   - `DInt.det = 2`, `DQ * DQinv = 1`, and `DQinv * DQ = 1` in `Matrix (Fin 2) (Fin 2) ℚ`,
   - `(|D|^k) 0 0 = 2^k` (exponential blowup) and `¬ CombZeroEntropy (matAbs D)`,
   - Yet `(|DQinv|^k) i j ≤ 1` for all `k, i, j` (bounded powers). -/
theorem rational_and_nonunimodular_failure_boundaries :
    let R : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 2 : ℚ), (1 / 2 : ℚ); -(1 / 2 : ℚ), (1 / 2 : ℚ)]
    let Rinv : Matrix (Fin 2) (Fin 2) ℚ := !![(1 : ℚ), -1; 1, 1]
    let BInt : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), -1; 1, 1]
    let DInt : Matrix (Fin 2) (Fin 2) ℤ := !![(2 : ℤ), 0; 0, 1]
    let DQ : Matrix (Fin 2) (Fin 2) ℚ := !![(2 : ℚ), 0; 0, 1]
    let DQinv : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 2 : ℚ), 0; 0, 1]
    (R * Rinv = 1 ∧ Rinv * R = 1 ∧
      (∀ (k : ℕ) (i j : Fin 2), (matAbsRat R ^ (k + 1)) i j = 1 / 2) ∧
      (∀ (k : ℕ) (i j : Fin 2), (matAbsRat Rinv ^ (k + 1)) i j = (2 : ℚ) ^ k) ∧
      ¬ CombZeroEntropy (matAbs BInt)) ∧
    (DInt.det = 2 ∧ DQ * DQinv = 1 ∧ DQinv * DQ = 1 ∧
      (∀ k : ℕ, (matAbs DInt ^ k) 0 0 = 2 ^ k) ∧
      ¬ CombZeroEntropy (matAbs DInt) ∧
      (∀ (k : ℕ) (i j : Fin 2), (matAbsRat DQinv ^ k) i j ≤ 1)) := by
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 2 : ℚ), (1 / 2 : ℚ); -(1 / 2 : ℚ), (1 / 2 : ℚ)]
  let Rinv : Matrix (Fin 2) (Fin 2) ℚ := !![(1 : ℚ), -1; 1, 1]
  let BInt : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), -1; 1, 1]
  let DInt : Matrix (Fin 2) (Fin 2) ℤ := !![(2 : ℤ), 0; 0, 1]
  let DQ : Matrix (Fin 2) (Fin 2) ℚ := !![(2 : ℚ), 0; 0, 1]
  let DQinv : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 2 : ℚ), 0; 0, 1]
  have hRR : R * Rinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRR' : Rinv * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_abs : ∀ i j : Fin 2, matAbsRat R i j = 1 / 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matAbsRat, R]
  have hRinv_abs : ∀ i j : Fin 2, matAbsRat Rinv i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matAbsRat, Rinv]
  have hR_pow : ∀ (k : ℕ) (i j : Fin 2), (matAbsRat R ^ (k + 1)) i j = 1 / 2 := by
    intro k
    induction k with
    | zero =>
      intro i j
      simpa using hR_abs i j
    | succ m ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, hR_abs i 0, hR_abs i 1, ih 0 j, ih 1 j]
      norm_num
  have hRinv_pow : ∀ (k : ℕ) (i j : Fin 2), (matAbsRat Rinv ^ (k + 1)) i j = (2 : ℚ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro i j
      simpa using hRinv_abs i j
    | succ m ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two,
          hRinv_abs i 0, hRinv_abs i 1, ih 0 j, ih 1 j, pow_succ]
      ring
  have hDQ : DQ * DQinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [DQ, DQinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hDQ' : DQinv * DQ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [DQ, DQinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hDInt_pow : ∀ k : ℕ,
      (matAbs DInt ^ k) 0 0 = 2 ^ k ∧ (matAbs DInt ^ k) 0 1 = 0 ∧
      (matAbs DInt ^ k) 1 0 = 0 ∧ (matAbs DInt ^ k) 1 1 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ m ih =>
      rcases ih with ⟨h00, h01, h10, h11⟩
      have d00 : matAbs DInt 0 0 = 2 := by decide
      have d01 : matAbs DInt 0 1 = 0 := by decide
      have d10 : matAbs DInt 1 0 = 0 := by decide
      have d11 : matAbs DInt 1 1 = 1 := by decide
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d00, d01, h00, h10]; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d00, d01, h01, h11]; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d10, d11, h00, h10]; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d10, d11, h01, h11]; ring
  have hDQinv_pow : ∀ k : ℕ,
      (matAbsRat DQinv ^ k) 0 0 = (1 / 2 : ℚ) ^ k ∧ (matAbsRat DQinv ^ k) 0 1 = 0 ∧
      (matAbsRat DQinv ^ k) 1 0 = 0 ∧ (matAbsRat DQinv ^ k) 1 1 = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, by simp, by simp, by simp⟩
    | succ m ih =>
      rcases ih with ⟨h00, h01, h10, h11⟩
      have d00 : matAbsRat DQinv 0 0 = 1 / 2 := by simp [matAbsRat, DQinv]
      have d01 : matAbsRat DQinv 0 1 = 0 := by simp [matAbsRat, DQinv]
      have d10 : matAbsRat DQinv 1 0 = 0 := by simp [matAbsRat, DQinv]
      have d11 : matAbsRat DQinv 1 1 = 1 := by simp [matAbsRat, DQinv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d00, d01, h00, h10, pow_succ']; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d00, d01, h01, h11]; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d10, d11, h00, h10]; ring
      · rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, d10, d11, h01, h11]; ring
  have hDInt_det : DInt.det = 2 := by simp [DInt, Matrix.det_fin_two]
  refine ⟨⟨hRR, hRR', hR_pow, hRinv_pow, by rw [← isCombZeroEntropy2_iff]; decide⟩,
          ⟨hDInt_det, hDQ, hDQ', fun k => (hDInt_pow k).1, by rw [← isCombZeroEntropy2_iff]; decide, ?_⟩⟩
  intro k i j
  rcases hDQinv_pow k with ⟨h00, h01, h10, h11⟩
  have hpow_le1 : ((1 / 2 : ℚ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  fin_cases i <;> fin_cases j
  · change (matAbsRat DQinv ^ k) 0 0 ≤ 1; rw [h00]; exact hpow_le1
  · change (matAbsRat DQinv ^ k) 0 1 ≤ 1; rw [h01]; norm_num
  · change (matAbsRat DQinv ^ k) 1 0 ≤ 1; rw [h10]; norm_num
  · change (matAbsRat DQinv ^ k) 1 1 ≤ 1; rw [h11]

/-! ## Section 8: Pattern-Containment Non-Closure vs Universal Layered-Permutation Characterization (M9b) -/

/-- Left endpoint `lo(x)` of the contiguous layer containing `x` under cut predicate
`cuts : Fin m → Bool`. -/
def layerLo {m : ℕ} (cuts : Fin m → Bool) : (x : ℕ) → x ≤ m → ℕ
  | 0, _ => 0
  | x + 1, hx =>
    if cuts ⟨x, by omega⟩ then x + 1 else layerLo cuts x (by omega)

/-- Fuel-bounded helper for computing the right endpoint `hi(x)` of a layer. -/
def layerHiGo {m : ℕ} (cuts : Fin m → Bool) : (fuel : ℕ) → (k : ℕ) → k ≤ m → ℕ
  | 0, k, _ => k
  | fuel + 1, k, hk =>
    if hlt : k < m then
      if cuts ⟨k, hlt⟩ then k else layerHiGo cuts fuel (k + 1) (by omega)
    else k

/-- Right endpoint `hi(x)` of the contiguous layer containing `x` under `cuts : Fin m → Bool`. -/
def layerHi {m : ℕ} (cuts : Fin m → Bool) (x : ℕ) (hx : x ≤ m) : ℕ :=
  layerHiGo cuts (m - x) x hx

lemma layerLo_spec {m : ℕ} (cuts : Fin m → Bool) (x : ℕ) (hx : x ≤ m) :
    let lo := layerLo cuts x hx
    lo ≤ x ∧
    (∀ k : Fin m, lo ≤ k.val → k.val < x → cuts k = false) ∧
    (0 < lo → ∀ hlt : lo - 1 < m, cuts ⟨lo - 1, hlt⟩ = true) := by
  induction x with
  | zero =>
    refine ⟨Nat.le_refl 0, fun k _ hk => by omega, fun h _ => by dsimp [layerLo] at h; omega⟩
  | succ y ih =>
    dsimp only [layerLo]
    by_cases hc : cuts ⟨y, by omega⟩ = true
    · simp only [hc, ↓reduceIte]
      refine ⟨Nat.le_refl _, fun k h1 h2 => by omega, fun _ _ => hc⟩
    · have hcf : cuts ⟨y, by omega⟩ = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rcases ih (by omega) with ⟨hle, hno, hprev⟩
      refine ⟨by omega, fun k h1 h2 => ?_, hprev⟩
      by_cases hky : k.val = y
      · have : k = ⟨y, by omega⟩ := Fin.ext hky; rw [this]; exact hcf
      · exact hno k h1 (by omega)

lemma layerHi_go_spec {m : ℕ} (cuts : Fin m → Bool) (fuel k : ℕ) (hk : k ≤ m) (hfuel : m - k ≤ fuel) :
    let hi := layerHiGo cuts fuel k hk
    k ≤ hi ∧ hi ≤ m ∧
    (∀ t : Fin m, k ≤ t.val → t.val < hi → cuts t = false) ∧
    (∀ hlt : hi < m, cuts ⟨hi, hlt⟩ = true) := by
  induction fuel generalizing k with
  | zero =>
    dsimp only [layerHiGo]
    refine ⟨Nat.le_refl k, hk, fun t h1 h2 => by omega, fun hlt => by omega⟩
  | succ f ih =>
    dsimp only [layerHiGo]
    by_cases hlt : k < m
    · simp only [hlt, ↓reduceDIte]
      by_cases hc : cuts ⟨k, hlt⟩ = true
      · simp only [hc, ↓reduceIte]
        exact ⟨Nat.le_refl k, hk, fun t h1 h2 => by omega, fun _ => trivial⟩
      · have hcf : cuts ⟨k, hlt⟩ = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        rcases ih (k + 1) (by omega) (by omega) with ⟨h1, h2, hno, hcut⟩
        refine ⟨by omega, h2, fun t ht1 ht2 => ?_, hcut⟩
        by_cases htk : t.val = k
        · have : t = ⟨k, hlt⟩ := Fin.ext htk; rw [this]; exact hcf
        · exact hno t (by omega) ht2
    · simp only [hlt, ↓reduceDIte]
      exact ⟨Nat.le_refl k, hk, fun t h1 h2 => by omega, fun h => False.elim h⟩

lemma layerHi_spec {m : ℕ} (cuts : Fin m → Bool) (x : ℕ) (hx : x ≤ m) :
    let hi := layerHi cuts x hx
    x ≤ hi ∧ hi ≤ m ∧
    (∀ t : Fin m, x ≤ t.val → t.val < hi → cuts t = false) ∧
    (∀ hlt : hi < m, cuts ⟨hi, hlt⟩ = true) :=
  layerHi_go_spec cuts (m - x) x hx (Nat.le_refl _)

lemma layer_endpoints_unique {m : ℕ} (cuts : Fin m → Bool)
    (a b x : ℕ) (hax : a ≤ x) (hxb : x ≤ b) (hbm : b ≤ m)
    (hno : ∀ t : Fin m, a ≤ t.val → t.val < b → cuts t = false)
    (hleft : 0 < a → ∀ hlt : a - 1 < m, cuts ⟨a - 1, hlt⟩ = true)
    (hright : ∀ hb : b < m, cuts ⟨b, hb⟩ = true) :
    layerLo cuts x (by omega) = a ∧ layerHi cuts x (by omega) = b := by
  rcases layerLo_spec cuts x (by omega) with ⟨hlo_le, hlo_no, hlo_cut⟩
  rcases layerHi_spec cuts x (by omega) with ⟨hhi_ge, hhi_le, hhi_no, hhi_cut⟩
  constructor
  · by_contra hne
    by_cases hlt : layerLo cuts x (by omega) < a
    · have hc1 := hleft (by omega) (by omega)
      have hc2 := hlo_no ⟨a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hc1] at hc2; exact Bool.noConfusion hc2
    · have hc1 := hlo_cut (by omega) (by omega)
      have hc2 := hno ⟨layerLo cuts x (by omega) - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hc1] at hc2; exact Bool.noConfusion hc2
  · by_contra hne
    by_cases hlt : layerHi cuts x (by omega) < b
    · have hc1 := hhi_cut (by omega)
      have hc2 := hno ⟨layerHi cuts x (by omega), by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hc1] at hc2; exact Bool.noConfusion hc2
    · have hc1 := hright (by omega)
      have hc2 := hhi_no ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hc1] at hc2; exact Bool.noConfusion hc2

/-- The canonical **layered permutation** `layeredPerm cuts : Fin (m + 1) → Fin (m + 1)`
reversing every contiguous block defined by `cuts : Fin m → Bool`. -/
def layeredPerm {m : ℕ} (cuts : Fin m → Bool) (x : Fin (m + 1)) : Fin (m + 1) :=
  let lo := layerLo cuts x.val (Nat.le_of_lt_succ x.isLt)
  let hi := layerHi cuts x.val (Nat.le_of_lt_succ x.isLt)
  ⟨lo + hi - x.val, by
    have h1 := (layerLo_spec cuts x.val (Nat.le_of_lt_succ x.isLt)).1
    have h2 := (layerHi_spec cuts x.val (Nat.le_of_lt_succ x.isLt)).1
    have h3 := (layerHi_spec cuts x.val (Nat.le_of_lt_succ x.isLt)).2.1
    omega⟩

lemma layeredPerm_invol {m : ℕ} (cuts : Fin m → Bool) (x : Fin (m + 1)) :
    layeredPerm cuts (layeredPerm cuts x) = x := by
  have hx := Nat.le_of_lt_succ x.isLt
  rcases layerLo_spec cuts x.val hx with ⟨hlo_le, hlo_no, hlo_cut⟩
  rcases layerHi_spec cuts x.val hx with ⟨hhi_ge, hhi_le, hhi_no, hhi_cut⟩
  let lo := layerLo cuts x.val hx
  let hi := layerHi cuts x.val hx
  have hno_ab : ∀ t : Fin m, lo ≤ t.val → t.val < hi → cuts t = false := by
    intro t ht1 ht2
    by_cases htx : t.val < x.val
    · exact hlo_no t ht1 htx
    · exact hhi_no t (by omega) ht2
  let y := layeredPerm cuts x
  have hy_val : y.val = lo + hi - x.val := rfl
  have huniq := layer_endpoints_unique cuts lo hi y.val (by omega) (by omega) hhi_le hno_ab hlo_cut hhi_cut
  apply Fin.ext
  change layerLo cuts y.val (Nat.le_of_lt_succ y.isLt) + layerHi cuts y.val (Nat.le_of_lt_succ y.isLt) - y.val = x.val
  rw [huniq.1, huniq.2, hy_val]
  omega

/-- `layeredPerm` is injective on `Fin m → Bool`, so its image has all `2^m` distinct layered permutations. -/
lemma layeredPerm_injective {m : ℕ} : Function.Injective (@layeredPerm m) := by
  intro c₁ c₂ heq
  have hascent : ∀ (cuts : Fin m → Bool) (i : Fin m),
      cuts i = true ↔ (layeredPerm cuts i.castSucc).val < (layeredPerm cuts i.succ).val := by
    intro cuts i
    by_cases hci : cuts i = true
    · constructor
      · intro _
        have hhi_i : layerHi cuts i.val (Nat.le_of_lt i.isLt) = i.val := by
          rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hge, _, hno, _⟩
          by_contra hne
          have hf := hno i (Nat.le_refl _) (by omega)
          rw [hci] at hf; exact Bool.noConfusion hf
        have hlo_i1 : layerLo cuts (i.val + 1) i.isLt = i.val + 1 := by simp [layerLo, hci]
        have hlo_le := (layerLo_spec cuts i.val (Nat.le_of_lt i.isLt)).1
        have hhi1_ge := (layerHi_spec cuts (i.val + 1) i.isLt).1
        change layerLo cuts i.val (Nat.le_of_lt i.isLt) + layerHi cuts i.val (Nat.le_of_lt i.isLt) - i.val <
          layerLo cuts (i.val + 1) i.isLt + layerHi cuts (i.val + 1) i.isLt - (i.val + 1)
        rw [hhi_i, hlo_i1]; omega
      · intro _; exact hci
    · have hcf : cuts i = false := Bool.eq_false_iff.mpr hci
      constructor
      · intro ht; rw [hcf] at ht; exact Bool.noConfusion ht
      · intro hlt
        rcases layerLo_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hlo_le, hlo_no, hlo_cut⟩
        rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hhi_ge, hhi_le, hhi_no, hhi_cut⟩
        have hgt : i.val < layerHi cuts i.val (Nat.le_of_lt i.isLt) := by
          by_contra hng
          have heq' : layerHi cuts i.val (Nat.le_of_lt i.isLt) = i.val := by omega
          have hlt' : layerHi cuts i.val (Nat.le_of_lt i.isLt) < m := by omega
          have hc := hhi_cut hlt'
          have hfin : (⟨layerHi cuts i.val (Nat.le_of_lt i.isLt), hlt'⟩ : Fin m) = i := Fin.ext heq'
          rw [hfin, hcf] at hc; exact Bool.noConfusion hc
        have hno : ∀ t : Fin m, layerLo cuts i.val (Nat.le_of_lt i.isLt) ≤ t.val →
            t.val < layerHi cuts i.val (Nat.le_of_lt i.isLt) → cuts t = false := by
          intro t ht1 ht2
          by_cases hti : t.val < i.val
          · exact hlo_no t ht1 hti
          · exact hhi_no t (by omega) ht2
        have hsame := layer_endpoints_unique cuts _ _ (i.val + 1) (by omega) (by omega) hhi_le hno hlo_cut hhi_cut
        change layerLo cuts i.val (Nat.le_of_lt i.isLt) + layerHi cuts i.val (Nat.le_of_lt i.isLt) - i.val <
          layerLo cuts (i.val + 1) i.isLt + layerHi cuts (i.val + 1) i.isLt - (i.val + 1) at hlt
        rw [hsame.1, hsame.2] at hlt
        omega
  funext i
  have hiff : c₁ i = true ↔ c₂ i = true := by
    rw [hascent c₁ i, heq, ← hascent c₂ i]
  cases h1 : c₁ i <;> cases h2 : c₂ i <;> simp [h1, h2] at hiff ⊢

/-- Every layered permutation has an explicit 2-level (`∀ i, lvl i ≤ 1`) `IsBlockUpperSignedPerm` normal form. -/
lemma layeredPerm_twoLevel_blockUpperSignedPerm {m : ℕ} (cuts : Fin m → Bool) :
    ∃ (lvl : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ),
      (∀ i, lvl i ≤ 1) ∧
      (∀ i j, anRepMatrix (layeredPerm cuts) i j ≠ 0 → lvl i ≤ lvl j) ∧
      (∀ i, lvl (σ i) = lvl i) ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i j, lvl i = lvl j → anRepMatrix (layeredPerm cuts) i j = if j = σ i then ε i else 0) := by
  let lvl : Fin m → ℕ := fun i => if cuts i then 0 else 1
  have hhi_gt_of_false : ∀ i : Fin m, cuts i = false → i.val < layerHi cuts i.val (Nat.le_of_lt i.isLt) := by
    intro i hcf
    rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hge, _, _, hcut⟩
    by_contra hng
    have heq : layerHi cuts i.val (Nat.le_of_lt i.isLt) = i.val := by omega
    have hlt : layerHi cuts i.val (Nat.le_of_lt i.isLt) < m := by omega
    have hc := hcut hlt
    have hfin : (⟨layerHi cuts i.val (Nat.le_of_lt i.isLt), hlt⟩ : Fin m) = i := Fin.ext heq
    rw [hfin, hcf] at hc
    exact Bool.noConfusion hc
  have hsame_block : ∀ i : Fin m, cuts i = false →
      layerLo cuts (i.val + 1) i.isLt = layerLo cuts i.val (Nat.le_of_lt i.isLt) ∧
      layerHi cuts (i.val + 1) i.isLt = layerHi cuts i.val (Nat.le_of_lt i.isLt) := by
    intro i hcf
    rcases layerLo_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hlo_le, hlo_no, hlo_cut⟩
    rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hhi_ge, hhi_le, hhi_no, hhi_cut⟩
    have hgt := hhi_gt_of_false i hcf
    have hno : ∀ t : Fin m, layerLo cuts i.val (Nat.le_of_lt i.isLt) ≤ t.val →
        t.val < layerHi cuts i.val (Nat.le_of_lt i.isLt) → cuts t = false := by
      intro t ht1 ht2
      by_cases hti : t.val < i.val
      · exact hlo_no t ht1 hti
      · exact hhi_no t (by omega) ht2
    exact layer_endpoints_unique cuts _ _ (i.val + 1) (by omega) (by omega) hhi_le hno hlo_cut hhi_cut
  have hcut_endpoints : ∀ i : Fin m, cuts i = true →
      layerHi cuts i.val (Nat.le_of_lt i.isLt) = i.val ∧
      layerLo cuts (i.val + 1) i.isLt = i.val + 1 := by
    intro i hct
    constructor
    · rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hge, _, hno, _⟩
      by_contra hne
      have hf := hno i (Nat.le_refl _) (by omega)
      rw [hct] at hf; exact Bool.noConfusion hf
    · simp [layerLo, hct]
  let σFun : Fin m → Fin m := fun i =>
    if h : cuts i = true then i
    else
      let lo := layerLo cuts i.val (Nat.le_of_lt i.isLt)
      let hi := layerHi cuts i.val (Nat.le_of_lt i.isLt)
      ⟨lo + hi - 1 - i.val, by
        have hcf : cuts i = false := Bool.eq_false_iff.mpr h
        have h1 := (layerLo_spec cuts i.val (Nat.le_of_lt i.isLt)).1
        have h2 := hhi_gt_of_false i hcf
        have h3 := (layerHi_spec cuts i.val (Nat.le_of_lt i.isLt)).2.1
        omega⟩
  have hσ_cuts_and_invol : ∀ i : Fin m, cuts (σFun i) = cuts i ∧ σFun (σFun i) = i := by
    intro i
    by_cases hci : cuts i = true
    · simp [σFun, hci]
    · have hcf : cuts i = false := Bool.eq_false_iff.mpr hci
      rcases layerLo_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hlo_le, hlo_no, hlo_cut⟩
      rcases layerHi_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hhi_ge, hhi_le, hhi_no, hhi_cut⟩
      have hgt := hhi_gt_of_false i hcf
      let lo := layerLo cuts i.val (Nat.le_of_lt i.isLt)
      let hi := layerHi cuts i.val (Nat.le_of_lt i.isLt)
      have hno : ∀ t : Fin m, lo ≤ t.val → t.val < hi → cuts t = false := by
        intro t ht1 ht2
        by_cases hti : t.val < i.val
        · exact hlo_no t ht1 hti
        · exact hhi_no t (by omega) ht2
      have hσ_val : (σFun i).val = lo + hi - 1 - i.val := by simp [σFun, hci, lo, hi]
      have hσ_cut : cuts (σFun i) = false := hno (σFun i) (by omega) (by omega)
      have huniq := layer_endpoints_unique cuts lo hi (σFun i).val (by omega) (by omega) hhi_le hno hlo_cut hhi_cut
      refine ⟨by rw [hσ_cut, hcf], ?_⟩
      apply Fin.ext
      set j := σFun i
      have hnot : ¬ (cuts j = true) := by rw [hσ_cut]; decide
      have hval : (σFun j).val =
          layerLo cuts j.val (Nat.le_of_lt j.isLt) +
          layerHi cuts j.val (Nat.le_of_lt j.isLt) - 1 - j.val := by
        simp [σFun, hnot]
      rw [hval, huniq.1, huniq.2, hσ_val]
      omega
  let σ : Equiv.Perm (Fin m) :=
    ⟨σFun, σFun, fun i => (hσ_cuts_and_invol i).2, fun i => (hσ_cuts_and_invol i).2⟩
  let ε : Fin m → ℤ := fun i => if cuts i then 1 else -1
  have hnoncut_row : ∀ (i j : Fin m), cuts i = false →
      anRepMatrix (layeredPerm cuts) i j = if j = σ i then -1 else 0 := by
    intro i j hcf
    have hsb := hsame_block i hcf
    have hlo_le := (layerLo_spec cuts i.val (Nat.le_of_lt i.isLt)).1
    have hgt := hhi_gt_of_false i hcf
    let lo := layerLo cuts i.val (Nat.le_of_lt i.isLt)
    let hi := layerHi cuts i.val (Nat.le_of_lt i.isLt)
    have ha : (layeredPerm cuts i.castSucc).val = lo + hi - i.val := rfl
    have hb : (layeredPerm cuts i.succ).val = lo + hi - (i.val + 1) := by
      dsimp only [layeredPerm, Fin.val_succ]
      rw [hsb.1, hsb.2]
    have hnt : ¬ cuts i = true := by rw [hcf]; decide
    have hσ_val : (σ i).val = lo + hi - 1 - i.val := by simp [σ, σFun, hnt, lo, hi]
    rw [anRepMatrix_entry_eq]
    dsimp [descentSign, connectTheDotsMatrix]
    rw [ha, hb]
    have hnotle : ¬ (lo + hi - i.val ≤ lo + hi - (i.val + 1)) := by omega
    have hmin : min (lo + hi - i.val) (lo + hi - (i.val + 1)) = lo + hi - 1 - i.val := by omega
    have hmax : max (lo + hi - i.val) (lo + hi - (i.val + 1)) = lo + hi - i.val := by omega
    simp only [hnotle, hmin, hmax, ↓reduceIte]
    by_cases hj : j = σ i
    · subst hj; rw [hσ_val]
      have hcond : lo + hi - 1 - i.val ≤ lo + hi - 1 - i.val ∧ lo + hi - 1 - i.val < lo + hi - i.val := by omega
      simp [hcond]
    · have hne : j.val ≠ lo + hi - 1 - i.val := fun h => hj (Fin.ext (by omega))
      have hcond : ¬ (lo + hi - 1 - i.val ≤ j.val ∧ j.val < lo + hi - i.val) := by omega
      simp only [hj, hcond, ↓reduceIte, Nat.cast_zero, mul_zero]
  have hcut_diag : ∀ (i j : Fin m), cuts i = true → cuts j = true →
      anRepMatrix (layeredPerm cuts) i j = if j = i then 1 else 0 := by
    intro i j hci hcj
    rcases hcut_endpoints i hci with ⟨hhi_i, hlo_i1⟩
    rcases layerLo_spec cuts i.val (Nat.le_of_lt i.isLt) with ⟨hlo_le, hlo_no, _⟩
    rcases layerHi_spec cuts (i.val + 1) i.isLt with ⟨hhi1_ge, _, hhi1_no, _⟩
    have ha : (layeredPerm cuts i.castSucc).val = layerLo cuts i.val (Nat.le_of_lt i.isLt) := by
      dsimp only [layeredPerm, Fin.val_castSucc]; rw [hhi_i]; omega
    have hb : (layeredPerm cuts i.succ).val = layerHi cuts (i.val + 1) i.isLt := by
      dsimp only [layeredPerm, Fin.val_succ]; rw [hlo_i1]; omega
    rw [anRepMatrix_entry_eq]
    dsimp [descentSign, connectTheDotsMatrix]
    rw [ha, hb]
    have hle : layerLo cuts i.val (Nat.le_of_lt i.isLt) ≤ layerHi cuts (i.val + 1) i.isLt := by omega
    have hmin : min (layerLo cuts i.val (Nat.le_of_lt i.isLt)) (layerHi cuts (i.val + 1) i.isLt) =
        layerLo cuts i.val (Nat.le_of_lt i.isLt) := Nat.min_eq_left hle
    have hmax : max (layerLo cuts i.val (Nat.le_of_lt i.isLt)) (layerHi cuts (i.val + 1) i.isLt) =
        layerHi cuts (i.val + 1) i.isLt := Nat.max_eq_right hle
    simp only [hle, hmin, hmax, ↓reduceIte, one_mul]
    by_cases hji : j = i
    · subst hji
      have hcond : layerLo cuts j.val (Nat.le_of_lt j.isLt) ≤ j.val ∧
          j.val < layerHi cuts (j.val + 1) j.isLt := by omega
      simp [hcond]
    · have hcond : ¬ (layerLo cuts i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧
          j.val < layerHi cuts (i.val + 1) i.isLt) := by
        rintro ⟨h1, h2⟩
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        by_cases hlt : j.val < i.val
        · have hf := hlo_no j h1 hlt; rw [hcj] at hf; exact Bool.noConfusion hf
        · have hf := hhi1_no j (by omega) h2; rw [hcj] at hf; exact Bool.noConfusion hf
      simp [hji, hcond]
  refine ⟨lvl, σ, ε, fun i => by dsimp [lvl]; cases cuts i <;> decide,
          ?_, fun i => by simp [lvl, σ, (hσ_cuts_and_invol i).1],
          fun i => by dsimp [ε]; cases cuts i <;> simp, ?_⟩
  · intro i j hnz
    by_cases hci : cuts i = true
    · dsimp [lvl]; rw [hci]; simp
    · have hcf : cuts i = false := Bool.eq_false_iff.mpr hci
      rw [hnoncut_row i j hcf] at hnz
      have hjσ : j = σ i := by
        by_contra hne; exact hnz (by simp [hne])
      subst hjσ
      have hcσ : cuts (σ i) = false := (hσ_cuts_and_invol i).1.trans hcf
      simp [lvl, hcf, hcσ]
  · intro i j hlv
    by_cases hci : cuts i = true
    · have hcj : cuts j = true := by
        by_contra hnf
        have hjf := Bool.eq_false_iff.mpr hnf
        dsimp [lvl] at hlv; rw [hci, hjf] at hlv; simp at hlv
      have hσi : σ i = i := by simp [σ, σFun, hci]
      rw [hcut_diag i j hci hcj, hσi]
      simp [ε, hci]
    · have hcf : cuts i = false := Bool.eq_false_iff.mpr hci
      rw [hnoncut_row i j hcf]
      simp [ε, hcf]

/-- Every layered permutation has an `IsBlockUpperSignedPerm` normal form (immediate from the 2-level form). -/
lemma layeredPerm_isBlockUpperSignedPerm {m : ℕ} (cuts : Fin m → Bool) :
    IsBlockUpperSignedPerm (anRepMatrix (layeredPerm cuts)) := by
  rcases layeredPerm_twoLevel_blockUpperSignedPerm cuts with ⟨lvl, σ, ε, _, h1, h2, h3, h4⟩
  exact ⟨lvl, σ, ε, h1, h2, h3, h4⟩

/-- **Main Theorem 10 (`pattern_containment_nonclosure_and_layered_class`, M9b)**:
1. **Non-hereditary counterexample**: `π = (3,4,1,2) ∈ Z_4` satisfies `CombZeroEntropy`, yet its
   restriction to `{0, 1, 2}` is order-isomorphic to `τ = (2,3,1)`, which fails `CombZeroEntropy`
   and has native `Matrix.charpoly` `X^2 - X - 1`;
2. **Universal 2-Level Layered-Permutation Characterization**: for every `m : ℕ`, `layeredPerm`
   is injective on `Fin m → Bool` (`Fintype.card (Fin m → Bool) = 2 ^ m`), and for every cut pattern
   `cuts : Fin m → Bool`, `layeredPerm cuts` is an involution admitting an explicit 2-level
   (`lvl i ≤ 1`) `IsBlockUpperSignedPerm (anRepMatrix (layeredPerm cuts))`,
   `CombZeroEntropy (connectTheDotsMatrix (layeredPerm cuts))`, and
   `∀ k, Matrix.trace (connectTheDotsMatrix (layeredPerm cuts) ^ k) ≤ m`. -/
theorem pattern_containment_nonclosure_and_layered_class :
    (CombZeroEntropy (connectTheDotsMatrix (perm4 (2,3,0,1))) ∧
      (∀ a b : Fin 3,
        (perm4 (2,3,0,1) a.castSucc).val < (perm4 (2,3,0,1) b.castSucc).val ↔
        ((match a with | ⟨0,_⟩ => (1 : Fin 3) | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0)).val <
        ((match b with | ⟨0,_⟩ => (1 : Fin 3) | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0)).val) ∧
      ¬ CombZeroEntropy (connectTheDotsMatrix
          (fun a : Fin 3 => match a with | ⟨0,_⟩ => (1 : Fin 3) | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0)) ∧
      (matCastInt (connectTheDotsMatrix
          (fun a : Fin 3 => match a with | ⟨0,_⟩ => (1 : Fin 3) | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0))).charpoly =
        X ^ 2 - X - 1) ∧
    (∀ m : ℕ, Function.Injective (@layeredPerm m) ∧ Fintype.card (Fin m → Bool) = 2 ^ m) ∧
    (∀ {m : ℕ} (cuts : Fin m → Bool),
      (∀ x : Fin (m + 1), layeredPerm cuts (layeredPerm cuts x) = x) ∧
      (∃ (lvl : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ),
        (∀ i, lvl i ≤ 1) ∧
        (∀ i j, anRepMatrix (layeredPerm cuts) i j ≠ 0 → lvl i ≤ lvl j) ∧
        (∀ i, lvl (σ i) = lvl i) ∧
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        (∀ i j, lvl i = lvl j → anRepMatrix (layeredPerm cuts) i j = if j = σ i then ε i else 0)) ∧
      IsBlockUpperSignedPerm (anRepMatrix (layeredPerm cuts)) ∧
      CombZeroEntropy (connectTheDotsMatrix (layeredPerm cuts)) ∧
      (∀ k : ℕ, Matrix.trace (connectTheDotsMatrix (layeredPerm cuts) ^ k) ≤ m)) := by
  let τ231 : Fin 3 → Fin 3 := fun a => match a with | ⟨0,_⟩ => 1 | ⟨1,_⟩ => 2 | ⟨2,_⟩ => 0
  have hcp231 : (matCastInt (connectTheDotsMatrix τ231)).charpoly = X ^ 2 - X - 1 := by
    rw [charpoly_fin_two_eq]
    have h00 : matCastInt (connectTheDotsMatrix τ231) 0 0 = 0 := by decide
    have h01 : matCastInt (connectTheDotsMatrix τ231) 0 1 = 1 := by decide
    have h10 : matCastInt (connectTheDotsMatrix τ231) 1 0 = 1 := by decide
    have h11 : matCastInt (connectTheDotsMatrix τ231) 1 1 = 1 := by decide
    rw [h00, h01, h10, h11]
    simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, map_one, map_neg]
    ring
  refine ⟨⟨(isCombZeroEntropy3_iff _).mp (by decide), by decide,
           by rw [← isCombZeroEntropy2_iff]; decide, hcp231⟩,
          fun m => ⟨layeredPerm_injective, by simp [Fintype.card_bool, Fintype.card_fin]⟩, ?_⟩
  intro m cuts
  have hinvol := layeredPerm_invol cuts
  let e : Equiv.Perm (Fin (m + 1)) := ⟨layeredPerm cuts, layeredPerm cuts, hinvol, hinvol⟩
  have h2lvl := layeredPerm_twoLevel_blockUpperSignedPerm cuts
  have hblock := layeredPerm_isBlockUpperSignedPerm cuts
  have hbridge := connect_the_dots_equals_abs_an_rep (m := m)
  have hmul := hbridge.2.2.2.1 e
  have hze : CombZeroEntropy (matAbs (anRepMatrix (layeredPerm cuts))) :=
    (gl_r_z_zero_entropy_rigidity _ _ hmul.1 hmul.2).1.mpr hblock
  have htr := (parabolic_permutation_normal_form_and_trace_bound _ _ hmul.1 hmul.2 hze).2.2
  rw [hbridge.2.2.2.2.2 (layeredPerm cuts)]
  exact ⟨hinvol, h2lvl, hblock, hze, htr⟩

end RootSystemZeroEntropy
