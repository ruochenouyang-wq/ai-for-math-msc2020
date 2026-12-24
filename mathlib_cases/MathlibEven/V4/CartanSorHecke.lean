module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Case 65-1 (v4.0): Cartan-Screened Coordinate SOR as an Iwahori–Hecke Representation, Zero-Winding Tits–Coxeter Intertwining, and Exact Finite-Sweep Direct Solvers

MSC2020 Cross-Domain Bridge: `65F10` (Iterative numerical methods for linear systems / SOR)
→ `20C08` (Hecke algebras and their representations).

Natively built on Mathlib `Matrix (Fin n) (Fin n) R`, `Matrix.trace`, `Matrix.diagonal`,
`Matrix.mulVec`, `Equiv.Perm (Fin n)`, `[CommRing R]`, `[Field K]`, `[CharZero K]`, `ℚ`,
and `ZMod 11`:
1. `sor_idempotent_and_hecke_quadratic` & `sor_braid_defect_identities` (`M1`): Over any
   `[CommRing R]`, `E_i² = E_i`, `E_i E_j E_i = (A_{ij} A_{ji}) • E_i`, Iwahori–Hecke
   quadratic relation, and exact Artin braid-defect factorizations for all `m ∈ {2, 3, 4, 6}`.
2. `cartan_screened_sor_iwahori_hecke_rep` (`M2`): Over any `[Field K]` (`u ≠ 0, 1 + u² ≠ 0`),
   numerical-SOR re-parametrization of Squier's (1988) deformed reflection representation of
   `H_{u²}(W(C))` plus exact `k = 1` braid-resonance biconditional `ω ∈ {1 + u², 1 + u⁻²}`.
3. `sor_sweep_triangular_equation_and_uniqueness` (`M3`): Inversion-free triangular sweep
   equations for SOR and Tits Coxeter elements (connecting to A'Campo 1976 / Howlett 1982)
   plus unit-lower-triangular left-cancellation uniqueness.
4. `zero_winding_diagonal_intertwining_and_tree_universality` (`M4`): Over any `[Field K]`,
   `(∃ φ, IsOrderPotential C π φ) ↔ IsZeroWinding C π`, universal tree zero-winding, and
   exact diagonal intertwining `D_φ(u) * L_SOR * D_φ(u)⁻¹ = u² • c_Tits`.
5. `coxeter_sor_homothety_and_exact_direct_solver` (`M5`): Over any `[Field K]`, full/half
   Coxeter homothety, exact affine error contraction, and zero-residual Richardson direct
   linear solver from any initial guess `x0`.
6. `finite_weyl_hecke_braid_and_homothety_witnesses` (`M6`): Universal `[Field K]` braid &
   homothety witnesses across `A_3, B_3, D_4, F_4, G_2` + exact `ℚ` direct solves at `u = 1/2`.
7. `char_p_f11_hecke_and_homothety_witness` (`M7`): Positive-characteristic certification on
   native Mathlib `ZMod 11` (`u = 2, q = 4, ω* = 5`) on `A_3` and `G_2`.
8. `affine_d4_tilde_jordan_block_obstruction` (`M8`): Affine `D4~` permanent Jordan-block
   obstruction over every `[Field K] [CharZero K]` and `ℚ`.
9. `c4_zero_winding_dichotomy_and_off_critical_failure` (`M9`): `C_4` red-black vs.
   lexicographic non-similarity via `Matrix.trace_mul_comm` (`1/16 ≠ 1/4`), exact `16` vs `8`
   24-permutation census, and off-critical Gauss–Seidel (`ω = 1`) breakdown on `A_3`.
-/

@[expose] public section

namespace CartanSorHecke

open Matrix Finset

universe u

/-! ## Section 1 (M1): Coordinate SOR Idempotents, Hecke Quadratic Law & Artin Braid Defects -/

/-- Rank-1 row-projection matrix `E_i := e_i e_i^T A` over any `[CommRing R]`. -/
def rowMat {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if r = i then A i c else 0

/-- Elementary coordinate SOR update matrix `S_i(ω) := 1 - ω • E_i`. -/
def sorElem {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  1 - ω • rowMat A i

/-- Negated elementary SOR generator `T_i(ω) := -S_i(ω)` (Hecke algebra convention). -/
def heckeGen {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  -sorElem A ω i

lemma rowMat_mul_rowMat {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rowMat A i * rowMat A j = Matrix.of fun r c => if r = i then A i j * A j c else 0 := by
  ext r c
  simp only [Matrix.mul_apply, rowMat, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hri : r = i <;> simp [hri]
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma rowMat_sq {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n)
    (hdiag : A i i = 1) : rowMat A i * rowMat A i = rowMat A i := by
  rw [rowMat_mul_rowMat]
  ext r c
  by_cases hri : r = i <;> simp [rowMat, hri, hdiag]

lemma rowMat_triple {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rowMat A i * rowMat A j * rowMat A i = (A i j * A j i) • rowMat A i := by
  rw [rowMat_mul_rowMat]
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, rowMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hri : r = i <;> simp [hri, mul_assoc]
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Main Theorem M1a (`sor_idempotent_and_hecke_quadratic`)**:
Over ANY Mathlib `[CommRing R]`, ANY unit-diagonal matrix `A : Matrix (Fin n) (Fin n) R`,
and ANY `ω : R`, setting `q := ω - 1`, `S := sorElem A ω i`, `T := heckeGen A ω i`:
1. `E_i² = E_i` and `E_i E_j E_i = (A_{ij} A_{ji}) • E_i`;
2. `(S - 1)(S + q • 1) = 0` and `S² = (1 - q) • S + q • 1`;
3. `(T - q • 1)(T + 1) = 0` and `T² = (q - 1) • T + q • 1`. -/
theorem sor_idempotent_and_hecke_quadratic {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hdiag : ∀ i : Fin n, A i i = 1) (ω : R) (i j : Fin n) :
    let E := rowMat A i
    let S := sorElem A ω i
    let T := heckeGen A ω i
    let q := ω - 1
    E * E = E ∧
    rowMat A i * rowMat A j * rowMat A i = (A i j * A j i) • E ∧
    (S - 1) * (S + q • 1) = 0 ∧
    S * S = (1 - q) • S + q • 1 ∧
    (T - q • 1) * (T + 1) = 0 ∧
    T * T = (q - 1) • T + q • 1 := by
  dsimp only
  have hE2 : rowMat A i * rowMat A i = rowMat A i := rowMat_sq A i (hdiag i)
  have hE3 := rowMat_triple A i j
  have hS2 : sorElem A ω i * sorElem A ω i = (1 - (ω - 1)) • sorElem A ω i + (ω - 1) • 1 := by
    simp only [sorElem, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hE2]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hS_fact : (sorElem A ω i - 1) * (sorElem A ω i + (ω - 1) • 1) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, mul_smul_comm, hS2]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have hT2 : heckeGen A ω i * heckeGen A ω i = ((ω - 1) - 1) • heckeGen A ω i + (ω - 1) • 1 := by
    simp only [heckeGen, neg_mul, mul_neg, neg_neg, hS2]
    ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hT_fact : (heckeGen A ω i - (ω - 1) • 1) * (heckeGen A ω i + 1) = 0 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hT2]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  exact ⟨hE2, hE3, hS_fact, hS2, hT_fact, hT2⟩

/-- 5-dimensional linear span `{1, E_i, E_j, E_i E_j, E_j E_i}` for exact algebraic braid defect proofs. -/
def lin5 {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n)
    (a b g d e : R) : Matrix (Fin n) (Fin n) R :=
  a • (1 : Matrix (Fin n) (Fin n) R) + b • rowMat A i + g • rowMat A j +
    d • (rowMat A i * rowMat A j) + e • (rowMat A j * rowMat A i)

lemma lin5_mul_rowLeft {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ k : Fin n, A k k = 1) (i j : Fin n) (a b g d e : R) :
    lin5 A i j a b g d e * rowMat A i =
      lin5 A i j 0 (a + b + (A i j * A j i) * d) 0 0 (g + e) := by
  simp only [lin5, add_mul, smul_mul_assoc, one_mul, rowMat_sq A i (hdiag i), rowMat_triple A i j,
    Matrix.mul_assoc (rowMat A j) (rowMat A i) (rowMat A i)]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma lin5_mul_rowRight {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ k : Fin n, A k k = 1) (i j : Fin n) (a b g d e : R) :
    lin5 A i j a b g d e * rowMat A j =
      lin5 A i j 0 0 (a + g + (A i j * A j i) * e) (b + d) 0 := by
  simp only [lin5, add_mul, smul_mul_assoc, one_mul, rowMat_sq A j (hdiag j), rowMat_triple A j i,
    Matrix.mul_assoc (rowMat A i) (rowMat A j) (rowMat A j)]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma lin5_mul_sorLeft {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ k : Fin n, A k k = 1) (ω : R) (i j : Fin n) (a b g d e : R) :
    lin5 A i j a b g d e * sorElem A ω i =
      lin5 A i j a (b - ω * (a + b + (A i j * A j i) * d)) g d (e - ω * (g + e)) := by
  rw [sorElem, mul_sub, mul_one, mul_smul_comm, lin5_mul_rowLeft A hdiag i j]
  ext r c
  simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma lin5_mul_sorRight {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ k : Fin n, A k k = 1) (ω : R) (i j : Fin n) (a b g d e : R) :
    lin5 A i j a b g d e * sorElem A ω j =
      lin5 A i j a b (g - ω * (a + g + (A i j * A j i) * e)) (d - ω * (b + d)) e := by
  rw [sorElem, mul_sub, mul_one, mul_smul_comm, lin5_mul_rowRight A hdiag i j]
  ext r c
  simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma lin5_sub {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n)
    (a1 b1 g1 d1 e1 a2 b2 g2 d2 e2 : R) :
    lin5 A i j a1 b1 g1 d1 e1 - lin5 A i j a2 b2 g2 d2 e2 =
      lin5 A i j (a1 - a2) (b1 - b2) (g1 - g2) (d1 - d2) (e1 - e2) := by
  ext r c
  simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Main Theorem M1b (`sor_braid_defect_identities`)**:
Over ANY Mathlib `[CommRing R]`, ANY unit-diagonal matrix `A`, ANY `i j : Fin n`, and ANY `ω : R`,
writing `c := A i j * A j i`, `E_i := rowMat A i`, `S_i := sorElem A ω i`, and `X := c * ω² - ω + 1`:
1. `m = 2`: `S_i * S_j - S_j * S_i = ω² • (E_i * E_j - E_j * E_i)`;
2. `m = 3`: `S_i * S_j * S_i - S_j * S_i * S_j = (-ω * X) • (E_i - E_j)`;
3. `m = 4`: `(S_i * S_j)^2 - (S_j * S_i)^2 = (ω² * (c * ω² - 2 * ω + 2)) • (E_i * E_j - E_j * E_i)`;
4. `m = 6`: `(S_i * S_j)^3 - (S_j * S_i)^3 = (ω² * X * (c * ω² - 3 * ω + 3)) • (E_i * E_j - E_j * E_i)`. -/
theorem sor_braid_defect_identities {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hdiag : ∀ k : Fin n, A k k = 1) (ω : R) (i j : Fin n) :
    let E_i := rowMat A i
    let E_j := rowMat A j
    let S_i := sorElem A ω i
    let S_j := sorElem A ω j
    let c := A i j * A j i
    let X := c * ω ^ 2 - ω + 1
    S_i * S_j - S_j * S_i = (ω ^ 2) • (E_i * E_j - E_j * E_i) ∧
    S_i * S_j * S_i - S_j * S_i * S_j = (-(ω * X)) • (E_i - E_j) ∧
    (S_i * S_j) ^ 2 - (S_j * S_i) ^ 2 = (ω ^ 2 * (c * ω ^ 2 - 2 * ω + 2)) • (E_i * E_j - E_j * E_i) ∧
    (S_i * S_j) ^ 3 - (S_j * S_i) ^ 3 = (ω ^ 2 * X * (c * ω ^ 2 - 3 * ω + 3)) • (E_i * E_j - E_j * E_i) := by
  dsimp only
  have hSi : sorElem A ω i = lin5 A i j 1 (-ω) 0 0 0 := by
    ext r c; simp only [sorElem, lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSj : sorElem A ω j = lin5 A i j 1 0 (-ω) 0 0 := by
    ext r c; simp only [sorElem, lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSiSj : sorElem A ω i * sorElem A ω j = lin5 A i j 1 (-ω) (-ω) (ω ^ 2) 0 := by
    rw [hSi, lin5_mul_sorRight A hdiag ω i j]; congr 1 <;> ring
  have hSjSi : sorElem A ω j * sorElem A ω i = lin5 A i j 1 (-ω) (-ω) 0 (ω ^ 2) := by
    rw [hSj, lin5_mul_sorLeft A hdiag ω i j]; congr 1 <;> ring
  have hSiSjSi : sorElem A ω i * sorElem A ω j * sorElem A ω i =
      lin5 A i j 1 (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2)) (-ω) (ω ^ 2) (ω ^ 2) := by
    rw [hSiSj, lin5_mul_sorLeft A hdiag ω i j]; congr 1 <;> ring
  have hSjSiSj : sorElem A ω j * sorElem A ω i * sorElem A ω j =
      lin5 A i j 1 (-ω) (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2)) (ω ^ 2) (ω ^ 2) := by
    rw [hSjSi, lin5_mul_sorRight A hdiag ω i j]; congr 1 <;> ring
  have hSiSj2 : (sorElem A ω i * sorElem A ω j) ^ 2 =
      lin5 A i j 1 (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2))
        (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2))
        (ω ^ 2 - ω * (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2) + ω ^ 2)) (ω ^ 2) := by
    rw [pow_two, ← Matrix.mul_assoc, hSiSjSi, lin5_mul_sorRight A hdiag ω i j]; congr 1; ring
  have hSjSi2 : (sorElem A ω j * sorElem A ω i) ^ 2 =
      lin5 A i j 1 (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2))
        (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2))
        (ω ^ 2) (ω ^ 2 - ω * (-ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2) + ω ^ 2)) := by
    rw [pow_two, ← Matrix.mul_assoc, hSjSiSj, lin5_mul_sorLeft A hdiag ω i j]; congr 1; ring
  let b3 := -ω - ω * (1 - ω + (A i j * A j i) * ω ^ 2)
  let d4 := ω ^ 2 - ω * (b3 + ω ^ 2)
  let b5 := b3 - ω * (1 + b3 + (A i j * A j i) * d4)
  let d6 := d4 - ω * (b5 + d4)
  have hSiSj3 : (sorElem A ω i * sorElem A ω j) ^ 3 = lin5 A i j 1 b5 b5 d6 d4 := by
    rw [pow_succ, ← Matrix.mul_assoc, hSiSj2, lin5_mul_sorLeft A hdiag ω i j, lin5_mul_sorRight A hdiag ω i j]
  have hSjSi3 : (sorElem A ω j * sorElem A ω i) ^ 3 = lin5 A i j 1 b5 b5 d4 d6 := by
    rw [pow_succ, ← Matrix.mul_assoc, hSjSi2, lin5_mul_sorRight A hdiag ω i j, lin5_mul_sorLeft A hdiag ω i j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSiSj, hSjSi, lin5_sub]; ext r c
    simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [hSiSjSi, hSjSiSj, lin5_sub]; ext r c
    simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [hSiSj2, hSjSi2, lin5_sub]; ext r c
    simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [hSiSj3, hSjSi3, lin5_sub]; ext r c
    simp only [lin5, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [b3, d4, b5, d6]; ring

/-! ## Section 2 (M2): Cartan-Screened SOR Iwahori–Hecke Representation (Squier 1988 Re-Parametrization) -/

/-- A generalized crystallographic Cartan matrix `C : Fin n → Fin n → ℤ`. -/
structure IsCrystallographicCartan {n : ℕ} (C : Fin n → Fin n → ℤ) : Prop where
  diag : ∀ i, C i i = 2
  symm_zero : ∀ i j, C i j = 0 ↔ C j i = 0
  bond_bound : ∀ i j, i ≠ j →
    C i j * C j i = 0 ∨ C i j * C j i = 1 ∨ C i j * C j i = 2 ∨ C i j * C j i = 3

/-- The Cartan-screened unit-diagonal linear system `A_C(u) := 1 + (u / (1 + u²)) • (C - 2 • 1)`. -/
def cartanScreened {K : Type u} [Field K] {n : ℕ} (C : Fin n → Fin n → ℤ) (u : K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j then 1 else (u / (1 + u ^ 2)) * (C i j : K)

/-- **Main Theorem M2 (`cartan_screened_sor_iwahori_hecke_rep`)**:
Over ANY Mathlib `[Field K]` (`u ≠ 0`, `1 + u² ≠ 0`) and ANY generalized crystallographic Cartan
matrix `C`, setting `ω* := 1 + u²`, `q := u²`, `A := cartanScreened C u`, `S_i := sorElem A ω* i`,
and `T_i := heckeGen A ω* i = -S_i` (numerical-SOR re-parametrization of Squier's 1988 deformed
reflection representation):
1. Both `{S_i}` and `{T_i}` satisfy ALL defining quadratic and Coxeter braid relations
   (`m ∈ {2, 3, 4, 6}`) of the Iwahori–Hecke algebra `H_{u²}(W(C))`;
2. On every `m = 3` edge (`C i j * C j i = 1`), the braid resonance polynomial `c * ω'² - ω' + 1 = 0`
   holds **if and only if** `ω' = 1 + u²` or `ω' = 1 + (u²)⁻¹`. -/
theorem cartan_screened_sor_iwahori_hecke_rep {K : Type u} [Field K] {n : ℕ}
    (C : Fin n → Fin n → ℤ) (hC : IsCrystallographicCartan C)
    (u : K) (hu : u ≠ 0) (hu2 : 1 + u ^ 2 ≠ 0) :
    let A := cartanScreened C u
    let ω := 1 + u ^ 2
    let q := u ^ 2
    let S := sorElem A ω
    let T := heckeGen A ω
    (∀ i, (T i - q • 1) * (T i + 1) = 0) ∧
    (∀ i j, C i j = 0 → S i * S j = S j * S i ∧ T i * T j = T j * T i) ∧
    (∀ i j, i ≠ j → C i j * C j i = 1 →
      S i * S j * S i = S j * S i * S j ∧ T i * T j * T i = T j * T i * T j) ∧
    (∀ i j, i ≠ j → C i j * C j i = 2 →
      (S i * S j) ^ 2 = (S j * S i) ^ 2 ∧ (T i * T j) ^ 2 = (T j * T i) ^ 2) ∧
    (∀ i j, i ≠ j → C i j * C j i = 3 →
      (S i * S j) ^ 3 = (S j * S i) ^ 3 ∧ (T i * T j) ^ 3 = (T j * T i) ^ 3) ∧
    (∀ i j, i ≠ j → C i j * C j i = 1 → ∀ ω' : K,
      (A i j * A j i) * ω' ^ 2 - ω' + 1 = 0 ↔ ω' = 1 + u ^ 2 ∨ ω' = 1 + (u ^ 2)⁻¹) := by
  dsimp only
  let A := cartanScreened C u
  let ω := 1 + u ^ 2
  let q := u ^ 2
  have hdiag : ∀ i : Fin n, A i i = 1 := fun i => by simp [A, cartanScreened]
  have hcw2 : ∀ i j, i ≠ j → A i j * A j i * ω ^ 2 = ((C i j * C j i : ℤ) : K) * q := by
    intro i j hij
    simp only [A, cartanScreened, Matrix.of_apply, hij, hij.symm, ↓reduceIte, ω, q, Int.cast_mul]
    field_simp [hu2]
  have hT_mul : ∀ i j, heckeGen A ω i * heckeGen A ω j = sorElem A ω i * sorElem A ω j := fun i j => by
    simp [heckeGen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hq := (sor_idempotent_and_hecke_quadratic A hdiag ω i i).2.2.2.2.1
    simpa [ω, q] using hq
  · intro i j h0
    have h0' : C j i = 0 := (hC.symm_zero i j).mp h0
    have hcomm_E : rowMat A i * rowMat A j = rowMat A j * rowMat A i := by
      have hij : i ≠ j := fun h => by subst h; have := hC.diag i; omega
      rw [rowMat_mul_rowMat, rowMat_mul_rowMat]
      ext r c
      simp only [Matrix.of_apply, A, cartanScreened, hij, hij.symm, ↓reduceIte, h0, h0',
        Int.cast_zero, mul_zero, zero_mul, ite_self]
    have hS : sorElem A ω i * sorElem A ω j = sorElem A ω j * sorElem A ω i := by
      apply sub_eq_zero.mp
      rw [(sor_braid_defect_identities A hdiag ω i j).1, hcomm_E, sub_self, smul_zero]
    exact ⟨hS, by rw [hT_mul, hT_mul, hS]⟩
  · intro i j hij h1
    have hS : sorElem A ω i * sorElem A ω j * sorElem A ω i =
        sorElem A ω j * sorElem A ω i * sorElem A ω j := by
      apply sub_eq_zero.mp
      rw [(sor_braid_defect_identities A hdiag ω i j).2.1, hcw2 i j hij, h1]
      have hX0 : ((1 : ℤ) : K) * q - ω + 1 = 0 := by dsimp [ω, q]; push_cast; ring
      rw [hX0, mul_zero, neg_zero, zero_smul]
    exact ⟨hS, by simp only [heckeGen, neg_mul, mul_neg, neg_neg]; exact congrArg Neg.neg hS⟩
  · intro i j hij h2
    have hS : (sorElem A ω i * sorElem A ω j) ^ 2 = (sorElem A ω j * sorElem A ω i) ^ 2 := by
      apply sub_eq_zero.mp
      rw [(sor_braid_defect_identities A hdiag ω i j).2.2.1, hcw2 i j hij, h2]
      have hY0 : ((2 : ℤ) : K) * q - 2 * ω + 2 = 0 := by dsimp [ω, q]; push_cast; ring
      rw [hY0, mul_zero, zero_smul]
    exact ⟨hS, by rw [hT_mul, hT_mul, hS]⟩
  · intro i j hij h3
    have hS : (sorElem A ω i * sorElem A ω j) ^ 3 = (sorElem A ω j * sorElem A ω i) ^ 3 := by
      apply sub_eq_zero.mp
      rw [(sor_braid_defect_identities A hdiag ω i j).2.2.2, hcw2 i j hij, h3]
      have hZ0 : ((3 : ℤ) : K) * q - 3 * ω + 3 = 0 := by dsimp [ω, q]; push_cast; ring
      rw [hZ0, mul_zero, zero_smul]
    exact ⟨hS, by rw [hT_mul, hT_mul, hS]⟩
  · intro i j hij h1 ω'
    have hq_nz : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hc_eq : A i j * A j i = u ^ 2 / (1 + u ^ 2) ^ 2 := by
      have h := hcw2 i j hij
      rw [h1, Int.cast_one, one_mul] at h
      have hw2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hu2
      exact (eq_div_iff hw2).mpr h
    rw [hc_eq]
    have hfact : u ^ 2 / (1 + u ^ 2) ^ 2 * ω' ^ 2 - ω' + 1 =
        (u ^ 2 / (1 + u ^ 2) ^ 2) * ((ω' - (1 + u ^ 2)) * (ω' - (1 + (u ^ 2)⁻¹))) := by
      field_simp [hu2, hq_nz]; ring
    rw [hfact, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    have hc_nz : u ^ 2 / (1 + u ^ 2) ^ 2 ≠ 0 := div_ne_zero hq_nz (pow_ne_zero 2 hu2)
    exact ⟨fun h => h.resolve_left hc_nz, fun h => Or.inr h⟩

/-! ## Section 3 (M3): Sweep Triangular Equations & Unit-Lower-Triangular Uniqueness -/

/-- Generic rank-1 elementary step `1 - α • rowMat B i`. -/
def elemStep {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (α : R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  1 - α • rowMat B i

/-- Prefix product of the first `k` elementary steps along permutation `π : Equiv.Perm (Fin n)`. -/
def sweepPrefix {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) (α : R)
    (π : Equiv.Perm (Fin n)) : (k : ℕ) → k ≤ n → Matrix (Fin n) (Fin n) R
  | 0, _ => 1
  | k + 1, hk => elemStep B α (π ⟨k, hk⟩) * sweepPrefix B α π k (Nat.le_of_lt hk)

/-- Full SOR sweep matrix `L_SOR^π(A, ω) = S_{π(n-1)}(ω) ⋯ S_{π(0)}(ω)`. -/
def sorSweep {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  sweepPrefix A ω π n (le_refl n)

/-- Integer Cartan matrix lifted into any `[CommRing R]` via `Int.cast`. -/
def liftCartan {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (C i j : R)

/-- Tits Coxeter element `c_Tits^π(C) = r_{π(n-1)} ⋯ r_{π(0)}` in any `[CommRing R]`. -/
def titsCoxeter {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  sweepPrefix (liftCartan C) 1 π n (le_refl n)

/-- Strict lower-triangular part of `B` relative to `π` (`π⁻¹ j < π⁻¹ i`). -/
def strictLower {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (π.symm j).val < (π.symm i).val then B i j else 0

/-- Strict upper-triangular part of `B` relative to `π` (`π⁻¹ i < π⁻¹ j`). -/
def strictUpper {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (π.symm i).val < (π.symm j).val then B i j else 0

lemma sweepPrefix_invariant {R : Type u} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (d : R) (hdiag : ∀ i : Fin n, B i i = d)
    (α : R) (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ r c : Fin n, k ≤ (π.symm r).val → sweepPrefix B α π k hk r c = (1 : Matrix (Fin n) (Fin n) R) r c) ∧
      (∀ r c : Fin n, (π.symm r).val < k →
        sweepPrefix B α π k hk r c +
          ∑ j : Fin n, (α * strictLower B π r j) * sweepPrefix B α π k hk j c =
        (1 - α * d) * (1 : Matrix (Fin n) (Fin n) R) r c - α * strictUpper B π r c) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨fun _ _ _ => rfl, fun r _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  | succ m ih =>
    intro hmn
    have hmle : m ≤ n := Nat.le_of_lt hmn
    rcases ih hmle with ⟨hhi, hlo⟩
    let p : Fin n := π ⟨m, hmn⟩
    have hpos_p : (π.symm p).val = m := by dsimp [p]; simp
    have hstep_other : ∀ (X : Matrix (Fin n) (Fin n) R) (r c : Fin n), r ≠ p →
        (elemStep B α p * X) r c = X r c := by
      intro X r c hrp
      rw [elemStep, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, rowMat, Matrix.of_apply,
        hrp, ↓reduceIte, zero_mul, Finset.sum_const_zero, smul_zero, sub_zero]
    have hstep_self : ∀ (X : Matrix (Fin n) (Fin n) R) (c : Fin n),
        (elemStep B α p * X) p c = X p c - α * ∑ j : Fin n, B p j * X j c := by
      intro X c
      rw [elemStep, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, rowMat, Matrix.of_apply,
        ↓reduceIte, smul_eq_mul]
    constructor
    · intro r c hrge
      have hrp : r ≠ p := fun h => by subst h; omega
      simp only [sweepPrefix]
      rw [hstep_other _ r c hrp]
      exact hhi r c (by omega)
    · intro r c hrlt
      by_cases hrm : (π.symm r).val < m
      · have hrp : r ≠ p := fun h => by subst h; omega
        simp only [sweepPrefix]
        rw [hstep_other _ r c hrp]
        have hsum_eq : ∑ j : Fin n, (α * strictLower B π r j) * (elemStep B α p * sweepPrefix B α π m hmle) j c =
            ∑ j : Fin n, (α * strictLower B π r j) * sweepPrefix B α π m hmle j c := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hjp : j = p
          · subst hjp; simp only [strictLower, Matrix.of_apply, show ¬ (π.symm p).val < (π.symm r).val by omega,
              ↓reduceIte, mul_zero, zero_mul]
          · rw [hstep_other _ j c hjp]
        rw [hsum_eq]; exact hlo r c hrm
      · have hr_eq : r = p := by
          have hv : π.symm r = ⟨m, hmn⟩ := Fin.ext (by dsimp; omega)
          calc r = π (π.symm r) := (π.apply_symm_apply r).symm
            _ = π ⟨m, hmn⟩ := by rw [hv]
        subst hr_eq
        simp only [sweepPrefix]
        rw [hstep_self]
        have hXp : sweepPrefix B α π m hmle p c = (1 : Matrix (Fin n) (Fin n) R) p c := hhi p c (by omega)
        have hsum_low : ∑ j : Fin n, (α * strictLower B π p j) * (elemStep B α p * sweepPrefix B α π m hmle) j c =
            ∑ j : Fin n, (α * strictLower B π p j) * sweepPrefix B α π m hmle j c := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hjp : j = p
          · subst hjp; simp [strictLower]
          · rw [hstep_other _ j c hjp]
        rw [hsum_low, hXp, Finset.mul_sum, sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin n,
            -(α * (B p j * sweepPrefix B α π m hmle j c)) +
              α * strictLower B π p j * sweepPrefix B α π m hmle j c =
            (if j = p then -(α * d * (1 : Matrix (Fin n) (Fin n) R) p c) else 0) +
            (if j = c then -(α * strictUpper B π p c) else 0) := by
          intro j
          by_cases hjlt : (π.symm j).val < (π.symm p).val
          · have hjp : j ≠ p := fun h => by subst h; omega
            have hnotgt : ¬ (π.symm p).val < (π.symm j).val := by omega
            by_cases hjc : j = c
            · subst hjc; simp only [strictLower, strictUpper, Matrix.of_apply, hjlt, hnotgt, hjp, ↓reduceIte]; ring
            · simp only [strictLower, Matrix.of_apply, hjlt, hjp, hjc, ↓reduceIte]; ring
          · by_cases hjp : j = p
            · subst hjp
              by_cases hpc : p = c
              · subst hpc; simp [strictLower, strictUpper, hdiag p, hXp]
              · simp [strictLower, hdiag p, hXp, hpc]
            · have hjgt : (π.symm p).val < (π.symm j).val := by
                have hne : (π.symm j).val ≠ (π.symm p).val := fun hv => hjp (π.symm.injective (Fin.ext hv))
                omega
              have hnotlt_fin : ¬ π.symm j < π.symm p := hjlt
              have hjgt_fin : π.symm p < π.symm j := hjgt
              have hXj : sweepPrefix B α π m hmle j c = (1 : Matrix (Fin n) (Fin n) R) j c := hhi j c (by omega)
              by_cases hjc : j = c
              · subst hjc; simp [strictLower, strictUpper, hnotlt_fin, hjp, hjgt_fin, hXj]
              · simp [strictLower, hnotlt_fin, hjp, hjc, hXj, Matrix.one_apply_ne hjc]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring

/-- **Main Theorem M3 (`sor_sweep_triangular_equation_and_uniqueness`)**:
Over ANY Mathlib `[CommRing R]` and ANY sweep permutation `π : Equiv.Perm (Fin n)`, without matrix
inversion (connecting to A'Campo 1976 / Howlett 1982 for the triangular Coxeter factorization):
1. `(1 + ω • L_π) * L_SOR^π(A, ω) = (1 - ω) • 1 - ω • U_π` for any unit-diagonal `A`;
2. `(1 + C_L^π) * c_Tits^π(C) = -1 - C_U^π` for any Cartan matrix `C` (`C i i = 2`);
3. Unit-lower-triangular left-cancellation: `(1 + M) * X = (1 + M) * Y → X = Y`. -/
theorem sor_sweep_triangular_equation_and_uniqueness {R : Type u} [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    (∀ (A : Matrix (Fin n) (Fin n) R), (∀ i, A i i = 1) → ∀ ω : R,
      (1 + ω • strictLower A π) * sorSweep A ω π = (1 - ω) • 1 - ω • strictUpper A π) ∧
    (∀ (C : Fin n → Fin n → ℤ), (∀ i, C i i = 2) →
      (1 + strictLower (liftCartan (R := R) C) π) * titsCoxeter C π =
        -1 - strictUpper (liftCartan (R := R) C) π) ∧
    (∀ (M X Y : Matrix (Fin n) (Fin n) R),
      (∀ r j : Fin n, (π.symm r).val ≤ (π.symm j).val → M r j = 0) →
      (1 + M) * X = (1 + M) * Y → X = Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hdiag ω
    have hinv := (sweepPrefix_invariant A 1 hdiag ω π n (le_refl n)).2
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    ext r c
    have hr := hinv r c (π.symm r).isLt
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, sorSweep]
    rw [Finset.mul_sum]
    simpa [mul_assoc] using hr
  · intro C hC
    have hdiag : ∀ i : Fin n, liftCartan (R := R) C i i = 2 := fun i => by
      simp [liftCartan, hC i]
    have hinv := (sweepPrefix_invariant (liftCartan (R := R) C) 2 hdiag 1 π n (le_refl n)).2
    rw [Matrix.add_mul, Matrix.one_mul]
    ext r c
    have hr := hinv r c (π.symm r).isLt
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, titsCoxeter]
    simp only [one_mul] at hr
    have h12 : (1 : R) - 2 = -1 := by ring
    rw [h12, neg_one_mul] at hr
    exact hr
  · intro M X Y hM heq
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, Matrix.one_mul] at heq
    have hrow : ∀ (k : ℕ) (r c : Fin n), (π.symm r).val < k → X r c = Y r c := by
      intro k; induction k with
      | zero => intro r _ hlt; exact False.elim (Nat.not_lt_zero _ hlt)
      | succ m ih =>
        intro r c hlt
        have hrc := congrArg (fun Z : Matrix (Fin n) (Fin n) R => Z r c) heq
        simp only [Matrix.add_apply, Matrix.mul_apply] at hrc
        have hsum_eq : ∑ j : Fin n, M r j * X j c = ∑ j : Fin n, M r j * Y j c := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hjlt : (π.symm j).val < (π.symm r).val
          · rw [ih j c (by omega)]
          · rw [hM r j (by omega), zero_mul, zero_mul]
        rw [hsum_eq] at hrc
        exact add_right_cancel hrc
    ext r c; exact hrow n r c (π.symm r).isLt

/-! ## Section 4 (M4): Zero-Winding Potentials, Tree Universality & Exact Diagonal Intertwining -/

/-- Support graph of a Cartan matrix `C`: distinct vertices with nonzero coupling `C i j ≠ 0`. -/
def cartanEdge {n : ℕ} (C : Fin n → Fin n → ℤ) (i j : Fin n) : Prop :=
  i ≠ j ∧ C i j ≠ 0

/-- Directed `π`-orientation edge increment: `-1` if `π⁻¹ j < π⁻¹ i`, `+1` if `π⁻¹ i < π⁻¹ j`. -/
def edgeDir {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if (π.symm j).val < (π.symm i).val then -1 else 1

lemma edgeDir_skew {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    edgeDir π j i = -edgeDir π i j := by
  dsimp [edgeDir]
  have hne : (π.symm i).val ≠ (π.symm j).val := fun hv => hij (π.symm.injective (Fin.ext hv))
  split_ifs <;> omega

/-- Young consistent-ordering potential `φ : Fin n → ℤ`: `φ i - φ j = edgeDir π i j` on all Cartan edges. -/
def IsOrderPotential {n : ℕ} (C : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) (φ : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, cartanEdge C i j → φ i - φ j = edgeDir π i j

/-- Directed walk in the Cartan support graph `E`. -/
inductive CWalk {n : ℕ} (E : Fin n → Fin n → Prop) : Fin n → Fin n → Type where
  | nil (u : Fin n) : CWalk E u u
  | cons {u v w : Fin n} (h : E u v) (rest : CWalk E v w) : CWalk E u w

def CWalk.append {n : ℕ} {E : Fin n → Fin n → Prop} {u v w : Fin n} :
    CWalk E u v → CWalk E v w → CWalk E u w
  | .nil _, q => q
  | .cons h p, q => .cons h (p.append q)

def CWalk.reverse {n : ℕ} {E : Fin n → Fin n → Prop}
    (hsym : ∀ {a b}, E a b → E b a) {u v : Fin n} : CWalk E u v → CWalk E v u
  | .nil u => .nil u
  | .cons h p => (p.reverse hsym).append (.cons (hsym h) (.nil _))

/-- Net `π`-orientation winding of a walk `u → ⋯ → v`. -/
def walkWinding {n : ℕ} {E : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n)) :
    {u v : Fin n} → CWalk E u v → ℤ
  | _, _, .nil _ => 0
  | _, _, .cons (u := a) (v := b) _ rest => edgeDir π b a + walkWinding π rest

lemma walkWinding_append {n : ℕ} {E : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n))
    {u v w : Fin n} (p : CWalk E u v) (q : CWalk E v w) :
    walkWinding π (p.append q) = walkWinding π p + walkWinding π q := by
  induction p with
  | nil _ => simp [CWalk.append, walkWinding]
  | cons _ _ ih => simp [CWalk.append, walkWinding, ih, add_assoc]

lemma walkWinding_cast {n : ℕ} {E : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n))
    {u u' v : Fin n} (h : u = u') (p : CWalk E u v) :
    walkWinding π (h ▸ p) = walkWinding π p := by
  subst h; rfl

lemma walkWinding_reverse {n : ℕ} {E : Fin n → Fin n → Prop}
    (hsym : ∀ {a b}, E a b → E b a) (hne : ∀ {a b}, E a b → a ≠ b) (π : Equiv.Perm (Fin n))
    {u v : Fin n} (p : CWalk E u v) :
    walkWinding π (p.reverse hsym) = -walkWinding π p := by
  induction p with
  | nil _ => rfl
  | @cons a b _ h rest ih =>
    simp only [CWalk.reverse, walkWinding_append, walkWinding, ih, add_zero]
    rw [edgeDir_skew π (hne h)]; omega

/-- Zero-winding (Young consistent-ordering) condition: every closed walk in `cartanEdge C` has winding `0`. -/
def IsZeroWinding {n : ℕ} (C : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (u : Fin n) (c : CWalk (cartanEdge C) u u), walkWinding π c = 0

/-- Rooted forest / tree structure on a Cartan support graph: every edge connects a child to its
unique parent of strictly smaller depth. -/
def IsForestCartan {n : ℕ} (C : Fin n → Fin n → ℤ) : Prop :=
  ∃ (parent : Fin n → Fin n) (depth : Fin n → ℕ),
    ∀ i j : Fin n, cartanEdge C i j →
      (i = parent j ∧ depth i < depth j) ∨ (j = parent i ∧ depth j < depth i)

/-- Every rooted forest / tree Cartan graph admits an explicit consistent-ordering potential `φ`
for EVERY sweep permutation `π : Equiv.Perm (Fin n)`. -/
lemma forest_has_orderPotential {n : ℕ} (C : Fin n → Fin n → ℤ) (hF : IsForestCartan C)
    (π : Equiv.Perm (Fin n)) : ∃ φ : Fin n → ℤ, IsOrderPotential C π φ := by
  rcases hF with ⟨parent, depth, htree⟩
  -- Construct `φ` recursively by depth using strong recursion on `depth i`.
  have hex : ∀ d : ℕ, ∃ φ : Fin n → ℤ,
      ∀ i j : Fin n, depth i ≤ d → depth j ≤ d → cartanEdge C i j → φ i - φ j = edgeDir π i j := by
    intro d; induction d with
    | zero =>
      refine ⟨fun _ => 0, fun i j hi hj hij => ?_⟩
      rcases htree i j hij with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    | succ m ih =>
      rcases ih with ⟨φ, hφ⟩
      let φ' : Fin n → ℤ := fun i =>
        if depth i = m + 1 then φ (parent i) + edgeDir π i (parent i) else φ i
      refine ⟨φ', fun i j hi hj hij => ?_⟩
      rcases htree i j hij with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
      · have hpi : depth (parent j) ≤ m := by omega
        by_cases hj' : depth j = m + 1
        · have hne : depth (parent j) ≠ m + 1 := by omega
          simp only [φ', hj', hne, ↓reduceIte]
          rw [edgeDir_skew π hij.1]; omega
        · have hjle : depth j ≤ m := by omega
          have hne1 : depth (parent j) ≠ m + 1 := by omega
          simp only [φ', hj', hne1, ↓reduceIte]
          exact hφ (parent j) j hpi hjle hij
      · have hpj : depth (parent i) ≤ m := by omega
        by_cases hi' : depth i = m + 1
        · have hne : depth (parent i) ≠ m + 1 := by omega
          simp only [φ', hi', hne, ↓reduceIte]; omega
        · have hile : depth i ≤ m := by omega
          have hne2 : depth (parent i) ≠ m + 1 := by omega
          simp only [φ', hi', hne2, ↓reduceIte]
          exact hφ i (parent i) hile hpj hij
  let D := (Finset.univ : Finset (Fin n)).sup depth
  rcases hex D with ⟨φ, hφ⟩
  exact ⟨φ, fun i j hij => hφ i j (Finset.le_sup (f := depth) (Finset.mem_univ i))
    (Finset.le_sup (f := depth) (Finset.mem_univ j)) hij⟩

noncomputable def minSat (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let r := minSat P m
    if r < m then r else if (Classical.propDecidable (P m)).decide then m else m + 1

lemma minSat_spec (P : ℕ → Prop) (k : ℕ) :
    (minSat P k < k → P (minSat P k)) ∧ ∀ j < k, P j → minSat P k ≤ j := by
  induction k with
  | zero => exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    simp only [minSat]
    by_cases hlt : minSat P m < m
    · simp only [hlt, ↓reduceIte]
      refine ⟨fun _ => ih.1 hlt, fun j hjm hpj => ?_⟩
      by_cases hj : j < m; exact ih.2 j hj hpj; omega
    · simp only [hlt, ↓reduceIte]
      by_cases hpm : P m
      · have hd : (Classical.propDecidable (P m)).decide = true := decide_eq_true (inst := Classical.propDecidable _) hpm
        simp only [hd, ↓reduceIte]
        refine ⟨fun _ => hpm, fun j hjm hpj => ?_⟩
        by_cases hj : j < m; have := ih.2 j hj hpj; omega; omega
      · have hd : (Classical.propDecidable (P m)).decide = false := @decide_eq_false _ (Classical.propDecidable _) hpm
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => False.elim (Nat.lt_irrefl _ h), fun j hjm hpj => ?_⟩
        by_cases hj : j < m
        · have := ih.2 j hj hpj; omega
        · have hjeq : j = m := by omega
          subst hjeq; exact False.elim (hpm hpj)

noncomputable def compRoot {n : ℕ} (E : Fin n → Fin n → Prop) (i : Fin n) : Fin n :=
  let P : ℕ → Prop := fun k => ∃ hk : k < n, Nonempty (CWalk E ⟨k, hk⟩ i)
  ⟨minSat P n, Nat.lt_of_le_of_lt ((minSat_spec P n).2 i.val i.isLt ⟨i.isLt, ⟨CWalk.nil i⟩⟩) i.isLt⟩

lemma compRoot_walk {n : ℕ} (E : Fin n → Fin n → Prop) (i : Fin n) :
    Nonempty (CWalk E (compRoot E i) i) := by
  let P : ℕ → Prop := fun k => ∃ hk : k < n, Nonempty (CWalk E ⟨k, hk⟩ i)
  have hr : minSat P n < n := Nat.lt_of_le_of_lt ((minSat_spec P n).2 i.val i.isLt ⟨i.isLt, ⟨CWalk.nil i⟩⟩) i.isLt
  rcases (minSat_spec P n).1 hr with ⟨_, hw⟩; exact hw

lemma compRoot_eq_of_walk {n : ℕ} {E : Fin n → Fin n → Prop}
    (hsym : ∀ {a b}, E a b → E b a) {i j : Fin n} (p : CWalk E i j) :
    compRoot E i = compRoot E j := by
  apply Fin.ext
  have hle : ∀ {a b : Fin n}, CWalk E a b → (compRoot E a).val ≤ (compRoot E b).val := by
    intro a b q
    let Pa : ℕ → Prop := fun k => ∃ hk : k < n, Nonempty (CWalk E ⟨k, hk⟩ a)
    rcases compRoot_walk E b with ⟨rb⟩
    exact (minSat_spec Pa n).2 (compRoot E b).val (compRoot E b).isLt
      ⟨(compRoot E b).isLt, ⟨rb.append (q.reverse hsym)⟩⟩
  exact Nat.le_antisymm (hle p) (hle (p.reverse hsym))

/-- Diagonal intertwining matrix `D_φ(u) := Matrix.diagonal (fun i => u ^ φ i)` over any `[Field K]`. -/
def diagPot {K : Type u} [Field K] {n : ℕ} (u : K) (φ : Fin n → ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => u ^ φ i

/-- Inverse diagonal intertwining matrix `D_φ(u)⁻¹ := Matrix.diagonal (fun i => u ^ (-φ i))`. -/
def diagPotInv {K : Type u} [Field K] {n : ℕ} (u : K) (φ : Fin n → ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => u ^ (-φ i)

/-- **Main Theorem M4 (`zero_winding_diagonal_intertwining_and_tree_universality`)**:
Over ANY Mathlib `[Field K]`, ANY Cartan matrix `C`, ANY permutation `π : Equiv.Perm (Fin n)`,
and ANY `u ≠ 0` with `1 + u² ≠ 0`:
1. **Zero-Winding Potential Equivalence**: `(∃ φ, IsOrderPotential C π φ) ↔ IsZeroWinding C π`;
2. **Tree Universality**: If `IsForestCartan C`, then `IsZeroWinding C π` holds for EVERY `π`;
3. **Exact Diagonal Intertwining**: For any `φ` with `IsOrderPotential C π φ`,
   `D_φ(u) * D_φ(u)⁻¹ = 1`, `D_φ(u)⁻¹ * D_φ(u) = 1`, and
   `D_φ(u) * L_SOR^π(A_C(u), 1 + u²) * D_φ(u)⁻¹ = u² • c_Tits^π(C)`. -/
theorem zero_winding_diagonal_intertwining_and_tree_universality {K : Type u} [Field K] {n : ℕ}
    (C : Fin n → Fin n → ℤ) (hC : IsCrystallographicCartan C) (π : Equiv.Perm (Fin n))
    (u : K) (hu : u ≠ 0) (hu2 : 1 + u ^ 2 ≠ 0) :
    ((∃ φ : Fin n → ℤ, IsOrderPotential C π φ) ↔ IsZeroWinding C π) ∧
    (IsForestCartan C → IsZeroWinding C π) ∧
    (∀ φ : Fin n → ℤ, IsOrderPotential C π φ →
      let D := diagPot u φ
      let Dinv := diagPotInv u φ
      let ω := 1 + u ^ 2
      D * Dinv = 1 ∧ Dinv * D = 1 ∧
      D * sorSweep (cartanScreened C u) ω π * Dinv = (u ^ 2) • titsCoxeter C π) := by
  have hsym : ∀ {a b : Fin n}, cartanEdge C a b → cartanEdge C b a := fun {a b} ⟨hne, hnz⟩ =>
    ⟨hne.symm, fun h0 => hnz ((hC.symm_zero a b).mpr h0)⟩
  have hne : ∀ {a b : Fin n}, cartanEdge C a b → a ≠ b := fun h => h.1
  have hiff : (∃ φ : Fin n → ℤ, IsOrderPotential C π φ) ↔ IsZeroWinding C π := by
    constructor
    · rintro ⟨φ, hφ⟩ v c
      have hwalk : ∀ {a b : Fin n} (q : CWalk (cartanEdge C) a b), walkWinding π q = φ b - φ a := by
        intro a b q; induction q with
        | nil x => simp [walkWinding]
        | @cons x y z hxy rest ih =>
          simp only [walkWinding, ih]
          have he := hφ y x (hsym hxy); omega
      rw [hwalk c]; omega
    · intro hzw
      let p : ∀ i : Fin n, CWalk (cartanEdge C) (compRoot (cartanEdge C) i) i :=
        fun i => Classical.choice (compRoot_walk (cartanEdge C) i)
      let φ : Fin n → ℤ := fun i => walkWinding π (p i)
      refine ⟨φ, fun i j hij => ?_⟩
      have hroot : compRoot (cartanEdge C) j = compRoot (cartanEdge C) i :=
        compRoot_eq_of_walk hsym (CWalk.cons (hsym hij) (CWalk.nil i))
      let pi' : CWalk (cartanEdge C) (compRoot (cartanEdge C) j) i := hroot.symm ▸ p i
      have hpi' : walkWinding π pi' = φ i := walkWinding_cast π hroot.symm (p i)
      have hcyc := hzw _ ((p j).append ((CWalk.cons (hsym hij) (CWalk.nil i)).append (pi'.reverse hsym)))
      rw [walkWinding_append, walkWinding_append, walkWinding, walkWinding,
          walkWinding_reverse hsym hne π pi', hpi'] at hcyc
      dsimp [φ] at hcyc ⊢; omega
  refine ⟨hiff, fun hF => hiff.mp (forest_has_orderPotential C hF π), ?_⟩
  intro φ hφ
  let D := diagPot u φ
  let Dinv := diagPotInv u φ
  let ω := 1 + u ^ 2
  let A := cartanScreened C u
  have hDD : D * Dinv = 1 := by
    ext r c; simp only [D, Dinv, diagPot, diagPotInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, zpow_neg]; exact mul_inv_cancel₀ (zpow_ne_zero _ hu)
    · simp [hrc]
  have hDinvD : Dinv * D = 1 := by
    ext r c; simp only [D, Dinv, diagPot, diagPotInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, zpow_neg]; exact inv_mul_cancel₀ (zpow_ne_zero _ hu)
    · simp [hrc]
  refine ⟨hDD, hDinvD, ?_⟩
  apply (sor_sweep_triangular_equation_and_uniqueness (R := K) π).2.2
    (strictLower (liftCartan (R := K) C) π)
    (D * sorSweep A ω π * Dinv)
    ((u ^ 2) • titsCoxeter C π)
  · intro r j hle
    have hnotlt : ¬ π.symm j < π.symm r := by rw [Fin.lt_def]; omega
    simp [strictLower, hnotlt]
  have hRHS : (1 + strictLower (liftCartan (R := K) C) π) * ((u ^ 2) • titsCoxeter C π) =
      (u ^ 2) • (-1 - strictUpper (liftCartan (R := K) C) π) := by
    rw [mul_smul_comm, (sor_sweep_triangular_equation_and_uniqueness (R := K) π).2.1 C hC.diag]
  rw [hRHS]
  have hA_diag : ∀ i, A i i = 1 := fun i => by simp [A, cartanScreened]
  have hωr : ω * (u / (1 + u ^ 2)) = u := by dsimp [ω]; field_simp [hu2]
  have hDL : D * (1 + ω • strictLower A π) * Dinv = 1 + strictLower (liftCartan (R := K) C) π := by
    ext r c
    simp only [D, Dinv, diagPot, diagPotInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, strictLower, Matrix.of_apply,
      Matrix.one_apply, A, cartanScreened, liftCartan]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, Nat.lt_irrefl, mul_zero, add_zero, mul_one, zpow_neg]
      exact mul_inv_cancel₀ (zpow_ne_zero _ hu)
    · by_cases hlt : (π.symm c).val < (π.symm r).val
      · simp only [hrc, hlt, ↓reduceIte, zero_add]
        rw [← mul_assoc ω, hωr]
        by_cases hc0 : C r c = 0
        · simp [hc0]
        · have hpot : φ r - φ c = -1 := by
            have := hφ r c ⟨hrc, hc0⟩; simpa [edgeDir, hlt] using this
          have hpow : u ^ φ r * u * u ^ (-φ c) = 1 := by
            rw [mul_right_comm, ← zpow_add₀ hu, ← zpow_add_one₀ hu, show φ r + -φ c + 1 = 0 by omega, zpow_zero]
          calc u ^ φ r * (u * (C r c : K)) * u ^ (-φ c)
              = (u ^ φ r * u * u ^ (-φ c)) * (C r c : K) := by ring
            _ = (C r c : K) := by rw [hpow, one_mul]
      · simp [hrc, hlt]
  have hDU : D * ((1 - ω) • 1 - ω • strictUpper A π) * Dinv =
      (u ^ 2) • (-1 - strictUpper (liftCartan (R := K) C) π) := by
    have h1w : (1 : K) - ω = -(u ^ 2) := by dsimp [ω]; ring
    ext r c
    simp only [h1w, D, Dinv, diagPot, diagPotInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, strictUpper, Matrix.of_apply,
      Matrix.one_apply, A, cartanScreened, liftCartan]
    by_cases hrc : r = c
    · subst hrc
      have h0 : u ^ φ r * u ^ (-φ r) = 1 := by rw [← zpow_add₀ hu, add_neg_cancel, zpow_zero]
      simp only [↓reduceIte, Nat.lt_irrefl, mul_zero, sub_zero, mul_one]
      calc u ^ φ r * -(u ^ 2) * u ^ (-φ r) = -(u ^ 2) * (u ^ φ r * u ^ (-φ r)) := by ring
        _ = u ^ 2 * -1 := by rw [h0]; ring
    · by_cases hlt : (π.symm r).val < (π.symm c).val
      · simp only [hrc, hlt, ↓reduceIte, mul_zero, zero_sub]
        rw [← mul_assoc ω, hωr]
        by_cases hc0 : C r c = 0
        · simp [hc0]
        · have hpot : φ r - φ c = 1 := by
            have hnot : ¬ (π.symm c).val < (π.symm r).val := by omega
            have := hφ r c ⟨hrc, hc0⟩; simpa [edgeDir, hnot] using this
          have hpow : u ^ φ r * u * u ^ (-φ c) = u ^ 2 := by
            rw [mul_right_comm, ← zpow_add₀ hu, ← zpow_add_one₀ hu, show φ r + -φ c + 1 = 2 by omega, zpow_two, sq]
          calc u ^ φ r * -(u * (C r c : K)) * u ^ (-φ c)
              = -(u ^ φ r * u * u ^ (-φ c)) * (C r c : K) := by ring
            _ = u ^ 2 * (-0 - (C r c : K)) := by rw [hpow]; ring
      · simp [hrc, hlt]
  calc (1 + strictLower (liftCartan (R := K) C) π) * (D * sorSweep A ω π * Dinv)
      = (D * (1 + ω • strictLower A π) * Dinv) * (D * sorSweep A ω π * Dinv) := by rw [hDL]
    _ = D * ((1 + ω • strictLower A π) * sorSweep A ω π) * Dinv := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Dinv D, hDinvD, Matrix.one_mul]
    _ = D * ((1 - ω) • 1 - ω • strictUpper A π) * Dinv := by
          rw [(sor_sweep_triangular_equation_and_uniqueness (R := K) π).1 A hA_diag ω]
    _ = (u ^ 2) • (-1 - strictUpper (liftCartan (R := K) C) π) := hDU

/-! ## Section 5 (M5): Coxeter-SOR Homothety & Exact Finite-Sweep Direct Solver -/

/-- Single coordinate affine SOR update `x_i ← x_i + ω * (b_i - (A *ᵥ x)_i)`. -/
def sorVecStep {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (i : Fin n) (b x : Fin n → R) : Fin n → R :=
  fun r => if r = i then x i + ω * (b i - (A *ᵥ x) i) else x r

/-- Prefix affine SOR sweep over the first `k` coordinates of `π`. -/
def sorVecPrefix {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (π : Equiv.Perm (Fin n)) (b : Fin n → R) : (k : ℕ) → k ≤ n → (Fin n → R) → (Fin n → R)
  | 0, _, x => x
  | k + 1, hk, x => sorVecStep A ω (π ⟨k, hk⟩) b (sorVecPrefix A ω π b k (Nat.le_of_lt hk) x)

/-- One full affine SOR sweep along `π`. -/
def sorVecSweep {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (π : Equiv.Perm (Fin n)) (b x : Fin n → R) : Fin n → R :=
  sorVecPrefix A ω π b n (le_refl n) x

/-- `m` successive affine SOR sweeps starting from `x0`. -/
def sorVecIter {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (π : Equiv.Perm (Fin n)) (b x0 : Fin n → R) : ℕ → Fin n → R
  | 0 => x0
  | m + 1 => sorVecSweep A ω π b (sorVecIter A ω π b x0 m)

/-- Exact Richardson extrapolation `x_ext := (1 - lam)⁻¹ • (xm - lam • x0)`. -/
def richardsonExtrap {K : Type u} [Field K] {n : ℕ} (lam : K) (x0 xm : Fin n → K) : Fin n → K :=
  (1 - lam)⁻¹ • (xm - lam • x0)

lemma matPow_conj {R : Type u} [CommRing R] {n : ℕ} (P Q A B : Matrix (Fin n) (Fin n) R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hsim : P * A * Q = B) :
    ∀ m : ℕ, P * A ^ m * Q = B ^ m := by
  intro m; induction m with
  | zero => simp [hPQ]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc P * (A ^ k * A) * Q = (P * A ^ k * 1) * (A * Q) := by simp [Matrix.mul_assoc]
      _ = (P * A ^ k * (Q * P)) * (A * Q) := by rw [hQP]
      _ = (P * A ^ k * Q) * (P * A * Q) := by simp [Matrix.mul_assoc]
      _ = (P * A ^ k * Q) * B := by rw [hsim]

lemma sorVecStep_err {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (i : Fin n) (b xstar x : Fin n → R) (hsol : A *ᵥ xstar = b) :
    sorVecStep A ω i b x - xstar = elemStep A ω i *ᵥ (x - xstar) := by
  ext r
  simp only [Pi.sub_apply, sorVecStep, elemStep, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    have hrow : (rowMat A r *ᵥ (x - xstar)) r = (A *ᵥ x) r - b r := by
      rw [← hsol, Matrix.mulVec_sub]
      simp [Matrix.mulVec, dotProduct, rowMat]
    simp only [↓reduceIte, hrow]; ring
  · have hrow : (rowMat A i *ᵥ (x - xstar)) r = 0 := by
      simp [Matrix.mulVec, dotProduct, rowMat, hri]
    simp only [hri, ↓reduceIte, hrow, mul_zero, sub_zero]

lemma sorVecPrefix_err {R : Type u} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (ω : R)
    (π : Equiv.Perm (Fin n)) (b xstar x : Fin n → R) (hsol : A *ᵥ xstar = b) :
    ∀ (k : ℕ) (hk : k ≤ n),
      sorVecPrefix A ω π b k hk x - xstar = sweepPrefix A ω π k hk *ᵥ (x - xstar) := by
  intro k; induction k with
  | zero => intro _; simp [sorVecPrefix, sweepPrefix]
  | succ m ih =>
    intro hmn
    simp only [sorVecPrefix, sweepPrefix]
    rw [sorVecStep_err A ω _ b xstar _ hsol, ih (Nat.le_of_lt hmn), Matrix.mulVec_mulVec]

/-- **Main Theorem M5 (`coxeter_sor_homothety_and_exact_direct_solver`)**:
Over ANY Mathlib `[Field K]`, ANY Cartan matrix `C`, ANY permutation `π`, and ANY `u ≠ 0`
with `1 + u² ≠ 0` admitting an orientation potential `φ` (`IsOrderPotential C π φ`):
1. `c^h = 1 → L^h = (u²) ^ h • 1`;
2. `c^m = -1 → L^m = -((u²) ^ m) • 1`;
3. Exact affine error contraction: `sorVecIter A ω π b x0 m - x* = L ^ m *ᵥ (x0 - x*)`;
4. Exact zero-residual Richardson direct solver from ANY initial guess `x0`: whenever
   `L ^ m = lam • 1` and `1 - lam ≠ 0`, `richardsonExtrap lam x0 x_m = x*` and `A *ᵥ x_ext = b`. -/
theorem coxeter_sor_homothety_and_exact_direct_solver {K : Type u} [Field K] {n : ℕ}
    (C : Fin n → Fin n → ℤ) (hC : IsCrystallographicCartan C) (π : Equiv.Perm (Fin n))
    (u : K) (hu : u ≠ 0) (hu2 : 1 + u ^ 2 ≠ 0) (φ : Fin n → ℤ) (hφ : IsOrderPotential C π φ) :
    let A := cartanScreened C u
    let ω := 1 + u ^ 2
    let q := u ^ 2
    let L := sorSweep A ω π
    let c := titsCoxeter (R := K) C π
    (∀ h : ℕ, c ^ h = 1 → L ^ h = (q ^ h) • 1) ∧
    (∀ m : ℕ, c ^ m = -1 → L ^ m = -(q ^ m) • 1) ∧
    (∀ (b xstar x0 : Fin n → K) (m : ℕ), A *ᵥ xstar = b →
      sorVecIter A ω π b x0 m - xstar = (L ^ m) *ᵥ (x0 - xstar)) ∧
    (∀ (b xstar x0 : Fin n → K) (m : ℕ) (lam : K),
      A *ᵥ xstar = b → L ^ m = lam • 1 → 1 - lam ≠ 0 →
      richardsonExtrap lam x0 (sorVecIter A ω π b x0 m) = xstar ∧
      A *ᵥ richardsonExtrap lam x0 (sorVecIter A ω π b x0 m) = b) := by
  dsimp only
  let A := cartanScreened C u
  let ω := 1 + u ^ 2
  let q := u ^ 2
  let L := sorSweep A ω π
  let c := titsCoxeter (R := K) C π
  have hZ := (zero_winding_diagonal_intertwining_and_tree_universality C hC π u hu hu2).2.2 φ hφ
  have hDD : diagPot u φ * diagPotInv u φ = 1 := hZ.1
  have hDinvD : diagPotInv u φ * diagPot u φ = 1 := hZ.2.1
  have hInter : diagPot u φ * L * diagPotInv u φ = q • c := hZ.2.2
  have hL_pow : ∀ m : ℕ, L ^ m = diagPotInv u φ * ((q ^ m) • (c ^ m)) * diagPot u φ := by
    intro m
    have hconj := matPow_conj (diagPot u φ) (diagPotInv u φ) L (q • c) hDD hDinvD hInter m
    rw [smul_pow] at hconj
    calc L ^ m = 1 * L ^ m * 1 := by simp
      _ = (diagPotInv u φ * diagPot u φ) * L ^ m * (diagPotInv u φ * diagPot u φ) := by rw [hDinvD]
      _ = diagPotInv u φ * (diagPot u φ * L ^ m * diagPotInv u φ) * diagPot u φ := by simp [Matrix.mul_assoc]
      _ = diagPotInv u φ * ((q ^ m) • (c ^ m)) * diagPot u φ := by rw [hconj]
  have herr : ∀ (b xstar x0 : Fin n → K) (m : ℕ), A *ᵥ xstar = b →
      sorVecIter A ω π b x0 m - xstar = (L ^ m) *ᵥ (x0 - xstar) := by
    intro b xstar x0 m hsol
    induction m with
    | zero => simp [sorVecIter]
    | succ k ih =>
      simp only [sorVecIter, sorVecSweep]
      rw [sorVecPrefix_err A ω π b xstar _ hsol n (le_refl n), ih, Matrix.mulVec_mulVec]
      change (L * L ^ k) *ᵥ (x0 - xstar) = (L ^ (k + 1)) *ᵥ (x0 - xstar)
      rw [pow_succ']
  refine ⟨?_, ?_, herr, ?_⟩
  · intro h hc
    rw [hL_pow h, hc, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hDinvD]
  · intro m hc
    rw [hL_pow m, hc, smul_neg, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hDinvD, neg_smul]
  · intro b xstar x0 m lam hsol hLm hne
    have he := herr b xstar x0 m hsol
    rw [hLm, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    have hrec : richardsonExtrap lam x0 (sorVecIter A ω π b x0 m) = xstar := by
      ext i
      have hi := congrFun he i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
      simp only [richardsonExtrap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hxm : sorVecIter A ω π b x0 m i = xstar i + lam * (x0 i - xstar i) := by
        calc sorVecIter A ω π b x0 m i = (sorVecIter A ω π b x0 m i - xstar i) + xstar i := by ring
          _ = lam * (x0 i - xstar i) + xstar i := by rw [hi]
          _ = xstar i + lam * (x0 i - xstar i) := by ring
      rw [hxm]
      field_simp [hne]; ring
    exact ⟨hrec, by rw [hrec, hsol]⟩

/-! ## Section 6 (M6): Finite Weyl Witnesses (A₃, B₃, D₄, F₄, G₂) & Exact ℚ Direct Solvers -/

/-- Entrywise integer-to-ring lifting `M ↦ M.map Int.cast` on `Matrix (Fin n) (Fin n) ℤ`. -/
def ofIntMat {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) R :=
  M.map Int.cast

lemma ofIntMat_one {R : Type u} [CommRing R] {n : ℕ} :
    ofIntMat (R := R) (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [ofIntMat, Matrix.one_apply, h]

lemma ofIntMat_neg {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ofIntMat (R := R) (-M) = -ofIntMat (R := R) M := by
  ext i j; simp [ofIntMat]

lemma ofIntMat_sub {R : Type u} [CommRing R] {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    ofIntMat (R := R) (M - N) = ofIntMat (R := R) M - ofIntMat (R := R) N := by
  ext i j; simp [ofIntMat]

lemma ofIntMat_mul {R : Type u} [CommRing R] {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    ofIntMat (R := R) (M * N) = ofIntMat (R := R) M * ofIntMat (R := R) N := by
  ext i j; simp [ofIntMat, Matrix.mul_apply]

lemma ofIntMat_pow {R : Type u} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∀ k : ℕ, ofIntMat (R := R) (M ^ k) = (ofIntMat (R := R) M) ^ k
  | 0 => by simp [ofIntMat_one]
  | k + 1 => by rw [pow_succ, pow_succ, ofIntMat_mul, ofIntMat_pow M k]

lemma ofIntMat_sweepPrefix {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ofIntMat (R := R) (sweepPrefix (liftCartan (R := ℤ) C) 1 π k hk) =
        sweepPrefix (liftCartan (R := R) C) 1 π k hk
  | 0, _ => by simp [sweepPrefix, ofIntMat_one]
  | k + 1, hk => by
    simp only [sweepPrefix, ofIntMat_mul, ofIntMat_sweepPrefix C π k (Nat.le_of_lt hk)]
    congr 1
    ext r c
    by_cases h1 : r = c <;> by_cases h2 : r = π ⟨k, hk⟩ <;>
      simp [ofIntMat, elemStep, rowMat, liftCartan, Matrix.one_apply, h1, h2]

lemma ofIntMat_titsCoxeter {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) :
    ofIntMat (R := R) (titsCoxeter (R := ℤ) C π) = titsCoxeter (R := R) C π :=
  ofIntMat_sweepPrefix C π n (le_refl n)

lemma lift_titsCoxeter_pow_one {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (h : titsCoxeter (R := ℤ) C π ^ k = 1) :
    titsCoxeter (R := R) C π ^ k = 1 := by
  rw [← ofIntMat_titsCoxeter, ← ofIntMat_pow, h, ofIntMat_one]

lemma lift_titsCoxeter_pow_neg_one {R : Type u} [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℤ)
    (π : Equiv.Perm (Fin n)) (k : ℕ) (h : titsCoxeter (R := ℤ) C π ^ k = -1) :
    titsCoxeter (R := R) C π ^ k = -1 := by
  rw [← ofIntMat_titsCoxeter, ← ofIntMat_pow, h, ofIntMat_neg, ofIntMat_one]

/-- Type `A_3` Cartan matrix (`0 — 1 — 2`). -/
def cartanA3 : Fin 3 → Fin 3 → ℤ :=
  fun i j => if i = j then 2
    else if (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) then -1 else 0

/-- Type `B_3` Cartan matrix (`0 — 1 ⇒ 2`, `C 1 2 = -2`, `C 2 1 = -1`). -/
def cartanB3 : Fin 3 → Fin 3 → ℤ :=
  fun i j => if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
    else if i = 1 ∧ j = 2 then -2
    else if i = 2 ∧ j = 1 then -1
    else 0

/-- Type `D_4` Cartan matrix (star centered at hub `1` connected to `0, 2, 3`). -/
def cartanD4 : Fin 4 → Fin 4 → ℤ :=
  fun i j => if i = j then 2
    else if (i = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ i ≠ 1) then -1 else 0

/-- Type `F_4` Cartan matrix (`0 — 1 ⇒ 2 — 3`, `C 1 2 = -2`, `C 2 1 = -1`). -/
def cartanF4 : Fin 4 → Fin 4 → ℤ :=
  fun i j => if i = j then 2
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
    else if i = 1 ∧ j = 2 then -2
    else if i = 2 ∧ j = 1 then -1
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -1
    else 0

/-- Type `G_2` Cartan matrix (`0 ⇛ 1`, `C 0 1 = -1`, `C 1 0 = -3`). -/
def cartanG2 : Fin 2 → Fin 2 → ℤ :=
  fun i j => if i = j then 2
    else if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 0 then -3
    else 0

lemma isCartan_A3 : IsCrystallographicCartan cartanA3 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanA3]⟩

lemma isCartan_B3 : IsCrystallographicCartan cartanB3 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanB3]⟩

lemma isCartan_D4 : IsCrystallographicCartan cartanD4 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanD4]⟩

lemma isCartan_F4 : IsCrystallographicCartan cartanF4 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanF4]⟩

lemma isCartan_G2 : IsCrystallographicCartan cartanG2 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanG2]⟩

lemma pot_A3 : IsOrderPotential cartanA3 (Equiv.refl (Fin 3)) (fun i => -(i.val : ℤ)) := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanA3, edgeDir]

lemma pot_B3 : IsOrderPotential cartanB3 (Equiv.refl (Fin 3)) (fun i => -(i.val : ℤ)) := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanB3, edgeDir]

lemma pot_D4 : IsOrderPotential cartanD4 (Equiv.refl (Fin 4)) ![0, -1, -2, -2] := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanD4, edgeDir]

lemma pot_F4 : IsOrderPotential cartanF4 (Equiv.refl (Fin 4)) (fun i => -(i.val : ℤ)) := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanF4, edgeDir]

lemma pot_G2 : IsOrderPotential cartanG2 (Equiv.refl (Fin 2)) (fun i => -(i.val : ℤ)) := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanG2, edgeDir]

lemma coxeter_A3_int : titsCoxeter (R := ℤ) cartanA3 (Equiv.refl (Fin 3)) ^ 4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma coxeter_B3_int : titsCoxeter (R := ℤ) cartanB3 (Equiv.refl (Fin 3)) ^ 3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma coxeter_D4_int : titsCoxeter (R := ℤ) cartanD4 (Equiv.refl (Fin 4)) ^ 3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma coxeter_F4_int : titsCoxeter (R := ℤ) cartanF4 (Equiv.refl (Fin 4)) ^ 6 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma coxeter_G2_int : titsCoxeter (R := ℤ) cartanG2 (Equiv.refl (Fin 2)) ^ 3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma finite_weyl_universal {K : Type u} [Field K] (u : K) (hu : u ≠ 0) (hu2 : 1 + u ^ 2 ≠ 0) :
    let ω := 1 + u ^ 2
    let q := u ^ 2
    let TA := heckeGen (cartanScreened cartanA3 u) ω
    let TB := heckeGen (cartanScreened cartanB3 u) ω
    let TF := heckeGen (cartanScreened cartanF4 u) ω
    let TG := heckeGen (cartanScreened cartanG2 u) ω
    (TA 0 * TA 1 * TA 2 * TA 0 * TA 1 * TA 0 = TA 2 * TA 1 * TA 0 * TA 2 * TA 1 * TA 2) ∧
    (sorSweep (cartanScreened cartanA3 u) ω (Equiv.refl (Fin 3)) ^ 4 = (q ^ 4) • 1) ∧
    ((TB 1 * TB 2) ^ 2 = (TB 2 * TB 1) ^ 2) ∧
    (sorSweep (cartanScreened cartanB3 u) ω (Equiv.refl (Fin 3)) ^ 3 = -(q ^ 3) • 1) ∧
    (sorSweep (cartanScreened cartanD4 u) ω (Equiv.refl (Fin 4)) ^ 3 = -(q ^ 3) • 1) ∧
    ((TF 1 * TF 2) ^ 2 = (TF 2 * TF 1) ^ 2) ∧
    (sorSweep (cartanScreened cartanF4 u) ω (Equiv.refl (Fin 4)) ^ 6 = -(q ^ 6) • 1) ∧
    ((TG 0 * TG 1) ^ 3 = (TG 1 * TG 0) ^ 3) ∧
    (sorSweep (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) ^ 3 = -(q ^ 3) • 1) := by
  dsimp only
  have hA_rep := cartan_screened_sor_iwahori_hecke_rep cartanA3 isCartan_A3 u hu hu2
  have hB_rep := cartan_screened_sor_iwahori_hecke_rep cartanB3 isCartan_B3 u hu hu2
  have hF_rep := cartan_screened_sor_iwahori_hecke_rep cartanF4 isCartan_F4 u hu hu2
  have hG_rep := cartan_screened_sor_iwahori_hecke_rep cartanG2 isCartan_G2 u hu hu2
  have hA02 : heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2 =
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0 :=
    (hA_rep.2.1 0 2 (by decide)).2
  have hA01 : heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0 =
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 :=
    (hA_rep.2.2.1 0 1 (by decide) (by decide)).2
  have hA12 : heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 =
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1 *
      heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2 :=
    (hA_rep.2.2.1 1 2 (by decide) (by decide)).2
  have hw0 : let TA := heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2)
      TA 0 * TA 1 * TA 2 * TA 0 * TA 1 * TA 0 = TA 2 * TA 1 * TA 0 * TA 2 * TA 1 * TA 2 := by
    dsimp only
    let T0 := heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 0
    let T1 := heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 1
    let T2 := heckeGen (cartanScreened cartanA3 u) (1 + u ^ 2) 2
    calc T0 * T1 * T2 * T0 * T1 * T0
        = (T0 * T1) * (T2 * T0) * T1 * T0 := by simp only [Matrix.mul_assoc]
      _ = (T0 * T1) * (T0 * T2) * T1 * T0 := by rw [← hA02]
      _ = (T0 * T1 * T0) * T2 * T1 * T0 := by simp only [Matrix.mul_assoc]
      _ = (T1 * T0 * T1) * T2 * T1 * T0 := by rw [hA01]
      _ = T1 * T0 * (T1 * T2 * T1) * T0 := by simp only [Matrix.mul_assoc]
      _ = T1 * T0 * (T2 * T1 * T2) * T0 := by rw [hA12]
      _ = T1 * (T0 * T2) * T1 * (T2 * T0) := by simp only [Matrix.mul_assoc]
      _ = T1 * (T2 * T0) * T1 * (T0 * T2) := by rw [hA02]
      _ = T1 * T2 * (T0 * T1 * T0) * T2 := by simp only [Matrix.mul_assoc]
      _ = T1 * T2 * (T1 * T0 * T1) * T2 := by rw [hA01]
      _ = (T1 * T2 * T1) * T0 * T1 * T2 := by simp only [Matrix.mul_assoc]
      _ = (T2 * T1 * T2) * T0 * T1 * T2 := by rw [hA12]
      _ = T2 * T1 * (T2 * T0) * T1 * T2 := by simp only [Matrix.mul_assoc]
      _ = T2 * T1 * (T0 * T2) * T1 * T2 := by rw [← hA02]
      _ = T2 * T1 * T0 * T2 * T1 * T2 := by simp only [Matrix.mul_assoc]
  have hA_hom := (coxeter_sor_homothety_and_exact_direct_solver cartanA3 isCartan_A3
    (Equiv.refl (Fin 3)) u hu hu2 _ pot_A3).1 4 (lift_titsCoxeter_pow_one _ _ 4 coxeter_A3_int)
  have hB_hom := (coxeter_sor_homothety_and_exact_direct_solver cartanB3 isCartan_B3
    (Equiv.refl (Fin 3)) u hu hu2 _ pot_B3).2.1 3 (lift_titsCoxeter_pow_neg_one _ _ 3 coxeter_B3_int)
  have hD_hom := (coxeter_sor_homothety_and_exact_direct_solver cartanD4 isCartan_D4
    (Equiv.refl (Fin 4)) u hu hu2 _ pot_D4).2.1 3 (lift_titsCoxeter_pow_neg_one _ _ 3 coxeter_D4_int)
  have hF_hom := (coxeter_sor_homothety_and_exact_direct_solver cartanF4 isCartan_F4
    (Equiv.refl (Fin 4)) u hu hu2 _ pot_F4).2.1 6 (lift_titsCoxeter_pow_neg_one _ _ 6 coxeter_F4_int)
  have hG_hom := (coxeter_sor_homothety_and_exact_direct_solver cartanG2 isCartan_G2
    (Equiv.refl (Fin 2)) u hu hu2 _ pot_G2).2.1 3 (lift_titsCoxeter_pow_neg_one _ _ 3 coxeter_G2_int)
  exact ⟨hw0, hA_hom, (hB_rep.2.2.2.1 1 2 (by decide) (by decide)).2, hB_hom, hD_hom,
    (hF_rep.2.2.2.1 1 2 (by decide) (by decide)).2, hF_hom,
    (hG_rep.2.2.2.2.1 0 1 (by decide) (by decide)).2, hG_hom⟩

/-- **Main Theorem M6 (`finite_weyl_hecke_braid_and_homothety_witnesses`)**:
1. Over **every** Mathlib `[Field K]` (`u ≠ 0`, `1 + u² ≠ 0`), certifies:
   - `A_3`: 6-letter longest-element `w_0` braid in `H_{u²}(S_4)` and `L^4 = (u²) ^ 4 • 1`;
   - `B_3`: `m = 4` braid `(T_1 T_2)^2 = (T_2 T_1)^2` and half-Coxeter `L^3 = -((u²) ^ 3) • 1`;
   - `D_4`: half-Coxeter `L^3 = -((u²) ^ 3) • 1`;
   - `F_4`: `m = 4` braid `(T_1 T_2)^2 = (T_2 T_1)^2` and half-Coxeter `L^6 = -((u²) ^ 6) • 1`;
   - `G_2`: `m = 6` braid `(T_0 T_1)^3 = (T_1 T_0)^3` and half-Coxeter `L^3 = -((u²) ^ 3) • 1`.
2. Over Mathlib `ℚ` at `u = 1 / 2` (`ω* = 5 / 4`, `q = 1 / 4`), certifies exact zero-residual
   Richardson finite-sweep direct linear solves from **any** initial guess `x0` on `A_3` (4 sweeps),
   `D_4` (3 sweeps), `F_4` (6 sweeps), and `G_2` (3 sweeps). -/
theorem finite_weyl_hecke_braid_and_homothety_witnesses :
    (∀ {K : Type u} [Field K] (u : K), u ≠ 0 → 1 + u ^ 2 ≠ 0 →
      let ω := 1 + u ^ 2
      let q := u ^ 2
      let TA := heckeGen (cartanScreened cartanA3 u) ω
      let TB := heckeGen (cartanScreened cartanB3 u) ω
      let TF := heckeGen (cartanScreened cartanF4 u) ω
      let TG := heckeGen (cartanScreened cartanG2 u) ω
      (TA 0 * TA 1 * TA 2 * TA 0 * TA 1 * TA 0 = TA 2 * TA 1 * TA 0 * TA 2 * TA 1 * TA 2) ∧
      (sorSweep (cartanScreened cartanA3 u) ω (Equiv.refl (Fin 3)) ^ 4 = (q ^ 4) • 1) ∧
      ((TB 1 * TB 2) ^ 2 = (TB 2 * TB 1) ^ 2) ∧
      (sorSweep (cartanScreened cartanB3 u) ω (Equiv.refl (Fin 3)) ^ 3 = -(q ^ 3) • 1) ∧
      (sorSweep (cartanScreened cartanD4 u) ω (Equiv.refl (Fin 4)) ^ 3 = -(q ^ 3) • 1) ∧
      ((TF 1 * TF 2) ^ 2 = (TF 2 * TF 1) ^ 2) ∧
      (sorSweep (cartanScreened cartanF4 u) ω (Equiv.refl (Fin 4)) ^ 6 = -(q ^ 6) • 1) ∧
      ((TG 0 * TG 1) ^ 3 = (TG 1 * TG 0) ^ 3) ∧
      (sorSweep (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) ^ 3 = -(q ^ 3) • 1)) ∧
    (let u : ℚ := 1 / 2
     let ω : ℚ := 5 / 4
     let bA : Fin 3 → ℚ := ![3, -7, 11]
     let xA : Fin 3 → ℚ := ![37 / 17, -35 / 17, 173 / 17]
     let bD : Fin 4 → ℚ := ![5, -3, 7, 11]
     let xD : Fin 4 → ℚ := ![127 / 13, 155 / 13, 153 / 13, 205 / 13]
     let bF : Fin 4 → ℚ := ![2, -1, 4, 9]
     let xF : Fin 4 → ℚ := ![1960 / 241, 3695 / 241, 3940 / 241, 3745 / 241]
     let bG : Fin 2 → ℚ := ![3, -5]
     let xG : Fin 2 → ℚ := ![25 / 13, -35 / 13]
     (∀ x0 : Fin 3 → ℚ,
       richardsonExtrap (1 / 256 : ℚ) x0
         (sorVecIter (cartanScreened cartanA3 u) ω (Equiv.refl (Fin 3)) bA x0 4) = xA ∧
       cartanScreened cartanA3 u *ᵥ
         richardsonExtrap (1 / 256 : ℚ) x0
           (sorVecIter (cartanScreened cartanA3 u) ω (Equiv.refl (Fin 3)) bA x0 4) = bA) ∧
     (∀ x0 : Fin 4 → ℚ,
       richardsonExtrap (-1 / 64 : ℚ) x0
         (sorVecIter (cartanScreened cartanD4 u) ω (Equiv.refl (Fin 4)) bD x0 3) = xD ∧
       cartanScreened cartanD4 u *ᵥ
         richardsonExtrap (-1 / 64 : ℚ) x0
           (sorVecIter (cartanScreened cartanD4 u) ω (Equiv.refl (Fin 4)) bD x0 3) = bD) ∧
     (∀ x0 : Fin 4 → ℚ,
       richardsonExtrap (-1 / 4096 : ℚ) x0
         (sorVecIter (cartanScreened cartanF4 u) ω (Equiv.refl (Fin 4)) bF x0 6) = xF ∧
       cartanScreened cartanF4 u *ᵥ
         richardsonExtrap (-1 / 4096 : ℚ) x0
           (sorVecIter (cartanScreened cartanF4 u) ω (Equiv.refl (Fin 4)) bF x0 6) = bF) ∧
     (∀ x0 : Fin 2 → ℚ,
       richardsonExtrap (-1 / 64 : ℚ) x0
         (sorVecIter (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) bG x0 3) = xG ∧
       cartanScreened cartanG2 u *ᵥ
         richardsonExtrap (-1 / 64 : ℚ) x0
           (sorVecIter (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) bG x0 3) = bG)) := by
  refine ⟨fun {K} _ u hu hu2 => finite_weyl_universal u hu hu2, ?_⟩
  dsimp only
  have hu : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have hu2 : (1 : ℚ) + (1 / 2 : ℚ) ^ 2 ≠ 0 := by norm_num
  have hω_eq : (1 : ℚ) + (1 / 2 : ℚ) ^ 2 = 5 / 4 := by norm_num
  have hQ := finite_weyl_universal (K := ℚ) (1 / 2 : ℚ) hu hu2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0
    have hsol : cartanScreened cartanA3 (1 / 2 : ℚ) *ᵥ ![37 / 17, -35 / 17, 173 / 17] = ![3, -7, 11] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cartanScreened, cartanA3] <;> norm_num
    have hL : sorSweep (cartanScreened cartanA3 (1 / 2 : ℚ)) (1 + (1 / 2 : ℚ) ^ 2) (Equiv.refl (Fin 3)) ^ 4 =
        (1 / 256 : ℚ) • 1 := by
      have h := hQ.2.1
      rw [show ((1 / 2 : ℚ) ^ 2) ^ 4 = (1 / 256 : ℚ) by norm_num] at h
      exact h
    have hres := (coxeter_sor_homothety_and_exact_direct_solver cartanA3 isCartan_A3
      (Equiv.refl (Fin 3)) (1 / 2 : ℚ) hu hu2 _ pot_A3).2.2.2
      ![3, -7, 11] ![37 / 17, -35 / 17, 173 / 17] x0 4 (1 / 256 : ℚ) hsol hL (by norm_num)
    rw [hω_eq] at hres; exact hres
  · intro x0
    have hsol : cartanScreened cartanD4 (1 / 2 : ℚ) *ᵥ
        ![127 / 13, 155 / 13, 153 / 13, 205 / 13] = ![5, -3, 7, 11] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cartanScreened, cartanD4] <;> norm_num
    have hL : sorSweep (cartanScreened cartanD4 (1 / 2 : ℚ)) (1 + (1 / 2 : ℚ) ^ 2) (Equiv.refl (Fin 4)) ^ 3 =
        (-1 / 64 : ℚ) • 1 := by
      have h := hQ.2.2.2.2.1
      rw [show -(((1 / 2 : ℚ) ^ 2) ^ 3) = (-1 / 64 : ℚ) by norm_num] at h
      exact h
    have hres := (coxeter_sor_homothety_and_exact_direct_solver cartanD4 isCartan_D4
      (Equiv.refl (Fin 4)) (1 / 2 : ℚ) hu hu2 _ pot_D4).2.2.2
      ![5, -3, 7, 11] ![127 / 13, 155 / 13, 153 / 13, 205 / 13] x0 3 (-1 / 64 : ℚ) hsol hL (by norm_num)
    rw [hω_eq] at hres; exact hres
  · intro x0
    have hsol : cartanScreened cartanF4 (1 / 2 : ℚ) *ᵥ
        ![1960 / 241, 3695 / 241, 3940 / 241, 3745 / 241] = ![2, -1, 4, 9] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cartanScreened, cartanF4] <;> norm_num
    have hL : sorSweep (cartanScreened cartanF4 (1 / 2 : ℚ)) (1 + (1 / 2 : ℚ) ^ 2) (Equiv.refl (Fin 4)) ^ 6 =
        (-1 / 4096 : ℚ) • 1 := by
      have h := hQ.2.2.2.2.2.2.1
      rw [show -(((1 / 2 : ℚ) ^ 2) ^ 6) = (-1 / 4096 : ℚ) by norm_num] at h
      exact h
    have hres := (coxeter_sor_homothety_and_exact_direct_solver cartanF4 isCartan_F4
      (Equiv.refl (Fin 4)) (1 / 2 : ℚ) hu hu2 _ pot_F4).2.2.2
      ![2, -1, 4, 9] ![1960 / 241, 3695 / 241, 3940 / 241, 3745 / 241] x0 6 (-1 / 4096 : ℚ) hsol hL (by norm_num)
    rw [hω_eq] at hres; exact hres
  · intro x0
    have hsol : cartanScreened cartanG2 (1 / 2 : ℚ) *ᵥ ![25 / 13, -35 / 13] = ![3, -5] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cartanScreened, cartanG2] <;> norm_num
    have hL : sorSweep (cartanScreened cartanG2 (1 / 2 : ℚ)) (1 + (1 / 2 : ℚ) ^ 2) (Equiv.refl (Fin 2)) ^ 3 =
        (-1 / 64 : ℚ) • 1 := by
      have h := hQ.2.2.2.2.2.2.2.2
      rw [show -(((1 / 2 : ℚ) ^ 2) ^ 3) = (-1 / 64 : ℚ) by norm_num] at h
      exact h
    have hres := (coxeter_sor_homothety_and_exact_direct_solver cartanG2 isCartan_G2
      (Equiv.refl (Fin 2)) (1 / 2 : ℚ) hu hu2 _ pot_G2).2.2.2
      ![3, -5] ![25 / 13, -35 / 13] x0 3 (-1 / 64 : ℚ) hsol hL (by norm_num)
    rw [hω_eq] at hres; exact hres

/-! ## Section 7 (M7): Positive-Characteristic Witness over Native Mathlib `ZMod 11` -/

instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Main Theorem M7 (`char_p_f11_hecke_and_homothety_witness`)**:
Positive-characteristic certification over native Mathlib `ZMod 11` at `u = 2`, `q = u² = 4`,
`ω* = 1 + u² = 5`:
1. `A_3`: 6-letter `w_0` braid in `H_4(S_4)` over `ZMod 11` and `L_{A_3}^4 = 3 • 1`;
2. `G_2`: `m = 6` braid `(T_0 T_1)^3 = (T_1 T_0)^3` and `L_{G_2}^3 = 2 • 1`;
3. Universal 3-sweep Richardson exact direct solver on `G_2` over `ZMod 11` (`1 - 2 = 10 ≠ 0`)
   plus concrete solved instance `A *ᵥ ![3, 5] = ![1, 8]`. -/
theorem char_p_f11_hecke_and_homothety_witness :
    let u : ZMod 11 := 2
    let ω : ZMod 11 := 5
    let TA := heckeGen (cartanScreened cartanA3 u) ω
    let TG := heckeGen (cartanScreened cartanG2 u) ω
    (TA 0 * TA 1 * TA 2 * TA 0 * TA 1 * TA 0 = TA 2 * TA 1 * TA 0 * TA 2 * TA 1 * TA 2) ∧
    (sorSweep (cartanScreened cartanA3 u) ω (Equiv.refl (Fin 3)) ^ 4 = (3 : ZMod 11) • 1) ∧
    ((TG 0 * TG 1) ^ 3 = (TG 1 * TG 0) ^ 3) ∧
    (sorSweep (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) ^ 3 = (2 : ZMod 11) • 1) ∧
    (∀ (b xstar x0 : Fin 2 → ZMod 11),
      cartanScreened cartanG2 u *ᵥ xstar = b →
      richardsonExtrap (2 : ZMod 11) x0
        (sorVecIter (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) b x0 3) = xstar ∧
      cartanScreened cartanG2 u *ᵥ
        richardsonExtrap (2 : ZMod 11) x0
          (sorVecIter (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) b x0 3) = b) ∧
    (∀ x0 : Fin 2 → ZMod 11,
      richardsonExtrap (2 : ZMod 11) x0
        (sorVecIter (cartanScreened cartanG2 u) ω (Equiv.refl (Fin 2)) ![1, 8] x0 3) = ![3, 5]) := by
  dsimp only
  have hu : (2 : ZMod 11) ≠ 0 := by decide
  have hu2 : (1 : ZMod 11) + (2 : ZMod 11) ^ 2 ≠ 0 := by decide
  have hω : (1 : ZMod 11) + (2 : ZMod 11) ^ 2 = 5 := by decide
  have hF11 := finite_weyl_universal (K := ZMod 11) (2 : ZMod 11) hu hu2
  have hL_A3 : sorSweep (cartanScreened cartanA3 (2 : ZMod 11)) 5 (Equiv.refl (Fin 3)) ^ 4 =
      (3 : ZMod 11) • 1 := by
    have h := hF11.2.1
    rw [hω, show ((2 : ZMod 11) ^ 2) ^ 4 = (3 : ZMod 11) by decide] at h
    exact h
  have hL_G2 : sorSweep (cartanScreened cartanG2 (2 : ZMod 11)) 5 (Equiv.refl (Fin 2)) ^ 3 =
      (2 : ZMod 11) • 1 := by
    have h := hF11.2.2.2.2.2.2.2.2
    rw [hω, show -(((2 : ZMod 11) ^ 2) ^ 3) = (2 : ZMod 11) by decide] at h
    exact h
  have hSolve : ∀ (b xstar x0 : Fin 2 → ZMod 11),
      cartanScreened cartanG2 (2 : ZMod 11) *ᵥ xstar = b →
      richardsonExtrap (2 : ZMod 11) x0
        (sorVecIter (cartanScreened cartanG2 (2 : ZMod 11)) 5 (Equiv.refl (Fin 2)) b x0 3) = xstar ∧
      cartanScreened cartanG2 (2 : ZMod 11) *ᵥ
        richardsonExtrap (2 : ZMod 11) x0
          (sorVecIter (cartanScreened cartanG2 (2 : ZMod 11)) 5 (Equiv.refl (Fin 2)) b x0 3) = b := by
    intro b xstar x0 hsol
    have hL' : sorSweep (cartanScreened cartanG2 (2 : ZMod 11)) (1 + (2 : ZMod 11) ^ 2)
        (Equiv.refl (Fin 2)) ^ 3 = (2 : ZMod 11) • 1 := by
      rw [hω]; exact hL_G2
    have hres := (coxeter_sor_homothety_and_exact_direct_solver cartanG2 isCartan_G2
      (Equiv.refl (Fin 2)) (2 : ZMod 11) hu hu2 _ pot_G2).2.2.2
      b xstar x0 3 (2 : ZMod 11) hsol hL' (by decide)
    rw [hω] at hres; exact hres
  have hr : (2 : ZMod 11) / (1 + (2 : ZMod 11) ^ 2) = 7 := by
    rw [div_eq_iff hu2]; decide
  have hInst : cartanScreened cartanG2 (2 : ZMod 11) *ᵥ ![3, 5] = ![1, 8] := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cartanScreened, cartanG2, hr] <;> decide
  exact ⟨by have h := hF11.1; rw [hω] at h; exact h,
    hL_A3,
    by have h := hF11.2.2.2.2.2.2.2.1; rw [hω] at h; exact h,
    hL_G2,
    hSolve, fun x0 => (hSolve ![1, 8] ![3, 5] x0 hInst).1⟩

/-! ## Section 8 (M8): Affine `D₄~` Permanent Jordan-Block Obstruction in Characteristic Zero -/

/-- Affine `D_4~` Cartan matrix: 5-vertex star centered at `0` connected to leaves `1, 2, 3, 4`. -/
def cartanD4Tilde : Fin 5 → Fin 5 → ℤ :=
  fun i j => if i = j then 2
    else if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then -1 else 0

lemma isCartan_D4Tilde : IsCrystallographicCartan cartanD4Tilde :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanD4Tilde]⟩

lemma isForest_D4Tilde : IsForestCartan cartanD4Tilde := by
  refine ⟨fun _ => 0, fun i => if i = 0 then 0 else 1, ?_⟩
  intro i j ⟨hne, hnz⟩
  fin_cases i <;> fin_cases j <;> simp_all [cartanD4Tilde]

lemma pot_D4Tilde : IsOrderPotential cartanD4Tilde (Equiv.refl (Fin 5))
    (fun i => if i = 0 then 0 else -1) := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanD4Tilde, edgeDir]

lemma d4Tilde_int_jordan_identities :
    let cI := titsCoxeter (R := ℤ) cartanD4Tilde (Equiv.refl (Fin 5))
    let MI := cI ^ 2 - 1
    MI ^ 2 = 0 ∧ cI * MI = MI ∧ cI 0 1 = 1 ∧ MI 0 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide

lemma d4Tilde_int_pow_formula :
    let cI := titsCoxeter (R := ℤ) cartanD4Tilde (Equiv.refl (Fin 5))
    let MI := cI ^ 2 - 1
    (∀ k : ℕ, cI ^ (2 * k) = 1 + (k : ℤ) • MI ∧ cI ^ (2 * k + 1) = cI + (k : ℤ) • MI) ∧
    (∀ m : ℕ, (cI ^ m) 0 1 = (m : ℤ)) := by
  dsimp only
  let cI := titsCoxeter (R := ℤ) cartanD4Tilde (Equiv.refl (Fin 5))
  let MI := cI ^ 2 - 1
  rcases d4Tilde_int_jordan_identities with ⟨hM2, hcM, hc01, hM01⟩
  have hc2 : cI ^ 2 = 1 + MI := by dsimp [MI]; abel
  have hpair : ∀ k : ℕ, cI ^ (2 * k) = 1 + (k : ℤ) • MI ∧ cI ^ (2 * k + 1) = cI + (k : ℤ) • MI := by
    intro k; induction k with
    | zero => simp
    | succ j ih =>
      rcases ih with ⟨heven, hodd⟩
      have heven' : cI ^ (2 * (j + 1)) = 1 + ((j + 1 : ℕ) : ℤ) • MI := by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, heven, hc2,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.smul_mul, ← pow_two, hM2, smul_zero, add_zero]
        push_cast; rw [add_smul, one_smul]; abel
      have hodd' : cI ^ (2 * (j + 1) + 1) = cI + ((j + 1 : ℕ) : ℤ) • MI := by
        rw [pow_succ', heven', Matrix.mul_add, Matrix.mul_one, mul_smul_comm, hcM]
      exact ⟨heven', hodd'⟩
  refine ⟨hpair, ?_⟩
  intro m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [(hpair k).1]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      show (0 : Fin 5) ≠ 1 by decide, ↓reduceIte, zero_add]
    rw [show MI 0 1 = 2 from hM01]; push_cast; ring
  · rw [(hpair k).2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show cI 0 1 = 1 from hc01, show MI 0 1 = 2 from hM01]; push_cast; ring

lemma d4Tilde_char0_universal {K : Type u} [Field K] [CharZero K] (u : K) (hu : u ≠ 0)
    (hu2 : 1 + u ^ 2 ≠ 0) :
    let L := sorSweep (cartanScreened cartanD4Tilde u) (1 + u ^ 2) (Equiv.refl (Fin 5))
    let q := u ^ 2
    let N := L ^ 2 - (q ^ 2) • 1
    N ^ 2 = 0 ∧ N ≠ 0 ∧
    (∀ k : ℕ, L ^ (2 * (k + 1)) =
      (q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N) ∧
    (∀ m : ℕ, m ≠ 0 → ∀ lam : K, L ^ m ≠ lam • 1) := by
  dsimp only
  let φ : Fin 5 → ℤ := fun i => if i = 0 then 0 else -1
  let D := diagPot u φ
  let Dinv := diagPotInv u φ
  let L := sorSweep (cartanScreened cartanD4Tilde u) (1 + u ^ 2) (Equiv.refl (Fin 5))
  let q := u ^ 2
  let cI := titsCoxeter (R := ℤ) cartanD4Tilde (Equiv.refl (Fin 5))
  let MI := cI ^ 2 - 1
  let c : Matrix (Fin 5) (Fin 5) K := titsCoxeter (R := K) cartanD4Tilde (Equiv.refl (Fin 5))
  let N := L ^ 2 - (q ^ 2) • 1
  have hc_lift : ofIntMat (R := K) cI = c := ofIntMat_titsCoxeter _ _
  have hZ := (zero_winding_diagonal_intertwining_and_tree_universality cartanD4Tilde
    isCartan_D4Tilde (Equiv.refl (Fin 5)) u hu hu2).2.2 φ pot_D4Tilde
  have hDD : D * Dinv = 1 := hZ.1
  have hDinvD : Dinv * D = 1 := hZ.2.1
  have hInter : D * L * Dinv = q • c := hZ.2.2
  have hPow : ∀ m : ℕ, D * L ^ m * Dinv = (q ^ m) • (c ^ m) := fun m => by
    rw [matPow_conj D Dinv L (q • c) hDD hDinvD hInter m, smul_pow]
  have hDN : D * N * Dinv = (q ^ 2) • ofIntMat (R := K) MI := by
    have h2 := hPow 2
    have hM : ofIntMat (R := K) MI = c ^ 2 - 1 := by
      change ofIntMat (R := K) (cI ^ 2 - 1) = c ^ 2 - 1
      rw [ofIntMat_sub, ofIntMat_pow, hc_lift, ofIntMat_one]
    rw [hM, smul_sub]
    calc D * (L ^ 2 - (q ^ 2) • 1) * Dinv
        = D * L ^ 2 * Dinv - D * ((q ^ 2) • 1) * Dinv := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (q ^ 2) • c ^ 2 - (q ^ 2) • (D * Dinv) := by
          rw [h2, mul_smul_comm, smul_mul_assoc, Matrix.mul_one]
      _ = (q ^ 2) • c ^ 2 - (q ^ 2) • 1 := by rw [hDD]
  have hN2 : N ^ 2 = 0 := by
    have hMI2_int : MI ^ 2 = 0 := d4Tilde_int_jordan_identities.1
    have hMI2 : (ofIntMat (R := K) MI) ^ 2 = 0 := by
      rw [← ofIntMat_pow, hMI2_int]
      ext i j; simp [ofIntMat]
    have hconj := matPow_conj D Dinv N ((q ^ 2) • ofIntMat (R := K) MI) hDD hDinvD hDN 2
    rw [smul_pow, hMI2, smul_zero] at hconj
    calc N ^ 2 = 1 * N ^ 2 * 1 := by simp
      _ = (Dinv * D) * N ^ 2 * (Dinv * D) := by rw [hDinvD]
      _ = Dinv * (D * N ^ 2 * Dinv) * D := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hconj, Matrix.mul_zero, Matrix.zero_mul]
  have hN_ne : N ≠ 0 := by
    intro h0
    have hDN0 : (D * N * Dinv) 0 1 = 0 := by simp [h0]
    rw [hDN] at hDN0
    have hMI01 : MI 0 1 = 2 := d4Tilde_int_jordan_identities.2.2.2
    simp only [Matrix.smul_apply, smul_eq_mul, ofIntMat, Matrix.map_apply] at hDN0
    rw [hMI01] at hDN0
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hu)
    have h2ne : ((2 : ℤ) : K) ≠ 0 := by norm_num
    exact mul_ne_zero hq2 h2ne hDN0
  have hEven : ∀ k : ℕ, L ^ (2 * (k + 1)) =
      (q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N := by
    intro k
    have hconj : D * L ^ (2 * (k + 1)) * Dinv =
        D * ((q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N) * Dinv := by
      rw [hPow (2 * (k + 1))]
      have hcI_even : cI ^ (2 * (k + 1)) = 1 + ((k + 1 : ℕ) : ℤ) • MI :=
        (d4Tilde_int_pow_formula.1 (k + 1)).1
      have hc_even : c ^ (2 * (k + 1)) = 1 + ((k + 1 : ℕ) : K) • ofIntMat (R := K) MI := by
        rw [← hc_lift, ← ofIntMat_pow, hcI_even]
        ext i j; by_cases hij : i = j <;>
          simp only [ofIntMat, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.one_apply, hij, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_one,
            Int.cast_zero, Int.cast_natCast]
      rw [hc_even, smul_add, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hDD, hDN, smul_smul, smul_smul]
      congr 1; congr 1
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    calc L ^ (2 * (k + 1)) = Dinv * (D * L ^ (2 * (k + 1)) * Dinv) * D := by
          simp only [Matrix.mul_assoc]; rw [hDinvD, Matrix.mul_one, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
      _ = Dinv * (D * ((q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N) * Dinv) * D := by
          rw [hconj]
      _ = (q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N := by
          simp only [Matrix.mul_assoc]; rw [hDinvD, Matrix.mul_one, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  have hNonHom : ∀ m : ℕ, m ≠ 0 → ∀ lam : K, L ^ m ≠ lam • 1 := by
    intro m hm lam heq
    have hconj := hPow m
    rw [heq, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hDD] at hconj
    have h01 := congrArg (fun M : Matrix (Fin 5) (Fin 5) K => M 0 1) hconj
    have hcI01 : (cI ^ m) 0 1 = (m : ℤ) := d4Tilde_int_pow_formula.2 m
    have hc01 : (c ^ m) 0 1 = (m : K) := by
      rw [← hc_lift, ← ofIntMat_pow]
      simp only [ofIntMat, Matrix.map_apply]
      rw [hcI01]; simp
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, show (0 : Fin 5) ≠ 1 by decide,
      ↓reduceIte, mul_zero, hc01] at h01
    have hqm : q ^ m ≠ 0 := pow_ne_zero m (pow_ne_zero 2 hu)
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact mul_ne_zero hqm hmK h01.symm
  exact ⟨hN2, hN_ne, hEven, hNonHom⟩

/-- **Main Theorem M8 (`affine_d4_tilde_jordan_block_obstruction`)**:
On the affine `D_4~` star Cartan matrix (which satisfies `IsForestCartan cartanD4Tilde` via
`isForest_D4Tilde`, and hence `M4` diagonal intertwining!), over **every** Mathlib `[Field K] [CharZero K]` (`u ≠ 0`, `1 + u² ≠ 0`) and concretely on `ℚ` at
`u = 1 / 2`:
1. The nilpotent Jordan operator `N := L² - (u²)² • 1` obeys `N² = 0` and `N ≠ 0`;
2. Exact Jordan even-power growth law:
   `L^(2*(k+1)) = (q^(2*(k+1))) • 1 + ((k+1) * q^(2*k)) • N` for all `k : ℕ`;
3. Permanent non-homothety obstruction: `∀ m ≠ 0, ∀ lam : K, L ^ m ≠ lam • 1`. -/
theorem affine_d4_tilde_jordan_block_obstruction :
    (∀ {K : Type u} [Field K] [CharZero K] (u : K), u ≠ 0 → 1 + u ^ 2 ≠ 0 →
      let L := sorSweep (cartanScreened cartanD4Tilde u) (1 + u ^ 2) (Equiv.refl (Fin 5))
      let q := u ^ 2
      let N := L ^ 2 - (q ^ 2) • 1
      N ^ 2 = 0 ∧ N ≠ 0 ∧
      (∀ k : ℕ, L ^ (2 * (k + 1)) =
        (q ^ (2 * (k + 1))) • 1 + (((k + 1 : ℕ) : K) * q ^ (2 * k)) • N) ∧
      (∀ m : ℕ, m ≠ 0 → ∀ lam : K, L ^ m ≠ lam • 1)) ∧
    (let L := sorSweep (cartanScreened cartanD4Tilde (1 / 2 : ℚ)) (5 / 4 : ℚ) (Equiv.refl (Fin 5))
     let N := L ^ 2 - (1 / 16 : ℚ) • 1
     N ^ 2 = 0 ∧ N ≠ 0 ∧
     (∀ m : ℕ, m ≠ 0 → ∀ lam : ℚ, L ^ m ≠ lam • 1)) := by
  refine ⟨fun {K} _ _ u hu hu2 => d4Tilde_char0_universal u hu hu2, ?_⟩
  dsimp only
  have hQ := d4Tilde_char0_universal (K := ℚ) (1 / 2 : ℚ) (by norm_num) (by norm_num)
  have hω : (1 : ℚ) + (1 / 2 : ℚ) ^ 2 = 5 / 4 := by norm_num
  have hq2 : ((1 / 2 : ℚ) ^ 2) ^ 2 = 1 / 16 := by norm_num
  dsimp only at hQ
  rw [hω, hq2] at hQ
  exact ⟨hQ.1, hQ.2.1, hQ.2.2.2⟩

/-! ## Section 9 (M9): `C₄` Zero-Winding Dichotomy, 24-Permutation Census & Gauss–Seidel Failure -/

/-- Cyclic 4-cycle Cartan matrix `C_4` (`0 — 1 — 2 — 3 — 0`). -/
def cartanC4 : Fin 4 → Fin 4 → ℤ :=
  fun i j => if i = j then 2
    else if (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
            (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 0)) then -1
    else 0

/-- Red-black (bipartite) permutation on `C_4`: visits red `{0, 2}` then black `{1, 3}`. -/
def permRB : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- Fundamental cycle winding number `w(0→1→2→3→0)` of a permutation `π` on `C_4`. -/
def c4CycleWinding (π : Equiv.Perm (Fin 4)) : ℤ :=
  edgeDir π 0 1 + edgeDir π 1 2 + edgeDir π 2 3 + edgeDir π 3 0

lemma isCartan_C4 : IsCrystallographicCartan cartanC4 :=
  ⟨fun i => by fin_cases i <;> decide,
   fun i j => by fin_cases i <;> fin_cases j <;> decide,
   fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [cartanC4]⟩

lemma pot_C4_RB : IsOrderPotential cartanC4 permRB ![0, -1, 0, -1] := by
  intro i j ⟨hne, hnz⟩; fin_cases i <;> fin_cases j <;> simp_all [cartanC4, edgeDir, permRB] <;> decide

lemma c4_zeroWinding_iff (π : Equiv.Perm (Fin 4)) :
    IsZeroWinding cartanC4 π ↔ c4CycleWinding π = 0 := by
  constructor
  · intro hzw
    have e01 : cartanEdge cartanC4 0 1 := ⟨by decide, by decide⟩
    have e12 : cartanEdge cartanC4 1 2 := ⟨by decide, by decide⟩
    have e23 : cartanEdge cartanC4 2 3 := ⟨by decide, by decide⟩
    have e30 : cartanEdge cartanC4 3 0 := ⟨by decide, by decide⟩
    let cyc : CWalk (cartanEdge cartanC4) 0 0 :=
      CWalk.cons e01 (CWalk.cons e12 (CWalk.cons e23 (CWalk.cons e30 (CWalk.nil 0))))
    have h0 := hzw 0 cyc
    have h01 := edgeDir_skew π (show (0 : Fin 4) ≠ 1 by decide)
    have h12 := edgeDir_skew π (show (1 : Fin 4) ≠ 2 by decide)
    have h23 := edgeDir_skew π (show (2 : Fin 4) ≠ 3 by decide)
    have h30 := edgeDir_skew π (show (3 : Fin 4) ≠ 0 by decide)
    dsimp [cyc, walkWinding] at h0
    dsimp [c4CycleWinding]; omega
  · intro hw0
    have hpot : IsOrderPotential cartanC4 π
        ![0, -edgeDir π 0 1, -(edgeDir π 0 1 + edgeDir π 1 2),
          -(edgeDir π 0 1 + edgeDir π 1 2 + edgeDir π 2 3)] := by
      intro i j ⟨hne, hnz⟩
      have h01 := edgeDir_skew π (show (0 : Fin 4) ≠ 1 by decide)
      have h12 := edgeDir_skew π (show (1 : Fin 4) ≠ 2 by decide)
      have h23 := edgeDir_skew π (show (2 : Fin 4) ≠ 3 by decide)
      have h30 := edgeDir_skew π (show (3 : Fin 4) ≠ 0 by decide)
      dsimp [c4CycleWinding] at hw0
      fin_cases i <;> fin_cases j <;> simp_all [cartanC4] <;> omega
    exact (zero_winding_diagonal_intertwining_and_tree_universality cartanC4 isCartan_C4 π
      (1 : ℚ) (by norm_num) (by norm_num)).1.mp ⟨_, hpot⟩

/-- **Main Theorem M9 (`c4_zero_winding_dichotomy_and_off_critical_failure`)**:
Counterexamples demonstrating necessity of the zero-winding condition (`M4`, at `u = 1 / 2 ∈ ℚ`;
note similarity still holds at `u = ±1`) and of the critical parameter `ω* = 1 + u²` (`M2`, at `m = 4`
for Gauss–Seidel):
1. **Red-black `C_4` positive witness** (over every `[Field K]`, `u ≠ 0, 1 + u² ≠ 0`): exact
   diagonal intertwining `D * L_RB * D⁻¹ = u² • c_RB` and trace identity `trace L_RB = u² * trace c_RB`;
2. **Lexicographic `C_4` negative witness**: `¬ IsZeroWinding`, `¬ ∃ φ, IsOrderPotential`, and
   over `ℚ` at `u = 1 / 2`, `Matrix.trace L_lex = 1 / 16 ≠ 1 / 4 = q * Matrix.trace c_lex`,
   refuting ANY similarity `P * L_lex * Q = q • c_lex` (`Q * P = 1`) via Mathlib `Matrix.trace_mul_comm`;
3. **Exact `C_4` 24-permutation census** on native Mathlib `Equiv.Perm (Fin 4)`: `16` zero-winding
   orderings (`c4CycleWinding π = 0`) vs. `8` nonzero-winding orderings (`c4CycleWinding π ≠ 0`);
4. **Off-critical Gauss–Seidel (`ω = 1`) breakdown on `A_3`**: braid relation fails over **every**
   `[Field K]` (`u ≠ 0, 1 + u² ≠ 0`), and over `ℚ` at `u = 1 / 2`, `(L_GS^4) 0 1 = 512 / 78125 ≠ 0`,
   refuting `L_GS^4 = lam • 1` for every `lam : ℚ`. -/
theorem c4_zero_winding_dichotomy_and_off_critical_failure :
    (∀ {K : Type u} [Field K] (u : K), u ≠ 0 → 1 + u ^ 2 ≠ 0 →
      let L := sorSweep (cartanScreened cartanC4 u) (1 + u ^ 2) permRB
      let c := titsCoxeter (R := K) cartanC4 permRB
      diagPot u ![0, -1, 0, -1] * L * diagPotInv u ![0, -1, 0, -1] = (u ^ 2) • c ∧
      Matrix.trace L = u ^ 2 * Matrix.trace c) ∧
    (¬ IsZeroWinding cartanC4 (Equiv.refl (Fin 4)) ∧
     ¬ (∃ φ, IsOrderPotential cartanC4 (Equiv.refl (Fin 4)) φ) ∧
     let Llex := sorSweep (cartanScreened cartanC4 (1 / 2 : ℚ)) (5 / 4 : ℚ) (Equiv.refl (Fin 4))
     let clex := titsCoxeter (R := ℚ) cartanC4 (Equiv.refl (Fin 4))
     Matrix.trace Llex = 1 / 16 ∧
     (1 / 4 : ℚ) * Matrix.trace clex = 1 / 4 ∧
     ∀ P Q : Matrix (Fin 4) (Fin 4) ℚ, Q * P = 1 → P * Llex * Q ≠ (1 / 4 : ℚ) • clex) ∧
    (Fintype.card (Equiv.Perm (Fin 4)) = 24 ∧
     (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => c4CycleWinding π = 0).card = 16 ∧
     (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => c4CycleWinding π ≠ 0).card = 8 ∧
     ∀ π : Equiv.Perm (Fin 4), IsZeroWinding cartanC4 π ↔ c4CycleWinding π = 0) ∧
    ((∀ {K : Type u} [Field K] (u : K), u ≠ 0 → 1 + u ^ 2 ≠ 0 →
        let S := sorElem (cartanScreened cartanA3 u) 1
        S 0 * S 1 * S 0 ≠ S 1 * S 0 * S 1) ∧
     let Lgs := sorSweep (cartanScreened cartanA3 (1 / 2 : ℚ)) 1 (Equiv.refl (Fin 3))
     (Lgs ^ 4) 0 1 = 512 / 78125 ∧
     ∀ lam : ℚ, Lgs ^ 4 ≠ lam • 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ u hu hu2
    dsimp only
    have hZ := (zero_winding_diagonal_intertwining_and_tree_universality cartanC4 isCartan_C4
      permRB u hu hu2).2.2 ![0, -1, 0, -1] pot_C4_RB
    refine ⟨hZ.2.2, ?_⟩
    have htr := congrArg Matrix.trace hZ.2.2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ.2.1, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at htr
    exact htr
  · have hlex_w : c4CycleWinding (Equiv.refl (Fin 4)) = 2 := by decide
    have hnotzw : ¬ IsZeroWinding cartanC4 (Equiv.refl (Fin 4)) := by
      rw [c4_zeroWinding_iff]; omega
    have hnotpot : ¬ (∃ φ, IsOrderPotential cartanC4 (Equiv.refl (Fin 4)) φ) := by
      intro h; exact hnotzw ((zero_winding_diagonal_intertwining_and_tree_universality
        cartanC4 isCartan_C4 (Equiv.refl (Fin 4)) (1 : ℚ) (by norm_num) (by norm_num)).1.mp h)
    let Mlex : Matrix (Fin 4) (Fin 4) ℚ :=
      !![-1 / 4, 1 / 2, 0, 1 / 2;
         -1 / 8, 0, 1 / 2, 1 / 4;
         -1 / 16, 0, 0, 5 / 8;
         -5 / 32, 1 / 4, 0, 5 / 16]
    have hA_diag : ∀ i : Fin 4, cartanScreened cartanC4 (1 / 2 : ℚ) i i = 1 := fun i => by
      simp [cartanScreened]
    have hL_eq : sorSweep (cartanScreened cartanC4 (1 / 2 : ℚ)) (5 / 4 : ℚ) (Equiv.refl (Fin 4)) = Mlex := by
      apply (sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 4))).2.2
        ((5 / 4 : ℚ) • strictLower (cartanScreened cartanC4 (1 / 2 : ℚ)) (Equiv.refl (Fin 4)))
      · intro r j hle
        simp only [Equiv.refl_symm, Equiv.refl_apply] at hle
        have hnotlt : ¬ j < r := by rw [Fin.lt_def]; omega
        simp [strictLower, hnotlt]
      · rw [(sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 4))).1
          _ hA_diag (5 / 4 : ℚ)]
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_four, strictLower, strictUpper, cartanScreened,
            cartanC4, Mlex] <;> norm_num
    have htrL : Matrix.trace (sorSweep (cartanScreened cartanC4 (1 / 2 : ℚ)) (5 / 4 : ℚ)
        (Equiv.refl (Fin 4))) = 1 / 16 := by
      rw [hL_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Mlex]; norm_num
    have htrC_int : Matrix.trace (titsCoxeter (R := ℤ) cartanC4 (Equiv.refl (Fin 4))) = 1 := by
      decide
    have htrC : (1 / 4 : ℚ) * Matrix.trace (titsCoxeter (R := ℚ) cartanC4 (Equiv.refl (Fin 4))) = 1 / 4 := by
      have h : Matrix.trace (titsCoxeter (R := ℚ) cartanC4 (Equiv.refl (Fin 4))) = 1 := by
        rw [← ofIntMat_titsCoxeter]
        have : Matrix.trace (ofIntMat (R := ℚ) (titsCoxeter (R := ℤ) cartanC4 (Equiv.refl (Fin 4)))) =
            ((Matrix.trace (titsCoxeter (R := ℤ) cartanC4 (Equiv.refl (Fin 4))) : ℤ) : ℚ) := by
          simp [Matrix.trace, Matrix.diag, ofIntMat]
        rw [this, htrC_int]; norm_num
      rw [h]; norm_num
    refine ⟨hnotzw, hnotpot, htrL, htrC, ?_⟩
    intro P Q hQP hsim
    have htr := congrArg Matrix.trace hsim
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, htrL, htrC] at htr
    norm_num at htr
  · refine ⟨by decide, by decide, by decide, c4_zeroWinding_iff⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro K _ u hu hu2
      dsimp only
      intro hbraid
      let A := cartanScreened cartanA3 u
      have hdiag : ∀ i : Fin 3, A i i = 1 := fun i => by simp [A, cartanScreened]
      have hdef := (sor_braid_defect_identities A hdiag 1 0 1).2.1
      rw [hbraid, sub_self] at hdef
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 1) hdef
      have hE01 : (rowMat A 0 - rowMat A 1) 0 1 = A 0 1 := by
        simp [rowMat]
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, hE01, one_pow, mul_one,
        one_mul] at h01
      have hA01 : A 0 1 = -(u / (1 + u ^ 2)) := by simp [A, cartanScreened, cartanA3]
      have hA10 : A 1 0 = -(u / (1 + u ^ 2)) := by simp [A, cartanScreened, cartanA3]
      rw [hA01, hA10] at h01
      have hr : u / (1 + u ^ 2) ≠ 0 := div_ne_zero hu hu2
      have hprod : -(-(u / (1 + u ^ 2)) * -(u / (1 + u ^ 2)) - 1 + 1) * -(u / (1 + u ^ 2)) ≠ 0 := by
        have h3 : (u / (1 + u ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hr
        have heq : -(-(u / (1 + u ^ 2)) * -(u / (1 + u ^ 2)) - 1 + 1) * -(u / (1 + u ^ 2)) =
            (u / (1 + u ^ 2)) ^ 3 := by ring
        rw [heq]; exact h3
      exact hprod h01.symm
    · let Mgs : Matrix (Fin 3) (Fin 3) ℚ :=
        !![0, 2 / 5, 0;
           0, 4 / 25, 2 / 5;
           0, 8 / 125, 4 / 25]
      have hA_diag : ∀ i : Fin 3, cartanScreened cartanA3 (1 / 2 : ℚ) i i = 1 := fun i => by
        simp [cartanScreened]
      have hLgs_eq : sorSweep (cartanScreened cartanA3 (1 / 2 : ℚ)) 1 (Equiv.refl (Fin 3)) = Mgs := by
        apply (sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 3))).2.2
          ((1 : ℚ) • strictLower (cartanScreened cartanA3 (1 / 2 : ℚ)) (Equiv.refl (Fin 3)))
        · intro r j hle
          simp only [Equiv.refl_symm, Equiv.refl_apply] at hle
          have hnotlt : ¬ j < r := by rw [Fin.lt_def]; omega
          simp [strictLower, hnotlt]
        · rw [(sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 3))).1
            _ hA_diag 1]
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, strictLower, strictUpper, cartanScreened,
              cartanA3, Mgs] <;> norm_num
      rw [hLgs_eq, show Mgs ^ 4 = (Mgs * Mgs) * (Mgs * Mgs) by rw [pow_succ, pow_succ, pow_succ, pow_one]; simp [Matrix.mul_assoc]]
      simp [Matrix.mul_apply, Fin.sum_univ_three, Mgs]; norm_num
    · intro lam hhom
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 1) hhom
      let Mgs : Matrix (Fin 3) (Fin 3) ℚ :=
        !![0, 2 / 5, 0;
           0, 4 / 25, 2 / 5;
           0, 8 / 125, 4 / 25]
      have hA_diag : ∀ i : Fin 3, cartanScreened cartanA3 (1 / 2 : ℚ) i i = 1 := fun i => by
        simp [cartanScreened]
      have hLgs_eq : sorSweep (cartanScreened cartanA3 (1 / 2 : ℚ)) 1 (Equiv.refl (Fin 3)) = Mgs := by
        apply (sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 3))).2.2
          ((1 : ℚ) • strictLower (cartanScreened cartanA3 (1 / 2 : ℚ)) (Equiv.refl (Fin 3)))
        · intro r j hle
          simp only [Equiv.refl_symm, Equiv.refl_apply] at hle
          have hnotlt : ¬ j < r := by rw [Fin.lt_def]; omega
          simp [strictLower, hnotlt]
        · rw [(sor_sweep_triangular_equation_and_uniqueness (R := ℚ) (Equiv.refl (Fin 3))).1
            _ hA_diag 1]
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_three, strictLower, strictUpper, cartanScreened,
              cartanA3, Mgs] <;> norm_num
      rw [hLgs_eq, show Mgs ^ 4 = (Mgs * Mgs) * (Mgs * Mgs) by rw [pow_succ, pow_succ, pow_succ, pow_one]; simp [Matrix.mul_assoc]] at h01
      simp [Matrix.mul_apply, Fin.sum_univ_three, Mgs] at h01
      norm_num at h01

end CartanSorHecke
