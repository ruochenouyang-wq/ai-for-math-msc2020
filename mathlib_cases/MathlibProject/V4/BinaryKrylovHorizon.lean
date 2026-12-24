module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Case R15 (`93-2`): Krylov-Orbit Binary Controllability Horizon and Super-Davenport Phase Transition

**MSC2020 Cross-Domain Route**:
`93B05` (Controllability of discrete-time linear systems over finite fields)
`→` `11B13` (Additive combinatorics: Kneser stabilizer bounds, Davenport constant, and cyclic-translate subset sums).

All foundations reuse native Mathlib4 structures: `ZMod p` (`[Fact (Nat.Prime p)]`),
`Matrix (Fin n) (Fin n) (ZMod p)`, `IsUnit`, `Matrix.mulVec`, `Matrix.vecMul`, `dotProduct`,
`Finset.card`, and `Fintype.card` (zero custom field or matrix boilerplate; pure kernel reduction).

## Main Theorems (M1–M9, Section 8, Section 9)
1. `similarity_and_block_basis_invariance` (`M1`): `GL_n(F_p)` similarity invariance, arbitrary
   consecutive `n`-step Krylov block spanning, and finite multiplicative period `1 ≤ P ≤ p^(n^2)`.
2. `binary_reachability_invertibility_dichotomy` (`M2`) & `odd_prime_true_invertibility_dichotomy`
   (Section 9): Odd-prime singular obstruction `|R_T(A, b)| ≤ 2 * p^(n-1) < p^n` for all `T`
   (upgraded in Section 9 to all singular controllable pairs via `singular_controllable_exists_left_kernel`)
   vs. finite-time full reachability for invertible controllable pairs over every prime `p`.
3. `binary_kneser_stabilizer_and_krylov_upper_bound` (`M3`): Iterated binary Kneser–stabilizer
   lower bound `(1 + N_H(T)) * |H| ≤ |R_T|` and period-independent Krylov–Kneser universal upper
   bound `p^n - 1 ≤ k * n → IsFullReach A b (k * n)`.
4. `nilpotent_block_companion_orbit_formula` (`M4`): Explicit block inverse, closed-form orbit,
   Kalman controllability, and exact minimal orbit period `p * d` for `compNilBlock d`.
5. `odd_prime_parity_obstruction_and_exact_missed_set` (`M5`): Universal odd-prime half-sum
   vanishing `∑ q : ZMod p, q = 0` and exact unreachability of all `p - 1` states `(-y, 0, ..., 0, y)`
   at `T = p * d`.
6. `subset_translate_surjectivity_and_exact_super_davenport_horizon` (`M6`): Cyclic-translate
   subset-sum surjectivity, exact iff classification of `R_{p*d}` (missed cardinality `p - 1`),
   exact super-Davenport horizon `p * d + 1`, and linear excess `n - p + 1` for `n ≥ p`.
7. `davenport_basis_repetition_and_n1_exact_benchmark` (`M7`): Exact Davenport benchmark `n * (p - 1)`
   for cyclic shift `C_n` and exact `n = 1` maximum `M(1, p) = p - 1`.
8. `exceptional_2_3_exhaustive_classification`, `concrete_super_davenport_witnesses_3_3_to_5_5`,
   and `exact_minimax_2_3_and_3_3` (`M8` + Section 9): Sound-and-complete in-kernel DP evaluator
   plus controllable canonical form similarity proving exact general minimax horizons `M(2, 3) = 5`
   and `M(3, 3) = 7` over all invertible controllable pairs (with companion counts `6 = 4 + 2` and
   `18 = 12 + 6`), plus explicit witnesses at `(5, 5)`, `(6, 5)`, and `(7, 7)`.
9. `three_sharp_failure_boundaries` (`M9`): Singular odd-prime shift `J_n`, characteristic-2 collapse,
   and exact multi-input cokernel bypass threshold `m = p - 1` vs `m = p - 2` on `J_2`.
10. `char2_exact_minimax_horizon` (Section 8) & `refute_OddPrimeMinimaxHorizonProp_4_7` (Section 9):
    Exact characteristic-2 minimax horizon `M(n, 2) = n` (`n < 2*(n-1)+1` for `n ≥ 2`) and pure-kernel
    refutation of `OddPrimeMinimaxHorizonProp 4 7` (`M(4, 7) ≥ 25 > 24 = max(4*6, 7*3+1)`).
-/

namespace BinaryKrylovHorizon

open Matrix Finset

/-! ## Section 1: Core Definitions & `GL_n(F_p)` Similarity / Block-Basis Invariance (M1) -/

/-- State vectors in `F_p^n` using native Mathlib `ZMod p`. -/
abbrev Vec (p n : ℕ) := Fin n → ZMod p

/-- Square `n × n` matrices over `ZMod p` using native Mathlib `Matrix`. -/
abbrev Mat (p n : ℕ) := Matrix (Fin n) (Fin n) (ZMod p)

/-- Standard basis vector `e_i` in `F_p^n`. -/
def basisVec {p n : ℕ} (i : Fin n) : Vec p n :=
  Pi.single i (1 : ZMod p)

/-- Iterated Krylov orbit vector `A^k b` in `F_p^n`. -/
def krylovVec {p n : ℕ} (A : Mat p n) (b : Vec p n) : ℕ → Vec p n
  | 0 => b
  | k + 1 => A.mulVec (krylovVec A b k)

/-- Binary-actuated Krylov sum `∑_{j < T} u_j • A^j b` for `u : Fin T → Bool`. -/
def binarySum {p n : ℕ} (A : Mat p n) (b : Vec p n) (T : ℕ) (u : Fin T → Bool) : Vec p n :=
  ∑ j : Fin T, if u j then krylovVec A b j.val else 0

/-- Binary `T`-step reachability predicate `x ∈ R_T(A, b; {0, 1})`. -/
def Reachable {p n : ℕ} (A : Mat p n) (b : Vec p n) (T : ℕ) (x : Vec p n) : Prop :=
  ∃ u : Fin T → Bool, binarySum A b T u = x

instance instDecidableReachable {p n T : ℕ} [NeZero p] (A : Mat p n) (b : Vec p n) :
    DecidablePred (Reachable A b T) :=
  fun _ => Fintype.decidableExistsFintype

/-- Full `T`-step binary reachability `R_T(A, b; {0, 1}) = F_p^n`. -/
def IsFullReach {p n : ℕ} (A : Mat p n) (b : Vec p n) (T : ℕ) : Prop :=
  ∀ x : Vec p n, Reachable A b T x

/-- Kalman controllability over `F_p`: `{b, A b, ..., A^(n-1) b}` spans `F_p^n`. -/
def IsControllable {p n : ℕ} (A : Mat p n) (b : Vec p n) : Prop :=
  ∀ x : Vec p n, ∃ c : Fin n → ZMod p, (∑ j : Fin n, c j • krylovVec A b j.val) = x

lemma krylovVec_eq_pow_mulVec {p n : ℕ} (A : Mat p n) (b : Vec p n) (k : ℕ) :
    krylovVec A b k = (A ^ k).mulVec b := by
  induction k with
  | zero => simp [krylovVec]
  | succ m ih =>
    rw [krylovVec, ih, pow_succ', Matrix.mulVec_mulVec]

lemma krylovVec_add {p n : ℕ} (A : Mat p n) (b : Vec p n) (a k : ℕ) :
    krylovVec A b (a + k) = (A ^ a).mulVec (krylovVec A b k) := by
  rw [krylovVec_eq_pow_mulVec, krylovVec_eq_pow_mulVec, pow_add, Matrix.mulVec_mulVec]

lemma mulVec_sum {p n m : ℕ} (A : Mat p n) (f : Fin m → Vec p n) :
    A.mulVec (∑ j : Fin m, f j) = ∑ j : Fin m, A.mulVec (f j) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Main Theorem 1 (`similarity_and_block_basis_invariance`, M1)**:
Over any prime finite field `ZMod p` (`[Fact (Nat.Prime p)]`):
1. `GL_n(F_p)` similarity invariance of binary reachability and full reachability;
2. Every consecutive `n`-step Krylov block `{A^k b, ..., A^(k+n-1) b}` spans `F_p^n` for any
   invertible controllable pair `(A, b)`;
3. Every invertible `n × n` matrix `A` over `ZMod p` has finite multiplicative order `1 ≤ P ≤ p^(n^2)`
   with `A ^ P = 1`. -/
theorem similarity_and_block_basis_invariance {p n : ℕ} [Fact (Nat.Prime p)] :
    -- (1) Similarity invariance
    (∀ (A B S Sinv : Mat p n) (b b' : Vec p n),
      S * A = B * S →
      S.mulVec b = b' →
      (∀ T x, Reachable A b T x → Reachable B b' T (S.mulVec x)) ∧
      (S * Sinv = 1 → Sinv * S = 1 → ∀ T, IsFullReach A b T ↔ IsFullReach B b' T)) ∧
    -- (2) Arbitrary consecutive n-step Krylov block spanning
    (∀ (A : Mat p n) (b : Vec p n),
      IsControllable A b → IsUnit A →
      ∀ (k : ℕ) (x : Vec p n),
        ∃ c : Fin n → ZMod p, (∑ j : Fin n, c j • krylovVec A b (k + j.val)) = x) ∧
    -- (3) Finite multiplicative order 1 ≤ P ≤ p^(n^2)
    (∀ (A : Mat p n), IsUnit A → ∃ P : ℕ, 1 ≤ P ∧ P ≤ p ^ (n ^ 2) ∧ A ^ P = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B S Sinv b b' hSA hSb
    have hkrylov : ∀ k : ℕ, S.mulVec (krylovVec A b k) = krylovVec B b' k := by
      intro k
      induction k with
      | zero => exact hSb
      | succ m ih =>
        rw [krylovVec, krylovVec, Matrix.mulVec_mulVec, hSA, ← Matrix.mulVec_mulVec, ih]
    have hmap : ∀ T x, Reachable A b T x → Reachable B b' T (S.mulVec x) := by
      rintro T x ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      dsimp only [binarySum]
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact (hkrylov j.val).symm
      · simp
    refine ⟨hmap, fun hSSinv hSinvS T => ?_⟩
    have hSA' : Sinv * B = A * Sinv := by
      calc Sinv * B = Sinv * B * (S * Sinv) := by rw [hSSinv, mul_one]
        _ = Sinv * (B * S) * Sinv := by simp only [mul_assoc]
        _ = Sinv * (S * A) * Sinv := by rw [← hSA]
        _ = (Sinv * S) * A * Sinv := by simp only [mul_assoc]
        _ = A * Sinv := by rw [hSinvS, one_mul]
    have hSb' : Sinv.mulVec b' = b := by
      rw [← hSb, Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec]
    have hkrylov' : ∀ k : ℕ, Sinv.mulVec (krylovVec B b' k) = krylovVec A b k := by
      intro k
      induction k with
      | zero => exact hSb'
      | succ m ih =>
        rw [krylovVec, krylovVec, Matrix.mulVec_mulVec, hSA', ← Matrix.mulVec_mulVec, ih]
    constructor
    · intro hfull y
      rcases hfull (Sinv.mulVec y) with ⟨u, hu⟩
      have h1 := hmap T (Sinv.mulVec y) ⟨u, hu⟩
      rwa [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec] at h1
    · intro hfull x
      rcases hfull (S.mulVec x) with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have h1 : Sinv.mulVec (binarySum B b' T u) = Sinv.mulVec (S.mulVec x) := congrArg Sinv.mulVec hu
      rw [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec] at h1
      rw [← h1]
      dsimp only [binarySum]
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact (hkrylov' j.val).symm
      · simp
  · intro A b hctrl hunit k x
    rcases hunit with ⟨U, rfl⟩
    let Ainv : Mat p n := (U⁻¹ : (Mat p n)ˣ).val
    have hmul_inv : U.val * Ainv = 1 := U.mul_inv
    have hpow_inv : U.val ^ k * Ainv ^ k = 1 := by
      induction k with
      | zero => simp
      | succ m ih =>
        calc U.val ^ (m + 1) * Ainv ^ (m + 1)
            = U.val * (U.val ^ m * Ainv ^ m) * Ainv := by
                rw [pow_succ', pow_succ]; simp only [mul_assoc]
          _ = U.val * 1 * Ainv := by rw [ih]
          _ = 1 := by simpa using hmul_inv
    rcases hctrl ((Ainv ^ k).mulVec x) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 := congrArg (U.val ^ k).mulVec hc
    rw [Matrix.mulVec_mulVec, hpow_inv, Matrix.one_mulVec] at h1
    rw [← h1, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, krylovVec_add]
  · intro A hunit
    rcases hunit with ⟨U, rfl⟩
    have hcard : Fintype.card (Mat p n) < Fintype.card (Fin (p ^ (n ^ 2) + 1)) := by
      change Fintype.card (Fin n → Fin n → ZMod p) < Fintype.card (Fin (p ^ (n ^ 2) + 1))
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, sq, pow_mul]
      omega
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (p ^ (n ^ 2) + 1) => U.val ^ k.val) hcard with
      ⟨i, j, hne, heq⟩
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have cancel_pow : ∀ a b : ℕ, a < b → U.val ^ a = U.val ^ b → U.val ^ (b - a) = 1 := by
      intro a b hab heq'
      have hU : U ^ a = U ^ b := Units.ext (by simpa using heq')
      have hsub : U ^ (b - a) = 1 := by
        have h1 : U ^ a * U ^ (b - a) = U ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hab), mul_one, hU]
        exact mul_left_cancel h1
      simpa using congrArg Units.val hsub
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨j.val - i.val, by omega, by have := j.isLt; omega, cancel_pow i.val j.val hlt heq⟩
    · exact ⟨i.val - j.val, by omega, by have := i.isLt; omega, cancel_pow j.val i.val hgt heq.symm⟩

/-! ## Section 2: Odd-Prime Invertibility Dichotomy (M2) -/

/-- Cardinality of a hyperplane `{x : Vec p n | w ⬝ᵥ x = α}` equals `p ^ (n - 1)` when `w ≠ 0`. -/
lemma hyperplane_card_eq {p n : ℕ} [Fact (Nat.Prime p)]
    (w : Vec p n) (i0 : Fin n) (hw : w i0 ≠ 0) (α : ZMod p) :
    (Finset.univ.filter (fun x : Vec p n => dotProduct w x = α)).card = p ^ (n - 1) := by
  let S := Finset.univ.filter (fun x : Vec p n => dotProduct w x = α)
  let Rest := {j : Fin n // j ≠ i0} → ZMod p
  let toRest : Vec p n → Rest := fun x j => x j.val
  let fromRest : Rest → Vec p n := fun r j =>
    if h : j = i0 then
      (w i0)⁻¹ * (α - ∑ k : Fin n, if k = i0 then 0 else w k * (if hk : k = i0 then 0 else r ⟨k, hk⟩))
    else r ⟨j, h⟩
  have hmem : ∀ r : Rest, fromRest r ∈ S := by
    intro r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest_sum : (∑ k ∈ Finset.univ.erase i0, w k * fromRest r k) =
        ∑ k : Fin n, if k = i0 then 0 else w k * (if hk : k = i0 then 0 else r ⟨k, hk⟩) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ i0 := (Finset.mem_erase.mp hk).1
      simp only [hne, ↓reduceIte, ↓reduceDIte, fromRest]
    rw [hrest_sum]
    simp only [fromRest, ↓reduceDIte]
    rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul, sub_add_cancel]
  have hleft : ∀ x ∈ S, fromRest (toRest x) = x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    funext j
    by_cases hj : j = i0
    · subst j
      simp only [fromRest, ↓reduceDIte]
      have hsum : (∑ k : Fin n, if k = i0 then 0 else w k * (if hk : k = i0 then 0 else toRest x ⟨k, hk⟩)) =
          dotProduct w x - w i0 * x i0 := by
        have hL : (∑ k : Fin n, if k = i0 then 0 else w k * (if hk : k = i0 then 0 else toRest x ⟨k, hk⟩)) =
            ∑ k ∈ Finset.univ.erase i0, w k * x k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ i0 := (Finset.mem_erase.mp hk).1
          simp only [hne, ↓reduceIte, ↓reduceDIte, toRest]
        have hR : dotProduct w x = w i0 * x i0 + ∑ k ∈ Finset.univ.erase i0, w k * x k :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
        rw [hL, hR, add_sub_cancel_left]
      rw [hsum, hx, sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    · simp only [fromRest, hj, ↓reduceDIte, toRest]
  have hright : ∀ r : Rest, toRest (fromRest r) = r := by
    intro r; funext j; simp only [toRest, fromRest, j.property, ↓reduceDIte]
  have hcardS : S.card = Fintype.card Rest := by
    refine Finset.card_bij (fun x _ => toRest x) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x1 hx1 x2 hx2 heq
      rw [← hleft x1 hx1, ← hleft x2 hx2, heq]
    · intro r _
      exact ⟨fromRest r, hmem r, hright r⟩
  rw [hcardS]
  have hcardSub : Fintype.card {j : Fin n // j ≠ i0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp only [Rest, Fintype.card_fun, ZMod.card, hcardSub]

/-- **Main Theorem 2 (`binary_reachability_invertibility_dichotomy`, M2)**:
Left-kernel obstruction and invertible sufficiency for single-input systems `(A, b)` over `F_p^n`
(upgraded to the full singular-vs-invertible dichotomy via `singular_controllable_exists_left_kernel`
and `odd_prime_true_invertibility_dichotomy` in Section 9):
1. For ALL odd primes `3 ≤ p`, ALL `n ≥ 1`, and ALL horizons `T : ℕ`, if `A` has a left kernel
   vector `w` (`w ᵥ* A = 0`) with `w ⬝ᵥ b ≠ 0`, then `w ⬝ᵥ x ∈ {0, w ⬝ᵥ b}` for every `x ∈ R_T`,
   `|R_T| ≤ 2 * p^(n-1) < p^n`, and `¬ IsFullReach A b T`;
2. Conversely, for ALL primes `p` (`[Fact (Nat.Prime p)]`), every invertible controllable pair
   `(A, b)` achieves full binary reachability in finite time `∃ T, IsFullReach A b T`. -/
theorem binary_reachability_invertibility_dichotomy {p n : ℕ} [Fact (Nat.Prime p)] :
    -- (1) Singular obstruction for all odd primes p ≥ 3
    (3 ≤ p → 1 ≤ n →
      ∀ (A : Mat p n) (b w : Vec p n),
        Matrix.vecMul w A = 0 →
        dotProduct w b ≠ 0 →
        ∀ T : ℕ,
          (∀ x, Reachable A b T x → dotProduct w x = 0 ∨ dotProduct w x = dotProduct w b) ∧
          (Finset.univ.filter (fun x => Reachable A b T x)).card ≤ 2 * p ^ (n - 1) ∧
          2 * p ^ (n - 1) < p ^ n ∧
          ¬ IsFullReach A b T) ∧
    -- (2) Invertible controllable finite-time reachability for all primes p ≥ 2
    (∀ (A : Mat p n) (b : Vec p n),
      IsControllable A b → IsUnit A → ∃ T : ℕ, IsFullReach A b T) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  refine ⟨?_, ?_⟩
  · intro hp3 hn A b w hwA hwb T
    have hdot_krylov : ∀ k : ℕ, 1 ≤ k → dotProduct w (krylovVec A b k) = 0 := by
      intro k hk
      cases k with
      | zero => omega
      | succ m =>
        rw [krylovVec, Matrix.dotProduct_mulVec, hwA, zero_dotProduct]
    have hdot_reach : ∀ x, Reachable A b T x → dotProduct w x = 0 ∨ dotProduct w x = dotProduct w b := by
      rintro x ⟨u, rfl⟩
      dsimp only [binarySum]
      have hlin : dotProduct w (∑ j : Fin T, if u j then krylovVec A b j.val else 0) =
          ∑ j : Fin T, dotProduct w (if u j then krylovVec A b j.val else 0) := by
        simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hlin]
      cases T with
      | zero => left; simp
      | succ M =>
        rw [Fin.sum_univ_succ]
        have htail : (∑ j : Fin M, dotProduct w (if u j.succ then krylovVec A b j.succ.val else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs
          · exact hdot_krylov (j.val + 1) (by omega)
          · simp
        rw [htail, add_zero]
        dsimp only [Fin.val_zero, krylovVec]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl (by simp)
    have hex_i0 : ∃ i0 : Fin n, w i0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hwb
      simp [dotProduct, hall]
    rcases hex_i0 with ⟨i0, hwi0⟩
    have hcard_le : (Finset.univ.filter (fun x => Reachable A b T x)).card ≤ 2 * p ^ (n - 1) := by
      let H0 := Finset.univ.filter (fun x : Vec p n => dotProduct w x = 0)
      let H1 := Finset.univ.filter (fun x : Vec p n => dotProduct w x = dotProduct w b)
      have hsub : Finset.univ.filter (fun x => Reachable A b T x) ⊆ H0 ∪ H1 := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, H0, H1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hdot_reach x hx
      calc (Finset.univ.filter (fun x => Reachable A b T x)).card
          ≤ (H0 ∪ H1).card := Finset.card_le_card hsub
        _ ≤ H0.card + H1.card := Finset.card_union_le H0 H1
        _ = p ^ (n - 1) + p ^ (n - 1) := by
              rw [hyperplane_card_eq w i0 hwi0 0, hyperplane_card_eq w i0 hwi0 (dotProduct w b)]
        _ = 2 * p ^ (n - 1) := by ring
    have hlt : 2 * p ^ (n - 1) < p ^ n := by
      have hpow : p ^ n = p * p ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hpow]
      have hpos : 0 < p ^ (n - 1) := pow_pos hp_prime.pos _
      nlinarith
    have hnot_full : ¬ IsFullReach A b T := by
      intro hfull
      have hfull_eq : (Finset.univ.filter (fun x => Reachable A b T x)).card = p ^ n := by
        have hfilt : Finset.univ.filter (fun x => Reachable A b T x) = Finset.univ := by
          ext x; simp [hfull x]
        rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      omega
    exact ⟨hdot_reach, hcard_le, hlt, hnot_full⟩
  · intro A b hctrl hunit
    rcases similarity_and_block_basis_invariance.2.2 A hunit with ⟨P, hP1, _, hAP⟩
    have hper : ∀ m k : ℕ, krylovVec A b (m * P + k) = krylovVec A b k := by
      intro m k
      rw [krylovVec_add, mul_comm m P, pow_mul, hAP, one_pow, Matrix.one_mulVec]
    let B := n * P
    have hperB : ∀ r k : ℕ, krylovVec A b (r * B + k) = krylovVec A b k := by
      intro r k
      have hmul : r * B = (r * n) * P := by dsimp [B]; ring
      rw [hmul]
      exact hper (r * n) k
    refine ⟨(p - 1) * B, fun x => ?_⟩
    rcases hctrl x with ⟨c, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => false, ?_⟩
      ext i; exact Fin.elim0 i
    · have hB_pos : 0 < B := Nat.mul_pos (Nat.pos_of_ne_zero hn0) (by omega)
      have hn_le_B : n ≤ B := by
        dsimp [B]
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * P := Nat.mul_le_mul_left n hP1
      let u : Fin ((p - 1) * B) → Bool := fun t =>
        let r := t.val / B
        let j := t.val % B
        if hj : j < n then decide (r < (c ⟨j, hj⟩).val) else false
      refine ⟨u, ?_⟩
      dsimp only [binarySum]
      -- Reindex `Fin ((p - 1) * B)` by `(r, j) : Fin (p - 1) × Fin B`
      let e : Fin (p - 1) × Fin B ≃ Fin ((p - 1) * B) :=
        { toFun := fun q => ⟨B * q.1.val + q.2.val, by
            have h1 := q.1.isLt; have h2 := q.2.isLt
            calc B * q.1.val + q.2.val < B * q.1.val + B := by omega
              _ = (q.1.val + 1) * B := by ring
              _ ≤ (p - 1) * B := Nat.mul_le_mul_right B h1⟩
          invFun := fun t => (⟨t.val / B, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩,
            ⟨t.val % B, Nat.mod_lt _ hB_pos⟩)
          left_inv := fun q => by
            ext
            · dsimp
              rw [Nat.mul_add_div hB_pos, Nat.div_eq_of_lt q.2.isLt, add_zero]
            · dsimp
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
          right_inv := fun t => by
            ext; dsimp; exact Nat.div_add_mod t.val B }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      have hinner : ∀ j : Fin B,
          (∑ r : Fin (p - 1), if u (e (r, j)) then krylovVec A b (e (r, j)).val else 0) =
            if hj : j.val < n then c ⟨j.val, hj⟩ • krylovVec A b j.val else 0 := by
        intro j
        have hdiv : ∀ r : Fin (p - 1), (e (r, j)).val / B = r.val := fun r => by
          change (B * r.val + j.val) / B = r.val
          rw [Nat.mul_add_div hB_pos, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : ∀ r : Fin (p - 1), (e (r, j)).val % B = j.val := fun r => by
          change (B * r.val + j.val) % B = j.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceDIte]
          have hterm : ∀ r : Fin (p - 1),
              (if u (e (r, j)) then krylovVec A b (e (r, j)).val else 0) =
              if r.val < (c ⟨j.val, hj⟩).val then krylovVec A b j.val else 0 := by
            intro r
            change (if (if hj' : (e (r, j)).val % B < n then
                decide ((e (r, j)).val / B < (c ⟨(e (r, j)).val % B, hj'⟩).val) else false) = true
                then krylovVec A b (B * r.val + j.val) else 0) = _
            rw [mul_comm B r.val, hperB r.val j.val]
            simp only [hmod r, hdiv r, hj, ↓reduceDIte, decide_eq_true_eq]
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
          have hcard_lt : (Finset.univ.filter (fun r : Fin (p - 1) => r.val < (c ⟨j.val, hj⟩).val)).card =
              (c ⟨j.val, hj⟩).val := by
            have hle : (c ⟨j.val, hj⟩).val ≤ p - 1 := by
              have := (c ⟨j.val, hj⟩).val_lt
              have := hp_prime.two_le
              omega
            let f : Fin (c ⟨j.val, hj⟩).val → Fin (p - 1) := fun k => ⟨k.val, by omega⟩
            have hbij : (Finset.univ.filter (fun r : Fin (p - 1) => r.val < (c ⟨j.val, hj⟩).val)).card =
                Fintype.card (Fin (c ⟨j.val, hj⟩).val) := by
              symm
              refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
              · intro k _; simp [f, k.isLt]
              · intro k1 _ k2 _ heq; exact Fin.ext (by simpa [f] using congrArg Fin.val heq)
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [hbij, Fintype.card_fin]
          rw [hcard_lt]
          ext coord
          simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]
        · simp only [hj, ↓reduceDIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          change (if (if hj' : (e (r, j)).val % B < n then _ else false) = true then _ else 0) = 0
          simp [hmod r, hj]
      simp_rw [hinner]
      -- Truncate sum over `Fin B` to `Fin n`
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      symm
      refine Finset.sum_bij (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hn_le_B⟩, by simp [j.isLt]⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j1 _ j2 _ heq
        exact Fin.ext (by simpa using congrArg (fun x => x.val.val) heq)
      · intro j _
        have hjlt : j.val.val < n := (Finset.mem_filter.mp j.property).2
        exact ⟨⟨j.val.val, hjlt⟩, Finset.mem_univ _, Subtype.ext (Fin.ext rfl)⟩
      · intro j _; rfl

/-! ## Section 3: Iterated Binary Kneser–Stabilizer & Period-Free Krylov Upper Bound (M3) -/

/-- Additive stabilizer `Stab(S) = {h ∈ F_p^n | ∀ x, x + h ∈ S ↔ x ∈ S}` as a `Finset`. -/
def addStab {p n : ℕ} [Fact (Nat.Prime p)] (S : Finset (Vec p n)) : Finset (Vec p n) :=
  Finset.univ.filter fun h => ∀ x : Vec p n, x + h ∈ S ↔ x ∈ S

/-- Set sum `A + B` of two `Finset`s in `F_p^n`. -/
def finsetSum {p n : ℕ} [Fact (Nat.Prime p)] (A B : Finset (Vec p n)) : Finset (Vec p n) :=
  Finset.univ.filter fun z => ∃ a ∈ A, ∃ b ∈ B, a + b = z

/-- Iterated binary sumset `K + ∑_{j < T} {0, v_j}` starting from `K : Finset (Vec p n)`. -/
def iterBinSum {p n : ℕ} [Fact (Nat.Prime p)] (K : Finset (Vec p n)) :
    (T : ℕ) → (Fin T → Vec p n) → Finset (Vec p n)
  | 0, _ => K
  | T + 1, v =>
    let prev := iterBinSum K T (fun j => v j.castSucc)
    prev ∪ prev.image (· + v ⟨T, Nat.lt_succ_self T⟩)

/-- Predicate asserting that `K : Finset (Vec p n)` is an additive subgroup of `F_p^n`. -/
def IsAddSubgroupSet {p n : ℕ} (K : Finset (Vec p n)) : Prop :=
  (0 : Vec p n) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ (∀ x ∈ K, -x ∈ K)

lemma addStab_isSubgroup {p n : ℕ} [Fact (Nat.Prime p)] (S : Finset (Vec p n)) :
    IsAddSubgroupSet (addStab S) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [addStab]
  · intro a ha b hb
    simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    intro x
    rw [← add_assoc, hb (x + a), ha x]
  · intro a ha
    simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro x
    have h := (ha (x + (-a))).symm
    rwa [add_assoc, neg_add_cancel, add_zero] at h

lemma mem_iterBinSum_iff {p n : ℕ} [Fact (Nat.Prime p)] (K : Finset (Vec p n))
    (T : ℕ) (v : Fin T → Vec p n) (z : Vec p n) :
    z ∈ iterBinSum K T v ↔
      ∃ k ∈ K, ∃ u : Fin T → Bool, k + (∑ j : Fin T, if u j then v j else 0) = z := by
  induction T generalizing z with
  | zero =>
    simp only [iterBinSum, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    constructor
    · intro hz; exact ⟨z, hz, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨k, hk, _, rfl⟩; exact hk
  | succ m ih =>
    simp only [iterBinSum, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨k, hk, u, rfl⟩ | ⟨a, ⟨k, hk, u, rfl⟩, rfl⟩)
      · refine ⟨k, hk, Fin.snoc u false, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
      · refine ⟨k, hk, Fin.snoc u true, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, add_assoc]
        rfl
    · rintro ⟨k, hk, u, rfl⟩
      rw [Fin.sum_univ_castSucc]
      cases huk : u ⟨m, Nat.lt_succ_self m⟩
      · left
        simp only [Fin.last, huk, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ⟨k, hk, fun j => u j.castSucc, rfl⟩
      · right
        simp only [Fin.last, huk, ↓reduceIte]
        refine ⟨k + ∑ j : Fin m, if u j.castSucc then v j.castSucc else 0,
          ⟨k, hk, fun j => u j.castSucc, rfl⟩, ?_⟩
        rw [add_assoc]

/-- Pure `11B13` Iterated Binary Kneser–Stabilizer Theorem:
For any additive subgroup `K ≤ F_p^n` and vectors `v : Fin T → F_p^n`, letting
`S = K + ∑_{j < T} {0, v_j}` and `H = Stab(S)`, if `K ⊆ H` then
`(1 + |{j | v j ∉ H}|) * |H| ≤ |S|`. -/
lemma iterated_binary_kneser_stabilizer {p n : ℕ} [Fact (Nat.Prime p)] :
    ∀ (T : ℕ) (K : Finset (Vec p n)) (v : Fin T → Vec p n),
      IsAddSubgroupSet K →
      K ⊆ addStab (iterBinSum K T v) →
      (1 + (Finset.univ.filter fun j : Fin T => v j ∉ addStab (iterBinSum K T v)).card) *
        (addStab (iterBinSum K T v)).card ≤ (iterBinSum K T v).card := by
  intro T
  induction T with
  | zero =>
    intro K v hK _
    have hstab_eq : addStab K = K := by
      ext g
      simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hg
        have := (hg 0).mpr hK.1
        rwa [zero_add] at this
      · intro hg x
        exact ⟨fun hxg => by
          have := hK.2.1 _ hxg _ (hK.2.2 g hg)
          rwa [add_assoc, add_neg_cancel, add_zero] at this,
          fun hx => hK.2.1 _ hx _ hg⟩
    simp [iterBinSum, hstab_eq]
  | succ m ih =>
    intro K v hK hKH
    let v' : Fin m → Vec p n := fun j => v j.castSucc
    let v_last : Vec p n := v ⟨m, Nat.lt_succ_self m⟩
    let A := iterBinSum K m v'
    let C := iterBinSum K (m + 1) v
    let H := addStab C
    have hHsub : IsAddSubgroupSet H := addStab_isSubgroup C
    have hAH_eq : finsetSum A H = iterBinSum H m v' := by
      ext z
      rw [mem_iterBinSum_iff]
      simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, h, hh, rfl⟩
        rcases (mem_iterBinSum_iff K m v' a).mp ha with ⟨k, hk, u, rfl⟩
        refine ⟨k + h, hHsub.2.1 _ (hKH hk) _ hh, u, ?_⟩
        abel
      · rintro ⟨h, hh, u, rfl⟩
        refine ⟨∑ j : Fin m, if u j then v' j else 0, ?_, h, hh, add_comm _ _⟩
        exact (mem_iterBinSum_iff K m v' _).mpr ⟨0, hK.1, u, zero_add _⟩
    have hC_eq_AH : ∀ z, z ∈ C ↔ z ∈ finsetSum A H ∨ ∃ a ∈ finsetSum A H, a + v_last = z := by
      intro z
      constructor
      · intro hz
        simp only [C, iterBinSum, Finset.mem_union, Finset.mem_image] at hz
        rcases hz with ha | ⟨a, ha, rfl⟩
        · left; simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨z, ha, 0, hHsub.1, add_zero z⟩
        · right
          refine ⟨a, ?_, rfl⟩
          simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, ha, 0, hHsub.1, add_zero a⟩
      · rintro (hz | ⟨a, ha, rfl⟩)
        · simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨a, ha, h, hh, rfl⟩
          simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          exact (hh a).mpr (Finset.mem_union_left _ ha)
        · simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases ha with ⟨a0, ha0, h, hh, rfl⟩
          simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hh
          have hmem : a0 + v_last ∈ C := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha0)
          have h1 := (hh (a0 + v_last)).mpr hmem
          have heq : a0 + v_last + h = a0 + h + v_last := by abel
          rwa [heq] at h1
    have hStabAH : addStab (iterBinSum H m v') = H := by
      ext g
      rw [← hAH_eq]
      simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hg
        simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x
        rw [hC_eq_AH, hC_eq_AH]
        constructor
        · rintro (h1 | ⟨a, ha, h2⟩)
          · exact Or.inl ((hg x).mp h1)
          · right
            have hng := (addStab_isSubgroup (finsetSum A H)).2.2 g (by simpa [addStab] using hg)
            simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hng
            refine ⟨a + (-g), (hng a).mpr ha, ?_⟩
            calc a + -g + v_last = (a + v_last) + -g := by abel
              _ = x + g + -g := by rw [h2]
              _ = x := by abel
        · rintro (h1 | ⟨a, ha, h2⟩)
          · exact Or.inl ((hg x).mpr h1)
          · right
            refine ⟨a + g, (hg a).mpr ha, ?_⟩
            calc a + g + v_last = (a + v_last) + g := by abel
              _ = x + g := by rw [h2]
      · intro hg x
        simp only [finsetSum, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, h, hh, heq⟩
          refine ⟨a, ha, h + (-g), hHsub.2.1 _ hh _ (hHsub.2.2 g hg), ?_⟩
          calc a + (h + -g) = (a + h) + -g := by abel
            _ = x + g + -g := by rw [heq]
            _ = x := by abel
        · rintro ⟨a, ha, h, hh, rfl⟩
          exact ⟨a, ha, h + g, hHsub.2.1 _ hh _ hg, by abel⟩
    have hIH := ih H v' hHsub (by rw [hStabAH])
    rw [hStabAH, ← hAH_eq] at hIH
    have hN_split : (Finset.univ.filter fun j : Fin (m + 1) => v j ∉ H).card =
        (Finset.univ.filter fun j : Fin m => v' j ∉ H).card + if v_last ∉ H then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rfl
    have hAH_sub_C : finsetSum A H ⊆ C := fun z hz => (hC_eq_AH z).mpr (Or.inl hz)
    by_cases hv : v_last ∈ H
    · rw [hN_split]
      simp only [hv, not_true_eq_false, ↓reduceIte, add_zero]
      exact le_trans hIH (Finset.card_le_card hAH_sub_C)
    · rw [hN_split]
      simp only [hv, not_false_eq_true, ↓reduceIte]
      have hex_c : ∃ c ∈ C, c ∉ finsetSum A H := by
        by_contra hno
        push Not at hno
        have hEq : finsetSum A H = C := Finset.Subset.antisymm hAH_sub_C hno
        apply hv
        simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and]
        -- Since `A + H = C`, `C + v_last ⊆ C`; by finiteness `x ↦ x + v_last` permutes `C`!
        have hstep_in : ∀ x ∈ C, x + v_last ∈ C := by
          intro x hx
          have hxAH : x ∈ finsetSum A H := hEq.symm ▸ hx
          exact (hC_eq_AH (x + v_last)).mpr (Or.inr ⟨x, hxAH, rfl⟩)
        have himg_eq : C.image (· + v_last) = C := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact hstep_in x hx
          · rw [Finset.card_image_of_injective C (fun x1 x2 h => add_right_cancel h)]
        intro x
        constructor
        · intro hxv
          rw [← himg_eq] at hxv
          rcases Finset.mem_image.mp hxv with ⟨y, hy, hyx⟩
          have heq : y = x := add_right_cancel hyx
          rwa [← heq]
        · exact hstep_in x
      rcases hex_c with ⟨c, hcC, hcnot⟩
      let coset := H.image (fun h => c + h)
      have hcoset_sub : coset ⊆ C := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨h, hh, rfl⟩
        simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact (hh c).mpr hcC
      have hdisj : Disjoint (finsetSum A H) coset := by
        rw [Finset.disjoint_left]
        intro z hzAH hzcos
        rcases Finset.mem_image.mp hzcos with ⟨h, hh, rfl⟩
        apply hcnot
        have hnh := hHsub.2.2 h hh
        have hst : -h ∈ addStab (finsetSum A H) := by
          rw [hAH_eq, hStabAH]; exact hnh
        simp only [addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hst
        have := (hst (c + h)).mpr hzAH
        rwa [add_assoc, add_neg_cancel, add_zero] at this
      have hcoset_card : coset.card = H.card :=
        Finset.card_image_of_injective H (fun h1 h2 heq => add_left_cancel heq)
      have hunion_sub : finsetSum A H ∪ coset ⊆ C := Finset.union_subset hAH_sub_C hcoset_sub
      have hcard_add : (finsetSum A H).card + H.card ≤ C.card := by
        rw [← hcoset_card, ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion_sub
      calc (1 + ((Finset.univ.filter fun j : Fin m => v' j ∉ H).card + 1)) * H.card
          = (1 + (Finset.univ.filter fun j : Fin m => v' j ∉ H).card) * H.card + H.card := by ring
        _ ≤ (finsetSum A H).card + H.card := Nat.add_le_add_right hIH _
        _ ≤ C.card := hcard_add

/-- Dimension-free spanning-block subgroup index bound:
If `w : Fin n → Vec p n` spans `F_p^n` and `H ≤ F_p^n` is an additive subgroup, letting
`c = |{j | w j ∉ H}|`, then `p ^ n ≤ p ^ c * H.card`. -/
lemma spanning_block_subgroup_bound {p n : ℕ} [Fact (Nat.Prime p)]
    (w : Fin n → Vec p n) (hspan : ∀ x : Vec p n, ∃ coeff : Fin n → ZMod p, (∑ j, coeff j • w j) = x)
    (H : Finset (Vec p n)) (hH : IsAddSubgroupSet H) :
    p ^ n ≤ p ^ (Finset.univ.filter fun j : Fin n => w j ∉ H).card * H.card := by
  have hsmul_mem : ∀ (a : ZMod p) (x : Vec p n), x ∈ H → a • x ∈ H := by
    intro a x hx
    have hnat : ∀ m : ℕ, (m : ZMod p) • x ∈ H := by
      intro m
      induction m with
      | zero => simp [hH.1]
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        exact hH.2.1 _ ih _ hx
    rw [← ZMod.natCast_zmod_val a]
    exact hnat a.val
  have hsum_mem : ∀ (S : Finset (Fin n)) (f : Fin n → Vec p n),
      (∀ j ∈ S, f j ∈ H) → (∑ j ∈ S, f j) ∈ H := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp [hH.1]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hH.2.1 _ (hf a (Finset.mem_insert_self a s)) _
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  -- Map `((J → ZMod p) × H) → Vec p n` where `J = {j // w j ∉ H}` surjects onto `Vec p n`!
  let J := {j : Fin n // w j ∉ H}
  let Φ : (J → ZMod p) × {h : Vec p n // h ∈ H} → Vec p n :=
    fun q => (∑ j : J, q.1 j • w j.val) + q.2.val
  have hsurj : Function.Surjective Φ := by
    intro x
    rcases hspan x with ⟨coeff, rfl⟩
    let S_out := Finset.univ.filter fun j : Fin n => w j ∉ H
    let S_in := Finset.univ.filter fun j : Fin n => w j ∈ H
    have hsplit : (∑ j : Fin n, coeff j • w j) =
        (∑ j ∈ S_out, coeff j • w j) + (∑ j ∈ S_in, coeff j • w j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => w j ∉ H)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [S_in]
    have hin_mem : (∑ j ∈ S_in, coeff j • w j) ∈ H :=
      hsum_mem S_in _ fun j hj => hsmul_mem (coeff j) (w j) (by simpa [S_in] using hj)
    refine ⟨(fun j => coeff j.val, ⟨∑ j ∈ S_in, coeff j • w j, hin_mem⟩), ?_⟩
    dsimp only [Φ]
    rw [hsplit]
    congr 1
    rw [← Finset.sum_coe_sort S_out (fun j => coeff j • w j)]
    refine Finset.sum_bij (fun j _ => ⟨j.val, by simpa [S_out] using j.property⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun j _ => ⟨⟨j.val, (Finset.mem_filter.mp j.property).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  have hle := Fintype.card_le_of_surjective Φ hsurj
  have hcard_J : Fintype.card J = (Finset.univ.filter fun j : Fin n => w j ∉ H).card := by
    rw [Fintype.card_subtype]
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_fin,
    hcard_J] using hle

/-- Elementary monotonicity lemma: for `p ≥ 2` and `1 ≤ c ≤ n`, `n * (p^c - 1) ≤ c * (p^n - 1)`. -/
lemma nat_pow_sub_one_ratio {p c n : ℕ} (hp : 2 ≤ p) (hc : 1 ≤ c) (hcn : c ≤ n) :
    n * (p ^ c - 1) ≤ c * (p ^ n - 1) := by
  -- Prove by induction on `n` starting at `c`: `(m+1)(p^m - 1) ≤ m(p^(m+1) - 1)` for `m ≥ 1`.
  have hstep : ∀ m : ℕ, 1 ≤ m → (m + 1) * (p ^ m - 1) ≤ m * (p ^ (m + 1) - 1) := by
    intro m hm
    have hgt : p ^ m ≥ m + 1 := by
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp; omega
        · have ih' := ih (by omega)
          calc p ^ (k + 1) = p ^ k * p := pow_succ p k
            _ ≥ (k + 1) * 2 := Nat.mul_le_mul ih' hp
            _ ≥ k + 2 := by omega
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hpm1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p (by omega)
    -- Compare `(m+1)(p^m - 1)` vs `m(p^(m+1) - 1)`: difference is `m(p-1)p^m - p^m + 1 ≥ 0`.
    zify [hpm, hpm1]
    rw [pow_succ']
    have h1 : (2 : ℤ) ≤ p := by exact_mod_cast hp
    have h2 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have h3 : (m : ℤ) + 1 ≤ (p : ℤ) ^ m := by exact_mod_cast hgt
    have h4 : (2 : ℤ) * (p : ℤ) ^ m ≤ (p : ℤ) * (p : ℤ) ^ m :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases heq : c = m + 1
    · subst heq; exact le_rfl
    · have hcm : c ≤ m := by omega
      have h1 := ih hcm
      have h2 := hstep m (by omega)
      have hmul : (m + 1) * (c * (p ^ m - 1)) ≤ c * (m * (p ^ (m + 1) - 1)) := by
        calc (m + 1) * (c * (p ^ m - 1))
            = c * ((m + 1) * (p ^ m - 1)) := by ring
          _ ≤ c * (m * (p ^ (m + 1) - 1)) := Nat.mul_le_mul_left c h2
      have hmul2 : m * ((m + 1) * (p ^ c - 1)) ≤ m * (c * (p ^ (m + 1) - 1)) := by
        calc m * ((m + 1) * (p ^ c - 1))
            = (m + 1) * (m * (p ^ c - 1)) := by ring
          _ ≤ (m + 1) * (c * (p ^ m - 1)) := Nat.mul_le_mul_left (m + 1) h1
          _ ≤ c * (m * (p ^ (m + 1) - 1)) := hmul
          _ = m * (c * (p ^ (m + 1) - 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul2 (by omega)

/-- **Main Theorem 3 (`binary_kneser_stabilizer_and_krylov_upper_bound`, M3)**:
1. **Iterated Binary Kneser–Stabilizer Lower Bound**: For any `T : ℕ` and vectors `v : Fin T → F_p^n`,
   letting `R = iterBinSum {0} T v` and `H = addStab R`,
   `(1 + |{j < T | v j ∉ H}|) * |H| ≤ |R|`.
2. **Period-Free Global Krylov–Kneser Upper Bound**: For ALL primes `p`, ALL `n ≥ 1`, and ANY
   invertible controllable pair `(A, b)`, whenever `k * n ≥ p ^ n - 1` we have
   `IsFullReach A b (k * n)` — completely independent of the multiplicative order of `A`! -/
theorem binary_kneser_stabilizer_and_krylov_upper_bound {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n) :
    -- (1) Iterated binary Kneser–stabilizer lower bound
    (∀ (T : ℕ) (v : Fin T → Vec p n),
      let R := iterBinSum ({0} : Finset (Vec p n)) T v
      let H := addStab R
      (1 + (Finset.univ.filter fun j : Fin T => v j ∉ H).card) * H.card ≤ R.card) ∧
    -- (2) Period-free universal Krylov–Kneser upper bound
    (∀ (A : Mat p n) (b : Vec p n),
      IsControllable A b → IsUnit A →
      ∀ k : ℕ, p ^ n - 1 ≤ k * n → IsFullReach A b (k * n)) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hK0 : IsAddSubgroupSet ({0} : Finset (Vec p n)) := by
    refine ⟨by simp, fun x hx y hy => ?_, fun x hx => ?_⟩
    · simp only [Finset.mem_singleton] at hx hy; simp [hx, hy]
    · simp only [Finset.mem_singleton] at hx; simp [hx]
  have hbound : ∀ (T : ℕ) (v : Fin T → Vec p n),
      let R := iterBinSum ({0} : Finset (Vec p n)) T v
      let H := addStab R
      (1 + (Finset.univ.filter fun j : Fin T => v j ∉ H).card) * H.card ≤ R.card := by
    intro T v
    refine iterated_binary_kneser_stabilizer T ({0} : Finset (Vec p n)) v hK0 ?_
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact (addStab_isSubgroup _).1
  refine ⟨hbound, ?_⟩
  intro A b hctrl hunit k hkn
  let v : Fin (k * n) → Vec p n := fun t => krylovVec A b t.val
  let R := iterBinSum ({0} : Finset (Vec p n)) (k * n) v
  let H := addStab R
  have hR_iff : ∀ x : Vec p n, x ∈ R ↔ Reachable A b (k * n) x := by
    intro x
    rw [mem_iterBinSum_iff]
    constructor
    · rintro ⟨z, hz, u, hu⟩
      simp only [Finset.mem_singleton] at hz
      subst hz
      rw [zero_add] at hu
      exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨0, Finset.mem_singleton_self 0, u, by rw [zero_add]; exact hu⟩
  have hHsub : IsAddSubgroupSet H := addStab_isSubgroup R
  have hR_le : R.card ≤ p ^ n := by
    calc R.card ≤ Fintype.card (Vec p n) := Finset.card_le_univ R
      _ = p ^ n := by simp [ZMod.card]
  -- If `R.card = p^n`, then `R = univ` and every `x` is reachable!
  suffices hfull_card : R.card = p ^ n by
    have hEq : R = Finset.univ := Finset.eq_univ_of_card R (by simpa [ZMod.card] using hfull_card)
    intro x
    exact (hR_iff x).mp (hEq ▸ Finset.mem_univ x)
  by_contra hlt_ne
  have hR_lt : R.card < p ^ n := lt_of_le_of_ne hR_le hlt_ne
  -- Count non-stabilizer steps in each of the `k` disjoint blocks of length `n`!
  let eBlock : Fin k × Fin n ≃ Fin (k * n) :=
    { toFun := fun q => ⟨n * q.1.val + q.2.val, by
        have h1 := q.1.isLt; have h2 := q.2.isLt
        calc n * q.1.val + q.2.val < n * q.1.val + n := by omega
          _ = (q.1.val + 1) * n := by ring
          _ ≤ k * n := Nat.mul_le_mul_right n h1⟩
      invFun := fun t => (⟨t.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩,
        ⟨t.val % n, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun q => by
        ext
        · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt q.2.isLt, add_zero]
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
      right_inv := fun t => by ext; dsimp; exact Nat.div_add_mod t.val n }
  have hblock_bound : ∀ r : Fin k,
      p ^ n ≤ p ^ (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card * H.card := by
    intro r
    have hspan := similarity_and_block_basis_invariance.2.1 A b hctrl hunit (n * r.val)
    exact spanning_block_subgroup_bound (fun j : Fin n => v (eBlock (r, j))) hspan H hHsub
  have hH_le_R : H.card ≤ R.card := by
    have h0R : (0 : Vec p n) ∈ R := (hR_iff 0).mpr ⟨fun _ => false, by simp [binarySum]⟩
    have hH_sub_R : H ⊆ R := by
      intro h hh
      simp only [H, addStab, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have := (hh 0).mpr h0R
      rwa [zero_add] at this
    exact Finset.card_le_card hH_sub_R
  have hH_lt : H.card < p ^ n := lt_of_le_of_lt hH_le_R hR_lt
  have hH_pos : 0 < H.card := Finset.card_pos.mpr ⟨0, hHsub.1⟩
  -- Every block `r : Fin k` has `c_r ≥ 1` and `n * (p^n - H.card) ≤ c_r * H.card * (p^n - 1)`?
  -- Even cleaner: for every block `r`, `p^n ≤ p^{c_r} * H.card`, and `c_r ≥ 1` (since `H.card < p^n`),
  -- and `n * (p^{c_r} - 1) ≤ c_r * (p^n - 1)`, so `n * (p^n - H.card) ≤ n * (p^{c_r} - 1) * H.card ≤ c_r * (p^n - 1) * H.card`!
  have hblock_ineq : ∀ r : Fin k,
      n * (p ^ n - H.card) ≤
        (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card * ((p ^ n - 1) * H.card) := by
    intro r
    set c_r := (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card
    have hbr : p ^ n ≤ p ^ c_r * H.card := hblock_bound r
    have hcr_pos : 1 ≤ c_r := by
      by_contra h0
      have hcr0 : c_r = 0 := by omega
      rw [hcr0, pow_zero, one_mul] at hbr
      omega
    have hcr_le : c_r ≤ n := by
      calc c_r ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    have hrat := nat_pow_sub_one_ratio hp_prime.two_le hcr_pos hcr_le
    have hdiff : p ^ n - H.card ≤ (p ^ c_r - 1) * H.card := by
      have h1 : 1 ≤ p ^ c_r := Nat.one_le_pow c_r p hp_prime.pos
      zify [Nat.le_of_lt hH_lt, h1]
      have hbrZ : (p ^ n : ℤ) ≤ (p ^ c_r : ℤ) * (H.card : ℤ) := by exact_mod_cast hbr
      nlinarith
    calc n * (p ^ n - H.card)
        ≤ n * ((p ^ c_r - 1) * H.card) := Nat.mul_le_mul_left n hdiff
      _ = (n * (p ^ c_r - 1)) * H.card := by ring
      _ ≤ (c_r * (p ^ n - 1)) * H.card := Nat.mul_le_mul_right H.card hrat
      _ = c_r * ((p ^ n - 1) * H.card) := by ring
  -- Sum over all `r : Fin k`: `k * n * (p^n - H.card) ≤ N_H * (p^n - 1) * H.card`!
  have hN_sum : (Finset.univ.filter fun t : Fin (k * n) => v t ∉ H).card =
      ∑ r : Fin k, (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp eBlock, Fintype.sum_prod_type]
  have hsum_ineq : k * (n * (p ^ n - H.card)) ≤
      (Finset.univ.filter fun t : Fin (k * n) => v t ∉ H).card * ((p ^ n - 1) * H.card) := by
    calc k * (n * (p ^ n - H.card))
        = ∑ _r : Fin k, n * (p ^ n - H.card) := by simp
      _ ≤ ∑ r : Fin k, (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card *
            ((p ^ n - 1) * H.card) := Finset.sum_le_sum fun r _ => hblock_ineq r
      _ = (∑ r : Fin k, (Finset.univ.filter fun j : Fin n => v (eBlock (r, j)) ∉ H).card) *
            ((p ^ n - 1) * H.card) := (Finset.sum_mul _ _ _).symm
      _ = (Finset.univ.filter fun t : Fin (k * n) => v t ∉ H).card * ((p ^ n - 1) * H.card) := by
            rw [hN_sum]
  -- Combine with `p^n - 1 ≤ k * n` and Kneser bound `(1 + N_H) * H.card ≤ R.card < p^n`!
  have hkn_bound := hbound (k * n) v
  set N_H := (Finset.univ.filter fun t : Fin (k * n) => v t ∉ H).card
  have hpn_ge1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp_prime.pos
  have hpn_ge2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp_prime.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp_prime.pos hn
  have h1 : (p ^ n - 1) * (p ^ n - H.card) ≤ N_H * ((p ^ n - 1) * H.card) := by
    calc (p ^ n - 1) * (p ^ n - H.card)
        ≤ (k * n) * (p ^ n - H.card) := Nat.mul_le_mul_right _ hkn
      _ = k * (n * (p ^ n - H.card)) := by ring
      _ ≤ N_H * ((p ^ n - 1) * H.card) := hsum_ineq
  have h2 : p ^ n - H.card ≤ N_H * H.card := by
    have hmul : (p ^ n - 1) * (p ^ n - H.card) ≤ (p ^ n - 1) * (N_H * H.card) := by
      calc (p ^ n - 1) * (p ^ n - H.card) ≤ N_H * ((p ^ n - 1) * H.card) := h1
        _ = (p ^ n - 1) * (N_H * H.card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have h3 : p ^ n ≤ (1 + N_H) * H.card := by
    have hle : H.card ≤ p ^ n := Nat.le_of_lt hH_lt
    calc p ^ n = H.card + (p ^ n - H.card) := (Nat.add_sub_of_le hle).symm
      _ ≤ H.card + N_H * H.card := Nat.add_le_add_left h2 _
      _ = (1 + N_H) * H.card := by ring
  change (1 + N_H) * H.card ≤ R.card at hkn_bound
  omega

/-! ## Section 4: Super-Davenport Companion Family `compNilBlock` (M4, M5, M6) -/

/-- Companion matrix of `P_n(t) = (t - 1)(t^d - 1) = t^(d+1) - t^d - t + 1` in dimension
`n = d + 1` (`d ≥ 2`): subdiagonal `1`s in columns `< d` and last column `(-1, 1, 0, ..., 0, 1)`. -/
def compNilBlock {p : ℕ} (d : ℕ) : Mat p (d + 1) :=
  fun i j =>
    if j.val < d then
      if i.val = j.val + 1 then 1 else 0
    else
      if i.val = 0 then (-1 : ZMod p)
      else if i.val = 1 then 1
      else if i.val = d then 1
      else 0

/-- Explicit block inverse of `compNilBlock d` for `d ≥ 2` (determinant-free). -/
def compNilBlockInv {p : ℕ} (d : ℕ) : Mat p (d + 1) :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 ∨ j.val = 1 then 1 else 0
    else if i.val = d - 1 then
      if j.val = 0 ∨ j.val = d then 1 else 0
    else if i.val = d then
      if j.val = 0 then (-1 : ZMod p) else 0
    else
      if j.val = i.val + 1 then 1 else 0

lemma compNilBlock_mulVec {p d : ℕ} (hd : 2 ≤ d) (v : Vec p (d + 1)) (i : Fin (d + 1)) :
    (compNilBlock d).mulVec v i =
      if i.val = 0 then -(v ⟨d, Nat.lt_succ_self d⟩)
      else if i.val = 1 then v ⟨0, Nat.zero_lt_succ d⟩ + v ⟨d, Nat.lt_succ_self d⟩
      else if i.val = d then v ⟨d - 1, by omega⟩ + v ⟨d, Nat.lt_succ_self d⟩
      else v ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  have hcol_d : compNilBlock (p := p) d i (Fin.last d) =
      if i.val = 0 then (-1 : ZMod p)
      else if i.val = 1 then 1
      else if i.val = d then 1
      else 0 := by
    simp [compNilBlock, Fin.last]
  have hfirst : (∑ j : Fin d, compNilBlock (p := p) d i j.castSucc * v j.castSucc) =
      if h0 : i.val = 0 then 0 else v ⟨i.val - 1, by have := i.isLt; omega⟩ := by
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [compNilBlock, j.isLt, hi0]
    · simp only [hi0, ↓reduceDIte]
      let jp : Fin d := ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single jp]
      · simp only [compNilBlock, Fin.val_castSucc, jp.isLt, ↓reduceIte]
        have heq : i.val = jp.val + 1 := by dsimp [jp]; omega
        simp only [heq, ↓reduceIte, one_mul]
        rfl
      · intro j _ hne
        simp only [compNilBlock, Fin.val_castSucc, j.isLt, ↓reduceIte]
        have hne' : i.val ≠ j.val + 1 := fun h => hne (Fin.ext (by dsimp [jp]; omega))
        simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_univ jp))
  rw [hfirst, hcol_d]
  by_cases hi0 : i.val = 0
  · simp [hi0, Fin.last]
  · simp only [hi0, ↓reduceDIte, ↓reduceIte]
    by_cases hi1 : i.val = 1
    · simp only [hi1, ↓reduceIte, one_mul]
      rfl
    · simp only [hi1, ↓reduceIte]
      by_cases hid : i.val = d
      · simp only [hid, ↓reduceIte, one_mul]
        rfl
      · simp [hid]

lemma compNilBlockInv_mulVec {p d : ℕ} (hd : 2 ≤ d) (v : Vec p (d + 1)) (i : Fin (d + 1)) :
    (compNilBlockInv d).mulVec v i =
      if _h0 : i.val = 0 then v ⟨0, Nat.zero_lt_succ d⟩ + v ⟨1, by omega⟩
      else if _hd1 : i.val = d - 1 then v ⟨0, Nat.zero_lt_succ d⟩ + v ⟨d, Nat.lt_succ_self d⟩
      else if _hd : i.val = d then -(v ⟨0, Nat.zero_lt_succ d⟩)
      else v ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  dsimp only [Matrix.mulVec, dotProduct]
  have h1lt : 1 < d + 1 := by omega
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    have h01 : (0 : Fin (d + 1)) ≠ ⟨1, h1lt⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hterm : ∀ j : Fin (d + 1),
        compNilBlockInv (p := p) d i j * v j =
          (if j = 0 then v 0 else 0) +
          (if j = ⟨1, h1lt⟩ then v ⟨1, h1lt⟩ else 0) := by
      intro j
      simp only [compNilBlockInv, hi0, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        rw [hj]; simp [h01]
      · by_cases hj1 : j.val = 1
        · have hj : j = ⟨1, h1lt⟩ := Fin.ext hj1
          rw [hj]; simp [h01.symm]
        · have hn0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
          have hn1 : j ≠ ⟨1, h1lt⟩ := fun h => hj1 (congrArg Fin.val h)
          simp [hj0, hj1, hn0, hn1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  · have hd0 : d ≠ 0 := by omega
    have hd1_ne0 : d - 1 ≠ 0 := by omega
    have hdd1 : d ≠ d - 1 := by omega
    by_cases hid1 : i.val = d - 1
    · simp only [hid1, hd1_ne0, ↓reduceDIte]
      have h0d : (0 : Fin (d + 1)) ≠ ⟨d, Nat.lt_succ_self d⟩ := fun h => hd0 (congrArg Fin.val h).symm
      have hterm : ∀ j : Fin (d + 1),
          compNilBlockInv (p := p) d i j * v j =
            (if j = 0 then v 0 else 0) +
            (if j = ⟨d, Nat.lt_succ_self d⟩ then v ⟨d, Nat.lt_succ_self d⟩ else 0) := by
        intro j
        simp only [compNilBlockInv, hid1, hd1_ne0, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · have hj : j = 0 := Fin.ext hj0
          rw [hj]; simp [h0d]
        · by_cases hjd : j.val = d
          · have hj : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hjd
            rw [hj]; simp [h0d.symm]
          · have hn0 : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
            have hnd : j ≠ ⟨d, Nat.lt_succ_self d⟩ := fun h => hjd (congrArg Fin.val h)
            simp [hj0, hjd, hn0, hnd]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    · by_cases hid : i.val = d
      · simp only [hid, hd0, hdd1, ↓reduceDIte]
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp [compNilBlockInv, hid, hd0, hdd1]
        · intro j _ hne
          have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [compNilBlockInv, hid, hd0, hdd1, hj0]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · simp only [hi0, hid1, hid, ↓reduceDIte]
        have hilt : i.val + 1 < d + 1 := by have := i.isLt; omega
        rw [Finset.sum_eq_single (⟨i.val + 1, hilt⟩ : Fin (d + 1))]
        · simp [compNilBlockInv, hi0, hid1, hid]
        · intro j _ hne
          have hne' : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
          simp [compNilBlockInv, hi0, hid1, hid, hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Closed-form Krylov orbit vector `A_n^(q*d + r) e_0` for `compNilBlock d` (`r < d`):
- `r = 0`: `(1 - q) e_0 + q e_d`
- `1 ≤ r < d`: `(-q) e_0 + e_r + q e_d`. -/
def nilBlockOrbitVec {p : ℕ} (d q r : ℕ) : Vec p (d + 1) :=
  fun i =>
    if r = 0 then
      if i.val = 0 then 1 - (q : ZMod p)
      else if i.val = d then (q : ZMod p)
      else 0
    else
      if i.val = 0 then -(q : ZMod p)
      else if i.val = r then 1
      else if i.val = d then (q : ZMod p)
      else 0

/-- **Main Theorem 4 (`nilpotent_block_companion_orbit_formula`, M4)**:
For ALL primes `p` (`[Fact (Nat.Prime p)]`) and ALL `d ≥ 2` (`n = d + 1 ≥ 3`), the companion
matrix `A = compNilBlock d` of `P_n(t) = (t - 1)(t^d - 1)` satisfies:
1. Explicit block invertibility `A * compNilBlockInv d = 1 ∧ compNilBlockInv d * A = 1` (`IsUnit A`);
2. Closed-form orbit `krylovVec A e_0 (q * d + r) = nilBlockOrbitVec d q r` for all `q : ℕ, r < d`;
3. Kalman controllability `IsControllable A e_0`;
4. Exact minimal orbit period `p * d` of `e_0`: `krylovVec A e_0 (p * d) = e_0` and `∀ k, 0 < k → k < p * d → krylovVec A e_0 k ≠ e_0`. -/
theorem nilpotent_block_companion_orbit_formula {p d : ℕ} [Fact (Nat.Prime p)] (hd : 2 ≤ d) :
    let A : Mat p (d + 1) := compNilBlock d
    let Ainv : Mat p (d + 1) := compNilBlockInv d
    let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
    (A * Ainv = 1 ∧ Ainv * A = 1 ∧ IsUnit A) ∧
    (∀ (q r : ℕ), r < d → krylovVec A e0 (q * d + r) = nilBlockOrbitVec d q r) ∧
    IsControllable A e0 ∧
    (krylovVec A e0 (p * d) = e0 ∧ ∀ k : ℕ, 0 < k → k < p * d → krylovVec A e0 k ≠ e0) := by
  dsimp only
  have hp_prime : Nat.Prime p := Fact.out
  let A : Mat p (d + 1) := compNilBlock d
  let Ainv : Mat p (d + 1) := compNilBlockInv d
  let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd1_ne0 : d - 1 ≠ 0 := by omega
  have hdd1 : d ≠ d - 1 := by omega
  have hd1_ned : d - 1 ≠ d := by omega
  have hmul1 : A * Ainv = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    rw [compNilBlock_mulVec hd]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      rw [compNilBlockInv_mulVec hd]
      simp only [hd0, hdd1, ↓reduceDIte, neg_neg]
      have hi : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
      rw [hi]
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i.val = 1
      · simp only [hi1, ↓reduceIte]
        rw [compNilBlockInv_mulVec hd, compNilBlockInv_mulVec hd]
        simp only [hd0, hdd1, ↓reduceDIte]
        have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi]; ring
      · simp only [hi1, ↓reduceIte]
        by_cases hid : i.val = d
        · simp only [hid, ↓reduceIte]
          rw [compNilBlockInv_mulVec hd, compNilBlockInv_mulVec hd]
          simp only [hd0, hd1_ne0, hdd1, ↓reduceDIte]
          have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
          rw [hi]; ring
        · simp only [hid, ↓reduceIte]
          rw [compNilBlockInv_mulVec hd]
          have hm0 : i.val - 1 ≠ 0 := by omega
          have hmd1 : i.val - 1 ≠ d - 1 := by have := i.isLt; omega
          have hmd : i.val - 1 ≠ d := by have := i.isLt; omega
          simp only [hm0, hmd1, hmd, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
  have hmul2 : Ainv * A = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    rw [compNilBlockInv_mulVec hd]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      rw [compNilBlock_mulVec hd, compNilBlock_mulVec hd]
      simp only [↓reduceIte, Nat.one_ne_zero]
      have hi : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
      rw [hi]; ring
    · by_cases hid1 : i.val = d - 1
      · simp only [hid1, hd1_ne0, ↓reduceDIte]
        rw [compNilBlock_mulVec hd, compNilBlock_mulVec hd]
        simp only [hd0, hd1, ↓reduceIte]
        have hi : i = ⟨d - 1, by omega⟩ := Fin.ext hid1
        rw [hi]; ring
      · by_cases hid : i.val = d
        · simp only [hid, hd0, hdd1, ↓reduceDIte]
          rw [compNilBlock_mulVec hd]
          simp only [↓reduceIte, neg_neg]
          have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
          rw [hi]
        · simp only [hi0, hid1, hid, ↓reduceDIte]
          rw [compNilBlock_mulVec hd]
          have hp0 : i.val + 1 ≠ 0 := by omega
          have hp1 : i.val + 1 ≠ 1 := by omega
          have hpd : i.val + 1 ≠ d := by have := i.isLt; omega
          simp only [hp0, hp1, hpd, ↓reduceIte]
          rfl
  have hunit : IsUnit A := ⟨⟨A, Ainv, hmul1, hmul2⟩, rfl⟩
  -- Step lemma for `A.mulVec (nilBlockOrbitVec d q r)`
  have hstep : ∀ (q r : ℕ), r < d →
      A.mulVec (nilBlockOrbitVec d q r) =
        if r + 1 < d then nilBlockOrbitVec d q (r + 1) else nilBlockOrbitVec d (q + 1) 0 := by
    intro q r hr
    ext i
    rw [compNilBlock_mulVec hd]
    by_cases hr0 : r = 0
    · subst hr0
      have h1lt : 0 + 1 < d := by omega
      simp only [h1lt, ↓reduceIte, nilBlockOrbitVec, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      by_cases hi0 : i.val = 0
      · simp [hi0, hd0]
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · simp [hi1, hd0]
        · by_cases hid : i.val = d
          · simp [hid, hd0, hd1, hd1_ne0, hd1_ned]
          · have hm0 : i.val - 1 ≠ 0 := by omega
            have hmd : i.val - 1 ≠ d := by have := i.isLt; omega
            simp [hi1, hid, hm0, hmd]
    · have hdr_ne : d ≠ r := by omega
      by_cases hr1 : r + 1 < d
      · simp only [hr1, ↓reduceIte]
        have hr1ne0 : r + 1 ≠ 0 := by omega
        by_cases hi0 : i.val = 0
        · simp [hi0, nilBlockOrbitVec, hr0, hd0, hdr_ne]
        · simp only [hi0, ↓reduceIte]
          by_cases hi1 : i.val = 1
          · have h1d : 1 ≠ d := by omega
            simp [hi1, nilBlockOrbitVec, hr0, h1d, hd0, hdr_ne]
          · by_cases hid : i.val = d
            · have hdr : d ≠ r + 1 := by omega
              have hd1r : d - 1 ≠ r := by omega
              simp [hid, hd1, nilBlockOrbitVec, hr0, hdr, hd1r, hd1_ne0, hd1_ned, hd0, hdr_ne]
            · simp only [hi1, hid, ↓reduceIte, nilBlockOrbitVec, hr0, hr1ne0, hi0]
              have hm0 : i.val - 1 ≠ 0 := by omega
              have hmd : i.val - 1 ≠ d := by have := i.isLt; omega
              simp only [hm0, hmd, ↓reduceIte]
              by_cases hir : i.val = r + 1
              · simp [hir]
              · have hmr : i.val - 1 ≠ r := by omega
                simp [hir, hmr]
      · have hrd1 : r = d - 1 := by omega
        simp only [hr1, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, nilBlockOrbitVec, hr0, hd0, hdr_ne, Nat.cast_add, Nat.cast_one]
          ring
        · simp only [hi0, ↓reduceIte]
          by_cases hi1 : i.val = 1
          · have h1d : 1 ≠ d := by omega
            simp [hi1, nilBlockOrbitVec, hr0, hd0, hdr_ne, h1d]
          · by_cases hid : i.val = d
            · simp only [hid, hd1, ↓reduceIte, nilBlockOrbitVec, hd1_ne0, hrd1, hd0, hdd1,
                Nat.cast_add, Nat.cast_one]
              ring
            · have hm0 : i.val - 1 ≠ 0 := by omega
              have hmr : i.val - 1 ≠ r := by have := i.isLt; omega
              have hmd : i.val - 1 ≠ d := by have := i.isLt; omega
              simp [hi1, hid, hi0, nilBlockOrbitVec, hr0, hm0, hmr, hmd]
  have horbit_all : ∀ k : ℕ, krylovVec A e0 k = nilBlockOrbitVec d (k / d) (k % d) := by
    intro k
    induction k with
    | zero =>
      ext i
      simp only [krylovVec, e0, basisVec, Pi.single_apply, Nat.zero_div, Nat.zero_mod,
        nilBlockOrbitVec, ↓reduceIte, Nat.cast_zero, sub_zero, ite_self]
      by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0
        simp [hi]
      · have hi : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
        simp [hi, hi0]
    | succ m ih =>
      rw [krylovVec, ih, hstep (m / d) (m % d) (Nat.mod_lt m (by omega))]
      by_cases hlt : m % d + 1 < d
      · simp only [hlt, ↓reduceIte]
        have hdiv : (m + 1) / d = m / d := by
          have := Nat.div_add_mod m d
          have h1 : m + 1 = d * (m / d) + (m % d + 1) := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
        have hmod : (m + 1) % d = m % d + 1 := by
          have := Nat.div_add_mod m d
          have h1 : m + 1 = d * (m / d) + (m % d + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hdiv, hmod]
      · simp only [hlt, ↓reduceIte]
        have hmlt : m % d < d := Nat.mod_lt m (by omega)
        have hmeq : m % d + 1 = d := by omega
        have hdiv : (m + 1) / d = m / d + 1 := by
          have hdm := Nat.div_add_mod m d
          have h1 : m + 1 = d * (m / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_div_right _ (by omega)]
        have hmod : (m + 1) % d = 0 := by
          have hdm := Nat.div_add_mod m d
          have h1 : m + 1 = d * (m / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_mod_right]
        rw [hdiv, hmod]
  have horbit : ∀ (q r : ℕ), r < d → krylovVec A e0 (q * d + r) = nilBlockOrbitVec d q r := by
    intro q r hr
    rw [horbit_all, mul_comm q d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hbasis : ∀ j : Fin (d + 1), krylovVec A e0 j.val = basisVec j := by
    intro j
    by_cases hjd : j.val < d
    · have h := horbit 0 j.val hjd
      rw [zero_mul, zero_add] at h
      rw [h]
      ext i
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0
        rw [hj]
        simp only [nilBlockOrbitVec, Nat.cast_zero, sub_zero, basisVec, Pi.single_apply, ite_self]
        by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0
          simp [hi]
        · have hi : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
          simp [hi, hi0]
      · simp only [nilBlockOrbitVec, hj0, ↓reduceIte, Nat.cast_zero, neg_zero, basisVec, Pi.single_apply, ite_self]
        by_cases hi0 : i.val = 0
        · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
          simp [hi0, hij]
        · by_cases hij : i = j
          · rw [hij]; simp [hj0]
          · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hi0, hij, hval]
    · have hjlt := j.isLt
      have hjeq : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq]
      have h := horbit 1 0 (by omega)
      rw [one_mul, add_zero] at h
      rw [h]
      ext i
      simp only [nilBlockOrbitVec, ↓reduceIte, Nat.cast_one, sub_self, basisVec, Pi.single_apply]
      by_cases hi0 : i.val = 0
      · have hid : i ≠ ⟨d, Nat.lt_succ_self d⟩ := fun h => hd0 (by rw [← hi0]; exact (congrArg Fin.val h).symm)
        simp [hi0, hid]
      · by_cases hid : i.val = d
        · have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
          simp [hi, hd0]
        · have hi : i ≠ ⟨d, Nat.lt_succ_self d⟩ := fun h => hid (congrArg Fin.val h)
          simp [hi0, hid, hi]
  have hctrl : IsControllable A e0 := by
    intro x
    refine ⟨x, ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbasis, basisVec, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hper : krylovVec A e0 (p * d) = e0 := by
    have h := horbit p 0 (by omega)
    rw [add_zero] at h
    rw [h]
    ext i
    simp only [nilBlockOrbitVec, ↓reduceIte, ZMod.natCast_self, sub_zero, e0, basisVec,
      Pi.single_apply, ite_self]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      simp [hi]
    · have hi : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
      simp [hi, hi0]
  have hmin : ∀ k : ℕ, 0 < k → k < p * d → krylovVec A e0 k ≠ e0 := by
    intro k hkpos hklt heq
    rw [horbit_all] at heq
    by_cases hr0 : k % d = 0
    · have hqpos : 0 < k / d :=
        Nat.div_pos (Nat.le_of_dvd hkpos (Nat.dvd_of_mod_eq_zero hr0)) (by omega)
      have hqlt : k / d < p := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hklt (mul_comm _ _))
      have hd_eq := congrFun heq ⟨d, Nat.lt_succ_self d⟩
      simp only [nilBlockOrbitVec, hr0, hd0, ↓reduceIte, e0, basisVec, Pi.single_apply] at hd_eq
      have hne0 : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ := fun h =>
        hd0 (congrArg Fin.val h)
      simp only [hne0, ↓reduceIte] at hd_eq
      have hval := congrArg ZMod.val hd_eq
      rw [ZMod.val_natCast_of_lt hqlt, ZMod.val_zero] at hval
      omega
    · have hrlt : k % d < d := Nat.mod_lt k (by omega)
      have hr_eq := congrFun heq ⟨k % d, Nat.lt_trans hrlt (Nat.lt_succ_self d)⟩
      simp only [nilBlockOrbitVec, hr0, ↓reduceIte, e0, basisVec, Pi.single_apply] at hr_eq
      have hne0 : (⟨k % d, Nat.lt_trans hrlt (Nat.lt_succ_self d)⟩ : Fin (d + 1)) ≠
          ⟨0, Nat.zero_lt_succ d⟩ := fun h => hr0 (congrArg Fin.val h)
      simp only [hne0, ↓reduceIte] at hr_eq
      exact one_ne_zero hr_eq
  exact ⟨⟨hmul1, hmul2, hunit⟩, horbit, hctrl, ⟨hper, hmin⟩⟩

/-- Canonical missed state `(-y, 0, ..., 0, y)` at horizon `T = p * d`. -/
def missedVec {p : ℕ} (d : ℕ) (y : ZMod p) : Vec p (d + 1) :=
  fun i => if i.val = 0 then -y else if i.val = d then y else 0

/-- Exact predicate characterizing the `p - 1` states missed by `compNilBlock d` at `T = p * d`:
all middle coordinates vanish, `x 0 + x d = 0`, and `x d ≠ 0`. -/
def IsMissedAtPD {p : ℕ} (d : ℕ) (x : Vec p (d + 1)) : Prop :=
  (∀ r : Fin d, 1 ≤ r.val → x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ = 0) ∧
  x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ = 0 ∧
  x ⟨d, Nat.lt_succ_self d⟩ ≠ 0

instance instDecidableIsMissedAtPD {p d : ℕ} [NeZero p] :
    DecidablePred (IsMissedAtPD (p := p) d) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **Main Theorem 5 (`odd_prime_parity_obstruction_and_exact_missed_set`, M5)**:
For ALL odd primes `3 ≤ p` and ALL `d ≥ 2`:
1. The odd-prime half-sum identity `(∑ q : ZMod p, q) = 0` holds in `ZMod p`;
2. Every binary sum `x = binarySum A_n e_0 (p * d) u` whose middle coordinates vanish and satisfies
   `x 0 + x d = 0` is forced to satisfy `x d = 0`;
3. Every state in `IsMissedAtPD d` — equivalently all `p - 1` states `missedVec d y` (`y ≠ 0`) —
   is strictly unreachable at horizon `T = p * d`. -/
theorem odd_prime_parity_obstruction_and_exact_missed_set {p d : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d) :
    let A : Mat p (d + 1) := compNilBlock d
    let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
    (∑ q : ZMod p, q) = 0 ∧
    (∀ u : Fin (p * d) → Bool,
      let x := binarySum A e0 (p * d) u
      (∀ r : Fin d, 1 ≤ r.val → x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ = 0) →
      x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ = 0 →
      x ⟨d, Nat.lt_succ_self d⟩ = 0) ∧
    (∀ x : Vec p (d + 1), IsMissedAtPD d x → ¬ Reachable A e0 (p * d) x) ∧
    (∀ y : ZMod p, y ≠ 0 → IsMissedAtPD d (missedVec d y) ∧ ¬ Reachable A e0 (p * d) (missedVec d y)) := by
  dsimp only
  have hp_prime : Nat.Prime p := Fact.out
  let A : Mat p (d + 1) := compNilBlock d
  let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h2lt : 2 < p := by omega
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.val_natCast_of_lt h2lt, ZMod.val_zero] at hv
    omega
  have hsum_zero : (∑ q : ZMod p, q) = 0 := by
    have hneg : (∑ q : ZMod p, -q) = ∑ q : ZMod p, q :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun q : ZMod p => q)
    have htwo : (2 : ZMod p) * (∑ q : ZMod p, q) = 0 := by
      calc (2 : ZMod p) * (∑ q : ZMod p, q)
          = (∑ q : ZMod p, q) + (∑ q : ZMod p, q) := by ring
        _ = (∑ q : ZMod p, q) + (∑ q : ZMod p, -q) := by rw [hneg]
        _ = ∑ q : ZMod p, (q + -q) := (Finset.sum_add_distrib).symm
        _ = 0 := by simp
    exact (mul_eq_zero.mp htwo).resolve_left h2ne
  have hsum_fin_zero : (∑ q : Fin p, (q.val : ZMod p)) = 0 := by
    have hbij : (∑ q : Fin p, (q.val : ZMod p)) = ∑ q : ZMod p, q := by
      refine Finset.sum_bij (fun q _ => (q.val : ZMod p))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at this))
        (fun z _ => ⟨⟨z.val, z.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
        (fun _ _ => rfl)
    rw [hbij, hsum_zero]
  -- Coordinate decomposition of `binarySum A e0 (p * d) u` via `Fin p × Fin d ≃ Fin (p * d)`
  have horbit := (nilpotent_block_companion_orbit_formula (p := p) hd).2.1
  let ePD : Fin p × Fin d ≃ Fin (p * d) :=
    { toFun := fun qr => ⟨d * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt
        calc d * qr.1.val + qr.2.val < d * qr.1.val + d := by omega
          _ = (qr.1.val + 1) * d := by ring
          _ ≤ p * d := Nat.mul_le_mul_right d h1⟩
      invFun := fun t => (⟨t.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩,
        ⟨t.val % d, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun qr => by
        ext
        · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt qr.2.isLt, add_zero]
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt]
      right_inv := fun t => by ext; dsimp; exact Nat.div_add_mod t.val d }
  have hsum_const_zero_imp : ∀ w : Fin p → Bool,
      (∑ q : Fin p, if w q then (1 : ZMod p) else 0) = 0 →
      (∑ q : Fin p, if w q then (q.val : ZMod p) else 0) = 0 := by
    intro w hw
    have hcard_cast : ((Finset.univ.filter fun q : Fin p => w q = true).card : ZMod p) = 0 := by
      simpa [Finset.sum_ite] using hw
    have hle : (Finset.univ.filter fun q : Fin p => w q = true).card ≤ p := by
      calc (Finset.univ.filter fun q : Fin p => w q = true).card
          ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_filter_le _ _
        _ = p := Fintype.card_fin p
    have hdvd : p ∣ (Finset.univ.filter fun q : Fin p => w q = true).card :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcard_cast
    rcases hdvd with ⟨m, hm⟩
    have hm01 : m = 0 ∨ m = 1 := by
      have hp0 := hp_prime.pos
      by_contra h
      have hge2 : 2 ≤ m := by omega
      have : 2 * p ≤ p * m := by nlinarith
      omega
    rcases hm01 with rfl | rfl
    · simp only [mul_zero] at hm
      have hempty : Finset.univ.filter (fun q : Fin p => w q = true) = ∅ :=
        Finset.card_eq_zero.mp hm
      refine Finset.sum_eq_zero fun q _ => ?_
      have hfalse : w q ≠ true := fun ht => by
        have : q ∈ Finset.univ.filter (fun q : Fin p => w q = true) := by simp [ht]
        rw [hempty] at this; simp at this
      simp [hfalse]
    · simp only [mul_one] at hm
      have huniv : Finset.univ.filter (fun q : Fin p => w q = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hm)
      have hall : ∀ q : Fin p, w q = true := fun q => by
        have : q ∈ Finset.univ.filter (fun q : Fin p => w q = true) := by rw [huniv]; exact Finset.mem_univ q
        simpa using this
      simp only [hall, ↓reduceIte]
      exact hsum_fin_zero
  have hobstruct : ∀ u : Fin (p * d) → Bool,
      let x := binarySum A e0 (p * d) u
      (∀ r : Fin d, 1 ≤ r.val → x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ = 0) →
      x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ = 0 →
      x ⟨d, Nat.lt_succ_self d⟩ = 0 := by
    intro u x hmid h0d
    -- Evaluate coordinates of `x = binarySum A e0 (p * d) u` via `ePD`
    have heval : ∀ i : Fin (d + 1),
        x i = ∑ r : Fin d, ∑ q : Fin p,
          if u (ePD (q, r)) then nilBlockOrbitVec d q.val r.val i else 0 := by
      intro i
      dsimp only [x, binarySum]
      rw [Finset.sum_apply, ← Equiv.sum_comp ePD, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      have hv : (ePD (q, r)).val = q.val * d + r.val := by
        change d * q.val + r.val = q.val * d + r.val; ring
      split_ifs
      · rw [hv, horbit q.val r.val r.isLt]
      · rfl
    have hdpos : 0 < d := by omega
    have hd0 : d ≠ 0 := by omega
    have hcount_r : ∀ r : Fin d,
        (∑ q : Fin p, if u (ePD (q, r)) then (1 : ZMod p) else 0) = 0 := by
      intro r
      by_cases hr0 : r.val = 0
      · have hr_eq : r = ⟨0, hdpos⟩ := Fin.ext hr0
        rw [hr_eq]
        rw [heval ⟨0, Nat.zero_lt_succ d⟩, heval ⟨d, Nat.lt_succ_self d⟩, ← Finset.sum_add_distrib] at h0d
        have hcollapse : ∀ r' : Fin d,
            (∑ q : Fin p, if u (ePD (q, r')) then nilBlockOrbitVec (p := p) d q.val r'.val ⟨0, Nat.zero_lt_succ d⟩ else 0) +
            (∑ q : Fin p, if u (ePD (q, r')) then nilBlockOrbitVec (p := p) d q.val r'.val ⟨d, Nat.lt_succ_self d⟩ else 0) =
            if r' = ⟨0, hdpos⟩ then ∑ q : Fin p, if u (ePD (q, r')) then (1 : ZMod p) else 0 else 0 := by
          intro r'
          rw [← Finset.sum_add_distrib]
          by_cases hr'0 : r'.val = 0
          · have hr'eq : r' = ⟨0, hdpos⟩ := Fin.ext hr'0
            rw [hr'eq]
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp [nilBlockOrbitVec, hd0]
            · simp
          · have hne : r' ≠ ⟨0, hdpos⟩ := fun h => hr'0 (congrArg Fin.val h)
            have hdr' : d ≠ r'.val := by have := r'.isLt; omega
            simp only [hne, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs
            · simp [nilBlockOrbitVec, hr'0, hd0, hdr']
            · simp
        simp_rw [hcollapse] at h0d
        simpa using h0d
      · have h1 := hmid r (by omega)
        rw [heval ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩] at h1
        have hcollapse : ∀ r' : Fin d,
            (∑ q : Fin p, if u (ePD (q, r')) then
              nilBlockOrbitVec (p := p) d q.val r'.val ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ else 0) =
            if r' = r then ∑ q : Fin p, if u (ePD (q, r')) then (1 : ZMod p) else 0 else 0 := by
          intro r'
          by_cases hrr' : r' = r
          · subst hrr'
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp [nilBlockOrbitVec, hr0]
            · rfl
          · simp only [hrr', ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs
            · have hne_val : r.val ≠ r'.val := fun h => hrr' (Fin.ext h.symm)
              have hrd : r.val ≠ d := by have := r.isLt; omega
              by_cases hr'0 : r'.val = 0
              · simp [nilBlockOrbitVec, hr'0, hr0, hrd]
              · simp [nilBlockOrbitVec, hr'0, hr0, hne_val, hrd]
            · rfl
        simp_rw [hcollapse] at h1
        simpa using h1
    rw [heval ⟨d, Nat.lt_succ_self d⟩]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hdr : d ≠ r.val := by have := r.isLt; omega
    have hd_val : ∀ q : Fin p, nilBlockOrbitVec (p := p) d q.val r.val ⟨d, Nat.lt_succ_self d⟩ = (q.val : ZMod p) := by
      intro q
      by_cases hr0 : r.val = 0
      · simp [nilBlockOrbitVec, hr0, hd0]
      · simp [nilBlockOrbitVec, hr0, hd0, hdr]
    simp_rw [hd_val]
    exact hsum_const_zero_imp (fun q => u (ePD (q, r))) (hcount_r r)
  have hmiss_unreach : ∀ x : Vec p (d + 1), IsMissedAtPD d x → ¬ Reachable A e0 (p * d) x := by
    rintro x ⟨hmid, h0d, hdne⟩ ⟨u, hu⟩
    have h0 := hobstruct u (by rw [hu]; exact hmid) (by rw [hu]; exact h0d)
    rw [hu] at h0
    exact hdne h0
  refine ⟨hsum_zero, hobstruct, hmiss_unreach, ?_⟩
  intro y hy
  have hd0 : d ≠ 0 := by omega
  have hm : IsMissedAtPD d (missedVec d y) := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hr0 : r.val ≠ 0 := by omega
      have hrd : r.val ≠ d := by have := r.isLt; omega
      simp [missedVec, hr0, hrd]
    · simp [missedVec, hd0]
    · simp [missedVec, hd0, hy]
  exact ⟨hm, hmiss_unreach _ hm⟩

/-- **Main Theorem 6 (`subset_translate_surjectivity_and_exact_super_davenport_horizon`, M6)**:
1. **Cyclic-Translate Subset-Sum Surjectivity**: For every prime `p`, every `s ≠ 0` in `ZMod p`,
   and every `b : ZMod p`, there exists `w : ZMod p → Bool` with
   `∑ q, (if w q then 1 else 0) = s` and `∑ q, (if w q then q else 0) = b`;
2. **Exact Classification & Super-Davenport Horizon**: For every odd prime `3 ≤ p` and `d ≥ 2`:
   - `Reachable (compNilBlock d) e_0 (p * d) x ↔ ¬ IsMissedAtPD d x`,
   - `(Finset.univ.filter (IsMissedAtPD d)).card = p - 1`,
   - `¬ IsFullReach (compNilBlock d) e_0 (p * d) ∧ IsFullReach (compNilBlock d) e_0 (p * d + 1)`,
   - Linear excess for `n = d + 1 ≥ p`: `(d + 1) * (p - 1) < p * d + 1` and
     `p * d + 1 = (d + 1) * (p - 1) + (d + 2 - p)`. -/
theorem subset_translate_surjectivity_and_exact_super_davenport_horizon {p : ℕ} [Fact (Nat.Prime p)] :
    -- (1) Pure 11B13 cyclic-translate subset-sum surjectivity
    (∀ s : ZMod p, s ≠ 0 → ∀ b : ZMod p,
      ∃ w : ZMod p → Bool,
        (∑ q : ZMod p, if w q then (1 : ZMod p) else 0) = s ∧
        (∑ q : ZMod p, if w q then q else 0) = b) ∧
    -- (2) Exact missed-set iff, cardinality p - 1, exact horizon p*d + 1, and linear excess
    (3 ≤ p → ∀ d : ℕ, 2 ≤ d →
      let A : Mat p (d + 1) := compNilBlock d
      let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
      (∀ x : Vec p (d + 1), Reachable A e0 (p * d) x ↔ ¬ IsMissedAtPD d x) ∧
      (Finset.univ.filter (fun x : Vec p (d + 1) => IsMissedAtPD d x)).card = p - 1 ∧
      ¬ IsFullReach A e0 (p * d) ∧
      IsFullReach A e0 (p * d + 1) ∧
      (p ≤ d + 1 → (d + 1) * (p - 1) < p * d + 1 ∧ p * d + 1 = (d + 1) * (p - 1) + (d + 2 - p))) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hsurj : ∀ s : ZMod p, s ≠ 0 → ∀ b : ZMod p,
      ∃ w : ZMod p → Bool,
        (∑ q : ZMod p, if w q then (1 : ZMod p) else 0) = s ∧
        (∑ q : ZMod p, if w q then q else 0) = b := by
    intro s hs b
    let m : ℕ := s.val
    let w0 : ZMod p → Bool := fun q => decide (q.val < m)
    have hcount0 : (∑ q : ZMod p, if w0 q then (1 : ZMod p) else 0) = s := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun q : ZMod p => w0 q = true).card = m := by
        have hbij : (Finset.univ : Finset (Fin m)).card =
            (Finset.univ.filter fun q : ZMod p => w0 q = true).card := by
          refine Finset.card_bij (fun j _ => (j.val : ZMod p)) ?_ ?_ ?_
          · intro j _
            have hjlt : j.val < p := lt_trans j.isLt s.val_lt
            simp [w0, ZMod.val_natCast_of_lt hjlt, j.isLt]
          · intro a _ b _ heq
            have ha : a.val < p := lt_trans a.isLt s.val_lt
            have hb : b.val < p := lt_trans b.isLt s.val_lt
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
            exact Fin.ext hv
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w0, decide_eq_true_eq] at hq
            exact ⟨⟨q.val, hq⟩, Finset.mem_univ _, ZMod.natCast_zmod_val q⟩
        rw [← hbij, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      exact ZMod.natCast_zmod_val s
    let baseSum : ZMod p := ∑ q : ZMod p, if w0 q then q else 0
    let k : ZMod p := s⁻¹ * (b - baseSum)
    let w : ZMod p → Bool := fun q => w0 (q - k)
    refine ⟨w, ?_, ?_⟩
    · have hshift := Equiv.sum_comp (Equiv.addRight k) (fun q : ZMod p => if w q then (1 : ZMod p) else 0)
      rw [← hshift]
      simpa [w] using hcount0
    · have hshift := Equiv.sum_comp (Equiv.addRight k) (fun q : ZMod p => if w q then q else 0)
      rw [← hshift]
      change (∑ q : ZMod p, if w (q + k) then q + k else 0) = b
      have hrew : (∑ q : ZMod p, if w (q + k) then q + k else 0) =
          (∑ q : ZMod p, if w0 q then q else 0) + (∑ q : ZMod p, if w0 q then (1 : ZMod p) else 0) * k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [w, add_sub_cancel_right]
        split_ifs <;> ring
      rw [hrew, hcount0]
      change baseSum + s * (s⁻¹ * (b - baseSum)) = b
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, add_sub_cancel]
  refine ⟨hsurj, ?_⟩
  intro hp3 d hd
  dsimp only
  let A : Mat p (d + 1) := compNilBlock d
  let e0 : Vec p (d + 1) := basisVec ⟨0, Nat.zero_lt_succ d⟩
  have h4 := nilpotent_block_companion_orbit_formula (p := p) hd
  have h5 := odd_prime_parity_obstruction_and_exact_missed_set (p := p) hp3 hd
  have horbit := h4.2.1
  -- Bijection `Fin p × Fin d ≃ Fin (p * d)`
  let ePD : Fin p × Fin d ≃ Fin (p * d) :=
    { toFun := fun qr => ⟨d * qr.1.val + qr.2.val, by
        have h1 := qr.1.isLt; have h2 := qr.2.isLt
        calc d * qr.1.val + qr.2.val < d * qr.1.val + d := by omega
          _ = (qr.1.val + 1) * d := by ring
          _ ≤ p * d := Nat.mul_le_mul_right d h1⟩
      invFun := fun t => (⟨t.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (mul_comm _ _))⟩,
        ⟨t.val % d, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun qr => by
        ext
        · dsimp; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt qr.2.isLt, add_zero]
        · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2.isLt]
      right_inv := fun t => by ext; dsimp; exact Nat.div_add_mod t.val d }
  have hsurj_fin : ∀ s : ZMod p, s ≠ 0 → ∀ b : ZMod p,
      ∃ w : Fin p → Bool,
        (∑ q : Fin p, if w q then (1 : ZMod p) else 0) = s ∧
        (∑ q : Fin p, if w q then (q.val : ZMod p) else 0) = b := by
    intro s hs b
    rcases hsurj s hs b with ⟨w, hw1, hw2⟩
    refine ⟨fun q => w (q.val : ZMod p), ?_, ?_⟩
    · rw [← hw1]
      refine Finset.sum_bij (fun q _ => (q.val : ZMod p))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at this))
        (fun z _ => ⟨⟨z.val, z.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
        (fun _ _ => rfl)
    · rw [← hw2]
      refine Finset.sum_bij (fun q _ => (q.val : ZMod p))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at this))
        (fun z _ => ⟨⟨z.val, z.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
        (fun _ _ => rfl)
  -- Helper: given `w : Fin d → Fin p → Bool`, evaluate `binarySum A e0 (p * d)` at each coordinate
  have hbuild_sum : ∀ (W : Fin d → Fin p → Bool) (x : Vec p (d + 1)),
      (∑ q : Fin p, if W ⟨0, by omega⟩ q then (1 : ZMod p) else 0) =
        x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ →
      (∀ r : Fin d, 1 ≤ r.val →
        (∑ q : Fin p, if W r q then (1 : ZMod p) else 0) =
          x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩) →
      (∑ r : Fin d, ∑ q : Fin p, if W r q then (q.val : ZMod p) else 0) =
        x ⟨d, Nat.lt_succ_self d⟩ →
      Reachable A e0 (p * d) x := by
    intro W x hW0 hWmid hWd
    let u : Fin (p * d) → Bool := fun t => W (ePD.symm t).2 (ePD.symm t).1
    refine ⟨u, ?_⟩
    have heval : ∀ i : Fin (d + 1),
        binarySum A e0 (p * d) u i = ∑ r : Fin d, ∑ q : Fin p,
          if W r q then nilBlockOrbitVec d q.val r.val i else 0 := by
      intro i
      dsimp only [binarySum]
      rw [Finset.sum_apply, ← Equiv.sum_comp ePD, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      have hu : u (ePD (q, r)) = W r q := by simp [u]
      have hv : (ePD (q, r)).val = q.val * d + r.val := by
        change d * q.val + r.val = q.val * d + r.val; ring
      rw [hu]
      split_ifs
      · rw [hv, horbit q.val r.val r.isLt]
      · rfl
    ext i
    rw [heval i]
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
      subst hieq
      have hdpos : 0 < d := by omega
      have hd0 : d ≠ 0 := by omega
      have hrew : ∀ r : Fin d,
          (∑ q : Fin p, if W r q then nilBlockOrbitVec (p := p) d q.val r.val ⟨0, Nat.zero_lt_succ d⟩ else 0) =
          (if r = ⟨0, hdpos⟩ then ∑ q : Fin p, if W r q then (1 : ZMod p) else 0 else 0) -
          (∑ q : Fin p, if W r q then (q.val : ZMod p) else 0) := by
        intro r
        by_cases hr0 : r.val = 0
        · have hr : r = ⟨0, hdpos⟩ := Fin.ext hr0
          rw [hr]
          simp only [↓reduceIte, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp [nilBlockOrbitVec]
        · have hne : r ≠ ⟨0, hdpos⟩ := fun h => hr0 (congrArg Fin.val h)
          simp only [hne, ↓reduceIte, zero_sub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp [nilBlockOrbitVec, hr0]
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, hWd]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hW0]
      ring
    · by_cases hid : i.val = d
      · have hieq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
        rw [hieq]
        have hd0 : d ≠ 0 := by omega
        have hd_val : ∀ r : Fin d, ∀ q : Fin p,
            nilBlockOrbitVec (p := p) d q.val r.val ⟨d, Nat.lt_succ_self d⟩ = (q.val : ZMod p) := by
          intro r q
          have hdr : d ≠ r.val := by have := r.isLt; omega
          by_cases hr0 : r.val = 0
          · simp [nilBlockOrbitVec, hr0, hd0]
          · simp [nilBlockOrbitVec, hr0, hd0, hdr]
        simp_rw [hd_val]
        exact hWd
      · have hilt : i.val < d := by have := i.isLt; omega
        let r0 : Fin d := ⟨i.val, hilt⟩
        have hcollapse : ∀ r : Fin d,
            (∑ q : Fin p, if W r q then nilBlockOrbitVec (p := p) d q.val r.val i else 0) =
            if r = r0 then ∑ q : Fin p, if W r q then (1 : ZMod p) else 0 else 0 := by
          intro r
          by_cases hrr0 : r = r0
          · subst hrr0
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs
            · simp [nilBlockOrbitVec, r0, hi0]
            · rfl
          · simp only [hrr0, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => ?_
            split_ifs
            · have hne_val : i.val ≠ r.val := fun h => hrr0 (Fin.ext (by dsimp [r0]; exact h.symm))
              by_cases hr0 : r.val = 0
              · simp [nilBlockOrbitVec, hr0, hi0, hid]
              · simp [nilBlockOrbitVec, hr0, hi0, hid, hne_val]
            · rfl
        simp_rw [hcollapse]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have := hWmid r0 (by dsimp [r0]; omega)
        simpa [r0] using this
  have hiff : ∀ x : Vec p (d + 1), Reachable A e0 (p * d) x ↔ ¬ IsMissedAtPD d x := by
    intro x
    constructor
    · intro hreach hmiss; exact h5.2.2.1 x hmiss hreach
    · intro hnot
      -- Target counts `target r` for each residue `r : Fin d`:
      let target : Fin d → ZMod p := fun r =>
        if r.val = 0 then x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩
        else x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩
      by_cases hex : ∃ rStar : Fin d, target rStar ≠ 0
      · rcases hex with ⟨rStar, hrStar⟩
        -- For every `r ≠ rStar`, pick standard prefix indicator `wDef r` of count `target r`
        let wDef : Fin d → Fin p → Bool := fun r q => decide (q.val < (target r).val)
        have hcount_def : ∀ r : Fin d,
            (∑ q : Fin p, if wDef r q then (1 : ZMod p) else 0) = target r := by
          intro r
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter fun q : Fin p => wDef r q = true).card = (target r).val := by
            have hbij : (Finset.univ : Finset (Fin (target r).val)).card =
                (Finset.univ.filter fun q : Fin p => wDef r q = true).card := by
              refine Finset.card_bij (fun j _ => ⟨j.val, lt_trans j.isLt (target r).val_lt⟩) ?_ ?_ ?_
              · intro j _; simp [wDef, j.isLt]
              · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro q hq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, wDef, decide_eq_true_eq] at hq
                exact ⟨⟨q.val, hq⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          rw [hcard, ZMod.natCast_zmod_val]
        let restSum : ZMod p :=
          ∑ r ∈ Finset.univ.erase rStar, ∑ q : Fin p, if wDef r q then (q.val : ZMod p) else 0
        rcases hsurj_fin (target rStar) hrStar (x ⟨d, Nat.lt_succ_self d⟩ - restSum) with
          ⟨wStar, hwStar1, hwStar2⟩
        let W : Fin d → Fin p → Bool := fun r => if r = rStar then wStar else wDef r
        apply hbuild_sum W x
        · have h0 : (∑ q : Fin p, if W ⟨0, by omega⟩ q then (1 : ZMod p) else 0) = target ⟨0, by omega⟩ := by
            by_cases h : (⟨0, by omega⟩ : Fin d) = rStar
            · subst h; simp only [W, ↓reduceIte]; exact hwStar1
            · simp only [W, h, ↓reduceIte]; exact hcount_def _
          simpa [target] using h0
        · intro r hr
          have hr_eq : (∑ q : Fin p, if W r q then (1 : ZMod p) else 0) = target r := by
            by_cases h : r = rStar
            · subst h; simp only [W, ↓reduceIte]; exact hwStar1
            · simp only [W, h, ↓reduceIte]; exact hcount_def r
          have hr0 : r.val ≠ 0 := by omega
          simpa [target, hr0] using hr_eq
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rStar)]
          have h1 : (∑ q : Fin p, if W rStar q then (q.val : ZMod p) else 0) =
              x ⟨d, Nat.lt_succ_self d⟩ - restSum := by
            simp only [W, ↓reduceIte]; exact hwStar2
          have h2 : (∑ r ∈ Finset.univ.erase rStar, ∑ q : Fin p, if W r q then (q.val : ZMod p) else 0) =
              restSum := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hne : r ≠ rStar := (Finset.mem_erase.mp hr).1
            simp [W, hne]
          rw [h1, h2, sub_add_cancel]
      · -- All targets vanish (`x r = 0` for `1 ≤ r < d` and `x 0 + x d = 0`); since `¬ IsMissedAtPD`, `x d = 0`, hence `x = 0`!
        push Not at hex
        have hmid : ∀ r : Fin d, 1 ≤ r.val → x ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ = 0 := by
          intro r hr
          have h := hex r
          have hr0 : r.val ≠ 0 := by omega
          simpa [target, hr0] using h
        have h0d : x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ = 0 := by
          simpa [target] using hex ⟨0, by omega⟩
        have hxd : x ⟨d, Nat.lt_succ_self d⟩ = 0 := by
          by_contra hne
          exact hnot ⟨hmid, h0d, hne⟩
        have hx0 : x ⟨0, Nat.zero_lt_succ d⟩ = 0 := by
          rw [hxd, add_zero] at h0d; exact h0d
        refine ⟨fun _ => false, ?_⟩
        ext i
        simp only [binarySum, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, Pi.zero_apply]
        by_cases hi0 : i.val = 0
        · have hieq : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0; rw [hieq, hx0]
        · by_cases hid : i.val = d
          · have hieq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid; rw [hieq, hxd]
          · have hilt : i.val < d := by have := i.isLt; omega
            have hi1 : 1 ≤ (⟨i.val, hilt⟩ : Fin d).val := by dsimp; omega
            have := hmid ⟨i.val, hilt⟩ hi1
            simpa using this.symm
  -- Exact cardinality of `IsMissedAtPD d` equals `p - 1`
  have hcard_miss : (Finset.univ.filter (fun x : Vec p (d + 1) => IsMissedAtPD d x)).card = p - 1 := by
    have hd0 : d ≠ 0 := by omega
    have hbij : (Finset.univ.filter (fun x : Vec p (d + 1) => IsMissedAtPD d x)).card =
        (Finset.univ.filter (fun y : ZMod p => y ≠ 0)).card := by
      symm
      refine Finset.card_bij (fun y _ => missedVec d y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (h5.2.2.2 y hy).1
      · intro y1 _ y2 _ heq
        have h := congrFun heq ⟨d, Nat.lt_succ_self d⟩
        simpa [missedVec, hd0] using h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hmid, h0d, hdne⟩
        refine ⟨x ⟨d, Nat.lt_succ_self d⟩, by simp [hdne], ?_⟩
        ext i
        by_cases hi0 : i.val = 0
        · have hieq : i = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hi0
          rw [hieq]
          simp only [missedVec, ↓reduceIte]
          exact eq_neg_of_add_eq_zero_left h0d |>.symm
        · by_cases hid : i.val = d
          · have hieq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hid
            rw [hieq]; simp [missedVec, hd0]
          · have hilt : i.val < d := by have := i.isLt; omega
            have hi1 : 1 ≤ (⟨i.val, hilt⟩ : Fin d).val := by dsimp; omega
            simp only [missedVec, hi0, hid, ↓reduceIte]
            exact (hmid ⟨i.val, hilt⟩ hi1).symm
    rw [hbij]
    have h0card : (Finset.univ.filter (fun y : ZMod p => y ≠ 0)).card +
        (Finset.univ.filter (fun y : ZMod p => ¬ y ≠ 0)).card = p := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
    have hzero : (Finset.univ.filter (fun y : ZMod p => ¬ y ≠ 0)).card = 1 := by
      have hEq : Finset.univ.filter (fun y : ZMod p => ¬ y ≠ 0) = {(0 : ZMod p)} := by
        ext y; simp
      rw [hEq, Finset.card_singleton]
    omega
  have hnot_full : ¬ IsFullReach A e0 (p * d) := by
    intro hfull
    exact (h5.2.2.2 1 one_ne_zero).2 (hfull (missedVec d 1))
  have hfull_succ : IsFullReach A e0 (p * d + 1) := by
    intro x
    by_cases hmiss : IsMissedAtPD d x
    · have hnot_shift : ¬ IsMissedAtPD d (x - e0) := by
        rintro ⟨_, h0d', _⟩
        have h0d := hmiss.2.1
        have he0_0 : e0 ⟨0, Nat.zero_lt_succ d⟩ = 1 := by simp [e0, basisVec]
        have he0_d : e0 ⟨d, Nat.lt_succ_self d⟩ = 0 := by
          have hd0 : d ≠ 0 := by omega
          simp [e0, basisVec, hd0]
        simp only [Pi.sub_apply, he0_0, he0_d, sub_zero] at h0d'
        have h1 : x ⟨0, Nat.zero_lt_succ d⟩ + x ⟨d, Nat.lt_succ_self d⟩ - 1 = 0 := by
          rw [← h0d']; ring
        rw [h0d, zero_sub, neg_eq_zero] at h1
        exact one_ne_zero h1
      rcases (hiff (x - e0)).mpr hnot_shift with ⟨u, hu⟩
      refine ⟨Fin.snoc u true, ?_⟩
      dsimp only [binarySum]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
      rw [h4.2.2.2.1]
      change binarySum A e0 (p * d) u + e0 = x
      rw [hu, sub_add_cancel]
    · rcases (hiff x).mpr hmiss with ⟨u, hu⟩
      refine ⟨Fin.snoc u false, ?_⟩
      dsimp only [binarySum]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero,
        Fin.val_castSucc]
      exact hu
  have hexcess : p ≤ d + 1 → (d + 1) * (p - 1) < p * d + 1 ∧ p * d + 1 = (d + 1) * (p - 1) + (d + 2 - p) := by
    intro hle
    have hmul : (d + 1) * (p - 1) + (d + 1) = (d + 1) * p := by
      calc (d + 1) * (p - 1) + (d + 1) = (d + 1) * ((p - 1) + 1) := by ring
        _ = (d + 1) * p := by rw [Nat.sub_add_cancel (by omega)]
    have hmul2 : (d + 1) * p = p * d + p := by ring
    omega
  exact ⟨hiff, hcard_miss, hnot_full, hfull_succ, hexcess⟩

/-! ## Section 5: Davenport Cyclic-Shift Benchmark & Exact `n = 1` Maximum (M7) -/

/-- Cyclic-shift companion matrix `C_n` of `t^n - 1` over `ZMod p` (`n ≥ 1`). -/
def compCyclic {p : ℕ} (n : ℕ) : Mat p n :=
  fun i j => if i.val = (j.val + 1) % n then 1 else 0

/-- Inverse cyclic-shift matrix `C_n⁻¹` over `ZMod p` (`n ≥ 1`). -/
def compCyclicInv {p : ℕ} (n : ℕ) : Mat p n :=
  fun i j => if j.val = (i.val + 1) % n then 1 else 0

/-- **Main Theorem 7 (`davenport_basis_repetition_and_n1_exact_benchmark`, M7)**:
For ALL primes `p` (`[Fact (Nat.Prime p)]`):
1. For ALL `n ≥ 1`, the cyclic-shift system `(compCyclic n, e_0)` is invertible, controllable,
   has orbit `krylovVec C_n e_0 k = basisVec ⟨k % n, _⟩`, and exact Davenport horizon `n * (p - 1)`:
   `¬ IsFullReach C_n e_0 (n * (p - 1) - 1) ∧ IsFullReach C_n e_0 (n * (p - 1))`;
2. Exact `n = 1` maximum `M(1, p) = p - 1`: every invertible controllable 1D system achieves full
   reachability in `p - 1` steps, and `(1, e_0)` fails at `p - 2` steps. -/
theorem davenport_basis_repetition_and_n1_exact_benchmark {p : ℕ} [Fact (Nat.Prime p)] :
    (∀ (n : ℕ) (hn : 1 ≤ n),
      let C : Mat p n := compCyclic n
      let e0 : Vec p n := basisVec ⟨0, hn⟩
      IsUnit C ∧
      IsControllable C e0 ∧
      (∀ k : ℕ, krylovVec C e0 k = basisVec ⟨k % n, Nat.mod_lt k hn⟩) ∧
      ¬ IsFullReach C e0 (n * (p - 1) - 1) ∧
      IsFullReach C e0 (n * (p - 1))) ∧
    (∀ (A : Mat p 1) (b : Vec p 1),
      IsUnit A → IsControllable A b → IsFullReach A b (p - 1)) ∧
    ¬ IsFullReach (1 : Mat p 1) (basisVec ⟨0, Nat.zero_lt_one⟩) (p - 2) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    let C : Mat p n := compCyclic n
    let Cinv : Mat p n := compCyclicInv n
    let e0 : Vec p n := basisVec ⟨0, hn⟩
    have hC_basis : ∀ j : Fin n, C.mulVec (basisVec j) = basisVec ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ := by
      intro j
      ext i
      simp only [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, C, compCyclic]
      by_cases h : i = ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩
      · subst h; simp
      · have hv : i.val ≠ (j.val + 1) % n := fun hv => h (Fin.ext hv)
        simp [h, hv]
    have hCinv_basis : ∀ j : Fin n,
        Cinv.mulVec (basisVec ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) = basisVec j := by
      intro j
      ext i
      simp only [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Cinv, compCyclicInv]
      have hiff : (j.val + 1) % n = (i.val + 1) % n ↔ i = j := by
        constructor
        · intro h
          apply Fin.ext
          have hi := i.isLt; have hj := j.isLt
          by_cases h1 : j.val + 1 < n <;> by_cases h2 : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
          · have : i.val + 1 = n := by omega
            rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
          · have : j.val + 1 = n := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
          · omega
        · intro h; subst h; rfl
      by_cases h : i = j
      · subst h; simp
      · have hne : (j.val + 1) % n ≠ (i.val + 1) % n := fun h' => h (hiff.mp h')
        simp [h, hne]
    have hmul2 : Cinv * C = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      change Cinv.mulVec (C.mulVec (basisVec j)) = basisVec j
      rw [hC_basis, hCinv_basis]
    have hmul1 : C * Cinv = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      change C.mulVec (Cinv.mulVec (basisVec j)) = basisVec j
      let jprev : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
      have hsucc : (jprev.val + 1) % n = j.val := by
        dsimp [jprev]
        by_cases hj0 : j.val = 0
        · have hlt : n - 1 < n := by omega
          rw [hj0, zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hn, Nat.mod_self]
        · have h1 : (j.val + n - 1) % n = j.val - 1 := by
            have hlt : j.val - 1 < n := by have := j.isLt; omega
            have heq : j.val + n - 1 = (j.val - 1) + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.isLt]
      have hj_eq : j = ⟨(jprev.val + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext hsucc.symm
      rw [hj_eq, hCinv_basis jprev, hC_basis jprev]
    have hunit : IsUnit C := ⟨⟨C, Cinv, hmul1, hmul2⟩, rfl⟩
    have horbit : ∀ k : ℕ, krylovVec C e0 k = basisVec ⟨k % n, Nat.mod_lt k hn⟩ := by
      intro k
      induction k with
      | zero => simp [krylovVec, e0]
      | succ m ih =>
        rw [krylovVec, ih, hC_basis]
        congr 1; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]
    have hctrl : IsControllable C e0 := by
      intro x
      refine ⟨x, ?_⟩
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, horbit]
      have hmod : ∀ j : Fin n, (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j :=
        fun j => Fin.ext (Nat.mod_eq_of_lt j.isLt)
      simp_rw [hmod]
      simp [basisVec, Pi.single_apply]
    have hfull : IsFullReach C e0 (n * (p - 1)) := by
      intro x
      let u : Fin (n * (p - 1)) → Bool := fun t =>
        decide (t.val / n < (x ⟨t.val % n, Nat.mod_lt _ hn⟩).val)
      refine ⟨u, ?_⟩
      let eB : Fin (p - 1) × Fin n ≃ Fin (n * (p - 1)) :=
        { toFun := fun q => ⟨n * q.1.val + q.2.val, by
            have h1 := q.1.isLt; have h2 := q.2.isLt
            calc n * q.1.val + q.2.val < n * q.1.val + n := by omega
              _ = n * (q.1.val + 1) := by ring
              _ ≤ n * (p - 1) := Nat.mul_le_mul_left n h1⟩
          invFun := fun t => (⟨t.val / n, Nat.div_lt_of_lt_mul t.isLt⟩,
            ⟨t.val % n, Nat.mod_lt _ hn⟩)
          left_inv := fun q => by
            ext
            · dsimp; rw [Nat.mul_add_div hn, Nat.div_eq_of_lt q.2.isLt, add_zero]
            · dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
          right_inv := fun t => by ext; dsimp; exact Nat.div_add_mod t.val n }
      ext i
      dsimp only [binarySum]
      rw [Finset.sum_apply, ← Equiv.sum_comp eB, Fintype.sum_prod_type_right]
      have hterm : ∀ j : Fin n,
          (∑ r : Fin (p - 1), (if u (eB (r, j)) then krylovVec C e0 (eB (r, j)).val else 0) i) =
          if j = i then x i else 0 := by
        intro j
        have hdiv : ∀ r : Fin (p - 1), (eB (r, j)).val / n = r.val := fun r => by
          change (n * r.val + j.val) / n = r.val
          rw [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : ∀ r : Fin (p - 1), (eB (r, j)).val % n = j.val := fun r => by
          change (n * r.val + j.val) % n = j.val
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          have h1 : ∀ r : Fin (p - 1),
              (if u (eB (r, j)) then krylovVec C e0 (eB (r, j)).val else 0) j =
              if r.val < (x j).val then (1 : ZMod p) else 0 := by
            intro r
            have hk : krylovVec C e0 (eB (r, j)).val = basisVec j := by
              rw [horbit]; congr 1; exact Fin.ext (hmod r)
            have hu : u (eB (r, j)) = decide (r.val < (x j).val) := by
              dsimp only [u]
              have hfin : (⟨(eB (r, j)).val % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext (hmod r)
              rw [hdiv r, hfin]
            rw [hk, hu]
            simp only [decide_eq_true_eq]
            split_ifs <;> simp [basisVec]
          simp_rw [h1]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter fun r : Fin (p - 1) => r.val < (x j).val).card = (x j).val := by
            have hle : (x j).val ≤ p - 1 := by have := (x j).val_lt; omega
            have hbij : (Finset.univ : Finset (Fin (x j).val)).card =
                (Finset.univ.filter fun r : Fin (p - 1) => r.val < (x j).val).card := by
              refine Finset.card_bij (fun k _ => ⟨k.val, lt_of_lt_of_le k.isLt hle⟩) ?_ ?_ ?_
              · intro k _; simp [k.isLt]
              · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                exact ⟨⟨r.val, hr⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          rw [hcard, ZMod.natCast_zmod_val]
        · simp only [hji, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hk : krylovVec C e0 (eB (r, j)).val = basisVec j := by
            rw [horbit]; congr 1; exact Fin.ext (hmod r)
          rw [hk]
          split_ifs
          · simp [basisVec, Ne.symm hji]
          · rfl
      simp_rw [hterm]
      simp
    have hnot_full : ¬ IsFullReach C e0 (n * (p - 1) - 1) := by
      intro hfull
      let jLast : Fin n := ⟨n - 1, by omega⟩
      let target : Vec p n := fun _ => (-1 : ZMod p)
      rcases hfull target with ⟨u, hu⟩
      have hcoord := congrFun hu jLast
      dsimp only [binarySum, target] at hcoord
      rw [Finset.sum_apply] at hcoord
      -- Count how many `t : Fin (n * (p - 1) - 1)` satisfy `u t = true ∧ t.val % n = n - 1`
      have hterm : ∀ t : Fin (n * (p - 1) - 1),
          (if u t then krylovVec C e0 t.val else 0) jLast =
          if u t = true ∧ t.val % n = n - 1 then (1 : ZMod p) else 0 := by
        intro t
        rw [horbit]
        by_cases hut : u t = true
        · simp only [hut, true_and, ↓reduceIte, basisVec, Pi.single_apply]
          by_cases hm : t.val % n = n - 1
          · have hfin : jLast = ⟨t.val % n, Nat.mod_lt t.val hn⟩ := Fin.ext hm.symm
            simp [hm, hfin]
          · have hfin : jLast ≠ ⟨t.val % n, Nat.mod_lt t.val hn⟩ := fun h => hm (congrArg Fin.val h).symm
            simp [hm, hfin]
        · simp [hut]
      simp_rw [hterm] at hcoord
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hcoord
      set cnt := (Finset.univ.filter fun t : Fin (n * (p - 1) - 1) => u t = true ∧ t.val % n = n - 1).card
      have hcnt_le : cnt ≤ p - 2 := by
        have hsub : (Finset.univ.filter fun t : Fin (n * (p - 1) - 1) => u t = true ∧ t.val % n = n - 1) ⊆
            (Finset.univ.filter fun t : Fin (n * (p - 1) - 1) => t.val % n = n - 1) := by
          intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
        have hinj : (Finset.univ.filter fun t : Fin (n * (p - 1) - 1) => t.val % n = n - 1).card ≤ p - 2 := by
          have hcard_le : (Finset.univ.filter fun t : Fin (n * (p - 1) - 1) => t.val % n = n - 1).card ≤
              (Finset.range (p - 2)).card := by
            refine Finset.card_le_card_of_injOn (fun t => t.val / n) ?_ ?_
            · intro t ht
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [Finset.mem_coe, Finset.mem_range]
              have hdiv := Nat.div_add_mod t.val n
              have htlt := t.isLt
              have hmul : n * (p - 1) = n * (p - 2) + n := by
                have hp12 : p - 1 = (p - 2) + 1 := by omega
                rw [hp12, Nat.mul_add, Nat.mul_one]
              have hlt_mul : n * (t.val / n) < n * (p - 2) := by omega
              exact Nat.lt_of_mul_lt_mul_left hlt_mul
            · intro a ha b hb heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              apply Fin.ext
              have h1 := Nat.div_add_mod a.val n
              have h2 := Nat.div_add_mod b.val n
              dsimp at heq
              rw [ha, heq] at h1
              rw [hb] at h2
              omega
          simpa only [Finset.card_range] using hcard_le
        exact le_trans (Finset.card_le_card hsub) hinj
      have hneg1 : ((-1 : ZMod p)).val = p - 1 := by
        have h1 : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
          have hp1 : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp_prime.pos
          have hcast : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, hp1, ZMod.natCast_self]
          simp only [Nat.cast_one] at hcast
          exact eq_neg_of_add_eq_zero_left hcast |>.symm
        rw [h1, ZMod.val_natCast_of_lt (by omega)]
      have hval := congrArg ZMod.val hcoord
      rw [ZMod.val_natCast_of_lt (by omega), hneg1] at hval
      omega
    exact ⟨hunit, hctrl, horbit, hnot_full, hfull⟩
  · intro A b hunit hctrl
    have h := (binary_kneser_stabilizer_and_krylov_upper_bound (p := p) (n := 1) le_rfl).2
      A b hctrl hunit (p - 1) (by simp)
    simpa using h
  · intro hfull
    rcases hfull (fun _ => (-1 : ZMod p)) with ⟨u, hu⟩
    have h0 := congrFun hu ⟨0, Nat.zero_lt_one⟩
    dsimp only [binarySum] at h0
    rw [Finset.sum_apply] at h0
    have hterm : ∀ t : Fin (p - 2),
        (if u t then krylovVec (1 : Mat p 1) (basisVec ⟨0, Nat.zero_lt_one⟩) t.val else 0) ⟨0, Nat.zero_lt_one⟩ =
        if u t then (1 : ZMod p) else 0 := by
      intro t
      rw [krylovVec_eq_pow_mulVec, one_pow, Matrix.one_mulVec]
      split_ifs <;> simp [basisVec]
    simp_rw [hterm] at h0
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    have hcnt : (Finset.univ.filter fun t : Fin (p - 2) => u t = true).card ≤ p - 2 := by
      calc (Finset.univ.filter fun t : Fin (p - 2) => u t = true).card
          ≤ (Finset.univ : Finset (Fin (p - 2))).card := Finset.card_filter_le _ _
        _ = p - 2 := Fintype.card_fin (p - 2)
    have hneg1 : ((-1 : ZMod p)).val = p - 1 := by
      have hp1 : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp_prime.pos
      have hcast : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hp1, ZMod.natCast_self]
      simp only [Nat.cast_one] at hcast
      rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast_of_lt (by omega)]
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), hneg1] at hval
    omega

/-! ## Section 6: Sound-and-Complete In-Kernel DP Evaluator & `(2,3)`/`(3,3)` Classification (M8) -/

/-- General companion matrix of `t^n + c_{n-1} t^{n-1} + ... + c_1 t + c_0` over `ZMod p`. -/
def compMat {p n : ℕ} (c : Fin n → ZMod p) : Mat p n :=
  fun i j =>
    if j.val + 1 < n then
      if i.val = j.val + 1 then 1 else 0
    else
      -(c i)

/-- Radix-`p` encoding `Vec p n → Fin (p ^ n)` for `p ≥ 1`. -/
def encodeVec {p : ℕ} [NeZero p] : {n : ℕ} → Vec p n → Fin (p ^ n)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, v =>
    let rest := encodeVec (fun i : Fin m => v i.castSucc)
    let last := (v ⟨m, Nat.lt_succ_self m⟩).val
    ⟨rest.val + p ^ m * last, by
      have h1 := rest.isLt
      have h2 : last < p := (v ⟨m, Nat.lt_succ_self m⟩).val_lt
      have h3 : p ^ m * (last + 1) ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) h2
      have h4 : p ^ (m + 1) = p ^ m * p := pow_succ p m
      calc rest.val + p ^ m * last < p ^ m + p ^ m * last := by omega
        _ = p ^ m * (last + 1) := by ring
        _ ≤ p ^ m * p := h3
        _ = p ^ (m + 1) := h4.symm⟩

/-- Radix-`p` decoding `Fin (p ^ n) → Vec p n` for `p ≥ 1`. -/
def decodeVec {p : ℕ} [NeZero p] : {n : ℕ} → Fin (p ^ n) → Vec p n
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, idx =>
    let q : ZMod p := ((idx.val / p ^ m : ℕ) : ZMod p)
    let r : Fin (p ^ m) := ⟨idx.val % p ^ m, Nat.mod_lt _ (pow_pos (NeZero.pos p) m)⟩
    fun i => if h : i.val < m then decodeVec r ⟨i.val, h⟩ else q

lemma decode_encode {p : ℕ} [NeZero p] : ∀ {n : ℕ} (v : Vec p n), decodeVec (encodeVec v) = v := by
  intro n
  induction n with
  | zero => intro v; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro v; funext i
    dsimp only [decodeVec, encodeVec]
    have hpm : 0 < p ^ m := pow_pos (NeZero.pos p) m
    have hrest : (encodeVec (fun j : Fin m => v j.castSucc)).val < p ^ m :=
      (encodeVec (fun j : Fin m => v j.castSucc)).isLt
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      have hmod : ((encodeVec (fun j : Fin m => v j.castSucc)).val +
          p ^ m * (v ⟨m, Nat.lt_succ_self m⟩).val) % p ^ m =
          (encodeVec (fun j : Fin m => v j.castSucc)).val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrest]
      have hr : (⟨((encodeVec (fun j : Fin m => v j.castSucc)).val +
          p ^ m * (v ⟨m, Nat.lt_succ_self m⟩).val) % p ^ m, Nat.mod_lt _ hpm⟩ : Fin (p ^ m)) =
          encodeVec (fun j : Fin m => v j.castSucc) := Fin.ext hmod
      rw [hr, ih]
      rfl
    · simp only [hi, ↓reduceDIte]
      have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hieq, Nat.add_mul_div_left _ _ hpm, Nat.div_eq_of_lt hrest, zero_add,
        ZMod.natCast_zmod_val]

lemma encode_decode {p : ℕ} [NeZero p] : ∀ {n : ℕ} (idx : Fin (p ^ n)), encodeVec (decodeVec idx) = idx := by
  intro n
  induction n with
  | zero =>
    intro idx; apply Fin.ext; dsimp only [encodeVec]
    have := idx.isLt; simp only [pow_zero] at this; omega
  | succ m ih =>
    intro idx; apply Fin.ext
    dsimp only [encodeVec, decodeVec]
    have hpm : 0 < p ^ m := pow_pos (NeZero.pos p) m
    have hcongr : (fun i : Fin m => if h : i.castSucc.val < m then
        decodeVec (⟨idx.val % p ^ m, Nat.mod_lt _ hpm⟩ : Fin (p ^ m)) ⟨i.castSucc.val, h⟩
        else ((idx.val / p ^ m : ℕ) : ZMod p)) =
        decodeVec (⟨idx.val % p ^ m, Nat.mod_lt _ hpm⟩ : Fin (p ^ m)) := by
      funext i; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    rw [hcongr, ih]
    have hnot : ¬ m < m := Nat.lt_irrefl m
    simp only [hnot, ↓reduceDIte]
    have hqlt : idx.val / p ^ m < p := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact idx.isLt)
    rw [ZMod.val_natCast_of_lt hqlt, add_comm]
    exact Nat.div_add_mod idx.val (p ^ m)

/-- Purely structural (quotient-free) dot product for fast kernel `decide` evaluation. -/
def fastDot {p : ℕ} : {n : ℕ} → Vec p n → Vec p n → ZMod p
  | 0, _, _ => 0
  | m + 1, u, v =>
    fastDot (fun j : Fin m => u j.castSucc) (fun j : Fin m => v j.castSucc) +
      u ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩

lemma fastDot_eq_dotProduct {p : ℕ} : ∀ {n : ℕ} (u v : Vec p n), fastDot u v = dotProduct u v := by
  intro n
  induction n with
  | zero => intro u v; simp [fastDot, dotProduct]
  | succ m ih =>
    intro u v
    dsimp only [fastDot, dotProduct]
    rw [Fin.sum_univ_castSucc, ih]
    rfl

/-- Fast kernel-computable matrix-vector product. -/
def fastMulVec {p n : ℕ} (A : Mat p n) (v : Vec p n) : Vec p n :=
  fun i => fastDot (A i) v

lemma fastMulVec_eq_mulVec {p n : ℕ} (A : Mat p n) (v : Vec p n) : fastMulVec A v = A.mulVec v := by
  ext i; exact fastDot_eq_dotProduct (A i) v

/-- Fast kernel-computable Krylov orbit `A^k b`. -/
def fastKrylovVec {p n : ℕ} (A : Mat p n) (b : Vec p n) : ℕ → Vec p n
  | 0 => b
  | k + 1 => fastMulVec A (fastKrylovVec A b k)

lemma fastKrylovVec_eq_krylovVec {p n : ℕ} (A : Mat p n) (b : Vec p n) (k : ℕ) :
    fastKrylovVec A b k = krylovVec A b k := by
  induction k with
  | zero => rfl
  | succ m ih => rw [fastKrylovVec, krylovVec, ih, fastMulVec_eq_mulVec]

/-- Sound-and-complete dynamic-programming evaluator of `R_T(A, b; {0, 1})` as a `List Bool` of
length `p ^ n` indexed by `encodeVec`. Runs in `O(T · p^n)` inside the Lean 4 kernel via pure
`decide` reduction. -/
def reachVecList {p n : ℕ} [NeZero p] (A : Mat p n) (b : Vec p n) : ℕ → List Bool
  | 0 => List.ofFn fun idx : Fin (p ^ n) => decide (idx.val = 0)
  | T + 1 =>
    let prev := reachVecList A b T
    let v := fastKrylovVec A b T
    List.ofFn fun idx : Fin (p ^ n) =>
      prev[idx.val]?.getD false ||
      prev[(encodeVec (decodeVec idx - v)).val]?.getD false

/-- Soundness & completeness of `reachVecList`: entry `encodeVec x` is `true` iff `Reachable A b T x`. -/
lemma reachVecList_iff {p n : ℕ} [NeZero p] (A : Mat p n) (b : Vec p n) :
    ∀ (T : ℕ) (x : Vec p n),
      (reachVecList A b T)[(encodeVec x).val]?.getD false = true ↔ Reachable A b T x := by
  intro T
  induction T with
  | zero =>
    intro x
    dsimp only [reachVecList]
    rw [List.getElem?_ofFn]
    have hlt : (encodeVec x).val < p ^ n := (encodeVec x).isLt
    simp only [hlt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
    have hzero_enc : (encodeVec (0 : Vec p n)).val = 0 := by
      have hrec : ∀ (k : ℕ) (v : Vec p k), (∀ i, v i = 0) → (encodeVec v).val = 0 := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro v hv
          dsimp only [encodeVec]
          rw [hv ⟨m, Nat.lt_succ_self m⟩, ZMod.val_zero, mul_zero, add_zero]
          exact ihm (fun j => v j.castSucc) (fun j => hv j.castSucc)
      exact hrec n 0 (fun _ => rfl)
    constructor
    · intro h0
      have heq : encodeVec x = encodeVec (0 : Vec p n) := Fin.ext (h0.trans hzero_enc.symm)
      have hx0 : x = 0 := by
        have h := congrArg decodeVec heq
        rwa [decode_encode, decode_encode] at h
      exact ⟨fun t => Fin.elim0 t, by simp [binarySum, hx0]⟩
    · rintro ⟨u, hu⟩
      have hx0 : x = 0 := by simpa [binarySum] using hu.symm
      rw [hx0]; exact hzero_enc
  | succ k ih =>
    intro x
    dsimp only [reachVecList]
    rw [List.getElem?_ofFn]
    have hlt : (encodeVec x).val < p ^ n := (encodeVec x).isLt
    simp only [hlt, ↓reduceDIte, Option.getD_some, Bool.or_eq_true]
    rw [decode_encode, fastKrylovVec_eq_krylovVec, ih x, ih (x - krylovVec A b k)]
    constructor
    · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · refine ⟨Fin.snoc u false, ?_⟩
        dsimp only [binarySum]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero,
          Fin.val_castSucc]
        exact hu
      · refine ⟨Fin.snoc u true, ?_⟩
        dsimp only [binarySum]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
        change binarySum A b k u + krylovVec A b k = x
        rw [hu, sub_add_cancel]
    · rintro ⟨u, hu⟩
      dsimp only [binarySum] at hu
      rw [Fin.sum_univ_castSucc] at hu
      cases huk : u (Fin.last k)
      · left
        simp only [huk, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_castSucc] at hu
        exact ⟨fun j => u j.castSucc, hu⟩
      · right
        simp only [huk, ↓reduceIte, Fin.val_castSucc, Fin.val_last] at hu
        refine ⟨fun j => u j.castSucc, ?_⟩
        rw [← hu, add_sub_cancel_right]
        rfl

/-- Full reachability holds iff every entry in `reachVecList` is `true`. -/
lemma isFullReach_iff_reachVecList {p n : ℕ} [NeZero p] (A : Mat p n) (b : Vec p n) (T : ℕ) :
    IsFullReach A b T ↔ (reachVecList A b T).all id = true := by
  have hlen : (reachVecList A b T).length = p ^ n := by
    cases T <;> simp only [reachVecList, List.length_ofFn]
  constructor
  · intro hfull
    rw [List.all_eq_true]
    intro bv hmem
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
    have hlt : idx < p ^ n := by omega
    have hreach : Reachable A b T (decodeVec ⟨idx, hlt⟩) := hfull _
    have htrue := (reachVecList_iff A b T (decodeVec ⟨idx, hlt⟩)).mpr hreach
    rw [encode_decode] at htrue
    have hget : (reachVecList A b T)[idx]? = some (reachVecList A b T)[idx] := List.getElem?_eq_getElem hidx
    rw [hget] at htrue; exact htrue
  · intro hall x
    rw [List.all_eq_true] at hall
    rw [← reachVecList_iff A b T x]
    have hlt : (encodeVec x).val < (reachVecList A b T).length := by rw [hlen]; exact (encodeVec x).isLt
    have hget : (reachVecList A b T)[(encodeVec x).val]? = some (reachVecList A b T)[(encodeVec x).val] :=
      List.getElem?_eq_getElem hlt
    rw [hget]; exact hall _ (List.getElem_mem hlt)

/-- 2D companion matrix over `ZMod 3` for `t^2 + c1 * t + c0`. -/
def compMat2F3 (c0 c1 : ZMod 3) : Mat 3 2 :=
  compMat (fun i => if i.val = 0 then c0 else c1)

/-- 3D companion matrix over `ZMod 3` for `t^3 + c2 * t^2 + c1 * t + c0`. -/
def compMat3F3 (c0 c1 c2 : ZMod 3) : Mat 3 3 :=
  compMat (fun i => if i.val = 0 then c0 else if i.val = 1 then c1 else c2)

/-- Exact predicate for the `6` horizon-`7` nonsingular cubic companion polynomials over `ZMod 3`. -/
def isMaxPoly3F3 (c0 c1 c2 : ZMod 3) : Bool :=
  (c0 == 1 && c1 == 0 && c2 == 2) ||
  (c0 == 1 && c1 == 2 && c2 == 0) ||
  (c0 == 1 && c1 == 2 && c2 == 2) ||
  (c0 == 2 && c1 == 0 && c2 == 1) ||
  (c0 == 2 && c1 == 2 && c2 == 0) ||
  (c0 == 2 && c1 == 2 && c2 == 1)

/-- **Main Theorem 8 (`exceptional_2_3_exhaustive_classification`, M8 part 1)**:
Exhaustive in-kernel classification (pure kernel `decide`) of all companion matrices `compMat2F3 c0 c1`
(`c0 ≠ 0`) with `e_0` over `(ZMod 3)^2` (lifted to all invertible controllable pairs `(A, b)` with
exact companion counts `6 = 4 + 2` in `exact_minimax_2_3_and_3_3`, Section 9):
1. Every `compMat2F3 c0 c1` (`c0 ≠ 0`) reaches `(ZMod 3)^2` in `T = 5` steps;
2. Full reachability at `T = 4` holds iff `¬ (c0 = 2 ∧ (c1 = 1 ∨ c1 = 2))`;
3. `compMat2F3 2 1` misses `(2, 1)` at `T = 4`, and `compMat2F3 2 2` misses `(0, 2)` at `T = 4`. -/
theorem exceptional_2_3_exhaustive_classification :
    let e0 : Vec 3 2 := basisVec ⟨0, by omega⟩
    (∀ (c0 c1 : ZMod 3), c0 ≠ 0 → IsFullReach (compMat2F3 c0 c1) e0 5) ∧
    (∀ (c0 c1 : ZMod 3), c0 ≠ 0 →
      (IsFullReach (compMat2F3 c0 c1) e0 4 ↔ ¬ (c0 = 2 ∧ (c1 = 1 ∨ c1 = 2)))) ∧
    ¬ Reachable (compMat2F3 2 1) e0 4 (fun i => if i.val = 0 then (2 : ZMod 3) else 1) ∧
    ¬ Reachable (compMat2F3 2 2) e0 4 (fun i => if i.val = 0 then (0 : ZMod 3) else 2) := by
  dsimp only
  let e0 : Vec 3 2 := basisVec ⟨0, by omega⟩
  have h5_dec : ∀ (c0 c1 : ZMod 3), c0 ≠ 0 →
      (reachVecList (compMat2F3 c0 c1) e0 5).all id = true := by
    decide
  have h4_dec : ∀ (c0 c1 : ZMod 3), c0 ≠ 0 →
      ((reachVecList (compMat2F3 c0 c1) e0 4).all id = true ↔ ¬ (c0 = 2 ∧ (c1 = 1 ∨ c1 = 2))) := by
    decide
  have hm1_dec : (reachVecList (compMat2F3 2 1) e0 4)[(encodeVec (fun i : Fin 2 =>
      if i.val = 0 then (2 : ZMod 3) else 1)).val]?.getD false = false := by
    decide
  have hm2_dec : (reachVecList (compMat2F3 2 2) e0 4)[(encodeVec (fun i : Fin 2 =>
      if i.val = 0 then (0 : ZMod 3) else 2)).val]?.getD false = false := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c0 c1 hc0; exact (isFullReach_iff_reachVecList _ _ 5).mpr (h5_dec c0 c1 hc0)
  · intro c0 c1 hc0; rw [isFullReach_iff_reachVecList _ _ 4]; exact h4_dec c0 c1 hc0
  · intro hreach
    have h1 := (reachVecList_iff _ _ 4 _).mpr hreach
    rw [hm1_dec] at h1; exact Bool.false_ne_true h1
  · intro hreach
    have h1 := (reachVecList_iff _ _ 4 _).mpr hreach
    rw [hm2_dec] at h1; exact Bool.false_ne_true h1

/-- **Main Theorem 9 (`concrete_super_davenport_witnesses_3_3_to_5_5`, M8 part 2)**:
1. **Exhaustive `(3, 3)` Companion Classification** (lifted to all invertible controllable pairs `(A, b)`
   with total companion count `18` and `compMat3F3 1 2 2 = compNilBlock 2` in `exact_minimax_2_3_and_3_3`,
   Section 9): across all `compMat3F3 c0 c1 c2` (`c0 ≠ 0`) over `(ZMod 3)^3`, every matrix reaches in
   `T = 7` steps, `12` (`isMaxPoly3F3 = false`) reach in `T = 6`, and `6` (`isMaxPoly3F3 = true`)
   achieve exact horizon `T = 7`;
2. **Higher-Prime Super-Davenport Witnesses** (direct instantiations of Theorem 6):
   - `(n = 5, p = 5)`: exact horizon `21 > 20`, missed-set cardinality `4`;
   - `(n = 6, p = 5)`: exact horizon `26 > 24`, missed-set cardinality `4`;
   - `(n = 7, p = 7)`: exact horizon `43 > 42`, missed-set cardinality `6`. -/
theorem concrete_super_davenport_witnesses_3_3_to_5_5 :
    let e0_3 : Vec 3 3 := basisVec ⟨0, by omega⟩
    (∀ (c0 c1 c2 : ZMod 3), c0 ≠ 0 → IsFullReach (compMat3F3 c0 c1 c2) e0_3 7) ∧
    (∀ (c0 c1 c2 : ZMod 3), c0 ≠ 0 →
      (IsFullReach (compMat3F3 c0 c1 c2) e0_3 6 ↔ isMaxPoly3F3 c0 c1 c2 = false)) ∧
    ((Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ isMaxPoly3F3 c.1 c.2.1 c.2.2 = false).card = 12 ∧
     (Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ isMaxPoly3F3 c.1 c.2.1 c.2.2 = true).card = 6) ∧
    -- `(n = 5, p = 5)` (`d = 4`): exact horizon `21 > 20`, missed card `4`
    (¬ IsFullReach (compNilBlock (p := 5) 4) (basisVec ⟨0, by omega⟩) 20 ∧
      IsFullReach (compNilBlock (p := 5) 4) (basisVec ⟨0, by omega⟩) 21 ∧
      (Finset.univ.filter (fun x : Vec 5 5 => IsMissedAtPD 4 x)).card = 4) ∧
    -- `(n = 6, p = 5)` (`d = 5`): exact horizon `26 > 24`, missed card `4`
    (¬ IsFullReach (compNilBlock (p := 5) 5) (basisVec ⟨0, by omega⟩) 25 ∧
      IsFullReach (compNilBlock (p := 5) 5) (basisVec ⟨0, by omega⟩) 26 ∧
      (Finset.univ.filter (fun x : Vec 5 6 => IsMissedAtPD 5 x)).card = 4) ∧
    -- `(n = 7, p = 7)` (`d = 6`): exact horizon `43 > 42`, missed card `6`
    (¬ IsFullReach (compNilBlock (p := 7) 6) (basisVec ⟨0, by omega⟩) 42 ∧
      IsFullReach (compNilBlock (p := 7) 6) (basisVec ⟨0, by omega⟩) 43 ∧
      (Finset.univ.filter (fun x : Vec 7 7 => IsMissedAtPD 6 x)).card = 6) := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e0_3 : Vec 3 3 := basisVec ⟨0, by omega⟩
  have h7_dec : ∀ (c0 c1 c2 : ZMod 3), c0 ≠ 0 →
      (reachVecList (compMat3F3 c0 c1 c2) e0_3 7).all id = true := by
    decide
  have h6_dec : ∀ (c0 c1 c2 : ZMod 3), c0 ≠ 0 →
      ((reachVecList (compMat3F3 c0 c1 c2) e0_3 6).all id = true ↔ isMaxPoly3F3 c0 c1 c2 = false) := by
    decide
  have hcounts :
      (Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ isMaxPoly3F3 c.1 c.2.1 c.2.2 = false).card = 12 ∧
      (Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ isMaxPoly3F3 c.1 c.2.1 c.2.2 = true).card = 6 := by
    decide
  have h5_4 := (subset_translate_surjectivity_and_exact_super_davenport_horizon (p := 5)).2 (by omega) 4 (by omega)
  have h5_5 := (subset_translate_surjectivity_and_exact_super_davenport_horizon (p := 5)).2 (by omega) 5 (by omega)
  have h7_6 := (subset_translate_surjectivity_and_exact_super_davenport_horizon (p := 7)).2 (by omega) 6 (by omega)
  refine ⟨?_, ?_, hcounts, ⟨h5_4.2.2.1, h5_4.2.2.2.1, h5_4.2.1⟩,
    ⟨h5_5.2.2.1, h5_5.2.2.2.1, h5_5.2.1⟩, ⟨h7_6.2.2.1, h7_6.2.2.2.1, h7_6.2.1⟩⟩
  · intro c0 c1 c2 hc0; exact (isFullReach_iff_reachVecList _ _ 7).mpr (h7_dec c0 c1 c2 hc0)
  · intro c0 c1 c2 hc0; rw [isFullReach_iff_reachVecList _ _ 6]; exact h6_dec c0 c1 c2 hc0

/-! ## Section 7: Three Universal Sharp Failure Boundaries (M9) -/

/-- Singular nilpotent Jordan shift matrix `J_n` over `ZMod p`: subdiagonal `1`s, last column `0`. -/
def nilShiftMat {p : ℕ} (n : ℕ) : Mat p n :=
  fun i j => if i.val = j.val + 1 then 1 else 0

/-- Multi-input binary reachability with `m` identical `b`-input channels over horizon `T`. -/
def ReachableMulti {p n : ℕ} (A : Mat p n) (b : Vec p n) (m T : ℕ) (x : Vec p n) : Prop :=
  ∃ u : Fin T → Fin m → Bool,
    (∑ t : Fin T, ∑ ch : Fin m, if u t ch then krylovVec A b t.val else 0) = x

lemma nilShiftMat_krylov {p n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, krylovVec (nilShiftMat (p := p) n) (basisVec ⟨0, hn⟩) k =
      if hk : k < n then basisVec ⟨k, hk⟩ else 0 := by
  intro k
  induction k with
  | zero =>
    have h0 : 0 < n := by omega
    simp [krylovVec, h0]
  | succ m ih =>
    rw [krylovVec, ih]
    by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      by_cases hm1 : m + 1 < n
      · simp only [hm1, ↓reduceDIte]
        ext i
        simp only [Matrix.mulVec, dotProduct, nilShiftMat, basisVec, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hi : i = ⟨m + 1, hm1⟩
        · subst hi; simp
        · have hne : i.val ≠ m + 1 := fun h => hi (Fin.ext h)
          simp [hi, hne]
      · simp only [hm1, ↓reduceDIte]
        ext i
        simp only [Matrix.mulVec, dotProduct, nilShiftMat, basisVec, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
        have hne : i.val ≠ m + 1 := by have := i.isLt; omega
        simp [hne]
    · have hnot : ¬ m + 1 < n := by omega
      simp [hm, hnot]

/-- **Main Theorem 10 (`three_sharp_failure_boundaries`, M9)**:
All three universal sharp failure boundaries:
1. **Odd-Prime Singular Shift `J_n`**: For all odd primes `3 ≤ p` and `2 ≤ n`, `(J_n, e_0)` is
   Kalman controllable, yet for ALL `T`, `|R_T| ≤ 2 * p^(n-1) < p^n` and `¬ IsFullReach J_n e_0 T`;
2. **Characteristic-2 Collapse**: Over `ZMod 2`, the same singular matrix `J_n` achieves full
   binary reachability `IsFullReach J_n e_0 n` in `n` steps for ALL `n ≥ 1`;
3. **Multi-Input Cokernel Bypass Threshold on `J_2`**: Over every odd prime `3 ≤ p`, `m = p - 1`
   parallel `e_0` binary channels reach all of `(ZMod p)^2` in `T = 2` steps, whereas `m = p - 2`
   channels NEVER reach `(-1, 0)` at ANY horizon `T : ℕ`. -/
theorem three_sharp_failure_boundaries :
    -- (1) Odd-prime singular shift J_n permanently unreachable
    (∀ {p n : ℕ} [Fact (Nat.Prime p)], 3 ≤ p → (hn2 : 2 ≤ n) →
      let J : Mat p n := nilShiftMat n
      let e0 : Vec p n := basisVec ⟨0, by omega⟩
      IsControllable J e0 ∧
      (∀ T : ℕ, (Finset.univ.filter (fun x => Reachable J e0 T x)).card ≤ 2 * p ^ (n - 1) ∧
        2 * p ^ (n - 1) < p ^ n) ∧
      (∀ T : ℕ, ¬ IsFullReach J e0 T)) ∧
    -- (2) Characteristic-2 collapse: singular J_n reaches F_2^n in n steps
    (∀ (n : ℕ) (hn : 1 ≤ n),
      IsFullReach (nilShiftMat (p := 2) n) (basisVec ⟨0, hn⟩) n) ∧
    -- (3) Multi-input cokernel bypass threshold m = p - 1 vs m = p - 2 on J_2
    (∀ {p : ℕ} [Fact (Nat.Prime p)], 3 ≤ p →
      let J2 : Mat p 2 := nilShiftMat 2
      let e0 : Vec p 2 := basisVec (0 : Fin 2)
      (∀ x : Vec p 2, ReachableMulti J2 e0 (p - 1) 2 x) ∧
      (∀ T : ℕ, ¬ ReachableMulti J2 e0 (p - 2) T (fun i => if i.val = 0 then (-1 : ZMod p) else 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p n _ hp3 hn2
    dsimp only
    let J : Mat p n := nilShiftMat n
    let e0 : Vec p n := basisVec ⟨0, by omega⟩
    have hctrl : IsControllable J e0 := by
      intro x
      refine ⟨x, ?_⟩
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hk : ∀ j : Fin n, krylovVec J e0 j.val = basisVec j := fun j => by
        rw [nilShiftMat_krylov (by omega)]
        simp [j.isLt]
      simp_rw [hk]
      simp [basisVec, Pi.single_apply]
    have hwA : Matrix.vecMul e0 J = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, e0, basisVec, J, nilShiftMat, Pi.zero_apply,
        mul_ite, mul_one, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · have hne : x ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hx; dsimp at hx; omega
        simp [hne]
      · rfl
    have hwb : dotProduct e0 e0 ≠ 0 := by
      have h1 : dotProduct e0 e0 = (1 : ZMod p) := by
        simp [dotProduct, e0, basisVec, Pi.single_apply]
      rw [h1]; exact one_ne_zero
    have h2 := binary_reachability_invertibility_dichotomy.1 hp3 (by omega) J e0 e0 hwA hwb
    exact ⟨hctrl, fun T => ⟨(h2 T).2.1, (h2 T).2.2.1⟩, fun T => (h2 T).2.2.2⟩
  · intro n hn x
    refine ⟨fun j => decide (x j = 1), ?_⟩
    ext i
    dsimp only [binarySum]
    rw [Finset.sum_apply]
    have hk : ∀ j : Fin n, krylovVec (nilShiftMat (p := 2) n) (basisVec ⟨0, hn⟩) j.val = basisVec j := fun j => by
      rw [nilShiftMat_krylov hn, dite_eq_left j.isLt]
    simp_rw [hk]
    have hterm : ∀ j : Fin n,
        (if decide (x j = 1) = true then basisVec (p := 2) j else 0) i =
        if j = i then x i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, decide_eq_true_eq]
        have hx01 : x j = 0 ∨ x j = 1 := by
          have hlt := (x j).val_lt
          have hval : (x j).val = 0 ∨ (x j).val = 1 := by omega
          rcases hval with h0 | h1
          · left; rw [← ZMod.natCast_zmod_val (x j), h0]; rfl
          · right; rw [← ZMod.natCast_zmod_val (x j), h1]; rfl
        rcases hx01 with hx0 | hx1
        · simp [hx0]
        · simp [basisVec, hx1]
      · simp only [hji, ↓reduceIte]
        split_ifs
        · simp [basisVec, Ne.symm hji]
        · rfl
    simp_rw [hterm]
    simp
  · intro p _ hp3
    dsimp only
    have hp_prime : Nat.Prime p := Fact.out
    have hk0 : krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 0 = basisVec (0 : Fin 2) := rfl
    have hk1 : krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 1 = basisVec (1 : Fin 2) := by
      have h := nilShiftMat_krylov (p := p) (n := 2) (by omega) 1
      simpa using h
    have hk_ge2 : ∀ t : ℕ, 2 ≤ t → krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) t = 0 := by
      intro t ht
      have h := nilShiftMat_krylov (p := p) (n := 2) (by omega) t
      have hnot : ¬ t < 2 := by omega
      simpa [hnot] using h
    constructor
    · intro x
      let u : Fin 2 → Fin (p - 1) → Bool := fun t ch => decide (ch.val < (x t).val)
      refine ⟨u, ?_⟩
      ext i
      rw [Finset.sum_apply, Fin.sum_univ_two]
      simp only [Finset.sum_apply, Fin.val_zero, Fin.val_one]
      have hcount_lt : ∀ a : ZMod p,
          (∑ ch : Fin (p - 1), if decide (ch.val < a.val) = true then (1 : ZMod p) else 0) = a := by
        intro a
        simp only [decide_eq_true_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle : a.val ≤ p - 1 := by have := a.val_lt; omega
        have hbij : (Finset.univ : Finset (Fin a.val)).card =
            (Finset.univ.filter fun ch : Fin (p - 1) => ch.val < a.val).card := by
          refine Finset.card_bij (fun k _ => ⟨k.val, lt_of_lt_of_le k.isLt hle⟩) ?_ ?_ ?_
          · intro k _; simp [k.isLt]
          · intro a1 _ a2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro ch hch
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hch
            exact ⟨⟨ch.val, hch⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [← hbij, Finset.card_univ, Fintype.card_fin, ZMod.natCast_zmod_val]
      fin_cases i
      · change (∑ ch : Fin (p - 1),
            (if u 0 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 0 else 0) 0) +
          (∑ ch : Fin (p - 1),
            (if u 1 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 1 else 0) 0) = x 0
        rw [hk0, hk1]
        have h0 : (∑ ch : Fin (p - 1),
            (if u 0 ch = true then basisVec (p := p) (0 : Fin 2) else 0) 0) = x 0 := by
          have hrew : ∀ ch : Fin (p - 1),
              (if u 0 ch = true then basisVec (p := p) (0 : Fin 2) else 0) 0 =
              if decide (ch.val < (x 0).val) = true then (1 : ZMod p) else 0 := by
            intro ch; dsimp [u]; split_ifs <;> simp [basisVec]
          simp_rw [hrew]; exact hcount_lt (x 0)
        have h1 : (∑ ch : Fin (p - 1),
            (if u 1 ch = true then basisVec (p := p) (1 : Fin 2) else 0) 0) = 0 := by
          refine Finset.sum_eq_zero fun ch _ => ?_
          split_ifs
          · simp [basisVec]
          · rfl
        rw [h0, h1, add_zero]
      · change (∑ ch : Fin (p - 1),
            (if u 0 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 0 else 0) 1) +
          (∑ ch : Fin (p - 1),
            (if u 1 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 1 else 0) 1) = x 1
        rw [hk0, hk1]
        have h0 : (∑ ch : Fin (p - 1),
            (if u 0 ch = true then basisVec (p := p) (0 : Fin 2) else 0) 1) = 0 := by
          refine Finset.sum_eq_zero fun ch _ => ?_
          split_ifs
          · simp [basisVec]
          · rfl
        have h1 : (∑ ch : Fin (p - 1),
            (if u 1 ch = true then basisVec (p := p) (1 : Fin 2) else 0) 1) = x 1 := by
          have hrew : ∀ ch : Fin (p - 1),
              (if u 1 ch = true then basisVec (p := p) (1 : Fin 2) else 0) 1 =
              if decide (ch.val < (x 1).val) = true then (1 : ZMod p) else 0 := by
            intro ch; dsimp [u]; split_ifs <;> simp [basisVec]
          simp_rw [hrew]; exact hcount_lt (x 1)
        rw [h0, h1, zero_add]
    · intro T ⟨u, hu⟩
      have h0 := congrFun hu (0 : Fin 2)
      simp only [Finset.sum_apply, Fin.val_zero, ↓reduceIte] at h0
      have hneg1 : ((-1 : ZMod p)).val = p - 1 := by
        have hp1 : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp_prime.pos
        have hcast : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, hp1, ZMod.natCast_self]
        simp only [Nat.cast_one] at hcast
        rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast_of_lt (by omega)]
      cases T with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_zero, hneg1] at hv
        omega
      | succ M =>
        rw [Fin.sum_univ_succ] at h0
        have htail : (∑ t : Fin M, ∑ ch : Fin (p - 2),
            (if u t.succ ch = true then
              krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) t.succ.val else 0) 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ch _ => ?_
          split_ifs
          · by_cases ht1 : t.succ.val = 1
            · rw [ht1, hk1]; simp [basisVec]
            · have hge2 : 2 ≤ t.succ.val := by rw [Fin.val_succ] at ht1 ⊢; omega
              rw [hk_ge2 t.succ.val hge2]; rfl
          · rfl
        rw [htail, add_zero] at h0
        simp only [Fin.val_zero] at h0
        have hhead : (∑ ch : Fin (p - 2),
            (if u 0 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 0 else 0) 0) =
            ((Finset.univ.filter fun ch : Fin (p - 2) => u 0 ch = true).card : ZMod p) := by
          have hrew : ∀ ch : Fin (p - 2),
              (if u 0 ch = true then krylovVec (nilShiftMat (p := p) 2) (basisVec (0 : Fin 2)) 0 else 0) 0 =
              if u 0 ch = true then (1 : ZMod p) else 0 := by
            intro ch; rw [hk0]; split_ifs <;> simp [basisVec]
          simp_rw [hrew]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hhead] at h0
        have hcnt : (Finset.univ.filter fun ch : Fin (p - 2) => u 0 ch = true).card ≤ p - 2 := by
          calc (Finset.univ.filter fun ch : Fin (p - 2) => u 0 ch = true).card
              ≤ (Finset.univ : Finset (Fin (p - 2))).card := Finset.card_filter_le _ _
            _ = p - 2 := Fintype.card_fin (p - 2)
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by omega), hneg1] at hv
        omega

/-! ## Section 8: Exact Characteristic-2 Minimax Horizon (`M(n, 2) = n`) & Odd-Prime Predicate -/

/-- **Theorem 11 (`char2_exact_minimax_horizon`)**:
Over `ZMod 2`, for every dimension `n ≥ 1` and every Kalman-controllable pair `(A, b)` (invertible
or singular), full binary reachability fails at `T = n - 1` (by cardinality `2^(n - 1) < 2^n`) and
holds at `T = n` (since `{0, 1} = ZMod 2`). Hence `M(n, 2) = n` for all `n ≥ 1`, and for `n ≥ 2`
we have `n < 2 * (n - 1) + 1`, explicitly refuting the unguarded formula `2 * (n - 1) + 1` at `p = 2`. -/
theorem char2_exact_minimax_horizon :
    (∀ (n : ℕ) (_hn : 1 ≤ n) (A : Mat 2 n) (b : Vec 2 n),
      IsControllable A b → ¬ IsFullReach A b (n - 1) ∧ IsFullReach A b n) ∧
    (∀ n : ℕ, 2 ≤ n → n < 2 * (n - 1) + 1) := by
  refine ⟨?_, ?_⟩
  · intro n hn A b hctrl
    constructor
    · intro hfull
      have hsurj : Function.Surjective (binarySum A b (n - 1)) := fun x => hfull x
      have hle : Fintype.card (Vec 2 n) ≤ Fintype.card (Fin (n - 1) → Bool) :=
        Fintype.card_le_of_surjective _ hsurj
      simp only [Vec, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool] at hle
      have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · intro x
      rcases hctrl x with ⟨c, hc⟩
      refine ⟨fun j => decide (c j = 1), ?_⟩
      dsimp only [binarySum]
      have hterm : ∀ j : Fin n,
          (if decide (c j = 1) = true then krylovVec A b j.val else 0) =
            c j • krylovVec A b j.val := by
        intro j
        have hc01 : c j = 0 ∨ c j = 1 := by
          have hlt := (c j).val_lt
          have hval : (c j).val = 0 ∨ (c j).val = 1 := by omega
          rcases hval with h0 | h1
          · left; rw [← ZMod.natCast_zmod_val (c j), h0]; rfl
          · right; rw [← ZMod.natCast_zmod_val (c j), h1]; rfl
        rcases hc01 with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hterm]
      exact hc
  · intro n hn
    omega

/-- Candidate odd-prime minimax horizon predicate: every invertible controllable pair `(A, b)` over
    `ZMod p` (`3 ≤ p`, `1 ≤ n`, `(n, p) ≠ (2, 3)`) reaches `Vec p n` within
    `max (n * (p - 1)) (p * (n - 1) + 1)` steps. Refuted at `(n, p) = (4, 7)` in Section 9
    (`refute_OddPrimeMinimaxHorizonProp_4_7`). -/
def OddPrimeMinimaxHorizonProp (n p : ℕ) [Fact (Nat.Prime p)] : Prop :=
  3 ≤ p → 1 ≤ n → ¬ (n = 2 ∧ p = 3) →
    ∀ (A : Mat p n) (b : Vec p n), IsUnit A → IsControllable A b →
      IsFullReach A b (max (n * (p - 1)) (p * (n - 1) + 1))

/-! ## Section 9: Full M2 Dichotomy, Controllable Canonical Form (`M(2,3)=5`, `M(3,3)=7`), & `(4, 7)` Refutation -/

/-- Over `ZMod p`, if `A.mulVec` is surjective on `Vec p n`, then `A` has a two-sided matrix inverse. -/
lemma mulVec_surjective_imp_exists_inv {p n : ℕ} [Fact (Nat.Prime p)] (A : Mat p n)
    (hsurj : Function.Surjective A.mulVec) :
    ∃ Ainv : Mat p n, A * Ainv = 1 ∧ Ainv * A = 1 := by
  have hbij : Function.Bijective A.mulVec :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Vec p n ≃ Vec p n := Equiv.ofBijective A.mulVec hbij
  have he_apply : ∀ x, e x = A.mulVec x := fun _ => rfl
  have he_symm_add : ∀ x y : Vec p n, e.symm (x + y) = e.symm x + e.symm y := by
    intro x y
    apply e.injective
    rw [e.apply_symm_apply, he_apply, Matrix.mulVec_add, ← he_apply, ← he_apply,
        e.apply_symm_apply, e.apply_symm_apply]
  have he_symm_smul : ∀ (a : ZMod p) (x : Vec p n), e.symm (a • x) = a • e.symm x := by
    intro a x
    apply e.injective
    rw [e.apply_symm_apply, he_apply, Matrix.mulVec_smul, ← he_apply, e.apply_symm_apply]
  have he_symm_zero : e.symm 0 = 0 := by
    apply e.injective
    rw [e.apply_symm_apply, he_apply, Matrix.mulVec_zero]
  have he_symm_sum : ∀ (f : Fin n → Vec p n), e.symm (∑ j : Fin n, f j) = ∑ j : Fin n, e.symm (f j) := by
    intro f
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using he_symm_zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, he_symm_add, ih]
  let Ainv : Mat p n := fun i j => e.symm (basisVec j) i
  have hAinv_mulVec : ∀ x : Vec p n, Ainv.mulVec x = e.symm x := by
    intro x
    have hx : x = ∑ j : Fin n, x j • basisVec j := by
      ext i
      simp [basisVec, Pi.single_apply]
    have h1 : e.symm x = ∑ j : Fin n, x j • e.symm (basisVec j) := by
      conv_lhs => rw [hx]
      rw [he_symm_sum]
      refine Finset.sum_congr rfl fun j _ => he_symm_smul (x j) (basisVec j)
    rw [h1]
    ext i
    simp [Ainv, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨Ainv, ?_, ?_⟩
  · ext i j
    have hcol : (A * Ainv).mulVec (basisVec j) = basisVec j := by
      rw [← Matrix.mulVec_mulVec, hAinv_mulVec]
      exact e.apply_symm_apply (basisVec j)
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply, Matrix.one_apply] using hi
  · ext i j
    have hcol : (Ainv * A).mulVec (basisVec j) = basisVec j := by
      rw [← Matrix.mulVec_mulVec, hAinv_mulVec]
      exact e.symm_apply_apply (basisVec j)
    have hi := congrFun hcol i
    simpa [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply, Matrix.one_apply] using hi

/-- **Left-Kernel Existence Bridge for M2 (`singular_controllable_exists_left_kernel`)**:
For every prime `p`, every `n : ℕ`, and every singular controllable pair `(A, b)` over `ZMod p`,
there exists a left kernel vector `w : Vec p n` with `Matrix.vecMul w A = 0` and `dotProduct w b ≠ 0`. -/
theorem singular_controllable_exists_left_kernel {p n : ℕ} [Fact (Nat.Prime p)]
    (A : Mat p n) (b : Vec p n) (hsing : ¬ IsUnit A) (hctrl : IsControllable A b) :
    ∃ w : Vec p n, Matrix.vecMul w A = 0 ∧ dotProduct w b ≠ 0 := by
  have hAt_not_surj : ¬ Function.Surjective Aᵀ.mulVec := by
    intro hsurj
    rcases mulVec_surjective_imp_exists_inv Aᵀ hsurj with ⟨B, hAB, hBA⟩
    have h1 : A * Bᵀ = 1 := by
      have ht := congrArg Matrix.transpose hBA
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
    have h2 : Bᵀ * A = 1 := by
      have ht := congrArg Matrix.transpose hAB
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using ht
    exact hsing ⟨⟨A, Bᵀ, h1, h2⟩, rfl⟩
  have hAt_not_inj : ¬ Function.Injective Aᵀ.mulVec := by
    intro hinj
    exact hAt_not_surj (Finite.injective_iff_surjective.mp hinj)
  have hex : ∃ u v : Vec p n, Aᵀ.mulVec u = Aᵀ.mulVec v ∧ u ≠ v := by
    by_contra h
    push Not at h
    exact hAt_not_inj (fun u v huv => h u v huv)
  rcases hex with ⟨u, v, huv, hne⟩
  let w : Vec p n := u - v
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hwA : Matrix.vecMul w A = 0 := by
    rw [← Matrix.mulVec_transpose]
    change Aᵀ.mulVec (u - v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  refine ⟨w, hwA, ?_⟩
  intro hwb
  have hdot_k : ∀ k : ℕ, dotProduct w (krylovVec A b k) = 0 := by
    intro k
    induction k with
    | zero => exact hwb
    | succ m _ =>
      rw [krylovVec, Matrix.dotProduct_mulVec, hwA, zero_dotProduct]
  have hex_i : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw_ne (funext h)
  rcases hex_i with ⟨i, hwi⟩
  rcases hctrl (basisVec i) with ⟨c, hc⟩
  have hdot_e : dotProduct w (basisVec i) = 0 := by
    rw [← hc]
    have hsum : dotProduct w (∑ j : Fin n, c j • krylovVec A b j.val) =
        ∑ j : Fin n, c j * dotProduct w (krylovVec A b j.val) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hdot_k j.val, mul_zero]
  have hdot_wi : dotProduct w (basisVec i) = w i := by
    simp [dotProduct, basisVec, Pi.single_apply]
  rw [hdot_wi] at hdot_e
  exact hwi hdot_e

/-- **Theorem 12 (`odd_prime_true_invertibility_dichotomy`, Full M2 Dichotomy)**:
For EVERY odd prime `3 ≤ p`, EVERY `n ≥ 1`, and EVERY controllable pair `(A, b)` over `ZMod p`
(with NO extra `w` hypothesis):
1. If `¬ IsUnit A`, then for every horizon `T`, `|R_T(A, b)| ≤ 2 * p^(n - 1) < p^n` and
   `¬ IsFullReach A b T`;
2. `(∃ T : ℕ, IsFullReach A b T) ↔ IsUnit A`. -/
theorem odd_prime_true_invertibility_dichotomy {p n : ℕ} [Fact (Nat.Prime p)]
    (hp3 : 3 ≤ p) (hn : 1 ≤ n) (A : Mat p n) (b : Vec p n) (hctrl : IsControllable A b) :
    (¬ IsUnit A → ∀ T : ℕ,
      (Finset.univ.filter (fun x => Reachable A b T x)).card ≤ 2 * p ^ (n - 1) ∧
      2 * p ^ (n - 1) < p ^ n ∧
      ¬ IsFullReach A b T) ∧
    ((∃ T : ℕ, IsFullReach A b T) ↔ IsUnit A) := by
  have hsing_trap : ¬ IsUnit A → ∀ T : ℕ,
      (Finset.univ.filter (fun x => Reachable A b T x)).card ≤ 2 * p ^ (n - 1) ∧
      2 * p ^ (n - 1) < p ^ n ∧
      ¬ IsFullReach A b T := by
    intro hsing T
    rcases singular_controllable_exists_left_kernel A b hsing hctrl with ⟨w, hwA, hwb⟩
    have hM2 := binary_reachability_invertibility_dichotomy.1 hp3 hn A b w hwA hwb T
    exact ⟨hM2.2.1, hM2.2.2.1, hM2.2.2.2⟩
  refine ⟨hsing_trap, ?_⟩
  constructor
  · rintro ⟨T, hT⟩
    by_contra hsing
    exact (hsing_trap hsing T).2.2 hT
  · intro hunit
    exact binary_reachability_invertibility_dichotomy.2 A b hctrl hunit

/-- Every companion matrix `compMat c` (`1 ≤ n`) with `e_0` has `krylovVec = e_k` for `k < n`
    and is therefore Kalman-controllable. -/
lemma compMat_krylovVec_lt {p n : ℕ} (c : Fin n → ZMod p) (hn : 1 ≤ n) :
    ∀ k : ℕ, (hk : k < n) →
      krylovVec (compMat c) (basisVec ⟨0, hn⟩) k = basisVec ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : m < n := by omega
    rw [krylovVec, ih hm']
    ext i
    simp only [Matrix.mulVec, dotProduct, basisVec, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨m, hm'⟩]
    · have hlt : (⟨m, hm'⟩ : Fin n).val + 1 < n := by simpa using hm
      simp only [↓reduceIte, mul_one, compMat, hlt]
      by_cases hi : i.val = m + 1
      · have hfin : i = ⟨m + 1, hm⟩ := Fin.ext hi
        simp [hfin]
      · have hfin : i ≠ ⟨m + 1, hm⟩ := fun h => hi (congrArg Fin.val h)
        simp [hi, hfin]
    · intro j _ hne
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma compMat_isControllable {p n : ℕ} (c : Fin n → ZMod p) (hn : 1 ≤ n) :
    IsControllable (compMat c) (basisVec ⟨0, hn⟩) := by
  intro x
  refine ⟨x, ?_⟩
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n, x j * krylovVec (compMat c) (basisVec ⟨0, hn⟩) j.val i =
      if i = j then x j else 0 := by
    intro j
    rw [compMat_krylovVec_lt c hn j.val j.isLt]
    simp [basisVec, Pi.single_apply]
  simp_rw [hterm]
  simp

/-- Explicit inverse of a nonsingular companion matrix `compMat c` (`c 0 ≠ 0`, `1 ≤ n`). -/
def compMatInv {p n : ℕ} [Fact (Nat.Prime p)] (c : Fin n → ZMod p) (hn : 1 ≤ n) : Mat p n :=
  fun i j =>
    if j.val = 0 then
      if h : i.val + 1 < n then
        -(c ⟨0, hn⟩)⁻¹ * c ⟨i.val + 1, h⟩
      else
        -(c ⟨0, hn⟩)⁻¹
    else
      if i.val + 1 = j.val then 1 else 0

lemma compMat_isUnit_of_ne_zero {p n : ℕ} [Fact (Nat.Prime p)]
    (c : Fin n → ZMod p) (hn : 1 ≤ n) (hc0 : c ⟨0, hn⟩ ≠ 0) :
    IsUnit (compMat c) := by
  let A := compMat c
  let B := compMatInv c hn
  have hAB : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
        have hij : i = j := hi_eq.trans hj_eq.symm
        simp only [hij, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · have hnotlt : ¬ (n - 1 + 1 < n) := by omega
          simp only [A, B, compMat, compMatInv, hj0, ↓reduceIte, ↓reduceDIte, hnotlt]
          rw [hj_eq, neg_mul_neg, mul_inv_cancel₀ hc0]
        · intro k _ hne
          have hklt : k.val + 1 < n := by
            have := k.isLt
            have hne' : k.val ≠ n - 1 := fun h => hne (Fin.ext h)
            omega
          have hne0 : ¬ (j.val = k.val + 1) := by omega
          simp only [A, compMat, hklt, hne0, ↓reduceIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
        simp only [hij, ↓reduceIte]
        have him : i.val - 1 < n := by omega
        let k1 : Fin n := ⟨i.val - 1, him⟩
        let k2 : Fin n := ⟨n - 1, by omega⟩
        have hk12 : k1 ≠ k2 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [k1, k2] at hv
          have := i.isLt
          omega
        have hsum2 : ∑ k : Fin n, A i k * B k j = A i k1 * B k1 j + A i k2 * B k2 j := by
          calc ∑ k : Fin n, A i k * B k j
              = ∑ k ∈ ({k1, k2} : Finset (Fin n)), A i k * B k j := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) ?_
                  intro k _ hnotmem
                  have hne1 : k ≠ k1 := fun h => hnotmem (by simp [h])
                  have hne2 : k ≠ k2 := fun h => hnotmem (by simp [h])
                  have hklt : k.val + 1 < n := by
                    have := k.isLt
                    have hne2' : k.val ≠ n - 1 := fun h => hne2 (Fin.ext h)
                    omega
                  have hnei : ¬ (i.val = k.val + 1) := by
                    intro h
                    apply hne1
                    exact Fin.ext (by dsimp [k1]; omega)
                  simp only [A, compMat, hklt, ↓reduceIte, hnei, zero_mul]
            _ = A i k1 * B k1 j + A i k2 * B k2 j := Finset.sum_pair hk12
        rw [hsum2]
        have hk1_lt : k1.val + 1 < n := by dsimp [k1]; omega
        have hk2_nlt : ¬ (k2.val + 1 < n) := by dsimp [k2]; omega
        have hi_eq1 : i.val = k1.val + 1 := by dsimp [k1]; omega
        have hi_fin : (⟨k1.val + 1, hk1_lt⟩ : Fin n) = i := Fin.ext hi_eq1.symm
        simp only [A, B, compMat, compMatInv, hj0, ↓reduceIte, ↓reduceDIte, hk1_lt, hk2_nlt, hi_eq1, hi_fin]
        ring
    · have hjm : j.val - 1 < n := by omega
      let k0 : Fin n := ⟨j.val - 1, hjm⟩
      rw [Finset.sum_eq_single k0]
      · have hk0_lt : k0.val + 1 < n := by dsimp [k0]; have := j.isLt; omega
        have hk0_eq : k0.val + 1 = j.val := by dsimp [k0]; omega
        simp only [A, B, compMat, compMatInv, hj0, ↓reduceIte, hk0_eq, mul_one]
        by_cases hij : i = j
        · simp [hij]
        · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, hne_val]
      · intro k _ hne
        have hne_val : ¬ (k.val + 1 = j.val) := by
          intro h
          apply hne
          exact Fin.ext (by dsimp [k0]; omega)
        simp only [B, compMatInv, hj0, ↓reduceIte, hne_val, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsurj : Function.Surjective A.mulVec := by
    intro y
    refine ⟨B.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rcases mulVec_surjective_imp_exists_inv A hsurj with ⟨Ainv, h1, h2⟩
  exact ⟨⟨A, Ainv, h1, h2⟩, rfl⟩

/-- **Controllable Canonical Form Theorem (`controllable_similar_to_compMat`)**:
For every prime `p`, every `n ≥ 1`, and every controllable pair `(A, b)` over `ZMod p`, there exist
coefficients `c : Fin n → ZMod p` and an invertible similarity matrix `S` (`S * Sinv = 1 ∧ Sinv * S = 1`)
such that `S * A = compMat c * S`, `S.mulVec b = basisVec 0`, and `IsUnit A → c 0 ≠ 0`. -/
theorem controllable_similar_to_compMat {p n : ℕ} [Fact (Nat.Prime p)] (hn : 1 ≤ n)
    (A : Mat p n) (b : Vec p n) (hctrl : IsControllable A b) :
    ∃ (c : Fin n → ZMod p) (S Sinv : Mat p n),
      S * Sinv = 1 ∧ Sinv * S = 1 ∧
      S * A = compMat c * S ∧
      S.mulVec b = basisVec ⟨0, hn⟩ ∧
      (IsUnit A → c ⟨0, hn⟩ ≠ 0) := by
  let K : Mat p n := fun i j => krylovVec A b j.val i
  have hK_mulVec : ∀ x : Vec p n, K.mulVec x = ∑ j : Fin n, x j • krylovVec A b j.val := by
    intro x
    ext i
    simp [K, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hK_surj : Function.Surjective K.mulVec := by
    intro x
    rcases hctrl x with ⟨d, hd⟩
    exact ⟨d, by rw [hK_mulVec, hd]⟩
  rcases mulVec_surjective_imp_exists_inv K hK_surj with ⟨S, hKS, hSK⟩
  let v : Vec p n := S.mulVec (krylovVec A b n)
  let c : Fin n → ZMod p := fun i => -(v i)
  have hAK : A * K = K * compMat c := by
    ext i j
    have hAK_ij : (A * K) i j = krylovVec A b (j.val + 1) i := by
      change (A.mulVec (krylovVec A b j.val)) i = krylovVec A b (j.val + 1) i
      rfl
    rw [hAK_ij]
    by_cases hj : j.val + 1 < n
    · simp only [Matrix.mul_apply, compMat, hj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp [K]
      · intro k _ hne
        have hne' : ¬ (k.val = j.val + 1) := fun h => hne (Fin.ext h)
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hjn : j.val + 1 = n := by have := j.isLt; omega
      rw [hjn]
      have hKv : (K * compMat c) i j = K.mulVec v i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, compMat, hj, ↓reduceIte, c, neg_neg]
      rw [hKv, Matrix.mulVec_mulVec, hKS, Matrix.one_mulVec]
  have hSA : S * A = compMat c * S := by
    calc S * A = S * (A * (K * S)) := by rw [hKS, Matrix.mul_one]
      _ = S * ((A * K) * S) := by rw [Matrix.mul_assoc]
      _ = S * ((K * compMat c) * S) := by rw [hAK]
      _ = (S * K) * (compMat c * S) := by simp only [Matrix.mul_assoc]
      _ = compMat c * S := by rw [hSK, Matrix.one_mul]
  have hSb : S.mulVec b = basisVec ⟨0, hn⟩ := by
    have hKe0 : K.mulVec (basisVec ⟨0, hn⟩) = b := by
      rw [hK_mulVec]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [basisVec, krylovVec]
      · intro j _ hne
        simp [basisVec, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    calc S.mulVec b = S.mulVec (K.mulVec (basisVec ⟨0, hn⟩)) := by rw [hKe0]
      _ = (S * K).mulVec (basisVec ⟨0, hn⟩) := by rw [Matrix.mulVec_mulVec]
      _ = basisVec ⟨0, hn⟩ := by rw [hSK, Matrix.one_mulVec]
  refine ⟨c, S, K, hSK, hKS, hSA, hSb, ?_⟩
  intro hunit hc0
  rcases hunit with ⟨uA, rfl⟩
  let A_mat : Mat p n := uA.val
  let A_inv : Mat p n := uA.inv
  have hAAinv : A_mat * A_inv = 1 := uA.val_inv
  have hcomp_eq : compMat c = S * A_mat * K := by
    calc compMat c = (compMat c * S) * K := by rw [Matrix.mul_assoc, hSK, Matrix.mul_one]
      _ = (S * A_mat) * K := by rw [← hSA]
  have hinv : compMat c * (S * A_inv * K) = 1 := by
    rw [hcomp_eq]
    calc (S * A_mat * K) * (S * A_inv * K)
        = S * (A_mat * ((K * S) * A_inv)) * K := by simp only [Matrix.mul_assoc]
      _ = S * (A_mat * A_inv) * K := by rw [hKS, Matrix.one_mul]
      _ = S * K := by rw [hAAinv, Matrix.mul_one]
      _ = 1 := hSK
  have hrow0 : Matrix.vecMul (basisVec ⟨0, hn⟩) (compMat c) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, basisVec, Pi.single_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [↓reduceIte, one_mul, compMat]
      split_ifs with hlt h0
      · exact absurd h0 (by simp)
      · rfl
      · rw [hc0, neg_zero]
    · intro i _ hne
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcontra : (basisVec (p := p) ⟨0, hn⟩) = 0 := by
    calc basisVec ⟨0, hn⟩
        = Matrix.vecMul (basisVec ⟨0, hn⟩) (1 : Mat p n) := by simp
      _ = Matrix.vecMul (basisVec ⟨0, hn⟩) (compMat c * (S * A_inv * K)) := by rw [hinv]
      _ = Matrix.vecMul (Matrix.vecMul (basisVec ⟨0, hn⟩) (compMat c)) (S * A_inv * K) := by
          rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hrow0, Matrix.zero_vecMul]
  have h10 : (1 : ZMod p) = 0 := by
    have := congrFun hcontra ⟨0, hn⟩
    simp [basisVec] at this
  exact one_ne_zero h10

/-- **Theorem 13 (`exact_minimax_2_3_and_3_3`, Full General M8 Minimax Theorem)**:
Combining `controllable_similar_to_compMat` with Theorems 1, 8, and 9 establishes:
1. Over `(ZMod 3)^2`: EVERY invertible controllable pair `(A, b)` satisfies `IsFullReach A b 5`,
   while `(compMat2F3 2 1, e_0)` is invertible, controllable, and satisfies `¬ IsFullReach ... 4`
   (proving exact general minimax horizon `M(2, 3) = 5`), with companion cardinalities `6`, `4`, `2`;
2. Over `(ZMod 3)^3`: EVERY invertible controllable pair `(A, b)` satisfies `IsFullReach A b 7`,
   while `(compMat3F3 1 2 2, e_0)` equals `(compNilBlock 2, e_0)`, is invertible, controllable, and
   satisfies `¬ IsFullReach ... 6` (proving exact general minimax horizon `M(3, 3) = 7`), with total
   nonsingular cubic companion cardinality `18` (`= 12 + 6`). -/
theorem exact_minimax_2_3_and_3_3 :
    let e0_2 : Vec 3 2 := basisVec ⟨0, by omega⟩
    let e0_3 : Vec 3 3 := basisVec ⟨0, by omega⟩
    -- (1) General M(2, 3) = 5 over ALL invertible controllable (A, b)
    (∀ (A : Mat 3 2) (b : Vec 3 2), IsUnit A → IsControllable A b → IsFullReach A b 5) ∧
    (IsUnit (compMat2F3 2 1) ∧ IsControllable (compMat2F3 2 1) e0_2 ∧
      ¬ IsFullReach (compMat2F3 2 1) e0_2 4) ∧
    -- Exact quadratic companion counts 6 = 4 + 2
    ((Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0).card = 6 ∧
     (Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ ¬ (c.1 = 2 ∧ (c.2 = 1 ∨ c.2 = 2))).card = 4 ∧
     (Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ (c.1 = 2 ∧ (c.2 = 1 ∨ c.2 = 2))).card = 2) ∧
    -- (2) General M(3, 3) = 7 over ALL invertible controllable (A, b)
    (∀ (A : Mat 3 3) (b : Vec 3 3), IsUnit A → IsControllable A b → IsFullReach A b 7) ∧
    (compMat3F3 1 2 2 = compNilBlock (p := 3) 2 ∧
      IsUnit (compMat3F3 1 2 2) ∧ IsControllable (compMat3F3 1 2 2) e0_3 ∧
      ¬ IsFullReach (compMat3F3 1 2 2) e0_3 6) ∧
    -- Exact total nonsingular cubic companion count 18
    (Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0).card = 18 := by
  dsimp only
  have hc21 : (fun i : Fin 2 => if i.val = 0 then (2 : ZMod 3) else 1) ⟨0, by omega⟩ ≠ 0 := by decide
  have hc122 : (fun i : Fin 3 => if i.val = 0 then (1 : ZMod 3) else if i.val = 1 then 2 else 2) ⟨0, by omega⟩ ≠ 0 := by decide
  have h1ne0 : (1 : ZMod 3) ≠ 0 := by decide
  have hcomp_eq_nil : compMat3F3 1 2 2 = compNilBlock (p := 3) 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcard6 : (Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0).card = 6 := by decide
  have hcard4 : (Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ ¬ (c.1 = 2 ∧ (c.2 = 1 ∨ c.2 = 2))).card = 4 := by decide
  have hcard2 : (Finset.univ.filter fun c : ZMod 3 × ZMod 3 => c.1 ≠ 0 ∧ (c.1 = 2 ∧ (c.2 = 1 ∨ c.2 = 2))).card = 2 := by decide
  have hcard18 : (Finset.univ.filter fun c : ZMod 3 × ZMod 3 × ZMod 3 => c.1 ≠ 0).card = 18 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e0_2 : Vec 3 2 := basisVec ⟨0, by omega⟩
  let e0_3 : Vec 3 3 := basisVec ⟨0, by omega⟩
  refine ⟨?_, ?_, ⟨hcard6, hcard4, hcard2⟩, ?_, ?_, hcard18⟩
  · intro A b hunit hctrl
    rcases controllable_similar_to_compMat (by omega) A b hctrl with
      ⟨c, S, Sinv, hSS, hinvS, hSA, hSb, hc0⟩
    have hcomp_eq : compMat c = compMat2F3 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
      ext i j
      simp only [compMat2F3, compMat]
      fin_cases i <;> fin_cases j <;> simp
    have hfull_comp : IsFullReach (compMat c) e0_2 5 := by
      rw [hcomp_eq]
      exact exceptional_2_3_exhaustive_classification.1 _ _ (hc0 hunit)
    exact ((similarity_and_block_basis_invariance.1 A (compMat c) S Sinv b e0_2 hSA hSb).2 hSS hinvS 5).mpr hfull_comp
  · refine ⟨?_, ?_, ?_⟩
    · exact compMat_isUnit_of_ne_zero (fun i : Fin 2 => if i.val = 0 then (2 : ZMod 3) else 1) (by omega) hc21
    · exact compMat_isControllable (fun i : Fin 2 => if i.val = 0 then (2 : ZMod 3) else 1) (by omega)
    · intro hfull
      exact exceptional_2_3_exhaustive_classification.2.2.1 (hfull _)
  · intro A b hunit hctrl
    rcases controllable_similar_to_compMat (by omega) A b hctrl with
      ⟨c, S, Sinv, hSS, hinvS, hSA, hSb, hc0⟩
    have hcomp_eq : compMat c = compMat3F3 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) := by
      ext i j
      simp only [compMat3F3, compMat]
      fin_cases i <;> fin_cases j <;> simp
    have hfull_comp : IsFullReach (compMat c) e0_3 7 := by
      rw [hcomp_eq]
      exact concrete_super_davenport_witnesses_3_3_to_5_5.1 _ _ _ (hc0 hunit)
    exact ((similarity_and_block_basis_invariance.1 A (compMat c) S Sinv b e0_3 hSA hSb).2 hSS hinvS 7).mpr hfull_comp
  · refine ⟨hcomp_eq_nil, ?_, ?_, ?_⟩
    · exact compMat_isUnit_of_ne_zero (fun i : Fin 3 => if i.val = 0 then (1 : ZMod 3) else if i.val = 1 then 2 else 2) (by omega) hc122
    · exact compMat_isControllable (fun i : Fin 3 => if i.val = 0 then (1 : ZMod 3) else if i.val = 1 then 2 else 2) (by omega)
    · intro hfull
      have hfalse := (concrete_super_davenport_witnesses_3_3_to_5_5.2.1 1 2 2 h1ne0).mp hfull
      have htrue : isMaxPoly3F3 1 2 2 = true := rfl
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse

/-- Coefficient vector `(1, 5, 2, 2)` of the anti-involution quartic `t^4 + 2t^3 + 2t^2 + 5t + 1`
    dividing `t^8 + 1` over `ZMod 7`. -/
def c47 : Fin 4 → ZMod 7 :=
  fun i =>
    match i.val with
    | 0 => 1
    | 1 => 5
    | 2 => 2
    | _ => 2

/-- Companion matrix `A47` over `(ZMod 7)^4` for `c47`, satisfying `A47 ^ 8 = -1`. -/
def A47 : Mat 7 4 := compMat c47

/-- Explicit missed state `(6, 3, 6, 2) ∈ (ZMod 7)^4` unreachable from `0` in `T = 24` steps under `(A47, e_0)`. -/
def target47 : Vec 7 4 :=
  fun i =>
    match i.val with
    | 0 => 6
    | 1 => 3
    | 2 => 6
    | _ => 2

/-- Decidable membership predicate for the 4-element coefficient set `{-1, 0, 1, 2} = {6, 0, 1, 2} ⊂ ZMod 7`. -/
def inCoeff47 (a : ZMod 7) : Bool :=
  a == 6 || a == 0 || a == 1 || a == 2

/-- Pure-kernel 256-case meet-in-the-middle test certifying that `target47` cannot be written as
    `∑_{j < 8} c_j • v_j` with every `c_j ∈ {6, 0, 1, 2} ⊂ ZMod 7`. -/
def checkTarget47Missed : Bool :=
  let S : List (ZMod 7) := [6, 0, 1, 2]
  S.all fun c4 => S.all fun c5 => S.all fun c6 => S.all fun c7 =>
    !(inCoeff47 ((6 : ZMod 7) - c4 * 6 - c5 * 2 - c6 * 5 - c7 * 5) &&
      inCoeff47 ((3 : ZMod 7) - c4 * 2 - c5 * 2 - c6 * 6 - c7 * 2) &&
      inCoeff47 ((6 : ZMod 7) - c4 * 5 - c5 * 6 - c6 * 5 - c7 * 2) &&
      inCoeff47 ((2 : ZMod 7) - c4 * 5 - c5 * 2 - c6 * 2 - c7 * 1))

/-- **Theorem 14 (`refute_OddPrimeMinimaxHorizonProp_4_7`, Odd-Prime Rule O Refutation at `(4, 7)`)**:
The anti-involution companion matrix `A47` over `(ZMod 7)^4` is invertible and controllable with
`e_0`, satisfies `A47 ^ 8 = -1`, misses `target47 = (6, 3, 6, 2)` at `T = 24 = max(4 * 6, 7 * 3 + 1)`,
and therefore formally refutes `OddPrimeMinimaxHorizonProp 4 7` (`M(4, 7) ≥ 25 > 24`). -/
theorem refute_OddPrimeMinimaxHorizonProp_4_7 :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let e0 : Vec 7 4 := basisVec ⟨0, by omega⟩
    IsUnit A47 ∧
    IsControllable A47 e0 ∧
    A47 ^ 8 = -1 ∧
    ¬ Reachable A47 e0 24 target47 ∧
    ¬ IsFullReach A47 e0 24 ∧
    ¬ OddPrimeMinimaxHorizonProp 4 7 := by
  have hc47_0 : c47 ⟨0, by omega⟩ ≠ 0 := by decide
  have hpow8 : A47 ^ 8 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hv4 : krylovVec A47 (basisVec ⟨0, by omega⟩) 4 =
      (fun i : Fin 4 => match i.val with | 0 => (6 : ZMod 7) | 1 => 2 | 2 => 5 | _ => 5) := by
    ext i; fin_cases i <;> decide
  have hv5 : krylovVec A47 (basisVec ⟨0, by omega⟩) 5 =
      (fun i : Fin 4 => match i.val with | 0 => (2 : ZMod 7) | 1 => 2 | 2 => 6 | _ => 2) := by
    ext i; fin_cases i <;> decide
  have hv6 : krylovVec A47 (basisVec ⟨0, by omega⟩) 6 =
      (fun i : Fin 4 => match i.val with | 0 => (5 : ZMod 7) | 1 => 6 | 2 => 5 | _ => 2) := by
    ext i; fin_cases i <;> decide
  have hv7 : krylovVec A47 (basisVec ⟨0, by omega⟩) 7 =
      (fun i : Fin 4 => match i.val with | 0 => (5 : ZMod 7) | 1 => 2 | 2 => 2 | _ => 1) := by
    ext i; fin_cases i <;> decide
  have hchk : checkTarget47Missed = true := by decide
  have hb_mem : ∀ a b c : Bool,
      ((if a then (1 : ZMod 7) else 0) - (if b then 1 else 0) + (if c then 1 else 0)) ∈
        ([6, 0, 1, 2] : List (ZMod 7)) := by
    decide
  have hb_in : ∀ a b c : Bool,
      inCoeff47 ((if a then (1 : ZMod 7) else 0) - (if b then 1 else 0) + (if c then 1 else 0)) = true := by
    decide
  have hmax : max (4 * (7 - 1)) (7 * (4 - 1) + 1) = 24 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let e0 : Vec 7 4 := basisVec ⟨0, by omega⟩
  have hunit : IsUnit A47 := compMat_isUnit_of_ne_zero c47 (by omega) hc47_0
  have hctrl : IsControllable A47 e0 := compMat_isControllable c47 (by omega)
  have hv_shift8 : ∀ j : ℕ, krylovVec A47 e0 (8 + j) = -(krylovVec A47 e0 j) := by
    intro j
    rw [krylovVec_add, hpow8, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hv_shift16 : ∀ j : ℕ, krylovVec A47 e0 (16 + j) = krylovVec A47 e0 j := by
    intro j
    have h16 : 16 + j = 8 + (8 + j) := by omega
    rw [h16, hv_shift8, hv_shift8, neg_neg]
  have hv0 : krylovVec A47 e0 0 = basisVec ⟨0, by omega⟩ := compMat_krylovVec_lt c47 (by omega) 0 (by omega)
  have hv1 : krylovVec A47 e0 1 = basisVec ⟨1, by omega⟩ := compMat_krylovVec_lt c47 (by omega) 1 (by omega)
  have hv2 : krylovVec A47 e0 2 = basisVec ⟨2, by omega⟩ := compMat_krylovVec_lt c47 (by omega) 2 (by omega)
  have hv3 : krylovVec A47 e0 3 = basisVec ⟨3, by omega⟩ := compMat_krylovVec_lt c47 (by omega) 3 (by omega)
  have hnot_reach : ¬ Reachable A47 e0 24 target47 := by
    rintro ⟨u, hu⟩
    let c : Fin 8 → ZMod 7 := fun j =>
      (if u ⟨j.val, by omega⟩ then (1 : ZMod 7) else 0) -
      (if u ⟨8 + j.val, by omega⟩ then 1 else 0) +
      (if u ⟨16 + j.val, by omega⟩ then 1 else 0)
    have hc_mem : ∀ j : Fin 8, c j ∈ ([6, 0, 1, 2] : List (ZMod 7)) :=
      fun j => hb_mem _ _ _
    have hc_in : ∀ j : Fin 8, inCoeff47 (c j) = true :=
      fun j => hb_in _ _ _
    have hfold : binarySum A47 e0 24 u = ∑ j : Fin 8, c j • krylovVec A47 e0 j.val := by
      ext i
      dsimp only [binarySum]
      rw [Finset.sum_apply, Finset.sum_apply]
      have hsplit : ∀ (f : Fin 24 → ZMod 7),
          ∑ t : Fin 24, f t =
            ∑ j : Fin 8, (f ⟨j.val, by omega⟩ + f ⟨8 + j.val, by omega⟩ + f ⟨16 + j.val, by omega⟩) := by
        intro f
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
        dsimp
        ring
      rw [hsplit]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h8 := congrFun (hv_shift8 j.val) i
      have h16 := congrFun (hv_shift16 j.val) i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, c] at h8 h16 ⊢
      cases h_a : u ⟨j.val, by omega⟩ <;> cases h_b : u ⟨8 + j.val, by omega⟩ <;>
        cases h_c : u ⟨16 + j.val, by omega⟩ <;>
        simp [h8, h16]
      ring
    rw [hfold] at hu
    have hcoord0 : c 0 = (6 : ZMod 7) - c 4 * 6 - c 5 * 2 - c 6 * 5 - c 7 * 5 := by
      have hr := congrFun hu ⟨0, by omega⟩
      rw [Finset.sum_apply] at hr
      simp only [Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul] at hr
      change c 0 * krylovVec A47 e0 0 ⟨0, by omega⟩ + c 1 * krylovVec A47 e0 1 ⟨0, by omega⟩ +
        c 2 * krylovVec A47 e0 2 ⟨0, by omega⟩ + c 3 * krylovVec A47 e0 3 ⟨0, by omega⟩ +
        c 4 * krylovVec A47 e0 4 ⟨0, by omega⟩ + c 5 * krylovVec A47 e0 5 ⟨0, by omega⟩ +
        c 6 * krylovVec A47 e0 6 ⟨0, by omega⟩ + c 7 * krylovVec A47 e0 7 ⟨0, by omega⟩ =
        target47 ⟨0, by omega⟩ at hr
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hr
      simp only [basisVec, Pi.single_apply, target47] at hr
      simp at hr
      linear_combination hr
    have hcoord1 : c 1 = (3 : ZMod 7) - c 4 * 2 - c 5 * 2 - c 6 * 6 - c 7 * 2 := by
      have hr := congrFun hu ⟨1, by omega⟩
      rw [Finset.sum_apply] at hr
      simp only [Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul] at hr
      change c 0 * krylovVec A47 e0 0 ⟨1, by omega⟩ + c 1 * krylovVec A47 e0 1 ⟨1, by omega⟩ +
        c 2 * krylovVec A47 e0 2 ⟨1, by omega⟩ + c 3 * krylovVec A47 e0 3 ⟨1, by omega⟩ +
        c 4 * krylovVec A47 e0 4 ⟨1, by omega⟩ + c 5 * krylovVec A47 e0 5 ⟨1, by omega⟩ +
        c 6 * krylovVec A47 e0 6 ⟨1, by omega⟩ + c 7 * krylovVec A47 e0 7 ⟨1, by omega⟩ =
        target47 ⟨1, by omega⟩ at hr
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hr
      simp only [basisVec, Pi.single_apply, target47] at hr
      simp at hr
      linear_combination hr
    have hcoord2 : c 2 = (6 : ZMod 7) - c 4 * 5 - c 5 * 6 - c 6 * 5 - c 7 * 2 := by
      have hr := congrFun hu ⟨2, by omega⟩
      rw [Finset.sum_apply] at hr
      simp only [Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul] at hr
      change c 0 * krylovVec A47 e0 0 ⟨2, by omega⟩ + c 1 * krylovVec A47 e0 1 ⟨2, by omega⟩ +
        c 2 * krylovVec A47 e0 2 ⟨2, by omega⟩ + c 3 * krylovVec A47 e0 3 ⟨2, by omega⟩ +
        c 4 * krylovVec A47 e0 4 ⟨2, by omega⟩ + c 5 * krylovVec A47 e0 5 ⟨2, by omega⟩ +
        c 6 * krylovVec A47 e0 6 ⟨2, by omega⟩ + c 7 * krylovVec A47 e0 7 ⟨2, by omega⟩ =
        target47 ⟨2, by omega⟩ at hr
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hr
      simp only [basisVec, Pi.single_apply, target47] at hr
      simp at hr
      linear_combination hr
    have hcoord3 : c 3 = (2 : ZMod 7) - c 4 * 5 - c 5 * 2 - c 6 * 2 - c 7 * 1 := by
      have hr := congrFun hu ⟨3, by omega⟩
      rw [Finset.sum_apply] at hr
      simp only [Fin.sum_univ_eight, Pi.smul_apply, smul_eq_mul] at hr
      change c 0 * krylovVec A47 e0 0 ⟨3, by omega⟩ + c 1 * krylovVec A47 e0 1 ⟨3, by omega⟩ +
        c 2 * krylovVec A47 e0 2 ⟨3, by omega⟩ + c 3 * krylovVec A47 e0 3 ⟨3, by omega⟩ +
        c 4 * krylovVec A47 e0 4 ⟨3, by omega⟩ + c 5 * krylovVec A47 e0 5 ⟨3, by omega⟩ +
        c 6 * krylovVec A47 e0 6 ⟨3, by omega⟩ + c 7 * krylovVec A47 e0 7 ⟨3, by omega⟩ =
        target47 ⟨3, by omega⟩ at hr
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hr
      simp only [basisVec, Pi.single_apply, target47] at hr
      simp at hr
      linear_combination hr
    dsimp only [checkTarget47Missed] at hchk
    simp only [List.all_eq_true] at hchk
    have hbad := hchk (c 4) (hc_mem 4) (c 5) (hc_mem 5) (c 6) (hc_mem 6) (c 7) (hc_mem 7)
    rw [← hcoord0, ← hcoord1, ← hcoord2, ← hcoord3] at hbad
    rw [hc_in 0, hc_in 1, hc_in 2, hc_in 3] at hbad
    exact Bool.noConfusion hbad
  have hnot_full : ¬ IsFullReach A47 e0 24 := fun hf => hnot_reach (hf target47)
  have hnot_prop : ¬ OddPrimeMinimaxHorizonProp 4 7 := by
    intro hprop
    have hfull := hprop (by omega) (by omega) (by omega) A47 e0 hunit hctrl
    rw [hmax] at hfull
    exact hnot_full hfull
  exact ⟨hunit, hctrl, hpow8, hnot_reach, hnot_full, hnot_prop⟩

end BinaryKrylovHorizon
