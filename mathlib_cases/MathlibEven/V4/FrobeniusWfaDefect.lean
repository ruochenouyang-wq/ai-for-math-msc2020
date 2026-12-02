module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Case 16-1 (v4.0): Frobenius Defect, Hankel-Asymmetry Nakayama Operator, and Peirce–Cartan Bottlenecks for Weighted Finite Automata

MSC2020 Cross-Domain Bridge: `16L60` (Frobenius and quasi-Frobenius rings / finite-dimensional
associative algebras) → `68Q70` (Algebraic theory of formal languages and weighted finite automata).

Natively built on Mathlib `[Field K]`, `Matrix (Fin m) (Fin n) K`, `Matrix.rank`, `Matrix.mulVecLin`,
`Module.finrank`, `Submodule`, `ℚ`, `ZMod 2`, `ZMod 3`, and `[Fintype P] [PartialOrder P]`:
1. `rank_nullity_and_syntactic_kernel_hierarchy` (`M1`): Equivalence between factorization rank and
   Mathlib `Matrix.rank`, transpose invariance, rank–nullity for left/right radicals, syntactic
   kernel hierarchy `I_λ ⊆ ker_L ∩ ker_R`, and three-kernel collapse for commutative algebras.
2. `frobenius_collapse_dichotomy_and_wfa_hankel_identity` (`M2`): General WFA–Gram Hankel block
   identity `G = P * B_λ * Pᵀ` and exact Frobenius collapse dichotomy `δ(λ) = 0 ↔ IsUnit B_λ ↔
   IsFrobeniusPair A λ → IsSyntactic A λ`.
3. `hankel_asymmetry_nakayama_and_wfa_intertwining` (`M3`): Purely constructive (`[propext, Quot.sound]`,
   zero `Classical.choice`) Hankel-asymmetry Nakayama operator `N := G⁻¹ Gᵀ` realizing `ν ∈ Aut_K(A)`,
   twisted cyclicity `λ(xy) = λ(y ν(x))`, WFA transition-matrix intertwining `M_a Nᵀ = Nᵀ M_{ν(a)}`,
   and symmetric Frobenius characterization `G = Gᵀ ↔ N = 1 ↔ ∀ x y, λ(xy) = λ(yx)`.
4. `peirce_cartan_imbalance_lower_bound` (`M4`): Universal Peirce–Cartan dimension-imbalance lower
   bound `∑ l_m = ∑ r_m = d`, `B_λ = ∑ L_m B_λ R_m`, `rank(B_λ) ≤ ∑ min(l_m, r_m)`, and
   `2 * δ(A, λ) ≥ ∑ |l_m - r_m|` over arbitrary `[Field K]`.
5. `upper_triangular_exact_defect_all_n` (`M5`): All-`n ≥ 1`, all-field exact defect formula
   `δ_min(T_n(K)) = ⌊n²/4⌋` via literal `I_r` submatrix of the anti-diagonal functional `λ*`.
6. `poset_incidence_algebra_syntactic_criterion_and_peirce_bound` (`M6`): General finite-poset
   `[Fintype P] [PartialOrder P]` incidence-algebra syntactic-faithfulness iff criterion,
   minimal–maximal pair necessity/sufficiency, poset Peirce–Cartan bound, and tight witnesses on
   the `V`-poset (`d = 5, r = 3, δ = 2`) and diamond `B_2` (`d = 9, r = 6, δ = 3`).
7. `quantum_exterior_infinite_order_nakayama_wfa` (`M7`): 4-state quantum exterior WFA `Λ_q(2)` over
   arbitrary `[Field K]` (`q ≠ 0`) with `N = diag(1, q⁻¹, q, 1)`, generator intertwining, symmetry
   iff `q = 1`, exact order 2 at `q = -1` and strictly infinite order at `q = 2` over Mathlib `ℚ`.
8. `cyclic_nakayama_order3_and_m2_non_frobenius_functional` (`M8`): Over arbitrary `[Field K]`,
   6D `K(Ã_2)/J²` order-3 cyclic Nakayama WFA and `M_2(K)` functional-dependence dichotomy
   (`λ_tr` with `δ = 0` vs. syntactic `λ_{00}` with exact rank `2`, `δ = 2 > 0`).
9. `radical_square_zero_imbalance_failure_boundary` & `poset_k313_f2_vs_large_field_sharp_boundary` (`M9`):
   Two sharp failure boundaries: (1) 6D `K(K_2^{loop})/J²` has zero Peirce–Cartan imbalance yet
   `δ_min = 2`; (2) 7-element poset `K_{3,1,3}` (`d = 22`, cap `10`) achieves `δ_min = 12` for every
   field with `c ∉ {0, 1}` (instantiated on `ℚ` and `ZMod 3`), whereas over `ZMod 2` every syntactic
   functional has `rank ≤ 9` with exact attainment `δ_min = 13`.
-/

@[expose] public section

namespace FrobeniusWfaDefect

open Matrix Finset

universe u v

/-! ## Section 1 (M1): Matrix Factorization Rank ↔ Mathlib `Matrix.rank`, Rank–Nullity & Syntactic Kernels -/

/-- Matrix factorization rank bound: `M` factors as an `(m × r)` matrix times an `(r × n)` matrix. -/
def HasRankLe {K : Type u} [Field K] {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (r : ℕ) : Prop :=
  ∃ (U : Matrix (Fin m) (Fin r) K) (V : Matrix (Fin r) (Fin n) K), M = U * V

/-- Exact equivalence between matrix factorization rank and Mathlib `Matrix.rank`. -/
lemma hasRankLe_iff_rank_le {K : Type u} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (r : ℕ) :
    HasRankLe M r ↔ M.rank ≤ r := by
  constructor
  · rintro ⟨U, V, rfl⟩
    exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)
  · intro hr
    let k := M.rank
    have hk : k ≤ r := hr
    have hfin : Module.finrank K (LinearMap.range M.mulVecLin) = k :=
      Matrix.finrank_range_mulVecLin M
    let b : Module.Basis (Fin k) K (LinearMap.range M.mulVecLin) :=
      Module.finBasisOfFinrankEq K (LinearMap.range M.mulVecLin) hfin
    let U : Matrix (Fin m) (Fin r) K := Matrix.of fun i t =>
      if ht : t.val < k then (b ⟨t.val, ht⟩ : Fin m → K) i else 0
    let V : Matrix (Fin r) (Fin n) K := Matrix.of fun t j =>
      if ht : t.val < k then
        b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ ⟨t.val, ht⟩
      else 0
    refine ⟨U, V, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply]
    have hcol : M i j = (M.mulVecLin (Pi.single j 1)) i := by
      simp [Matrix.mulVec_single]
    rw [hcol]
    have hrepr : (⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ :
        LinearMap.range M.mulVecLin) =
        ∑ s : Fin k, b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ s • b s :=
      (b.sum_repr _).symm
    have hval := congrArg (fun v : LinearMap.range M.mulVecLin => (v : Fin m → K) i) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    rw [hval]
    have hsum_split :
        ∑ t : Fin r,
          (if ht : t.val < k then (b ⟨t.val, ht⟩ : Fin m → K) i else 0) *
          (if ht : t.val < k then
            b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ ⟨t.val, ht⟩ else 0) =
        ∑ s : Fin k,
          b.repr ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩ s *
          (b s : Fin m → K) i := by
      let emb : Fin k ↪ Fin r := ⟨fun s => ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl; intro s _
        have hs : (emb s).val < k := s.isLt
        have hfs : (⟨(emb s).val, hs⟩ : Fin k) = s := Fin.ext rfl
        simp only [hs, ↓reduceDIte, hfs, mul_comm]
      · intro t _ ht_not
        have hnot : ¬ t.val < k := fun hlt => ht_not (Finset.mem_map.mpr
          ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [hnot, ↓reduceDIte, mul_zero]
    exact hsum_split.symm

lemma rank_eq_iff_exact_factorization {K : Type u} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (r : ℕ) :
    M.rank = r ↔ HasRankLe M r ∧ ∀ s < r, ¬ HasRankLe M s := by
  simp only [hasRankLe_iff_rank_le]
  constructor
  · rintro rfl; exact ⟨le_rfl, fun s hs => Nat.not_le_of_lt hs⟩
  · rintro ⟨hle, hmin⟩
    by_contra hne
    exact hmin M.rank (Nat.lt_of_le_of_ne hle hne) le_rfl

lemma rank_submatrix_le_self {K : Type u} [Field K] {m n r s : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (rowIdx : Fin r → Fin m) (colIdx : Fin s → Fin n) :
    (M.submatrix rowIdx colIdx).rank ≤ M.rank := by
  let P : Matrix (Fin r) (Fin m) K := Matrix.of fun a i => if i = rowIdx a then 1 else 0
  let Q : Matrix (Fin n) (Fin s) K := Matrix.of fun j b => if j = colIdx b then 1 else 0
  have hfac : M.submatrix rowIdx colIdx = P * M * Q := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero]
  rw [hfac]
  exact (Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M)

lemma le_rank_of_submatrix_right_inv {K : Type u} [Field K] {m n r : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (rowIdx : Fin r → Fin m) (colIdx : Fin r → Fin n)
    (Sinv : Matrix (Fin r) (Fin r) K) (h : M.submatrix rowIdx colIdx * Sinv = 1) :
    r ≤ M.rank := by
  calc r = (1 : Matrix (Fin r) (Fin r) K).rank := by simp [Matrix.rank_one]
    _ = (M.submatrix rowIdx colIdx * Sinv).rank := by rw [h]
    _ ≤ (M.submatrix rowIdx colIdx).rank := Matrix.rank_mul_le_left _ _
    _ ≤ M.rank := rank_submatrix_le_self M rowIdx colIdx

lemma rank_add_le_sum {K : Type u} [Field K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hadd]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

lemma rank_finset_sum_le {K : Type u} [Field K] {ι : Type*} [DecidableEq ι] {m n : ℕ}
    (s : Finset ι) (F : ι → Matrix (Fin m) (Fin n) K) :
    (∑ i ∈ s, F i).rank ≤ ∑ i ∈ s, (F i).rank := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le_sum _ _).trans (Nat.add_le_add_left ih _)

lemma rank_eq_iff_isUnit {K : Type u} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K) :
    M.rank = d ↔ IsUnit M := by
  constructor
  · intro hr
    have hsurj : Function.Surjective M.mulVecLin := by
      have hfin : Module.finrank K (LinearMap.range M.mulVecLin) = Module.finrank K (Fin d → K) := by
        rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun]; exact hr
      have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
      intro y
      have hy : y ∈ LinearMap.range M.mulVecLin := by rw [htop]; trivial
      exact hy
    have hinj : Function.Injective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    let e : (Fin d → K) ≃ₗ[K] (Fin d → K) := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
    let N : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hN : ∀ v : Fin d → K, N *ᵥ v = e.symm v := fun v => by
      have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      ext i
      simp only [Matrix.mulVec, dotProduct, N, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    have hMN : M * N = 1 := by
      ext i j
      have h' : (M * N) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec, hN]
        exact e.apply_symm_apply (Pi.single j 1)
      have hi := congrFun h' i
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
    have hNM : N * M = 1 := by
      ext i j
      have h' : (N * M) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec, hN]
        exact e.symm_apply_apply (Pi.single j 1)
      have hi := congrFun h' i
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  · rintro ⟨⟨M, N, hMN, _⟩, rfl⟩
    apply le_antisymm
    · exact Matrix.rank_le_width M
    · calc d = (1 : Matrix (Fin d) (Fin d) K).rank := by simp [Matrix.rank_one]
        _ = (M * N).rank := by rw [hMN]
        _ ≤ M.rank := Matrix.rank_mul_le_left M N

/-! ### Finite-Dimensional Associative Unital Algebras & Syntactic Kernels -/

/-- Finite-dimensional associative unital `K`-algebra of dimension `d` given by structure constants
`e_i * e_j = ∑_l struct i j l • e_l` and unit `one : Fin d → K` (defined over any `[CommRing K]`). -/
structure FinAlg (K : Type u) [CommRing K] (d : ℕ) where
  struct : Fin d → Fin d → Fin d → K
  one : Fin d → K
  mul_assoc_basis : ∀ i j k l : Fin d,
    ∑ t : Fin d, struct i j t * struct t k l = ∑ t : Fin d, struct i t l * struct j k t
  one_mul_basis : ∀ j l : Fin d, ∑ i : Fin d, one i * struct i j l = if j = l then 1 else 0
  mul_one_basis : ∀ i l : Fin d, ∑ j : Fin d, struct i j l * one j = if i = l then 1 else 0

/-- Bilinear algebra multiplication on `Fin d → K`. -/
def algMul {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x y : Fin d → K) : Fin d → K :=
  fun l => ∑ i : Fin d, ∑ j : Fin d, (x i * y j) * A.struct i j l

/-- Evaluation of linear functional `lam : Fin d → K` on `x : Fin d → K`. -/
def algEval {K : Type u} [CommRing K] {d : ℕ} (lam x : Fin d → K) : K :=
  dotProduct lam x

/-- Associative bilinear form `β_λ(x, y) := λ(x y)`. -/
def assocForm {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (lam x y : Fin d → K) : K :=
  algEval lam (algMul A x y)

/-- Gram matrix `(B_λ)_{i,j} = λ(e_i e_j)` of the associative bilinear form `β_λ`. -/
def gramMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (lam : Fin d → K) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => ∑ l : Fin d, lam l * A.struct i j l

/-- The Frobenius defect `δ(A, λ) := d - rank_K(B_λ)`. -/
noncomputable def frobeniusDefect {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d)
    (lam : Fin d → K) : ℕ :=
  d - (gramMat A lam).rank

/-- Right-multiplication matrix `(M_a)_{i,l} = (e_i · a)_l` (row-vector action `x ᵥ* M_a = x · a`). -/
def rightMulMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (a : Fin d → K) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i l => ∑ j : Fin d, A.struct i j l * a j

/-- Left-multiplication matrix `(L_a)_{l,j} = (a · e_j)_l` (column-vector action `L_a *ᵥ y = a · y`). -/
def leftMulMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (a : Fin d → K) :
    Matrix (Fin d) (Fin d) K :=
  Matrix.of fun l j => ∑ i : Fin d, a i * A.struct i j l

lemma algMul_assoc {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x y z : Fin d → K) :
    algMul A (algMul A x y) z = algMul A x (algMul A y z) := by
  ext l
  simp only [algMul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ t : Fin d, ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          x i * y j * A.struct i j t * z k * A.struct t k l
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (x i * y j * z k) * ∑ t : Fin d, A.struct i j t * A.struct t k l := by
        rw [Finset.sum_comm]
        trans ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin d,
            x i * y j * z k * (A.struct i j t * A.struct t k l)
        · apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro t _; ring
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (x i * y j * z k) * ∑ t : Fin d, A.struct i t l * A.struct j k t := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        rw [A.mul_assoc_basis i j k l]
    _ = ∑ i : Fin d, ∑ t : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          x i * (y j * z k * A.struct j k t) * A.struct i t l := by
        apply Finset.sum_congr rfl; intro i _
        trans ∑ j : Fin d, ∑ t : Fin d, ∑ k : Fin d,
            x i * (y j * z k * A.struct j k t) * A.struct i t l
        · apply Finset.sum_congr rfl; intro j _
          trans ∑ k : Fin d, ∑ t : Fin d, x i * (y j * z k * A.struct j k t) * A.struct i t l
          · apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]

lemma algMul_one_left {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x : Fin d → K) :
    algMul A A.one x = x := by
  ext l
  simp only [algMul]
  rw [Finset.sum_comm]
  have h : ∀ j : Fin d, ∑ i : Fin d, A.one i * x j * A.struct i j l =
      if j = l then x l else 0 := fun j => by
    calc ∑ i : Fin d, A.one i * x j * A.struct i j l
        = x j * ∑ i : Fin d, A.one i * A.struct i j l := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = x j * (if j = l then 1 else 0) := by rw [A.one_mul_basis j l]
      _ = if j = l then x l else 0 := by by_cases hjl : j = l <;> simp [hjl]
  simp [h]

lemma algMul_one_right {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x : Fin d → K) :
    algMul A x A.one = x := by
  ext l
  simp only [algMul]
  have h : ∀ i : Fin d, ∑ j : Fin d, x i * A.one j * A.struct i j l =
      if i = l then x l else 0 := fun i => by
    calc ∑ j : Fin d, x i * A.one j * A.struct i j l
        = x i * ∑ j : Fin d, A.struct i j l * A.one j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = x i * (if i = l then 1 else 0) := by rw [A.mul_one_basis i l]
      _ = if i = l then x l else 0 := by by_cases hil : i = l <;> simp [hil]
  simp [h]

lemma algMul_add_left {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x y z : Fin d → K) :
    algMul A (x + y) z = algMul A x z + algMul A y z := by
  ext l; simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

lemma algMul_add_right {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x y z : Fin d → K) :
    algMul A x (y + z) = algMul A x y + algMul A x z := by
  ext l; simp only [algMul, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

lemma algMul_zero_left {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (y : Fin d → K) :
    algMul A 0 y = 0 := by
  ext l; simp [algMul]

lemma algMul_zero_right {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (x : Fin d → K) :
    algMul A x 0 = 0 := by
  ext l; simp [algMul]

lemma algMul_smul_left {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (c : K) (x y : Fin d → K) :
    algMul A (c • x) y = c • algMul A x y := by
  ext l; simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

lemma algMul_smul_right {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (c : K) (x y : Fin d → K) :
    algMul A x (c • y) = c • algMul A x y := by
  ext l; simp only [algMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

lemma algMul_eq_vecMul_rightMulMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d)
    (x a : Fin d → K) :
    algMul A x a = x ᵥ* rightMulMat A a := by
  ext l
  simp only [algMul, Matrix.vecMul, dotProduct, rightMulMat, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

lemma algMul_eq_mulVec_leftMulMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d)
    (a y : Fin d → K) :
    algMul A a y = leftMulMat A a *ᵥ y := by
  ext l
  simp only [algMul, Matrix.mulVec, dotProduct, leftMulMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; ring

lemma rightMulMat_mul {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (a b : Fin d → K) :
    rightMulMat A (algMul A a b) = rightMulMat A a * rightMulMat A b := by
  ext i l
  have h1 : ∀ c : Fin d → K, (Pi.single i (1 : K) ᵥ* rightMulMat A c) l = rightMulMat A c i l :=
    fun c => by simp [Matrix.single_vecMul]
  rw [← h1 (algMul A a b), ← algMul_eq_vecMul_rightMulMat, ← algMul_assoc,
    algMul_eq_vecMul_rightMulMat, algMul_eq_vecMul_rightMulMat, Matrix.vecMul_vecMul]
  simp [Matrix.single_vecMul]

lemma leftMulMat_mul {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) (a b : Fin d → K) :
    leftMulMat A (algMul A a b) = leftMulMat A a * leftMulMat A b := by
  ext l j
  have h1 : ∀ c : Fin d → K, (leftMulMat A c *ᵥ Pi.single j (1 : K)) l = leftMulMat A c l j :=
    fun c => by simp [Matrix.mulVec_single]
  rw [← h1 (algMul A a b), ← algMul_eq_mulVec_leftMulMat, algMul_assoc,
    algMul_eq_mulVec_leftMulMat, algMul_eq_mulVec_leftMulMat, Matrix.mulVec_mulVec]
  simp [Matrix.mulVec_single]

lemma rightMulMat_one {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) :
    rightMulMat A A.one = 1 := by
  ext i l; simp [rightMulMat, A.mul_one_basis i l, Matrix.one_apply]

lemma leftMulMat_one {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d) :
    leftMulMat A A.one = 1 := by
  ext l j; simp [leftMulMat, A.one_mul_basis j l, Matrix.one_apply, eq_comm]

lemma assocForm_eq_dotProduct_gramMat {K : Type u} [CommRing K] {d : ℕ} (A : FinAlg K d)
    (lam x y : Fin d → K) :
    assocForm A lam x y = dotProduct x (gramMat A lam *ᵥ y) := by
  simp only [assocForm, algEval, algMul, dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _; ring

/-- Left radical submodule `ker_L(β_λ) = {x | ∀ y, λ(x y) = 0} = ker((B_λ)ᵀ)`. -/
def leftKerSubmodule {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (lam : Fin d → K) :
    Submodule K (Fin d → K) :=
  LinearMap.ker (gramMat A lam)ᵀ.mulVecLin

/-- Right radical submodule `ker_R(β_λ) = {y | ∀ x, λ(x y) = 0} = ker(B_λ)`. -/
def rightKerSubmodule {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (lam : Fin d → K) :
    Submodule K (Fin d → K) :=
  LinearMap.ker (gramMat A lam).mulVecLin

lemma mem_leftKerSubmodule_iff {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d)
    (lam x : Fin d → K) :
    x ∈ leftKerSubmodule A lam ↔ ∀ y : Fin d → K, assocForm A lam x y = 0 := by
  simp only [leftKerSubmodule, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx y
    rw [assocForm_eq_dotProduct_gramMat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx,
      zero_dotProduct]
  · intro h
    ext j
    have hj := h (Pi.single j 1)
    rw [assocForm_eq_dotProduct_gramMat, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hj
    simpa [dotProduct_single] using hj

lemma mem_rightKerSubmodule_iff {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d)
    (lam y : Fin d → K) :
    y ∈ rightKerSubmodule A lam ↔ ∀ x : Fin d → K, assocForm A lam x y = 0 := by
  simp only [rightKerSubmodule, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hy x
    rw [assocForm_eq_dotProduct_gramMat, hy, dotProduct_zero]
  · intro h
    ext i
    have hi := h (Pi.single i 1)
    rw [assocForm_eq_dotProduct_gramMat] at hi
    simpa [single_dotProduct] using hi

/-- Membership in the two-sided syntactic ideal `I_λ = {x | ∀ u v, λ(u x v) = 0}`. -/
def InSyntacticIdeal {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (lam x : Fin d → K) : Prop :=
  ∀ u v : Fin d → K, assocForm A lam (algMul A u x) v = 0

/-- Two-sided syntactic faithfulness: `I_λ = 0`. -/
def IsSyntactic {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (lam : Fin d → K) : Prop :=
  ∀ x : Fin d → K, InSyntacticIdeal A lam x → x = 0

/-- Commutativity of a `FinAlg K d`. -/
def IsCommAlg {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) : Prop :=
  ∀ i j l : Fin d, A.struct i j l = A.struct j i l

lemma algMul_comm_of_comm {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (hcomm : IsCommAlg A)
    (x y : Fin d → K) :
    algMul A x y = algMul A y x := by
  ext l; simp only [algMul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm (x i) (y j), hcomm i j l]

/-- **Main Theorem 1 (`M1`: `rank_nullity_and_syntactic_kernel_hierarchy`)**:
Over ANY Mathlib `[Field K]` and ANY finite-dimensional associative unital algebra `A` with
functional `λ`:
1. Exact rank `r := (gramMat A lam).rank ≤ d` agrees with exact factorization rank and is transpose
   invariant (`(gramMat A lam)ᵀ.rank = r`);
2. Equal left & right radical dimensions via Mathlib rank–nullity:
   `Module.finrank K (leftKerSubmodule A lam) = d - r` and
   `Module.finrank K (rightKerSubmodule A lam) = d - r`;
3. Syntactic kernel hierarchy: `I_λ ⊆ ker_L(β_λ) ∩ ker_R(β_λ)`;
4. Commutative collapse: if `IsCommAlg A`, then `I_λ = ker_L(β_λ) = ker_R(β_λ)`. -/
theorem rank_nullity_and_syntactic_kernel_hierarchy {K : Type u} [Field K] {d : ℕ}
    (A : FinAlg K d) (lam : Fin d → K) :
    let G := gramMat A lam
    let r := G.rank
    (r ≤ d ∧
      (HasRankLe G r ∧ ∀ s < r, ¬ HasRankLe G s) ∧
      Gᵀ.rank = r ∧
      Module.finrank K (leftKerSubmodule A lam) = d - r ∧
      Module.finrank K (rightKerSubmodule A lam) = d - r) ∧
    (∀ x : Fin d → K, InSyntacticIdeal A lam x →
      x ∈ leftKerSubmodule A lam ∧ x ∈ rightKerSubmodule A lam) ∧
    (IsCommAlg A → ∀ x : Fin d → K,
      (InSyntacticIdeal A lam x ↔ x ∈ leftKerSubmodule A lam) ∧
      (InSyntacticIdeal A lam x ↔ x ∈ rightKerSubmodule A lam)) := by
  dsimp only
  let G := gramMat A lam
  let r := G.rank
  have hr_le : r ≤ d := (Matrix.rank_le_width G).trans (by simp)
  have hGT : Gᵀ.rank = r := Matrix.rank_transpose G
  have hkerR : Module.finrank K (rightKerSubmodule A lam) = d - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hrn
    change r + Module.finrank K (rightKerSubmodule A lam) = d at hrn
    omega
  have hkerL : Module.finrank K (leftKerSubmodule A lam) = d - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Gᵀ.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hGT, Module.finrank_fin_fun] at hrn
    change r + Module.finrank K (leftKerSubmodule A lam) = d at hrn
    omega
  refine ⟨⟨hr_le, (rank_eq_iff_exact_factorization G r).mp rfl, hGT, hkerL, hkerR⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_leftKerSubmodule_iff, mem_rightKerSubmodule_iff]
    refine ⟨fun y => ?_, fun u => ?_⟩
    · have h := hx A.one y; rwa [algMul_one_left] at h
    · have h := hx u A.one; simpa [assocForm, algMul_one_right] using h
  · intro hcomm x
    rw [mem_leftKerSubmodule_iff, mem_rightKerSubmodule_iff]
    constructor
    · constructor
      · intro hx y; have h := hx A.one y; rwa [algMul_one_left] at h
      · intro hx u v
        rw [algMul_comm_of_comm A hcomm u x, assocForm, algMul_assoc]
        exact hx (algMul A u v)
    · constructor
      · intro hx u; have h := hx u A.one; simpa [assocForm, algMul_one_right] using h
      · intro hx u v
        rw [assocForm, algMul_assoc, algMul_comm_of_comm A hcomm x v, ← algMul_assoc]
        exact hx (algMul A u v)

/-! ## Section 2 (M2): Frobenius Collapse Dichotomy & WFA Hankel Identity -/

/-- Weighted Finite Automaton (WFA) over `K` with alphabet `Alph` and state-space dimension `r`. -/
structure WFA (K : Type u) [Field K] (Alph : Type v) (r : ℕ) where
  alpha : Fin r → K
  trans : Alph → Matrix (Fin r) (Fin r) K
  gamma : Fin r → K

/-- Word transition matrix `M_w = M_{a_1} ⋯ M_{a_k}` (row-vector convention `v ↦ v ᵥ* M_a`). -/
def wfaWordMat {K : Type u} [Field K] {Alph : Type v} {r : ℕ} (W : WFA K Alph r) :
    List Alph → Matrix (Fin r) (Fin r) K
  | [] => 1
  | a :: w => W.trans a * wfaWordMat W w

/-- Formal power series `S_W(w) = α M_w γ` recognized by a WFA `W`. -/
def wfaSeries {K : Type u} [Field K] {Alph : Type v} {r : ℕ} (W : WFA K Alph r) (w : List Alph) : K :=
  dotProduct (W.alpha ᵥ* wfaWordMat W w) W.gamma

/-- Canonical regular WFA associated to `(A, λ)` and a letter-to-algebra map `φ : Alph → Fin d → K`. -/
def algRegularWFA {K : Type u} [Field K] {Alph : Type v} {d : ℕ} (A : FinAlg K d)
    (lam : Fin d → K) (φ : Alph → Fin d → K) : WFA K Alph d where
  alpha := A.one
  trans := fun a => rightMulMat A (φ a)
  gamma := lam

/-- Algebra evaluation of a word `w = a_1 ⋯ a_k` under `φ : Alph → Fin d → K`. -/
def algWordEval {K : Type u} [Field K] {Alph : Type v} {d : ℕ} (A : FinAlg K d)
    (φ : Alph → Fin d → K) : List Alph → Fin d → K
  | [] => A.one
  | a :: w => algMul A (φ a) (algWordEval A φ w)

lemma algWordEval_append {K : Type u} [Field K] {Alph : Type v} {d : ℕ} (A : FinAlg K d)
    (φ : Alph → Fin d → K) (u w : List Alph) :
    algWordEval A φ (u ++ w) = algMul A (algWordEval A φ u) (algWordEval A φ w) := by
  induction u with
  | nil => simp [algWordEval, algMul_one_left]
  | cons a u' ih => simp [algWordEval, ih, algMul_assoc]

lemma algRegularWFA_wordMat {K : Type u} [Field K] {Alph : Type v} {d : ℕ} (A : FinAlg K d)
    (lam : Fin d → K) (φ : Alph → Fin d → K) (w : List Alph) :
    wfaWordMat (algRegularWFA A lam φ) w = rightMulMat A (algWordEval A φ w) := by
  induction w with
  | nil => simp [wfaWordMat, algWordEval, rightMulMat_one]
  | cons a w' ih =>
    change rightMulMat A (φ a) * wfaWordMat (algRegularWFA A lam φ) w' =
      rightMulMat A (algMul A (φ a) (algWordEval A φ w'))
    rw [ih, rightMulMat_mul]

lemma algRegularWFA_series {K : Type u} [Field K] {Alph : Type v} {d : ℕ} (A : FinAlg K d)
    (lam : Fin d → K) (φ : Alph → Fin d → K) (w : List Alph) :
    wfaSeries (algRegularWFA A lam φ) w = algEval lam (algWordEval A φ w) := by
  dsimp only [wfaSeries, algEval]
  rw [algRegularWFA_wordMat]
  change dotProduct (A.one ᵥ* rightMulMat A (algWordEval A φ w)) lam =
    dotProduct lam (algWordEval A φ w)
  rw [← algMul_eq_vecMul_rightMulMat, algMul_one_left, dotProduct_comm]

/-- Finite Hankel block `G_{ij} = S_W(u_i ++ u_j)` indexed by a word tuple `U : Fin d → List Alph`. -/
def hankelBlock {K : Type u} [Field K] {Alph : Type v} {r d : ℕ} (W : WFA K Alph r)
    (U : Fin d → List Alph) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => wfaSeries W (U i ++ U j)

/-- A Frobenius pair `(A, λ)`: both left and right regular pairings `A → A*` are bijective. -/
def IsFrobeniusPair {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) (lam : Fin d → K) : Prop :=
  Function.Bijective (fun x : Fin d → K => (gramMat A lam)ᵀ *ᵥ x) ∧
  Function.Bijective (fun y : Fin d → K => gramMat A lam *ᵥ y)

/-- **Main Theorem 2 (`M2`: `frobenius_collapse_dichotomy_and_wfa_hankel_identity`)**:
Over ANY Mathlib `[Field K]` and ANY `d`-dimensional associative unital algebra `(A, λ)`:
1. **WFA–Gram Hankel Identity**: For any regular WFA `W = algRegularWFA A lam φ` and word tuple
   `U : Fin d → List Alph`, `hankelBlock W U = P * gramMat A lam * Pᵀ`, specializing to
   `hankelBlock W U = gramMat A lam` when `algWordEval A φ (U i) = Pi.single i 1`.
2. **Exact Frobenius Collapse Dichotomy**:
   `frobeniusDefect A lam = 0 ↔ (gramMat A lam).rank = d ↔ IsUnit (gramMat A lam) ↔
    IsFrobeniusPair A lam ↔ (∀ x, x ∈ leftKerSubmodule A lam → x = 0)`,
   and any of these implies two-sided syntactic faithfulness `IsSyntactic A lam`. -/
theorem frobenius_collapse_dichotomy_and_wfa_hankel_identity {K : Type u} [Field K] {d : ℕ}
    (A : FinAlg K d) (lam : Fin d → K) :
    (∀ {Alph : Type v} (φ : Alph → Fin d → K) (U : Fin d → List Alph),
      let P : Matrix (Fin d) (Fin d) K := Matrix.of fun i k => algWordEval A φ (U i) k
      hankelBlock (algRegularWFA A lam φ) U = P * gramMat A lam * Pᵀ ∧
      ((∀ i, algWordEval A φ (U i) = Pi.single i 1) →
        hankelBlock (algRegularWFA A lam φ) U = gramMat A lam)) ∧
    ((frobeniusDefect A lam = 0 ↔ (gramMat A lam).rank = d) ∧
     ((gramMat A lam).rank = d ↔ IsUnit (gramMat A lam)) ∧
     (IsUnit (gramMat A lam) ↔ IsFrobeniusPair A lam) ∧
     (IsFrobeniusPair A lam ↔ ∀ x : Fin d → K, x ∈ leftKerSubmodule A lam → x = 0) ∧
     (IsFrobeniusPair A lam → IsSyntactic A lam)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Alph φ U
    dsimp only
    let P : Matrix (Fin d) (Fin d) K := Matrix.of fun i k => algWordEval A φ (U i) k
    have hgen : hankelBlock (algRegularWFA A lam φ) U = P * gramMat A lam * Pᵀ := by
      ext i j
      simp only [hankelBlock, Matrix.of_apply, algRegularWFA_series, algWordEval_append]
      change assocForm A lam (algWordEval A φ (U i)) (algWordEval A φ (U j)) =
        (P * gramMat A lam * Pᵀ) i j
      rw [assocForm_eq_dotProduct_gramMat]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        P, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _; ring
    refine ⟨hgen, fun hbasis => ?_⟩
    have hP : P = 1 := by
      ext i k; simp [P, hbasis i, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hgen, hP, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  · have hr_le : (gramMat A lam).rank ≤ d := (Matrix.rank_le_width _).trans (by simp)
    simp only [frobeniusDefect]; omega
  · exact rank_eq_iff_isUnit (gramMat A lam)
  · constructor
    · rintro ⟨⟨G, Ginv, hGG, hGinvG⟩, hGeq⟩
      dsimp only at hGeq
      subst hGeq
      have hGT : (gramMat A lam)ᵀ * Ginvᵀ = 1 := by
        rw [← Matrix.transpose_mul, hGinvG, Matrix.transpose_one]
      have hGinvT : Ginvᵀ * (gramMat A lam)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
      constructor
      · refine ⟨fun x y hxy => ?_, fun b => ⟨Ginvᵀ *ᵥ b, by
          dsimp only; rw [Matrix.mulVec_mulVec, hGT, Matrix.one_mulVec]⟩⟩
        have h := congrArg (Ginvᵀ *ᵥ ·) hxy
        dsimp only at h
        simpa [Matrix.mulVec_mulVec, hGinvT] using h
      · refine ⟨fun x y hxy => ?_, fun b => ⟨Ginv *ᵥ b, by
          dsimp only; rw [Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]⟩⟩
        have h := congrArg (Ginv *ᵥ ·) hxy
        dsimp only at h
        simpa [Matrix.mulVec_mulVec, hGinvG] using h
    · rintro ⟨_, hR⟩
      rw [← rank_eq_iff_isUnit, ← Matrix.finrank_range_mulVecLin]
      have htop : LinearMap.range (gramMat A lam).mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hR.2
      rw [htop, finrank_top, Module.finrank_fin_fun]
  · constructor
    · rintro ⟨hL, _⟩ x hx
      apply hL.1
      have hx' : (gramMat A lam)ᵀ *ᵥ x = 0 := by
        simpa only [leftKerSubmodule, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hx
      simpa only [Matrix.mulVec_zero] using hx'
    · intro htriv
      have hbot : leftKerSubmodule A lam = ⊥ := by
        rw [Submodule.eq_bot_iff]; exact htriv
      have hinjL : Function.Injective (gramMat A lam)ᵀ.mulVecLin :=
        LinearMap.ker_eq_bot.mp hbot
      have hsurjL : Function.Surjective (gramMat A lam)ᵀ.mulVecLin :=
        LinearMap.injective_iff_surjective.mp hinjL
      have hrankT : (gramMat A lam)ᵀ.rank = d := by
        rw [← Matrix.finrank_range_mulVecLin]
        have htop : LinearMap.range (gramMat A lam)ᵀ.mulVecLin = ⊤ :=
          LinearMap.range_eq_top.mpr hsurjL
        rw [htop, finrank_top, Module.finrank_fin_fun]
      have hrank : (gramMat A lam).rank = d := by rwa [Matrix.rank_transpose] at hrankT
      rcases (rank_eq_iff_isUnit _).mp hrank with ⟨⟨G, Ginv, hGG, hGinvG⟩, hGeq⟩
      dsimp only at hGeq
      dsimp only [IsFrobeniusPair]
      rw [← hGeq]
      have hGT : Gᵀ * Ginvᵀ = 1 := by rw [← Matrix.transpose_mul, hGinvG, Matrix.transpose_one]
      have hGinvT : Ginvᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
      exact ⟨⟨fun x y hxy => by dsimp only at hxy; simpa [Matrix.mulVec_mulVec, hGinvT] using congrArg (Ginvᵀ *ᵥ ·) hxy,
              fun b => ⟨Ginvᵀ *ᵥ b, by dsimp only; rw [Matrix.mulVec_mulVec, hGT, Matrix.one_mulVec]⟩⟩,
             ⟨fun x y hxy => by dsimp only at hxy; simpa [Matrix.mulVec_mulVec, hGinvG] using congrArg (Ginv *ᵥ ·) hxy,
              fun b => ⟨Ginv *ᵥ b, by dsimp only; rw [Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]⟩⟩⟩
  · rintro ⟨hL, _⟩ x hx
    apply hL.1
    have hmem := (rank_nullity_and_syntactic_kernel_hierarchy A lam).2.1 x hx
    have hx' : (gramMat A lam)ᵀ *ᵥ x = 0 := by
      simpa only [leftKerSubmodule, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem.1
    simpa only [Matrix.mulVec_zero] using hx'

/-! ## Section 3 (M3): Constructive Hankel-Asymmetry Nakayama Operator & WFA Intertwining -/

/-- **Main Theorem 3 (`M3`: `hankel_asymmetry_nakayama_and_wfa_intertwining`)**:
Purely constructive (`[propext, Quot.sound]`, zero `Classical.choice`) over ANY Mathlib `[Field K]`.
For any Frobenius pair `(A, λ)` with explicit Hankel Gram inverse `Ginv` (`G * Ginv = 1`, `Ginv * G = 1`),
let `N := Ginv * Gᵀ` and `ν x := N *ᵥ x`. Then:
1. `G * N = Gᵀ`, `N * (Ginvᵀ * G) = 1`, `(Ginvᵀ * G) * N = 1`;
2. **Twisted cyclicity**: `λ(x y) = λ(y · ν(x))` for all `x, y`;
3. **Nakayama algebra automorphism**: `ν(1) = 1`, `ν(x + y) = ν(x) + ν(y)`, `ν(c • x) = c • ν(x)`,
   `ν(x y) = ν(x) ν(y)`, and `Function.Bijective ν`;
4. **WFA transition-matrix intertwining law**: `M_a * Nᵀ = Nᵀ * M_{ν(a)}` for every `a`;
5. **Symmetric Frobenius characterization**: `G = Gᵀ ↔ N = 1 ↔ ∀ x y, λ(x y) = λ(y x)`. -/
theorem hankel_asymmetry_nakayama_and_wfa_intertwining {K : Type u} [CommRing K] {d : ℕ}
    (A : FinAlg K d) (lam : Fin d → K) (Ginv : Matrix (Fin d) (Fin d) K)
    (hGG : gramMat A lam * Ginv = 1) (hGinvG : Ginv * gramMat A lam = 1) :
    let G := gramMat A lam
    let N := Ginv * Gᵀ
    let Ninv := Ginvᵀ * G
    let ν : (Fin d → K) → (Fin d → K) := fun x => N *ᵥ x
    (G * N = Gᵀ ∧ N * Ninv = 1 ∧ Ninv * N = 1) ∧
    (∀ x y : Fin d → K, assocForm A lam x y = assocForm A lam y (ν x)) ∧
    (ν A.one = A.one ∧
      (∀ x y, ν (x + y) = ν x + ν y) ∧
      (∀ (c : K) x, ν (c • x) = c • ν x) ∧
      (∀ x y, ν (algMul A x y) = algMul A (ν x) (ν y)) ∧
      Function.Bijective ν) ∧
    (∀ a : Fin d → K, rightMulMat A a * Nᵀ = Nᵀ * rightMulMat A (ν a)) ∧
    ((G = Gᵀ ↔ N = 1) ∧ (N = 1 ↔ ∀ x y : Fin d → K, assocForm A lam x y = assocForm A lam y x)) := by
  dsimp only
  let G := gramMat A lam
  let N := Ginv * Gᵀ
  let Ninv := Ginvᵀ * G
  let ν : (Fin d → K) → (Fin d → K) := fun x => N *ᵥ x
  have hGT : Gᵀ * Ginvᵀ = 1 := by rw [← Matrix.transpose_mul, hGinvG, Matrix.transpose_one]
  have hGinvT : Ginvᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGG, Matrix.transpose_one]
  have hGN : G * N = Gᵀ := by
    dsimp only [N]; rw [← Matrix.mul_assoc, hGG, Matrix.one_mul]
  have hNNinv : N * Ninv = 1 := by
    dsimp only [N, Ninv]
    calc Ginv * Gᵀ * (Ginvᵀ * G) = Ginv * (Gᵀ * Ginvᵀ) * G := by simp [Matrix.mul_assoc]
      _ = Ginv * G := by rw [hGT, Matrix.mul_one]
      _ = 1 := hGinvG
  have hNinvN : Ninv * N = 1 := by
    dsimp only [N, Ninv]
    calc Ginvᵀ * G * (Ginv * Gᵀ) = Ginvᵀ * (G * Ginv) * Gᵀ := by simp [Matrix.mul_assoc]
      _ = Ginvᵀ * Gᵀ := by rw [hGG, Matrix.mul_one]
      _ = 1 := hGinvT
  have hcancelR : ∀ u v : Fin d → K, (∀ z : Fin d → K, assocForm A lam z u = assocForm A lam z v) → u = v := by
    intro u v h
    have hGu : G *ᵥ u = G *ᵥ v := by
      ext i
      have hi := h (Pi.single i 1)
      rw [assocForm_eq_dotProduct_gramMat, assocForm_eq_dotProduct_gramMat] at hi
      simpa [single_dotProduct] using hi
    have := congrArg (Ginv *ᵥ ·) hGu
    simpa [Matrix.mulVec_mulVec, G, hGinvG] using this
  have htwist : ∀ x y : Fin d → K, assocForm A lam x y = assocForm A lam y (ν x) := by
    intro x y
    rw [assocForm_eq_dotProduct_gramMat, assocForm_eq_dotProduct_gramMat]
    dsimp only [ν]
    rw [Matrix.mulVec_mulVec, hGN, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact dotProduct_comm _ _
  have hν_one : ν A.one = A.one := by
    apply hcancelR; intro z
    rw [← htwist]; simp [assocForm, algMul_one_left, algMul_one_right]
  have hν_mul : ∀ x y : Fin d → K, ν (algMul A x y) = algMul A (ν x) (ν y) := by
    intro x y
    apply hcancelR; intro z
    calc assocForm A lam z (ν (algMul A x y))
        = assocForm A lam (algMul A x y) z := (htwist (algMul A x y) z).symm
      _ = assocForm A lam x (algMul A y z) := by simp [assocForm, algMul_assoc]
      _ = assocForm A lam (algMul A y z) (ν x) := htwist x (algMul A y z)
      _ = assocForm A lam y (algMul A z (ν x)) := by simp [assocForm, algMul_assoc]
      _ = assocForm A lam (algMul A z (ν x)) (ν y) := htwist y (algMul A z (ν x))
      _ = assocForm A lam z (algMul A (ν x) (ν y)) := by simp [assocForm, algMul_assoc]
  have hν_bij : Function.Bijective ν :=
    ⟨fun x y hxy => by simpa [ν, Matrix.mulVec_mulVec, hNinvN] using congrArg (Ninv *ᵥ ·) hxy,
     fun y => ⟨Ninv *ᵥ y, by simp [ν, Matrix.mulVec_mulVec, hNNinv]⟩⟩
  have hinter : ∀ a : Fin d → K, rightMulMat A a * Nᵀ = Nᵀ * rightMulMat A (ν a) := by
    intro a
    ext i j
    have hvec : ∀ x : Fin d → K, (x ᵥ* (rightMulMat A a * Nᵀ)) = (x ᵥ* (Nᵀ * rightMulMat A (ν a))) := by
      intro x
      have h1 : x ᵥ* (rightMulMat A a * Nᵀ) = ν (algMul A x a) := by
        rw [← Matrix.vecMul_vecMul, ← algMul_eq_vecMul_rightMulMat, Matrix.vecMul_transpose]
      have h2 : x ᵥ* (Nᵀ * rightMulMat A (ν a)) = algMul A (ν x) (ν a) := by
        rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, ← algMul_eq_vecMul_rightMulMat]
      rw [h1, h2, hν_mul x a]
    have hi := congrFun (hvec (Pi.single i 1)) j
    simpa [Matrix.single_vecMul] using hi
  refine ⟨⟨hGN, hNNinv, hNinvN⟩, htwist,
    ⟨hν_one, fun x y => Matrix.mulVec_add N x y, fun c x => Matrix.mulVec_smul N c x, hν_mul, hν_bij⟩,
    hinter, ?_, ?_⟩
  · constructor
    · intro hsym; change Ginv * Gᵀ = 1; rw [← hsym, hGinvG]
    · intro hN1
      have hN1' : N = 1 := hN1
      rw [← hGN, hN1', Matrix.mul_one]
  · constructor
    · intro hN1 x y
      have hN1' : N = 1 := hN1
      rw [htwist x y]; dsimp only [ν]; rw [hN1', Matrix.one_mulVec]
    · intro hsym
      have hN1_vec : ∀ x : Fin d → K, ν x = x := fun x =>
        hcancelR (ν x) x (fun z => by rw [← htwist, hsym])
      ext i j
      have hj := congrFun (hN1_vec (Pi.single j 1)) i
      simpa [ν, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hj

/-! ## Section 4 (M4): Universal Peirce–Cartan Dimension-Imbalance Lower Bound -/

/-- Complete family of orthogonal idempotents `e : Fin n → Fin d → K` in `A`. -/
def IsCompleteOrthIdempotents {K : Type u} [Field K] {d n : ℕ} (A : FinAlg K d)
    (e : Fin n → Fin d → K) : Prop :=
  (∑ m : Fin n, e m = A.one) ∧
  (∀ m k : Fin n, algMul A (e m) (e k) = if m = k then e m else 0)

lemma rightMulMat_sum {K : Type u} [Field K] {d n : ℕ} (A : FinAlg K d) (e : Fin n → Fin d → K) :
    rightMulMat A (∑ m : Fin n, e m) = ∑ m : Fin n, rightMulMat A (e m) := by
  ext i l
  simp only [rightMulMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma leftMulMat_sum {K : Type u} [Field K] {d n : ℕ} (A : FinAlg K d) (e : Fin n → Fin d → K) :
    leftMulMat A (∑ m : Fin n, e m) = ∑ m : Fin n, leftMulMat A (e m) := by
  ext l j
  simp only [leftMulMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma rightMulMat_zero {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) :
    rightMulMat A 0 = 0 := by
  ext i l; simp [rightMulMat]

lemma leftMulMat_zero {K : Type u} [Field K] {d : ℕ} (A : FinAlg K d) :
    leftMulMat A 0 = 0 := by
  ext l j; simp [leftMulMat]

/-- Orthogonal projection rank partition: if `P_m * P_k = δ_{mk} P_m` and `∑ P_m = 1`, then
`∑_m rank(P_m) = d` over ANY Mathlib `[Field K]`. -/
lemma orth_proj_rank_sum {K : Type u} [Field K] {d n : ℕ} (P : Fin n → Matrix (Fin d) (Fin d) K)
    (hsum : ∑ m : Fin n, P m = 1)
    (horth : ∀ m k : Fin n, P m * P k = if m = k then P m else 0) :
    ∑ m : Fin n, (P m).rank = d := by
  have hge : d ≤ ∑ m : Fin n, (P m).rank := by
    calc d = (1 : Matrix (Fin d) (Fin d) K).rank := by simp [Matrix.rank_one]
      _ = (∑ m : Fin n, P m).rank := by rw [hsum]
      _ ≤ ∑ m : Fin n, (P m).rank := rank_finset_sum_le Finset.univ P
  have hsub : ∀ s : Finset (Fin n),
      ∑ m ∈ s, (P m).rank =
        Module.finrank K ↥(s.sup fun m => LinearMap.range (P m).mulVecLin) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, ih]
      have hdisj : LinearMap.range (P a).mulVecLin ⊓
          (s.sup fun m => LinearMap.range (P m).mulVecLin) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hva, hvs⟩
        rcases hva with ⟨w, rfl⟩
        have hPa_v : P a *ᵥ (P a *ᵥ w) = P a *ᵥ w := by
          rw [Matrix.mulVec_mulVec, horth a a]; simp
        have hzero : ∀ t : Finset (Fin n), a ∉ t →
            ∀ u ∈ t.sup (fun m => LinearMap.range (P m).mulVecLin), P a *ᵥ u = 0 := by
          intro t; induction t using Finset.induction_on with
          | empty =>
            intro _ u hu; simp at hu; subst hu; simp
          | insert b t hb iht =>
            intro hat u hu
            rw [Finset.sup_insert] at hu
            rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
            have hab : a ≠ b := fun h => hat (h ▸ Finset.mem_insert_self a t)
            have hat' : a ∉ t := fun h => hat (Finset.mem_insert_of_mem h)
            rcases hu1 with ⟨z, rfl⟩
            simp only [Matrix.mulVecLin_apply]
            have hab0 : P a * P b = 0 := by rw [horth a b]; simp [hab]
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hab0, Matrix.zero_mulVec,
              zero_add, iht hat' u2 hu2]
        have hPa0 : P a *ᵥ (P a *ᵥ w) = 0 := hzero s ha _ hvs
        simp only [Matrix.mulVecLin_apply]
        rw [← hPa_v, hPa0]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (P a).mulVecLin) (s.sup fun m => LinearMap.range (P m).mulVecLin)
      rw [hdisj, finrank_bot, add_zero, Matrix.finrank_range_mulVecLin] at hadd
      exact hadd.symm
  have hle : ∑ m : Fin n, (P m).rank ≤ d := by
    rw [hsub Finset.univ]
    calc Module.finrank K ↥(Finset.univ.sup fun m => LinearMap.range (P m).mulVecLin)
        ≤ Module.finrank K (Fin d → K) := Submodule.finrank_le _
      _ = d := by simp
  exact le_antisymm hle hge

/-- **Main Theorem 4 (`M4`: `peirce_cartan_imbalance_lower_bound`)**:
Over ANY Mathlib `[Field K]`, ANY `d`-dimensional associative unital algebra `A`, ANY complete
orthogonal idempotent family `e : Fin n → Fin d → K`, and ANY linear functional `λ`:
Let `L_m := rightMulMat A (e m)`, `R_m := leftMulMat A (e m)`, `l_m := L_m.rank`, `r_m := R_m.rank`.
1. `∑_m l_m = d` and `∑_m r_m = d`;
2. **Peirce block-diagonalization**: `B_λ = ∑_m L_m * B_λ * R_m`;
3. **Universal rank cap**: `rank(B_λ) ≤ ∑_m min(l_m, r_m)`;
4. **Universal Peirce–Cartan defect lower bound**:
   `2 * δ(A, λ) ≥ ∑_m |l_m - r_m|`. -/
theorem peirce_cartan_imbalance_lower_bound {K : Type u} [Field K] {d n : ℕ}
    (A : FinAlg K d) (e : Fin n → Fin d → K) (he : IsCompleteOrthIdempotents A e)
    (lam : Fin d → K) :
    let L : Fin n → Matrix (Fin d) (Fin d) K := fun m => rightMulMat A (e m)
    let R : Fin n → Matrix (Fin d) (Fin d) K := fun m => leftMulMat A (e m)
    let l : Fin n → ℕ := fun m => (L m).rank
    let r : Fin n → ℕ := fun m => (R m).rank
    (∑ m : Fin n, l m = d ∧ ∑ m : Fin n, r m = d) ∧
    (gramMat A lam = ∑ m : Fin n, L m * gramMat A lam * R m) ∧
    ((gramMat A lam).rank ≤ ∑ m : Fin n, min (l m) (r m)) ∧
    (∑ m : Fin n, Int.natAbs ((l m : ℤ) - (r m : ℤ)) ≤ 2 * frobeniusDefect A lam) := by
  dsimp only
  let L : Fin n → Matrix (Fin d) (Fin d) K := fun m => rightMulMat A (e m)
  let R : Fin n → Matrix (Fin d) (Fin d) K := fun m => leftMulMat A (e m)
  let l : Fin n → ℕ := fun m => (L m).rank
  let r : Fin n → ℕ := fun m => (R m).rank
  have hL_sum : ∑ m : Fin n, L m = 1 := by
    rw [← rightMulMat_sum, he.1, rightMulMat_one]
  have hR_sum : ∑ m : Fin n, R m = 1 := by
    rw [← leftMulMat_sum, he.1, leftMulMat_one]
  have hL_orth : ∀ m k : Fin n, L m * L k = if m = k then L m else 0 := fun m k => by
    dsimp only [L]; rw [← rightMulMat_mul, he.2 m k]
    by_cases h : m = k <;> simp [h, rightMulMat_zero]
  have hR_orth : ∀ m k : Fin n, R m * R k = if m = k then R m else 0 := fun m k => by
    dsimp only [R]; rw [← leftMulMat_mul, he.2 m k]
    by_cases h : m = k <;> simp [h, leftMulMat_zero]
  have hl_sum : ∑ m : Fin n, l m = d := orth_proj_rank_sum L hL_sum hL_orth
  have hr_sum : ∑ m : Fin n, r m = d := orth_proj_rank_sum R hR_sum hR_orth
  have hPeirce : gramMat A lam = ∑ m : Fin n, L m * gramMat A lam * R m := by
    ext i j
    have hxy : assocForm A lam (Pi.single i 1) (Pi.single j 1) =
        ∑ m : Fin n, assocForm A lam (algMul A (Pi.single i 1) (e m)) (algMul A (e m) (Pi.single j 1)) := by
      have hprod : algMul A (Pi.single i 1) (Pi.single j 1) =
          ∑ m : Fin n, algMul A (algMul A (Pi.single i 1) (e m)) (algMul A (e m) (Pi.single j 1)) := by
        have hstep : ∀ m : Fin n,
            algMul A (algMul A (Pi.single i 1) (e m)) (algMul A (e m) (Pi.single j 1)) =
            algMul A (Pi.single i 1) (algMul A (e m) (Pi.single j 1)) := fun m => by
          rw [algMul_assoc, ← algMul_assoc A (e m), he.2 m m]; simp
        simp_rw [hstep]
        have hsum_alg : ∀ (s : Finset (Fin n)),
            ∑ m ∈ s, algMul A (Pi.single i 1) (algMul A (e m) (Pi.single j 1)) =
            algMul A (Pi.single i 1) (algMul A (∑ m ∈ s, e m) (Pi.single j 1)) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [algMul_zero_left, algMul_zero_right]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, algMul_add_left, algMul_add_right]
        rw [hsum_alg Finset.univ, he.1, algMul_one_left]
      simp only [assocForm, algEval, hprod, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hL_side : assocForm A lam (Pi.single i 1) (Pi.single j 1) = gramMat A lam i j := by
      rw [assocForm_eq_dotProduct_gramMat]; simp [single_dotProduct, Matrix.mulVec_single]
    rw [← hL_side, hxy, Matrix.sum_apply]
    apply Finset.sum_congr rfl; intro m _
    rw [assocForm_eq_dotProduct_gramMat, algMul_eq_vecMul_rightMulMat, algMul_eq_mulVec_leftMulMat,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    simp [Matrix.single_vecMul, dotProduct_single, L, R]
  have hrank_cap : (gramMat A lam).rank ≤ ∑ m : Fin n, min (l m) (r m) := by
    rw [hPeirce]
    refine (rank_finset_sum_le Finset.univ (fun m => L m * gramMat A lam * R m)).trans ?_
    apply Finset.sum_le_sum; intro m _
    apply le_min
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)
    · exact Matrix.rank_mul_le_right _ _
  have himb : ∑ m : Fin n, Int.natAbs ((l m : ℤ) - (r m : ℤ)) ≤ 2 * frobeniusDefect A lam := by
    have hpt : ∀ m : Fin n, 2 * min (l m) (r m) + Int.natAbs ((l m : ℤ) - (r m : ℤ)) = l m + r m :=
      fun m => by omega
    have hsum_eq : 2 * (∑ m : Fin n, min (l m) (r m)) +
        ∑ m : Fin n, Int.natAbs ((l m : ℤ) - (r m : ℤ)) = 2 * d := by
      calc 2 * (∑ m : Fin n, min (l m) (r m)) + ∑ m : Fin n, Int.natAbs ((l m : ℤ) - (r m : ℤ))
          = ∑ m : Fin n, (2 * min (l m) (r m) + Int.natAbs ((l m : ℤ) - (r m : ℤ))) := by
            rw [Finset.mul_sum, Finset.sum_add_distrib]
        _ = ∑ m : Fin n, (l m + r m) := Finset.sum_congr rfl (fun m _ => hpt m)
        _ = (∑ m : Fin n, l m) + (∑ m : Fin n, r m) := Finset.sum_add_distrib
        _ = 2 * d := by rw [hl_sum, hr_sum]; ring
    have hr_le : (gramMat A lam).rank ≤ d := (Matrix.rank_le_width _).trans (by simp)
    dsimp only [frobeniusDefect]; omega
  exact ⟨⟨hl_sum, hr_sum⟩, hPeirce, hrank_cap, himb⟩

/-! ## Section 5 (M5 & M6 Core): General Finite Poset Incidence Algebras & Exact All-`n` `T_n(K)` Defect -/

/-- The finite set of comparable pairs `{(x, y) ∈ P × P | x ≤ y}` of a finite poset `P`. -/
abbrev PosetPairs (P : Type*) [PartialOrder P] := { p : P × P // p.1 ≤ p.2 }

/-- Incidence-algebra dimension `|{ (x, y) ∈ P × P | x ≤ y }|`. -/
noncomputable def posetDim (P : Type*) [Fintype P] [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)] : ℕ :=
  Fintype.card (PosetPairs P)

/-- Canonical bijection between `PosetPairs P` and `Fin (posetDim P)`. -/
noncomputable def posetEquiv (P : Type*) [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] : PosetPairs P ≃ Fin (posetDim P) :=
  Fintype.equivFin (PosetPairs P)

/-- Basis index in `Fin (posetDim P)` for a comparable pair `x ≤ y`. -/
noncomputable def posetIdx (P : Type*) [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (x y : P) (hxy : x ≤ y) : Fin (posetDim P) :=
  posetEquiv P ⟨(x, y), hxy⟩

/-- Comparable pair `(x, y)` associated to a basis index `a : Fin (posetDim P)`. -/
noncomputable def posetPairOf (P : Type*) [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (a : Fin (posetDim P)) : PosetPairs P :=
  (posetEquiv P).symm a

lemma posetPairOf_posetIdx {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (x y : P) (hxy : x ≤ y) :
    posetPairOf P (posetIdx P x y hxy) = ⟨(x, y), hxy⟩ :=
  (posetEquiv P).symm_apply_apply _

lemma posetIdx_posetPairOf {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (a : Fin (posetDim P)) :
    posetIdx P (posetPairOf P a).1.1 (posetPairOf P a).1.2 (posetPairOf P a).2 = a :=
  (posetEquiv P).apply_symm_apply a

/-- Down-set cardinality `|↓z| = |{ x ∈ P | x ≤ z }|`. -/
def downCard (P : Type*) [Fintype P] [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)] (z : P) : ℕ :=
  (Finset.univ.filter fun x : P => x ≤ z).card

/-- Up-set cardinality `|↑z| = |{ y ∈ P | z ≤ y }|`. -/
def upCard (P : Type*) [Fintype P] [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)] (z : P) : ℕ :=
  (Finset.univ.filter fun y : P => z ≤ y).card

/-- Incidence algebra `I(P, K)` of an arbitrary finite poset `[Fintype P] [PartialOrder P]` over `[Field K]`. -/
noncomputable def posetAlg {K : Type u} [Field K] (P : Type*) [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] : FinAlg K (posetDim P) where
  struct a b c :=
    if (posetPairOf P a).1.2 = (posetPairOf P b).1.1 ∧
       (posetPairOf P c).1.1 = (posetPairOf P a).1.1 ∧
       (posetPairOf P c).1.2 = (posetPairOf P b).1.2
    then 1 else 0
  one a := if (posetPairOf P a).1.1 = (posetPairOf P a).1.2 then 1 else 0
  mul_assoc_basis i j k l := by
    let pi := posetPairOf P i
    let pj := posetPairOf P j
    let pk := posetPairOf P k
    let pl := posetPairOf P l
    by_cases hcond : pi.1.2 = pj.1.1 ∧ pj.1.2 = pk.1.1 ∧ pl.1.1 = pi.1.1 ∧ pl.1.2 = pk.1.2
    · have hij : pi.1.1 ≤ pj.1.2 := pi.2.trans (hcond.1 ▸ pj.2)
      have hjk : pj.1.1 ≤ pk.1.2 := pj.2.trans (hcond.2.1 ▸ pk.2)
      let t1 := posetIdx P pi.1.1 pj.1.2 hij
      let t2 := posetIdx P pj.1.1 pk.1.2 hjk
      have hL : ∀ t : Fin (posetDim P),
          (if pi.1.2 = pj.1.1 ∧ (posetPairOf P t).1.1 = pi.1.1 ∧ (posetPairOf P t).1.2 = pj.1.2 then (1 : K) else 0) *
          (if (posetPairOf P t).1.2 = pk.1.1 ∧ pl.1.1 = (posetPairOf P t).1.1 ∧ pl.1.2 = pk.1.2 then 1 else 0) =
          if t = t1 then 1 else 0 := fun t => by
        by_cases ht : t = t1
        · subst ht
          simp only [t1, posetPairOf_posetIdx, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2,
            and_self, ↓reduceIte, mul_one]
        · have hne : ¬ ((posetPairOf P t).1.1 = pi.1.1 ∧ (posetPairOf P t).1.2 = pj.1.2) := by
            intro ⟨h1, h2⟩
            apply ht
            have hsub : posetPairOf P t = ⟨(pi.1.1, pj.1.2), hij⟩ :=
              Subtype.ext (Prod.ext h1 h2)
            rw [← posetIdx_posetPairOf t]
            simpa [t1, posetIdx] using congrArg (posetEquiv P) hsub
          simp [ht, hne]
      have hR : ∀ t : Fin (posetDim P),
          (if pi.1.2 = (posetPairOf P t).1.1 ∧ pl.1.1 = pi.1.1 ∧ pl.1.2 = (posetPairOf P t).1.2 then (1 : K) else 0) *
          (if pj.1.2 = pk.1.1 ∧ (posetPairOf P t).1.1 = pj.1.1 ∧ (posetPairOf P t).1.2 = pk.1.2 then 1 else 0) =
          if t = t2 then 1 else 0 := fun t => by
        by_cases ht : t = t2
        · subst ht
          have hp := posetPairOf_posetIdx pj.1.1 pk.1.2 hjk
          simp [t2, hp, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
        · have hne : ¬ ((posetPairOf P t).1.1 = pj.1.1 ∧ (posetPairOf P t).1.2 = pk.1.2) := by
            intro ⟨h1, h2⟩
            apply ht
            have hsub : posetPairOf P t = ⟨(pj.1.1, pk.1.2), hjk⟩ :=
              Subtype.ext (Prod.ext h1 h2)
            rw [← posetIdx_posetPairOf t]
            simpa [t2, posetIdx] using congrArg (posetEquiv P) hsub
          simp [ht, hne]
      simp [pi, pj, pk, pl, hL, hR]
    · have hL0 : ∀ t : Fin (posetDim P),
          (if pi.1.2 = pj.1.1 ∧ (posetPairOf P t).1.1 = pi.1.1 ∧ (posetPairOf P t).1.2 = pj.1.2 then (1 : K) else 0) *
          (if (posetPairOf P t).1.2 = pk.1.1 ∧ pl.1.1 = (posetPairOf P t).1.1 ∧ pl.1.2 = pk.1.2 then 1 else 0) = 0 := fun t => by
        by_cases h1 : pi.1.2 = pj.1.1 ∧ (posetPairOf P t).1.1 = pi.1.1 ∧ (posetPairOf P t).1.2 = pj.1.2
        · have h2 : ¬ ((posetPairOf P t).1.2 = pk.1.1 ∧ pl.1.1 = (posetPairOf P t).1.1 ∧ pl.1.2 = pk.1.2) := by
            intro ⟨ha, hb, hc⟩
            exact hcond ⟨h1.1, h1.2.2.symm.trans ha, hb.trans h1.2.1, hc⟩
          simp [h2]
        · simp [h1]
      have hR0 : ∀ t : Fin (posetDim P),
          (if pi.1.2 = (posetPairOf P t).1.1 ∧ pl.1.1 = pi.1.1 ∧ pl.1.2 = (posetPairOf P t).1.2 then (1 : K) else 0) *
          (if pj.1.2 = pk.1.1 ∧ (posetPairOf P t).1.1 = pj.1.1 ∧ (posetPairOf P t).1.2 = pk.1.2 then 1 else 0) = 0 := fun t => by
        by_cases h2 : pj.1.2 = pk.1.1 ∧ (posetPairOf P t).1.1 = pj.1.1 ∧ (posetPairOf P t).1.2 = pk.1.2
        · have h1 : ¬ (pi.1.2 = (posetPairOf P t).1.1 ∧ pl.1.1 = pi.1.1 ∧ pl.1.2 = (posetPairOf P t).1.2) := by
            intro ⟨ha, hb, hc⟩
            exact hcond ⟨ha.trans h2.2.1, h2.1, hb, hc.trans h2.2.2⟩
          simp [h1]
        · simp [h2]
      simp [pi, pj, pk, pl, hL0, hR0]
  one_mul_basis j l := by
    let pj := posetPairOf P j
    let pl := posetPairOf P l
    let i0 := posetIdx P pj.1.1 pj.1.1 le_rfl
    have hterm : ∀ i : Fin (posetDim P),
        (if (posetPairOf P i).1.1 = (posetPairOf P i).1.2 then (1 : K) else 0) *
        (if (posetPairOf P i).1.2 = pj.1.1 ∧ pl.1.1 = (posetPairOf P i).1.1 ∧ pl.1.2 = pj.1.2 then 1 else 0) =
        if i = i0 then (if j = l then 1 else 0) else 0 := fun i => by
      by_cases hi : i = i0
      · subst hi
        have hp := posetPairOf_posetIdx pj.1.1 pj.1.1 le_rfl
        by_cases hjl : j = l
        · subst hjl; simp [i0, hp, pj, pl]
        · have hne : ¬ (pl.1.1 = pj.1.1 ∧ pl.1.2 = pj.1.2) := fun ⟨h1, h2⟩ =>
            hjl ((posetEquiv P).symm.injective (Subtype.ext (Prod.ext h1.symm h2.symm)))
          simp [i0, hp, hjl, hne]
      · have hne : ¬ ((posetPairOf P i).1.1 = (posetPairOf P i).1.2 ∧ (posetPairOf P i).1.2 = pj.1.1) := by
          intro ⟨h1, h2⟩
          apply hi
          have hsub : posetPairOf P i = ⟨(pj.1.1, pj.1.1), le_rfl⟩ :=
            Subtype.ext (Prod.ext (h1.trans h2) h2)
          rw [← posetIdx_posetPairOf i]
          simpa [i0, posetIdx] using congrArg (posetEquiv P) hsub
        by_cases h1 : (posetPairOf P i).1.1 = (posetPairOf P i).1.2
        · have h2 : (posetPairOf P i).1.2 ≠ pj.1.1 := fun heq => hne ⟨h1, heq⟩
          simp [hi, h1, h2]
        · simp [hi, h1]
    simp [pj, pl, hterm]
  mul_one_basis i l := by
    let pi := posetPairOf P i
    let pl := posetPairOf P l
    let j0 := posetIdx P pi.1.2 pi.1.2 le_rfl
    have hterm : ∀ j : Fin (posetDim P),
        (if pi.1.2 = (posetPairOf P j).1.1 ∧ pl.1.1 = pi.1.1 ∧ pl.1.2 = (posetPairOf P j).1.2 then (1 : K) else 0) *
        (if (posetPairOf P j).1.1 = (posetPairOf P j).1.2 then 1 else 0) =
        if j = j0 then (if i = l then 1 else 0) else 0 := fun j => by
      by_cases hj : j = j0
      · subst hj
        have hp := posetPairOf_posetIdx pi.1.2 pi.1.2 le_rfl
        by_cases hil : i = l
        · subst hil; simp [j0, hp, pi, pl]
        · have hne : ¬ (pl.1.1 = pi.1.1 ∧ pl.1.2 = pi.1.2) := fun ⟨h1, h2⟩ =>
            hil ((posetEquiv P).symm.injective (Subtype.ext (Prod.ext h1.symm h2.symm)))
          simp [j0, hp, hil, hne]
      · have hne : ¬ (pi.1.2 = (posetPairOf P j).1.1 ∧ (posetPairOf P j).1.1 = (posetPairOf P j).1.2) := by
          intro ⟨h1, h2⟩
          apply hj
          have hsub : posetPairOf P j = ⟨(pi.1.2, pi.1.2), le_rfl⟩ :=
            Subtype.ext (Prod.ext h1.symm (h1.trans h2).symm)
          rw [← posetIdx_posetPairOf j]
          simpa [j0, posetIdx] using congrArg (posetEquiv P) hsub
        by_cases h1 : (posetPairOf P j).1.1 = (posetPairOf P j).1.2
        · have h2 : pi.1.2 ≠ (posetPairOf P j).1.1 := fun heq => hne ⟨heq, h1⟩
          simp [hj, h2]
        · simp [hj, h1]
    simp [pi, pl, hterm]

/-- Direct entry formula for `gramMat (posetAlg P) lam a b`. -/
lemma posetAlg_gramMat {K : Type u} [Field K] {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : Fin (posetDim P) → K) (a b : Fin (posetDim P)) :
    gramMat (posetAlg (K := K) P) lam a b =
      if hmid : (posetPairOf P a).1.2 = (posetPairOf P b).1.1 then
        lam (posetIdx P (posetPairOf P a).1.1 (posetPairOf P b).1.2
          ((posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2)))
      else 0 := by
  simp only [gramMat, posetAlg, Matrix.of_apply]
  by_cases hmid : (posetPairOf P a).1.2 = (posetPairOf P b).1.1
  · simp only [hmid, ↓reduceDIte, true_and]
    let c0 := posetIdx P (posetPairOf P a).1.1 (posetPairOf P b).1.2
      ((posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2))
    have hterm : ∀ l : Fin (posetDim P),
        lam l * (if (posetPairOf P l).1.1 = (posetPairOf P a).1.1 ∧
            (posetPairOf P l).1.2 = (posetPairOf P b).1.2 then (1 : K) else 0) =
        if l = c0 then lam c0 else 0 := fun l => by
      by_cases hl : l = c0
      · subst hl; simp [c0, posetPairOf_posetIdx]
      · have hne : ¬ ((posetPairOf P l).1.1 = (posetPairOf P a).1.1 ∧
            (posetPairOf P l).1.2 = (posetPairOf P b).1.2) := by
          intro ⟨h1, h2⟩; apply hl
          have hsub : posetPairOf P l = ⟨((posetPairOf P a).1.1, (posetPairOf P b).1.2),
              (posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2)⟩ :=
            Subtype.ext (Prod.ext h1 h2)
          rw [← posetIdx_posetPairOf l]
          simpa [c0, posetIdx] using congrArg (posetEquiv P) hsub
        simp [hl, hne]
    simp [hterm, c0]
  · simp [hmid]

lemma posetAlg_mul_single {K : Type u} [Field K] {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (a b : Fin (posetDim P)) :
    algMul (posetAlg (K := K) P) (Pi.single a 1) (Pi.single b 1) =
      if hmid : (posetPairOf P a).1.2 = (posetPairOf P b).1.1 then
        Pi.single (posetIdx P (posetPairOf P a).1.1 (posetPairOf P b).1.2
          ((posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2))) 1
      else 0 := by
  ext c
  have h1 : algMul (posetAlg (K := K) P) (Pi.single a 1) (Pi.single b 1) c =
      (posetAlg (K := K) P).struct a b c := by
    simp only [algMul]
    have hinner : ∀ i : Fin (posetDim P),
        (∑ j : Fin (posetDim P),
          ((Pi.single a (1 : K) : Fin (posetDim P) → K) i *
            (Pi.single b (1 : K) : Fin (posetDim P) → K) j) *
          (posetAlg (K := K) P).struct i j c) =
        if i = a then (posetAlg (K := K) P).struct a b c else 0 := fun i => by
      by_cases hi : i = a
      · subst hi; simp [Pi.single_apply]
      · simp [hi]
    simp [hinner]
  rw [h1]
  simp only [posetAlg]
  by_cases hmid : (posetPairOf P a).1.2 = (posetPairOf P b).1.1
  · simp only [hmid, ↓reduceDIte, true_and, Pi.single_apply]
    let c0 := posetIdx P (posetPairOf P a).1.1 (posetPairOf P b).1.2
      ((posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2))
    by_cases hc : c = c0
    · subst hc; simp [c0, posetPairOf_posetIdx]
    · have hne : ¬ ((posetPairOf P c).1.1 = (posetPairOf P a).1.1 ∧
          (posetPairOf P c).1.2 = (posetPairOf P b).1.2) := by
        intro ⟨h1, h2⟩; apply hc
        have hsub : posetPairOf P c = ⟨((posetPairOf P a).1.1, (posetPairOf P b).1.2),
            (posetPairOf P a).2.trans (hmid ▸ (posetPairOf P b).2)⟩ :=
          Subtype.ext (Prod.ext h1 h2)
        rw [← posetIdx_posetPairOf c]
        simpa [c0, posetIdx] using congrArg (posetEquiv P) hsub
      dsimp only [c0] at hc
      simp [hc, hne]
  · simp [hmid]

/-- Exact vertex-idempotent Peirce ranks for any finite poset incidence algebra `I(P, K)`. -/
lemma posetAlg_peirce_ranks {K : Type u} [Field K] {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] :
    let eP : Fin (Fintype.card P) → Fin (posetDim P) → K := fun m =>
      Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1
    IsCompleteOrthIdempotents (posetAlg (K := K) P) eP ∧
    (∀ m : Fin (Fintype.card P),
      (rightMulMat (posetAlg (K := K) P) (eP m)).rank = downCard P ((Fintype.equivFin P).symm m) ∧
      (leftMulMat (posetAlg (K := K) P) (eP m)).rank = upCard P ((Fintype.equivFin P).symm m)) := by
  classical
  dsimp only
  let eqP := Fintype.equivFin P
  let eP : Fin (Fintype.card P) → Fin (posetDim P) → K := fun m =>
    Pi.single (posetIdx P (eqP.symm m) (eqP.symm m) le_rfl) 1
  have hsum : ∑ m : Fin (Fintype.card P), eP m = (posetAlg (K := K) P).one := by
    ext a
    simp only [Finset.sum_apply, eP, Pi.single_apply, posetAlg]
    by_cases heq : (posetPairOf P a).1.1 = (posetPairOf P a).1.2
    · simp only [heq, ↓reduceIte]
      let m0 : Fin (Fintype.card P) := eqP (posetPairOf P a).1.1
      have hterm : ∀ m : Fin (Fintype.card P),
          (if a = posetIdx P (eqP.symm m) (eqP.symm m) le_rfl then (1 : K) else 0) =
          if m = m0 then 1 else 0 := fun m => by
        by_cases hm : m = m0
        · subst hm
          have ha : a = posetIdx P (eqP.symm m0) (eqP.symm m0) le_rfl := by
            have h1 : eqP.symm m0 = (posetPairOf P a).1.1 := eqP.symm_apply_apply _
            have hsub : posetPairOf P a = ⟨(eqP.symm m0, eqP.symm m0), le_rfl⟩ :=
              Subtype.ext (Prod.ext h1.symm (heq.symm.trans h1.symm))
            rw [← posetIdx_posetPairOf a]
            exact congrArg (posetEquiv P) hsub
          simp [ha]
        · have hne : a ≠ posetIdx P (eqP.symm m) (eqP.symm m) le_rfl := by
            intro h; apply hm
            have h1 := congrArg (fun idx => (posetPairOf P idx).1.1) h
            rw [posetPairOf_posetIdx] at h1
            have : eqP (posetPairOf P a).1.1 = m := by rw [h1]; exact eqP.apply_symm_apply m
            exact this.symm
          simp [hm, hne]
      simp [hterm]
    · simp only [heq, ↓reduceIte]
      have hzero : ∀ m : Fin (Fintype.card P),
          (if a = posetIdx P (eqP.symm m) (eqP.symm m) le_rfl then (1 : K) else 0) = 0 := fun m => by
        have hne : a ≠ posetIdx P (eqP.symm m) (eqP.symm m) le_rfl := by
          intro h; apply heq
          have h1 := congrArg (fun idx => (posetPairOf P idx).1.1) h
          have h2 := congrArg (fun idx => (posetPairOf P idx).1.2) h
          rw [posetPairOf_posetIdx] at h1 h2; exact h1.trans h2.symm
        simp [hne]
      simp [hzero]
  have horth : ∀ m k : Fin (Fintype.card P),
      algMul (posetAlg (K := K) P) (eP m) (eP k) = if m = k then eP m else 0 := by
    intro m k
    dsimp only [eP]
    rw [posetAlg_mul_single]
    by_cases hmk : m = k
    · subst hmk; simp [posetPairOf_posetIdx]
    · have hne : eqP.symm m ≠ eqP.symm k := fun h => hmk (eqP.symm.injective h)
      simp [hmk, posetPairOf_posetIdx, hne]
  refine ⟨⟨hsum, horth⟩, fun m => ?_⟩
  let z := eqP.symm m
  have hR_diag : rightMulMat (posetAlg (K := K) P) (eP m) =
      Matrix.diagonal (fun a : Fin (posetDim P) => if (posetPairOf P a).1.2 = z then (1 : K) else 0) := by
    ext a b
    simp only [rightMulMat, Matrix.of_apply, eP, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, posetAlg, posetPairOf_posetIdx,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [z]
    · have hne : ¬ ((posetPairOf P b).1.1 = (posetPairOf P a).1.1 ∧ (posetPairOf P b).1.2 = z ∧
          (posetPairOf P a).1.2 = z) := by
        intro ⟨h1, h2, h3⟩; apply hab
        exact (posetEquiv P).symm.injective (Subtype.ext (Prod.ext h1.symm (h3.trans h2.symm)))
      by_cases haz : (posetPairOf P a).1.2 = z
      · have : ¬ ((posetPairOf P b).1.1 = (posetPairOf P a).1.1 ∧ (posetPairOf P b).1.2 = z) :=
          fun ⟨h1, h2⟩ => hne ⟨h1, h2, haz⟩
        simp [hab, haz, z, this]
      · simp [hab, haz, z]
  have hL_diag : leftMulMat (posetAlg (K := K) P) (eP m) =
      Matrix.diagonal (fun a : Fin (posetDim P) => if (posetPairOf P a).1.1 = z then (1 : K) else 0) := by
    ext a b
    simp only [leftMulMat, Matrix.of_apply, eP, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, posetAlg, posetPairOf_posetIdx,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [z, eq_comm]
    · have hne : ¬ (z = (posetPairOf P b).1.1 ∧ (posetPairOf P a).1.1 = z ∧
          (posetPairOf P a).1.2 = (posetPairOf P b).1.2) := by
        intro ⟨h1, h2, h3⟩; apply hab
        exact (posetEquiv P).symm.injective (Subtype.ext (Prod.ext (h2.trans h1) h3))
      by_cases hbz : z = (posetPairOf P b).1.1
      · have : ¬ ((posetPairOf P a).1.1 = z ∧ (posetPairOf P a).1.2 = (posetPairOf P b).1.2) :=
          fun ⟨h1, h2⟩ => hne ⟨hbz, h1, h2⟩
        dsimp only [z] at hbz this ⊢
        simp only [hab, ↓reduceIte, ← hbz]
        have hfalse : ¬ ((posetPairOf P a).1.1 = eqP.symm m ∧
            (posetPairOf P a).1.2 = (posetPairOf P b).1.2) := this
        simp [hfalse]
      · simp [hab, hbz, z]
  constructor
  · rw [hR_diag, Matrix.rank_diagonal]
    have hcard : Fintype.card { a : Fin (posetDim P) //
        (if (posetPairOf P a).1.2 = z then (1 : K) else 0) ≠ 0 } = downCard P z := by
      let f : { a : Fin (posetDim P) // (if (posetPairOf P a).1.2 = z then (1 : K) else 0) ≠ 0 } ≃
          { x : P // x ≤ z } :=
        { toFun := fun ⟨a, ha⟩ =>
            ⟨(posetPairOf P a).1.1, by
              have hz : (posetPairOf P a).1.2 = z := by
                by_contra hne; simp [hne] at ha
              exact hz ▸ (posetPairOf P a).2⟩
          invFun := fun ⟨x, hx⟩ =>
            ⟨posetIdx P x z hx, by simp [posetPairOf_posetIdx]⟩
          left_inv := fun ⟨a, ha⟩ => by
            apply Subtype.ext
            have hz : (posetPairOf P a).1.2 = z := by by_contra hne; simp [hne] at ha
            have hsub : posetPairOf P a = ⟨((posetPairOf P a).1.1, z), hz ▸ (posetPairOf P a).2⟩ :=
              Subtype.ext (Prod.ext rfl hz)
            exact (congrArg (posetEquiv P) hsub).symm.trans (posetIdx_posetPairOf a)
          right_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; simp [posetPairOf_posetIdx] }
      rw [Fintype.card_congr f, Fintype.card_subtype]; rfl
    exact hcard
  · rw [hL_diag, Matrix.rank_diagonal]
    have hcard : Fintype.card { a : Fin (posetDim P) //
        (if (posetPairOf P a).1.1 = z then (1 : K) else 0) ≠ 0 } = upCard P z := by
      let f : { a : Fin (posetDim P) // (if (posetPairOf P a).1.1 = z then (1 : K) else 0) ≠ 0 } ≃
          { y : P // z ≤ y } :=
        { toFun := fun ⟨a, ha⟩ =>
            ⟨(posetPairOf P a).1.2, by
              have hz : (posetPairOf P a).1.1 = z := by
                by_contra hne; simp [hne] at ha
              exact hz ▸ (posetPairOf P a).2⟩
          invFun := fun ⟨y, hy⟩ =>
            ⟨posetIdx P z y hy, by simp [posetPairOf_posetIdx]⟩
          left_inv := fun ⟨a, ha⟩ => by
            apply Subtype.ext
            have hz : (posetPairOf P a).1.1 = z := by by_contra hne; simp [hne] at ha
            have hsub : posetPairOf P a = ⟨(z, (posetPairOf P a).1.2), hz ▸ (posetPairOf P a).2⟩ :=
              Subtype.ext (Prod.ext hz rfl)
            exact (congrArg (posetEquiv P) hsub).symm.trans (posetIdx_posetPairOf a)
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext; simp [posetPairOf_posetIdx] }
      rw [Fintype.card_congr f, Fintype.card_subtype]; rfl
    exact hcard

/-- Exact triple-product projection in `I(P, K)`: `E_{a,x} · X · E_{y,b} = X_{x,y} · E_{a,b}`. -/
lemma posetAlg_triple_proj {K : Type u} [Field K] {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (a x y b : P) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) (X : Fin (posetDim P) → K) :
    algMul (posetAlg (K := K) P)
      (algMul (posetAlg (K := K) P) (Pi.single (posetIdx P a x hax) 1) X)
      (Pi.single (posetIdx P y b hyb) 1) =
    X (posetIdx P x y hxy) • Pi.single (posetIdx P a b (hax.trans (hxy.trans hyb))) 1 := by
  let idx_ax := posetIdx P a x hax
  let idx_xy := posetIdx P x y hxy
  let idx_yb := posetIdx P y b hyb
  let idx_ab := posetIdx P a b (hax.trans (hxy.trans hyb))
  have hX_sum : X = ∑ j : Fin (posetDim P), X j • Pi.single j (1 : K) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  have hlinR : ∀ (s : Finset (Fin (posetDim P))) (a0 : Fin (posetDim P) → K),
      algMul (posetAlg (K := K) P) a0 (∑ j ∈ s, X j • Pi.single j (1 : K)) =
      ∑ j ∈ s, X j • algMul (posetAlg (K := K) P) a0 (Pi.single j 1) := by
    intro s a0; induction s using Finset.induction_on with
    | empty => simp [algMul_zero_right]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, algMul_add_right, algMul_smul_right, ih]
  have h1 : algMul (posetAlg (K := K) P) (Pi.single idx_ax 1) X =
      ∑ j : Fin (posetDim P), X j • algMul (posetAlg (K := K) P) (Pi.single idx_ax 1) (Pi.single j 1) := by
    conv_lhs => rw [hX_sum]
    exact hlinR Finset.univ (Pi.single idx_ax 1)
  have hstep : ∀ j : Fin (posetDim P),
      algMul (posetAlg (K := K) P)
        (algMul (posetAlg (K := K) P) (Pi.single idx_ax 1) (Pi.single j 1))
        (Pi.single idx_yb 1) =
      if j = idx_xy then Pi.single idx_ab 1 else 0 := fun j => by
    rw [posetAlg_mul_single]
    by_cases h1j : x = (posetPairOf P j).1.1
    · have hmid1 : (posetPairOf P idx_ax).1.2 = (posetPairOf P j).1.1 := by
        simpa [idx_ax, posetPairOf_posetIdx] using h1j
      simp only [hmid1, ↓reduceDIte]
      rw [posetAlg_mul_single]
      by_cases h2j : (posetPairOf P j).1.2 = y
      · have hj_eq : j = idx_xy := by
          have hsub : posetPairOf P j = ⟨(x, y), hxy⟩ := Subtype.ext (Prod.ext h1j.symm h2j)
          rw [← posetIdx_posetPairOf j]; exact congrArg (posetEquiv P) hsub
        subst hj_eq
        simp [idx_ax, idx_xy, idx_yb, idx_ab, posetPairOf_posetIdx]
      · have hj_ne : j ≠ idx_xy := fun heq => h2j (by rw [heq]; simp [idx_xy, posetPairOf_posetIdx])
        have hmid2 : (posetPairOf P (posetIdx P (posetPairOf P idx_ax).1.1 (posetPairOf P j).1.2
            ((posetPairOf P idx_ax).2.trans (hmid1 ▸ (posetPairOf P j).2)))).1.2 ≠
            (posetPairOf P idx_yb).1.1 := by
          simpa [idx_yb, posetPairOf_posetIdx] using h2j
        simp [hj_ne, hmid2]
    · have hj_ne : j ≠ idx_xy := fun heq => h1j (by rw [heq]; simp [idx_xy, posetPairOf_posetIdx])
      have hmid1 : (posetPairOf P idx_ax).1.2 ≠ (posetPairOf P j).1.1 := by
        simpa [idx_ax, posetPairOf_posetIdx] using h1j
      simp [hj_ne, hmid1, algMul_zero_left]
  rw [h1]
  have hlin : ∀ (s : Finset (Fin (posetDim P))),
      algMul (posetAlg (K := K) P)
        (∑ j ∈ s, X j • algMul (posetAlg (K := K) P) (Pi.single idx_ax 1) (Pi.single j 1))
        (Pi.single idx_yb 1) =
      ∑ j ∈ s, X j • algMul (posetAlg (K := K) P)
        (algMul (posetAlg (K := K) P) (Pi.single idx_ax 1) (Pi.single j 1))
        (Pi.single idx_yb 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [algMul_zero_left]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, algMul_add_left, algMul_smul_left, ih]
  rw [hlin Finset.univ]
  simp [hstep, idx_xy, idx_ab]

/-- Exact two-sided syntactic faithfulness iff criterion for arbitrary finite poset incidence algebras `I(P, K)`. -/
lemma posetAlg_isSyntactic_iff {K : Type u} [Field K] {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : Fin (posetDim P) → K) :
    IsSyntactic (posetAlg (K := K) P) lam ↔
      ∀ x y : P, (hxy : x ≤ y) →
        ∃ a b : P, ∃ hax : a ≤ x, ∃ hyb : y ≤ b,
          lam (posetIdx P a b (hax.trans (hxy.trans hyb))) ≠ 0 := by
  constructor
  · intro hsyn x y hxy
    by_contra hnone
    push Not at hnone
    have hmem : InSyntacticIdeal (posetAlg (K := K) P) lam (Pi.single (posetIdx P x y hxy) 1) := by
      intro u v
      have hbasis : ∀ i j : Fin (posetDim P),
          assocForm (posetAlg (K := K) P) lam
            (algMul (posetAlg (K := K) P) (Pi.single i 1) (Pi.single (posetIdx P x y hxy) 1))
            (Pi.single j 1) = 0 := by
        intro i j
        rw [posetAlg_mul_single]
        by_cases h1 : (posetPairOf P i).1.2 = x
        · have hmid1 : (posetPairOf P i).1.2 = (posetPairOf P (posetIdx P x y hxy)).1.1 := by
            simpa [posetPairOf_posetIdx] using h1
          simp only [hmid1, ↓reduceDIte, assocForm, algEval]
          rw [posetAlg_mul_single]
          by_cases h2 : y = (posetPairOf P j).1.1
          · have hmid2 : (posetPairOf P (posetIdx P (posetPairOf P i).1.1
                (posetPairOf P (posetIdx P x y hxy)).1.2
                ((posetPairOf P i).2.trans (hmid1 ▸ (posetPairOf P (posetIdx P x y hxy)).2)))).1.2 =
                (posetPairOf P j).1.1 := by
              simpa [posetPairOf_posetIdx] using h2
            simp only [hmid2, ↓reduceDIte, dotProduct_single, mul_one]
            have hax : (posetPairOf P i).1.1 ≤ x := h1 ▸ (posetPairOf P i).2
            have hyb : y ≤ (posetPairOf P j).1.2 := h2 ▸ (posetPairOf P j).2
            have heq_idx : posetIdx P
                (posetPairOf P (posetIdx P (posetPairOf P i).1.1 (posetPairOf P (posetIdx P x y hxy)).1.2
                  ((posetPairOf P i).2.trans (hmid1 ▸ (posetPairOf P (posetIdx P x y hxy)).2)))).1.1
                (posetPairOf P j).1.2
                ((posetPairOf P _).2.trans (hmid2 ▸ (posetPairOf P j).2)) =
                posetIdx P (posetPairOf P i).1.1 (posetPairOf P j).1.2 (hax.trans (hxy.trans hyb)) := by
              simp [posetPairOf_posetIdx]
            rw [heq_idx]
            exact hnone _ _ hax hyb
          · have hmid2 : (posetPairOf P (posetIdx P (posetPairOf P i).1.1
                (posetPairOf P (posetIdx P x y hxy)).1.2
                ((posetPairOf P i).2.trans (hmid1 ▸ (posetPairOf P (posetIdx P x y hxy)).2)))).1.2 ≠
                (posetPairOf P j).1.1 := by
              simpa [posetPairOf_posetIdx] using h2
            simp [hmid2]
        · have hmid1 : (posetPairOf P i).1.2 ≠ (posetPairOf P (posetIdx P x y hxy)).1.1 := by
            simpa [posetPairOf_posetIdx] using h1
          simp [hmid1, assocForm, algEval, algMul_zero_left]
      have hu : u = ∑ i : Fin (posetDim P), u i • Pi.single i (1 : K) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      have hv : v = ∑ j : Fin (posetDim P), v j • Pi.single j (1 : K) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      have hlinL : ∀ (s : Finset (Fin (posetDim P))) (w : Fin (posetDim P) → K),
          assocForm (posetAlg (K := K) P) lam
            (algMul (posetAlg (K := K) P) (∑ i ∈ s, u i • Pi.single i (1 : K)) (Pi.single (posetIdx P x y hxy) 1)) w =
          ∑ i ∈ s, u i * assocForm (posetAlg (K := K) P) lam
            (algMul (posetAlg (K := K) P) (Pi.single i 1) (Pi.single (posetIdx P x y hxy) 1)) w := by
        intro s w; induction s using Finset.induction_on with
        | empty => simp [assocForm, algEval, algMul_zero_left]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, algMul_add_left, algMul_smul_left]
          simp only [assocForm, algEval, algMul_add_left, algMul_smul_left, dotProduct_add,
            dotProduct_smul, smul_eq_mul] at ih ⊢
          rw [ih]
      have hlinR : ∀ (s : Finset (Fin (posetDim P))) (a : Fin (posetDim P) → K),
          assocForm (posetAlg (K := K) P) lam a (∑ j ∈ s, v j • Pi.single j (1 : K)) =
          ∑ j ∈ s, v j * assocForm (posetAlg (K := K) P) lam a (Pi.single j 1) := by
        intro s a; induction s using Finset.induction_on with
        | empty => simp [assocForm, algEval, algMul_zero_right]
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          simp only [assocForm, algEval, algMul_add_right, algMul_smul_right, dotProduct_add,
            dotProduct_smul, smul_eq_mul] at ih ⊢
          rw [ih]
      rw [hu, hlinL Finset.univ v]
      apply Finset.sum_eq_zero; intro i _
      rw [hv, hlinR Finset.univ, Finset.sum_eq_zero (fun j _ => by rw [hbasis i j, mul_zero]), mul_zero]
    have h0 := congrFun (hsyn _ hmem) (posetIdx P x y hxy)
    simp at h0
  · intro hall X hX
    ext idx
    let x := (posetPairOf P idx).1.1
    let y := (posetPairOf P idx).1.2
    have hxy : x ≤ y := (posetPairOf P idx).2
    rcases hall x y hxy with ⟨a, b, hax, hyb, hne⟩
    have h0 := hX (Pi.single (posetIdx P a x hax) 1) (Pi.single (posetIdx P y b hyb) 1)
    simp only [assocForm, algEval, posetAlg_triple_proj a x y b hax hxy hyb X,
      dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one] at h0
    have hX0 : X (posetIdx P x y hxy) = 0 := (mul_eq_zero.mp h0).resolve_right hne
    simpa [x, y, posetIdx_posetPairOf] using hX0

/-! ### Exact All-`n ≥ 1` Defect Formula for Upper-Triangular Algebras `T_n(K) = I(Fin n, K)` (`M5`) -/

/-- Exact dimension of `T_n(K)`: `|{ (i, j) ∈ Fin n × Fin n | i ≤ j }| = n * (n + 1) / 2`. -/
lemma posetDim_fin (n : ℕ) : posetDim (Fin n) = n * (n + 1) / 2 := by
  induction n with
  | zero =>
    simp [posetDim]
  | succ m ih =>
    have hsplit : posetDim (Fin (m + 1)) = posetDim (Fin m) + (m + 1) := by
      dsimp only [posetDim]
      let f : PosetPairs (Fin (m + 1)) ≃ PosetPairs (Fin m) ⊕ Fin (m + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.val < m then
              Sum.inl ⟨(⟨i.val, Nat.lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩
            else
              Sum.inr i
          invFun := fun s => match s with
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr i => ⟨(i, ⟨m, Nat.lt_succ_self m⟩), Nat.le_of_lt_succ i.isLt⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            by_cases hj : j.val < m
            · simp [hj]
            · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
              subst hjm; simp
          right_inv := fun s => by
            cases s with
            | inl p =>
              rcases p with ⟨⟨i, j⟩, hij⟩
              simp [j.isLt]
            | inr i =>
              simp }
      rw [Fintype.card_congr f, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, ih]
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma tn_peirce_sum (n : ℕ) :
    ∑ m : Fin n, min (m.val + 1) (n - m.val) = (n + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      -- Step `r + 2` from `r`: peel off `m = 0` (`min = 1`) and `m = r + 1` (`min = 1`),
      -- and the middle `r` terms each increase by `1`!
      have hstep : ∀ t : ℕ,
          ∑ m : Fin (t + 2), min (m.val + 1) (t + 2 - m.val) =
          (∑ m : Fin t, min (m.val + 1) (t - m.val)) + (t + 2) := by
        intro t
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        have h0 : min (0 + 1) (t + 2 - 0) = 1 := by omega
        have hlast : min (t + 1 + 1) (t + 2 - (t + 1)) = 1 := by omega
        rw [h0, hlast]
        have hmid : ∀ m : Fin t, min (m.val + 1 + 1) (t + 2 - (m.val + 1)) =
            min (m.val + 1) (t - m.val) + 1 := fun m => by omega
        simp_rw [hmid]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      -- Use strong induction via a helper `∀ N` so `t` matches `r`:
      clear ih
      suffices hall : ∀ N : ℕ, ∑ m : Fin N, min (m.val + 1) (N - m.val) = (N + 1) ^ 2 / 4 from hall (r + 2)
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ihN =>
        match N with
        | 0 => simp
        | 1 => simp
        | t + 2 =>
          rw [hstep t, ihN t (by omega)]
          have hsq : (t + 2 + 1) ^ 2 = (t + 1) ^ 2 + 4 * (t + 2) := by ring
          rw [hsq, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]

/-- Anti-diagonal functional `λ*(E_{i,l}) = δ_{i + l, n - 1}` on `T_n(K)`. -/
noncomputable def antiDiagLam {K : Type u} [Field K] (n : ℕ) : Fin (posetDim (Fin n)) → K :=
  fun a => if (posetPairOf (Fin n) a).1.1.val + (posetPairOf (Fin n) a).1.2.val = n - 1 then 1 else 0

/-- **Main Theorem 5 (`M5`: `upper_triangular_exact_defect_all_n`)**:
For **every** `n ≥ 1` and **every** Mathlib `[Field K]` (including `ZMod 2`), the upper-triangular
algebra `T_n(K) = posetAlg (Fin n)` satisfies:
1. `posetDim (Fin n) = n * (n + 1) / 2`;
2. Universal rank cap: `∀ lam, (gramMat (posetAlg (Fin n)) lam).rank ≤ (n + 1) ^ 2 / 4` and
   `n ^ 2 / 4 ≤ frobeniusDefect (posetAlg (Fin n)) lam`;
3. Exact attainment via the anti-diagonal functional `antiDiagLam n`:
   `IsSyntactic (posetAlg (Fin n)) (antiDiagLam n)`, exact rank `(n + 1) ^ 2 / 4` (certified by a
   literal `I_r` submatrix of `gramMat`), and exact minimal Frobenius defect `frobeniusDefect = n ^ 2 / 4`. -/
theorem upper_triangular_exact_defect_all_n {K : Type u} [Field K] (n : ℕ) (hn : 1 ≤ n) :
    posetDim (Fin n) = n * (n + 1) / 2 ∧
    (∀ lam : Fin (posetDim (Fin n)) → K,
      (gramMat (posetAlg (K := K) (Fin n)) lam).rank ≤ (n + 1) ^ 2 / 4 ∧
      n ^ 2 / 4 ≤ frobeniusDefect (posetAlg (K := K) (Fin n)) lam) ∧
    (IsSyntactic (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n) ∧
      (gramMat (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n)).rank = (n + 1) ^ 2 / 4 ∧
      frobeniusDefect (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n) = n ^ 2 / 4) := by
  have hdim : posetDim (Fin n) = n * (n + 1) / 2 := posetDim_fin n
  have hdown : ∀ m : Fin n, downCard (Fin n) m = m.val + 1 := fun m => by
    dsimp only [downCard]
    have h : (Finset.univ.filter fun x : Fin n => x ≤ m) =
        Finset.univ.filter fun x : Fin n => x.val < m.val + 1 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [h]
    let f : { x : Fin n // x.val < m.val + 1 } ≃ Fin (m.val + 1) :=
      { toFun := fun ⟨x, hx⟩ => ⟨x.val, hx⟩
        invFun := fun y => ⟨⟨y.val, Nat.lt_of_lt_of_le y.isLt m.isLt⟩, y.isLt⟩
        left_inv := fun ⟨x, _⟩ => by ext; rfl
        right_inv := fun y => by ext; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr f, Fintype.card_fin]
  have hup : ∀ m : Fin n, upCard (Fin n) m = n - m.val := fun m => by
    dsimp only [upCard]
    let f : { y : Fin n // m ≤ y } ≃ Fin (n - m.val) :=
      { toFun := fun ⟨y, hy⟩ => ⟨y.val - m.val, by have := y.isLt; rw [Fin.le_def] at hy; omega⟩
        invFun := fun t => ⟨⟨m.val + t.val, by have := t.isLt; omega⟩, by rw [Fin.le_def]; dsimp; omega⟩
        left_inv := fun ⟨y, hy⟩ => by ext; dsimp; rw [Fin.le_def] at hy; omega
        right_inv := fun t => by ext; dsimp; omega }
    rw [← Fintype.card_subtype, Fintype.card_congr f, Fintype.card_fin]
  have hdiff : n * (n + 1) / 2 - (n + 1) ^ 2 / 4 = n ^ 2 / 4 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := by
        rw [show 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have h2 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
        rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0 < 4)]; simp
      have h3 : (2 * k) ^ 2 / 4 = k * k := by
        rw [show (2 * k) ^ 2 = 4 * (k * k) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rw [h1, h2, h3]
      have : k * (2 * k + 1) = (k * k + k) + k * k := by ring
      omega
    · have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
        rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      have h2 : (2 * k + 1 + 1) ^ 2 / 4 = (k + 1) * (k + 1) := by
        rw [show (2 * k + 1 + 1) ^ 2 = 4 * ((k + 1) * (k + 1)) by ring,
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      have h3 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
        rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k * k + k) by ring,
          Nat.add_mul_div_left _ _ (by decide : 0 < 4)]; simp
      rw [h1, h2, h3]
      have : (2 * k + 1) * (k + 1) = (k + 1) * (k + 1) + (k * k + k) := by ring
      omega
  have hcap : ∀ lam : Fin (posetDim (Fin n)) → K,
      (gramMat (posetAlg (K := K) (Fin n)) lam).rank ≤ (n + 1) ^ 2 / 4 ∧
      n ^ 2 / 4 ≤ frobeniusDefect (posetAlg (K := K) (Fin n)) lam := by
    intro lam
    have hP := posetAlg_peirce_ranks (K := K) (P := Fin n)
    have hB := peirce_cartan_imbalance_lower_bound (posetAlg (K := K) (Fin n)) _ hP.1 lam
    have hrank_le : (gramMat (posetAlg (K := K) (Fin n)) lam).rank ≤ (n + 1) ^ 2 / 4 := by
      refine hB.2.2.1.trans ?_
      have hsum : ∑ m : Fin (Fintype.card (Fin n)),
          min (rightMulMat (posetAlg (K := K) (Fin n))
            (Pi.single (posetIdx (Fin n) ((Fintype.equivFin (Fin n)).symm m)
              ((Fintype.equivFin (Fin n)).symm m) le_rfl) 1)).rank
            (leftMulMat (posetAlg (K := K) (Fin n))
            (Pi.single (posetIdx (Fin n) ((Fintype.equivFin (Fin n)).symm m)
              ((Fintype.equivFin (Fin n)).symm m) le_rfl) 1)).rank =
          ∑ z : Fin n, min (z.val + 1) (n - z.val) := by
        have h1 : ∀ m : Fin (Fintype.card (Fin n)),
            min (rightMulMat (posetAlg (K := K) (Fin n))
              (Pi.single (posetIdx (Fin n) ((Fintype.equivFin (Fin n)).symm m)
                ((Fintype.equivFin (Fin n)).symm m) le_rfl) 1)).rank
              (leftMulMat (posetAlg (K := K) (Fin n))
              (Pi.single (posetIdx (Fin n) ((Fintype.equivFin (Fin n)).symm m)
                ((Fintype.equivFin (Fin n)).symm m) le_rfl) 1)).rank =
            min (((Fintype.equivFin (Fin n)).symm m).val + 1)
              (n - ((Fintype.equivFin (Fin n)).symm m).val) := fun m => by
          rw [(hP.2 m).1, (hP.2 m).2, hdown, hup]
        simp_rw [h1]
        exact Equiv.sum_comp (Fintype.equivFin (Fin n)).symm (fun z : Fin n => min (z.val + 1) (n - z.val))
      rw [hsum, tn_peirce_sum n]
    refine ⟨hrank_le, ?_⟩
    show n ^ 2 / 4 ≤ posetDim (Fin n) - (gramMat (posetAlg (K := K) (Fin n)) lam).rank
    have hsub : n * (n + 1) / 2 - (n + 1) ^ 2 / 4 ≤
        posetDim (Fin n) - (gramMat (posetAlg (K := K) (Fin n)) lam).rank := by
      omega
    rwa [hdiff] at hsub
  -- Syntactic faithfulness of `antiDiagLam n`
  have hsyn : IsSyntactic (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n) := by
    rw [posetAlg_isSyntactic_iff]
    intro x y _
    refine ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, Nat.zero_le _, Nat.le_sub_one_of_lt y.isLt, ?_⟩
    simp [antiDiagLam, posetPairOf_posetIdx]
  -- Exact rank attainment via literal `I_r` submatrix on `SL := {(i, m) | i ≤ m ∧ i + m ≤ n - 1}`
  let SL := { p : Fin n × Fin n // p.1.val ≤ p.2.val ∧ p.1.val + p.2.val ≤ n - 1 }
  have hSL_card : Fintype.card SL = (n + 1) ^ 2 / 4 := by
    let g : SL ≃ Σ m : Fin n, Fin (min (m.val + 1) (n - m.val)) :=
      { toFun := fun ⟨⟨i, m⟩, h1, h2⟩ =>
          ⟨m, ⟨i.val, Nat.lt_min.mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; have := m.isLt; omega⟩⟩⟩
        invFun := fun ⟨m, t⟩ =>
          ⟨(⟨t.val, by have ht := Nat.lt_min.mp t.isLt; have := m.isLt; omega⟩, m),
           by dsimp only; have ht := Nat.lt_min.mp t.isLt; omega,
           by dsimp only; have ht := Nat.lt_min.mp t.isLt; have := m.isLt; omega⟩
        left_inv := fun ⟨⟨i, m⟩, _, _⟩ => by ext <;> rfl
        right_inv := fun ⟨m, t⟩ => by ext <;> rfl }
    rw [Fintype.card_congr g, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact tn_peirce_sum n
  let eSL : Fin ((n + 1) ^ 2 / 4) ≃ SL := (Fintype.equivFinOfCardEq hSL_card).symm
  let rowIdx : Fin ((n + 1) ^ 2 / 4) → Fin (posetDim (Fin n)) := fun a =>
    posetIdx (Fin n) (eSL a).1.1 (eSL a).1.2 (eSL a).2.1
  let colIdx : Fin ((n + 1) ^ 2 / 4) → Fin (posetDim (Fin n)) := fun b =>
    posetIdx (Fin n) (eSL b).1.2 ⟨n - 1 - (eSL b).1.1.val, by omega⟩
      (by have := (eSL b).2.2; rw [Fin.le_def]; dsimp; omega)
  have hsub_id : (gramMat (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n)).submatrix
      rowIdx colIdx = 1 := by
    ext a b
    simp only [Matrix.submatrix_apply, rowIdx, colIdx, posetAlg_gramMat, posetPairOf_posetIdx,
      Matrix.one_apply]
    by_cases hmid : (eSL a).1.2 = (eSL b).1.2
    · simp only [hmid, ↓reduceDIte, antiDiagLam, posetPairOf_posetIdx]
      have hval : (eSL a).1.1.val + (n - 1 - (eSL b).1.1.val) = n - 1 ↔ (eSL a).1.1 = (eSL b).1.1 := by
        have h1 := (eSL a).1.1.isLt; have h2 := (eSL b).1.1.isLt
        constructor
        · intro heq; exact Fin.ext (by omega)
        · intro heq; rw [heq]; omega
      by_cases hab : a = b
      · subst hab; simp [hval]
      · have hne : (eSL a).1.1 ≠ (eSL b).1.1 := fun h1 =>
          hab (eSL.injective (Subtype.ext (Prod.ext h1 hmid)))
        have hne' : ¬ (eSL a).1.1.val + (n - 1 - (eSL b).1.1.val) = n - 1 := fun h => hne (hval.mp h)
        simp [hab, hne']
    · have hab : a ≠ b := fun h => hmid (by rw [h])
      simp [hmid, hab]
  have hrank_ge : (n + 1) ^ 2 / 4 ≤ (gramMat (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n)).rank :=
    le_rank_of_submatrix_right_inv _ rowIdx colIdx 1 (by rw [hsub_id, Matrix.mul_one])
  have hrank_eq : (gramMat (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n)).rank = (n + 1) ^ 2 / 4 :=
    le_antisymm (hcap _).1 hrank_ge
  have hdef_eq : frobeniusDefect (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n) = n ^ 2 / 4 := by
    show posetDim (Fin n) - (gramMat (posetAlg (K := K) (Fin n)) (antiDiagLam (K := K) n)).rank = n ^ 2 / 4
    omega
  exact ⟨hdim, hcap, hsyn, hrank_eq, hdef_eq⟩

/-! ## Section 6 (M6): General Finite-Poset Syntactic Criterion, Peirce–Cartan Bound & `V` / `B₂` Witnesses -/

/-- The 3-element `V`-poset (`0 < 1`, `0 < 2`; `1` and `2` incomparable). -/
inductive VPoset : Type where
  | v0 | v1 | v2
  deriving DecidableEq

instance : Fintype VPoset :=
  ⟨{.v0, .v1, .v2}, fun x => by cases x <;> simp⟩

instance : PartialOrder VPoset where
  le a b := a = b ∨ a = .v0
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | rfl
    · exact h2
    · exact Or.inr rfl
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | rfl
    · rfl
    · rcases h2 with rfl | rfl <;> rfl

instance : DecidableRel (· ≤ · : VPoset → VPoset → Prop) := fun a b =>
  inferInstanceAs (Decidable (a = b ∨ a = .v0))

/-- The 4-element diamond poset `B_2` (`0 < 1 < 3`, `0 < 2 < 3`; `1` and `2` incomparable). -/
inductive B2Poset : Type where
  | b0 | b1 | b2 | b3
  deriving DecidableEq

instance : Fintype B2Poset :=
  ⟨{.b0, .b1, .b2, .b3}, fun x => by cases x <;> simp⟩

instance : PartialOrder B2Poset where
  le a b := a = b ∨ a = .b0 ∨ b = .b3
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | rfl | rfl
    · exact h2
    · exact Or.inr (Or.inl rfl)
    · rcases h2 with rfl | h2 | rfl
      · exact Or.inr (Or.inr rfl)
      · cases h2
      · exact Or.inr (Or.inr rfl)
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | rfl | rfl
    · rfl
    · rcases h2 with rfl | rfl | h2
      · rfl
      · rfl
      · cases h2
    · rcases h2 with rfl | h2 | rfl
      · rfl
      · cases h2
      · rfl

instance : DecidableRel (· ≤ · : B2Poset → B2Poset → Prop) := fun a b =>
  inferInstanceAs (Decidable (a = b ∨ a = .b0 ∨ b = .b3))

lemma poset_general_criterion {K : Type u} [Field K] {P : Type v} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
    (lam : Fin (posetDim P) → K) :
    (IsSyntactic (posetAlg (K := K) P) lam ↔
      ∀ x y : P, (hxy : x ≤ y) →
        ∃ a b : P, ∃ hax : a ≤ x, ∃ hyb : y ≤ b,
          lam (posetIdx P a b (hax.trans (hxy.trans hyb))) ≠ 0) ∧
    (IsSyntactic (posetAlg (K := K) P) lam ↔
      ∀ a b : P, (hab : a ≤ b) →
        (∀ u : P, u ≤ a → u = a) → (∀ v : P, b ≤ v → v = b) →
        lam (posetIdx P a b hab) ≠ 0) ∧
    ((gramMat (posetAlg (K := K) P) lam).rank ≤ ∑ z : P, min (downCard P z) (upCard P z)) ∧
    (∑ z : P, Int.natAbs ((downCard P z : ℤ) - (upCard P z : ℤ)) ≤
      2 * frobeniusDefect (posetAlg (K := K) P) lam) := by
  have hiff := posetAlg_isSyntactic_iff (K := K) (P := P) lam
  have hminmax : IsSyntactic (posetAlg (K := K) P) lam ↔
      ∀ a b : P, (hab : a ≤ b) →
        (∀ u : P, u ≤ a → u = a) → (∀ v : P, b ≤ v → v = b) →
        lam (posetIdx P a b hab) ≠ 0 := by
    rw [hiff]
    constructor
    · intro h a b hab hmin hmax
      rcases h a b hab with ⟨a', b', ha', hb', hne⟩
      have ha_eq : a' = a := hmin a' ha'
      have hb_eq : b' = b := hmax b' hb'
      subst ha_eq; subst hb_eq; exact hne
    · intro h x y hxy
      have hex_min : ∀ z : P, ∃ a : P, a ≤ z ∧ ∀ u : P, u ≤ a → u = a := by
        intro z
        have hwf : ∀ k : ℕ, ∀ w : P, downCard P w ≤ k → ∃ a : P, a ≤ w ∧ ∀ u : P, u ≤ a → u = a := by
          intro k; induction k with
          | zero =>
            intro w hw
            have hpos : 0 < downCard P w := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩⟩
            omega
          | succ m ih =>
            intro w hw
            by_cases hmin : ∀ u : P, u ≤ w → u = w
            · exact ⟨w, le_rfl, hmin⟩
            · push Not at hmin
              rcases hmin with ⟨u, huw, hne⟩
              have hlt : downCard P u < downCard P w := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun t ht => ?_, fun heq => ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  exact ht.trans huw
                · have hw_mem : w ∈ Finset.univ.filter fun t : P => t ≤ w :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩
                  rw [← heq] at hw_mem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
                  exact hne (le_antisymm huw hw_mem)
              rcases ih u (by omega) with ⟨a, hau, hamin⟩
              exact ⟨a, hau.trans huw, hamin⟩
        exact hwf (downCard P z) z le_rfl
      have hex_max : ∀ z : P, ∃ b : P, z ≤ b ∧ ∀ v : P, b ≤ v → v = b := by
        intro z
        have hwf : ∀ k : ℕ, ∀ w : P, upCard P w ≤ k → ∃ b : P, w ≤ b ∧ ∀ v : P, b ≤ v → v = b := by
          intro k; induction k with
          | zero =>
            intro w hw
            have hpos : 0 < upCard P w := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩⟩
            omega
          | succ m ih =>
            intro w hw
            by_cases hmax : ∀ v : P, w ≤ v → v = w
            · exact ⟨w, le_rfl, hmax⟩
            · push Not at hmax
              rcases hmax with ⟨v, hwv, hne⟩
              have hlt : upCard P v < upCard P w := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun t ht => ?_, fun heq => ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  exact hwv.trans ht
                · have hw_mem : w ∈ Finset.univ.filter fun t : P => w ≤ t :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩
                  rw [← heq] at hw_mem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
                  exact hne (le_antisymm hw_mem hwv)
              rcases ih v (by omega) with ⟨b, hvb, hbmax⟩
              exact ⟨b, hwv.trans hvb, hbmax⟩
        exact hwf (upCard P z) z le_rfl
      rcases hex_min x with ⟨a, hax, hamin⟩
      rcases hex_max y with ⟨b, hyb, hbmax⟩
      exact ⟨a, b, hax, hyb, h a b (hax.trans (hxy.trans hyb)) hamin hbmax⟩
  have hP := posetAlg_peirce_ranks (K := K) (P := P)
  have hB := peirce_cartan_imbalance_lower_bound (posetAlg (K := K) P) _ hP.1 lam
  have hsum_min : ∑ m : Fin (Fintype.card P),
      min (rightMulMat (posetAlg (K := K) P)
        (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank
        (leftMulMat (posetAlg (K := K) P)
        (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank =
      ∑ z : P, min (downCard P z) (upCard P z) := by
    have h1 : ∀ m : Fin (Fintype.card P),
        min (rightMulMat (posetAlg (K := K) P)
          (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank
          (leftMulMat (posetAlg (K := K) P)
          (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank =
        min (downCard P ((Fintype.equivFin P).symm m)) (upCard P ((Fintype.equivFin P).symm m)) :=
      fun m => by rw [(hP.2 m).1, (hP.2 m).2]
    simp_rw [h1]
    exact Equiv.sum_comp (Fintype.equivFin P).symm (fun z : P => min (downCard P z) (upCard P z))
  have hsum_abs : ∑ m : Fin (Fintype.card P),
      Int.natAbs (((rightMulMat (posetAlg (K := K) P)
        (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank : ℤ) -
        ((leftMulMat (posetAlg (K := K) P)
        (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank : ℤ)) =
      ∑ z : P, Int.natAbs ((downCard P z : ℤ) - (upCard P z : ℤ)) := by
    have h1 : ∀ m : Fin (Fintype.card P),
        Int.natAbs (((rightMulMat (posetAlg (K := K) P)
          (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank : ℤ) -
          ((leftMulMat (posetAlg (K := K) P)
          (Pi.single (posetIdx P ((Fintype.equivFin P).symm m) ((Fintype.equivFin P).symm m) le_rfl) 1)).rank : ℤ)) =
        Int.natAbs ((downCard P ((Fintype.equivFin P).symm m) : ℤ) -
          (upCard P ((Fintype.equivFin P).symm m) : ℤ)) := fun m => by rw [(hP.2 m).1, (hP.2 m).2]
    simp_rw [h1]
    exact Equiv.sum_comp (Fintype.equivFin P).symm
      (fun z : P => Int.natAbs ((downCard P z : ℤ) - (upCard P z : ℤ)))
  exact ⟨hiff, hminmax, hsum_min ▸ hB.2.2.1, hsum_abs ▸ hB.2.2.2⟩

/-- **Main Theorem 6 (`M6`: `poset_incidence_algebra_syntactic_criterion_and_peirce_bound`)**:
1. Over **every** Mathlib `[Field K]` and **every** finite poset `[Fintype P] [PartialOrder P]`:
   - Exact two-sided syntactic faithfulness iff criterion (`IsSyntactic ↔ ∀ x ≤ y, ∃ a ≤ x, y ≤ b, λ(a,b) ≠ 0`);
   - Exact minimal–maximal pair necessity & sufficiency: `IsSyntactic ↔ ∀ a ≤ b, IsMin a → IsMax b → λ(a,b) ≠ 0`
     (on finite posets, every `x` lies above a minimal element and every `y` lies below a maximal element);
   - Universal poset Peirce–Cartan rank cap & defect lower bound:
     `rank(B_λ) ≤ ∑_z min(|↓z|, |↑z|)` and `2 * δ(λ) ≥ ∑_z | |↓z| - |↑z| |`.
2. Tight non-chain saturation witnesses over **every** `[Field K]`:
   - `V`-poset: `dim = 5`, Peirce cap `3`, syntactic witness with exact rank `3` (`δ = 2`);
   - Diamond `B_2`: `dim = 9`, Peirce cap `6`, syntactic witness with exact rank `6` (`δ = 3`). -/
theorem poset_incidence_algebra_syntactic_criterion_and_peirce_bound :
    (∀ {K : Type u} [Field K] {P : Type v} [Fintype P] [PartialOrder P]
      [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)]
      (lam : Fin (posetDim P) → K),
      (IsSyntactic (posetAlg (K := K) P) lam ↔
        ∀ x y : P, (hxy : x ≤ y) →
          ∃ a b : P, ∃ hax : a ≤ x, ∃ hyb : y ≤ b,
            lam (posetIdx P a b (hax.trans (hxy.trans hyb))) ≠ 0) ∧
      (IsSyntactic (posetAlg (K := K) P) lam ↔
        ∀ a b : P, (hab : a ≤ b) →
          (∀ u : P, u ≤ a → u = a) → (∀ v : P, b ≤ v → v = b) →
          lam (posetIdx P a b hab) ≠ 0) ∧
      ((gramMat (posetAlg (K := K) P) lam).rank ≤ ∑ z : P, min (downCard P z) (upCard P z)) ∧
      (∑ z : P, Int.natAbs ((downCard P z : ℤ) - (upCard P z : ℤ)) ≤
        2 * frobeniusDefect (posetAlg (K := K) P) lam)) ∧
    (∀ {K : Type u} [Field K],
      (posetDim VPoset = 5 ∧
        (∑ z : VPoset, min (downCard VPoset z) (upCard VPoset z) = 3) ∧
        ∃ lam : Fin (posetDim VPoset) → K,
          IsSyntactic (posetAlg (K := K) VPoset) lam ∧
          (gramMat (posetAlg (K := K) VPoset) lam).rank = 3 ∧
          frobeniusDefect (posetAlg (K := K) VPoset) lam = 2) ∧
      (posetDim B2Poset = 9 ∧
        (∑ z : B2Poset, min (downCard B2Poset z) (upCard B2Poset z) = 6) ∧
        ∃ lam : Fin (posetDim B2Poset) → K,
          IsSyntactic (posetAlg (K := K) B2Poset) lam ∧
          (gramMat (posetAlg (K := K) B2Poset) lam).rank = 6 ∧
          frobeniusDefect (posetAlg (K := K) B2Poset) lam = 3)) := by
  refine ⟨fun {K} _ {P} _ _ _ _ lam => poset_general_criterion lam, fun {K} _ => ⟨?_, ?_⟩⟩
  · have hdimV : posetDim VPoset = 5 := by decide
    have hcapV : ∑ z : VPoset, min (downCard VPoset z) (upCard VPoset z) = 3 := by decide
    let lamV : Fin (posetDim VPoset) → K := fun a =>
      if (posetPairOf VPoset a).1.1 = .v0 ∧ ((posetPairOf VPoset a).1.2 = .v1 ∨ (posetPairOf VPoset a).1.2 = .v2)
      then 1 else 0
    have hsynV : IsSyntactic (posetAlg (K := K) VPoset) lamV := by
      rw [(poset_general_criterion lamV).2.1]
      intro a b hab hmin hmax
      have ha : a = .v0 := (hmin .v0 (Or.inr rfl)).symm
      have hb : b = .v1 ∨ b = .v2 := by
        cases b with
        | v0 => exact False.elim (by have := hmax .v1 (Or.inr rfl); cases this)
        | v1 => exact Or.inl rfl
        | v2 => exact Or.inr rfl
      subst ha; simp [lamV, posetPairOf_posetIdx, hb]
    let rowV : Fin 3 → Fin (posetDim VPoset) := ![
      posetIdx VPoset .v0 .v0 (by decide),
      posetIdx VPoset .v0 .v1 (by decide),
      posetIdx VPoset .v0 .v2 (by decide)]
    let colV : Fin 3 → Fin (posetDim VPoset) := ![
      posetIdx VPoset .v0 .v1 (by decide),
      posetIdx VPoset .v1 .v1 (by decide),
      posetIdx VPoset .v2 .v2 (by decide)]
    have hsubV : (gramMat (posetAlg (K := K) VPoset) lamV).submatrix rowV colV = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rowV, colV, posetAlg_gramMat, posetPairOf_posetIdx, lamV]
    have hrV : (gramMat (posetAlg (K := K) VPoset) lamV).rank = 3 :=
      le_antisymm (hcapV ▸ (poset_general_criterion lamV).2.2.1)
        (le_rank_of_submatrix_right_inv _ rowV colV 1 (by rw [hsubV, Matrix.mul_one]))
    have hdV : frobeniusDefect (posetAlg (K := K) VPoset) lamV = 2 := by
      show posetDim VPoset - (gramMat (posetAlg (K := K) VPoset) lamV).rank = 2; omega
    exact ⟨hdimV, hcapV, lamV, hsynV, hrV, hdV⟩
  · have hdimB : posetDim B2Poset = 9 := by decide
    have hcapB : ∑ z : B2Poset, min (downCard B2Poset z) (upCard B2Poset z) = 6 := by decide
    let lamB : Fin (posetDim B2Poset) → K := fun a =>
      if ((posetPairOf B2Poset a).1.1 = .b0 ∧ (posetPairOf B2Poset a).1.2 = .b3) ∨
         ((posetPairOf B2Poset a).1.1 = .b1 ∧ (posetPairOf B2Poset a).1.2 = .b1) ∨
         ((posetPairOf B2Poset a).1.1 = .b2 ∧ (posetPairOf B2Poset a).1.2 = .b2)
      then 1 else 0
    have hsynB : IsSyntactic (posetAlg (K := K) B2Poset) lamB := by
      rw [(poset_general_criterion lamB).2.1]
      intro a b hab hmin hmax
      have ha : a = .b0 := (hmin .b0 (Or.inr (Or.inl rfl))).symm
      have hb : b = .b3 := (hmax .b3 (Or.inr (Or.inr rfl))).symm
      subst ha; subst hb; simp [lamB, posetPairOf_posetIdx]
    let rowB : Fin 6 → Fin (posetDim B2Poset) := ![
      posetIdx B2Poset .b0 .b0 (by decide),
      posetIdx B2Poset .b0 .b1 (by decide),
      posetIdx B2Poset .b1 .b1 (by decide),
      posetIdx B2Poset .b0 .b2 (by decide),
      posetIdx B2Poset .b2 .b2 (by decide),
      posetIdx B2Poset .b0 .b3 (by decide)]
    let colB : Fin 6 → Fin (posetDim B2Poset) := ![
      posetIdx B2Poset .b0 .b3 (by decide),
      posetIdx B2Poset .b1 .b3 (by decide),
      posetIdx B2Poset .b1 .b1 (by decide),
      posetIdx B2Poset .b2 .b3 (by decide),
      posetIdx B2Poset .b2 .b2 (by decide),
      posetIdx B2Poset .b3 .b3 (by decide)]
    have hsubB : (gramMat (posetAlg (K := K) B2Poset) lamB).submatrix rowB colB = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rowB, colB, posetAlg_gramMat, posetPairOf_posetIdx, lamB]
    have hrB : (gramMat (posetAlg (K := K) B2Poset) lamB).rank = 6 :=
      le_antisymm (hcapB ▸ (poset_general_criterion lamB).2.2.1)
        (le_rank_of_submatrix_right_inv _ rowB colB 1 (by rw [hsubB, Matrix.mul_one]))
    have hdB : frobeniusDefect (posetAlg (K := K) B2Poset) lamB = 3 := by
      show posetDim B2Poset - (gramMat (posetAlg (K := K) B2Poset) lamB).rank = 3; omega
    exact ⟨hdimB, hcapB, lamB, hsynB, hrB, hdB⟩

/-!
## Section 7: Infinite-Order Quantum Exterior Nakayama WFA (`M7`)

For any Mathlib `[Field K]` and `q ∈ K`, the 4-dimensional quantum exterior algebra
`Λ_q(K²) = K⟨x, y⟩ / (x², y², yx - q·xy)` on basis `(1, x, y, xy)` with top-degree functional
`λ(xy) = 1` is Frobenius whenever `q ≠ 0`, with exact Nakayama matrix
`N_q = diag(1, q⁻¹, q, 1)`. Over `ℚ`, `q = -1` gives exact Nakayama order `2`, whereas `q = 2`
yields an infinite-order Nakayama automorphism (`∀ k ≥ 1, N_2^k ≠ I_4`), and the regular WFA
generators obey `M_x · N_qᵀ = N_qᵀ · M_{q⁻¹ x}` and `M_y · N_qᵀ = N_qᵀ · M_{q y}`.
-/

/-- The 4-dimensional quantum exterior algebra `Λ_q(K²)` on basis `0: 1, 1: x, 2: y, 3: xy`. -/
def quantumExtAlg {K : Type u} [Field K] (q : K) : FinAlg K 4 where
  struct := fun i j l =>
    match i.val, j.val, l.val with
    | 0, a, b => if a = b then 1 else 0
    | a, 0, b => if a = b then 1 else 0
    | 1, 2, 3 => 1
    | 2, 1, 3 => q
    | _, _, _ => 0
  one := Pi.single 0 1
  mul_assoc_basis := by
    intro i j k l
    by_cases hi : i = 0
    · subst hi
      have hL : ∀ t : Fin 4, (if j.val = t.val then (1 : K) else 0) = if j = t then 1 else 0 :=
        fun t => by simp [Fin.ext_iff]
      have hR : ∀ t : Fin 4, (if t.val = l.val then (1 : K) else 0) = if t = l then 1 else 0 :=
        fun t => by simp [Fin.ext_iff]
      simp [hL, hR]
    · by_cases hj : j = 0
      · subst hj
        have hL : ∀ t : Fin 4, (match i.val, 0, t.val with
            | 0, a, b => if a = b then (1 : K) else 0
            | a, 0, b => if a = b then 1 else 0
            | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) = if i = t then 1 else 0 := by
          intro t; fin_cases i <;> simp [Fin.ext_iff]
        have hR : ∀ t : Fin 4, (if k.val = t.val then (1 : K) else 0) = if k = t then 1 else 0 :=
          fun t => by simp [Fin.ext_iff]
        simp [hL, hR]
      · by_cases hk : k = 0
        · subst hk
          have hL : ∀ t : Fin 4, (match t.val, 0, l.val with
              | 0, a, b => if a = b then (1 : K) else 0
              | a, 0, b => if a = b then 1 else 0
              | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) = if t = l then 1 else 0 := by
            intro t; fin_cases t <;> simp [Fin.ext_iff]
          have hR : ∀ t : Fin 4, (match j.val, 0, t.val with
              | 0, a, b => if a = b then (1 : K) else 0
              | a, 0, b => if a = b then 1 else 0
              | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) = if j = t then 1 else 0 := by
            intro t; fin_cases j <;> simp [Fin.ext_iff]
          simp [hL, hR]
        · have hL0 : ∀ t : Fin 4,
              (match i.val, j.val, t.val with
                | 0, a, b => if a = b then (1 : K) else 0
                | a, 0, b => if a = b then 1 else 0
                | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) *
              (match t.val, k.val, l.val with
                | 0, a, b => if a = b then (1 : K) else 0
                | a, 0, b => if a = b then 1 else 0
                | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) = 0 := by
            intro t
            fin_cases i
            · exact False.elim (hi rfl)
            all_goals fin_cases j
            · exact False.elim (hj rfl)
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · exact False.elim (hj rfl)
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · exact False.elim (hj rfl)
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
            · fin_cases t <;> fin_cases k <;> first | exact False.elim (hk rfl) | simp
          have hR0 : ∀ t : Fin 4,
              (match i.val, t.val, l.val with
                | 0, a, b => if a = b then (1 : K) else 0
                | a, 0, b => if a = b then 1 else 0
                | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) *
              (match j.val, k.val, t.val with
                | 0, a, b => if a = b then (1 : K) else 0
                | a, 0, b => if a = b then 1 else 0
                | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) = 0 := by
            intro t
            fin_cases j
            · exact False.elim (hj rfl)
            all_goals fin_cases k
            · exact False.elim (hk rfl)
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · exact False.elim (hk rfl)
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · exact False.elim (hk rfl)
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
            · fin_cases t <;> fin_cases i <;> first | exact False.elim (hi rfl) | simp
          simp [hL0, hR0]
  one_mul_basis := by
    intro j l
    have h0 : ∀ i : Fin 4,
        (Pi.single (0 : Fin 4) (1 : K) : Fin 4 → K) i *
        (match i.val, j.val, l.val with
          | 0, a, b => if a = b then 1 else 0
          | a, 0, b => if a = b then 1 else 0
          | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) =
        if i = 0 then (if j = l then 1 else 0) else 0 := fun i => by
      by_cases hi : i = 0
      · subst hi; simp [Fin.ext_iff]
      · simp [hi]
    simp [h0]
  mul_one_basis := by
    intro i l
    have h0 : ∀ j : Fin 4,
        (match i.val, j.val, l.val with
          | 0, a, b => if a = b then (1 : K) else 0
          | a, 0, b => if a = b then 1 else 0
          | 1, 2, 3 => 1 | 2, 1, 3 => q | _, _, _ => 0) *
        (Pi.single (0 : Fin 4) (1 : K) : Fin 4 → K) j =
        if j = 0 then (if i = l then 1 else 0) else 0 := fun j => by
      by_cases hj : j = 0
      · subst hj; fin_cases i <;> simp [Fin.ext_iff]
      · simp [hj]
    simp [h0]

/-- Top-degree functional `λ(1) = λ(x) = λ(y) = 0, λ(xy) = 1` on `Λ_q(K²)`. -/
def qExtLam {K : Type u} [Field K] : Fin 4 → K := Pi.single 3 1

/-- Explicit inverse of `gramMat (quantumExtAlg q) qExtLam` for `q ≠ 0`. -/
def qExtGramInv {K : Type u} [Field K] (q : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 3 => 1
    | 1, 2 => q⁻¹
    | 2, 1 => 1
    | 3, 0 => 1
    | _, _ => 0

/-- Exact Nakayama matrix `N_q = diag(1, q⁻¹, q, 1)` of `(Λ_q(K²), λ_{xy})`. -/
def qExtNakayamaMat {K : Type u} [Field K] (q : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![1, q⁻¹, q, 1]

/-- **Main Theorem 7 (`M7`: `quantum_exterior_infinite_order_nakayama_wfa`)**:
1. Over **every** Mathlib `[Field K]` and every `q ≠ 0`:
   - `B_λ * Ginv = 1`, `Ginv * B_λ = 1`, `rank(B_λ) = 4`, `frobeniusDefect = 0`;
   - Exact Nakayama matrix `N = Ginv * B_λᵀ = diag(1, q⁻¹, q, 1)`;
   - Explicit WFA generator intertwining identities:
     `M_x * Nᵀ = Nᵀ * M_{q⁻¹ • x}` and `M_y * Nᵀ = Nᵀ * M_{q • y}`;
   - Exact symmetry threshold: `B_λ = B_λᵀ ↔ q = 1`.
2. Over native Mathlib `ℚ`:
   - At `q = -1`: `N_{-1} ≠ 1 ∧ N_{-1} ^ 2 = 1` (classical exterior algebra, exact order 2);
   - At `q = 2`: `∀ k ≥ 1, N_2 ^ k ≠ 1` (infinite-order Nakayama operator). -/
theorem quantum_exterior_infinite_order_nakayama_wfa :
    (∀ {K : Type u} [Field K] (q : K), q ≠ 0 →
      let G := gramMat (quantumExtAlg q) (qExtLam (K := K))
      let Ginv := qExtGramInv q
      let N := Ginv * Gᵀ
      (G * Ginv = 1 ∧ Ginv * G = 1) ∧
      (G.rank = 4 ∧ frobeniusDefect (quantumExtAlg q) (qExtLam (K := K)) = 0) ∧
      (N = qExtNakayamaMat q) ∧
      (rightMulMat (quantumExtAlg q) (Pi.single 1 (1 : K) : Fin 4 → K) * Nᵀ =
          Nᵀ * rightMulMat (quantumExtAlg q) (q⁻¹ • (Pi.single 1 (1 : K) : Fin 4 → K)) ∧
       rightMulMat (quantumExtAlg q) (Pi.single 2 (1 : K) : Fin 4 → K) * Nᵀ =
          Nᵀ * rightMulMat (quantumExtAlg q) (q • (Pi.single 2 (1 : K) : Fin 4 → K))) ∧
      (G = Gᵀ ↔ q = 1)) ∧
    (qExtNakayamaMat (-1 : ℚ) ≠ 1 ∧ qExtNakayamaMat (-1 : ℚ) ^ 2 = 1) ∧
    (∀ k : ℕ, 1 ≤ k → qExtNakayamaMat (2 : ℚ) ^ k ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q hq
    dsimp only
    let G := gramMat (quantumExtAlg q) (qExtLam (K := K))
    let Ginv := qExtGramInv q
    let N := Ginv * Gᵀ
    have hGGinv : G * Ginv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Ginv, gramMat, quantumExtAlg, qExtLam, qExtGramInv, Matrix.mul_apply,
          Fin.sum_univ_four, Pi.single_apply, mul_inv_cancel₀ hq]
    have hGinvG : Ginv * G = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [G, Ginv, gramMat, quantumExtAlg, qExtLam, qExtGramInv, Matrix.mul_apply,
          Fin.sum_univ_four, Pi.single_apply, inv_mul_cancel₀ hq]
    have hrank : G.rank = 4 := by
      have hle : G.rank ≤ 4 := Matrix.rank_le_width G
      have hge : 4 ≤ G.rank := by
        simpa using le_rank_of_submatrix_right_inv G id id Ginv (by simpa using hGGinv)
      exact le_antisymm hle hge
    have hdef : frobeniusDefect (quantumExtAlg q) (qExtLam (K := K)) = 0 := by
      show 4 - G.rank = 0; omega
    have hN : N = qExtNakayamaMat q := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (dsimp only [N, qExtNakayamaMat]; rw [Matrix.mul_apply];
         simp [G, Ginv, gramMat, quantumExtAlg, qExtLam, qExtGramInv,
           Fin.sum_univ_four, Pi.single_apply])
    have hM3 := hankel_asymmetry_nakayama_and_wfa_intertwining (quantumExtAlg q) (qExtLam (K := K))
      Ginv hGGinv hGinvG
    have hNx : N *ᵥ (Pi.single 1 (1 : K) : Fin 4 → K) = q⁻¹ • (Pi.single 1 (1 : K) : Fin 4 → K) := by
      rw [hN]; ext i; fin_cases i <;>
        simp [qExtNakayamaMat, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hNy : N *ᵥ (Pi.single 2 (1 : K) : Fin 4 → K) = q • (Pi.single 2 (1 : K) : Fin 4 → K) := by
      rw [hN]; ext i; fin_cases i <;>
        simp [qExtNakayamaMat, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hIx : rightMulMat (quantumExtAlg q) (Pi.single 1 (1 : K) : Fin 4 → K) * Nᵀ =
        Nᵀ * rightMulMat (quantumExtAlg q) (q⁻¹ • (Pi.single 1 (1 : K) : Fin 4 → K)) := by
      have h := hM3.2.2.2.1 (Pi.single 1 (1 : K) : Fin 4 → K)
      change rightMulMat (quantumExtAlg q) (Pi.single 1 (1 : K) : Fin 4 → K) * Nᵀ =
        Nᵀ * rightMulMat (quantumExtAlg q) (N *ᵥ (Pi.single 1 (1 : K) : Fin 4 → K)) at h
      rwa [hNx] at h
    have hIy : rightMulMat (quantumExtAlg q) (Pi.single 2 (1 : K) : Fin 4 → K) * Nᵀ =
        Nᵀ * rightMulMat (quantumExtAlg q) (q • (Pi.single 2 (1 : K) : Fin 4 → K)) := by
      have h := hM3.2.2.2.1 (Pi.single 2 (1 : K) : Fin 4 → K)
      change rightMulMat (quantumExtAlg q) (Pi.single 2 (1 : K) : Fin 4 → K) * Nᵀ =
        Nᵀ * rightMulMat (quantumExtAlg q) (N *ᵥ (Pi.single 2 (1 : K) : Fin 4 → K)) at h
      rwa [hNy] at h
    have hsym : G = Gᵀ ↔ q = 1 := by
      constructor
      · intro h
        have h12 := congrFun (congrFun h 1) 2
        simp [G, gramMat, quantumExtAlg, qExtLam, Pi.single_apply] at h12
        exact h12.symm
      · intro hq1; subst hq1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [G, gramMat, quantumExtAlg, qExtLam, Pi.single_apply]
    exact ⟨⟨hGGinv, hGinvG⟩, ⟨hrank, hdef⟩, hN, ⟨hIx, hIy⟩, hsym⟩
  · constructor
    · intro h
      have h11 := congrFun (congrFun h 1) 1
      norm_num [qExtNakayamaMat, Matrix.diagonal_apply] at h11
    · dsimp only [qExtNakayamaMat]
      rw [Matrix.diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro k hk heq
    have hpow : qExtNakayamaMat (2 : ℚ) ^ k =
        Matrix.diagonal (fun i : Fin 4 => (![(1 : ℚ), (2 : ℚ)⁻¹, 2, 1] i) ^ k) := by
      dsimp only [qExtNakayamaMat]
      exact Matrix.diagonal_pow _ k
    have h22 := congrFun (congrFun (hpow.symm.trans heq) 2) 2
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h22
    have hgt : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
    have h22' : (2 : ℚ) ^ k = 1 := by simpa using h22
    linarith

/-!
## Section 8: Exact Order-3 Cyclic Nakayama & Simple `M_2(K)` Non-Frobenius Functional (`M8`)

1. The 6-dimensional radical-square-zero 3-cycle quiver algebra `K(Ã_2)/J²` with arrow-sum
   functional is Frobenius over every `[Field K]` (`δ = 0`) with Nakayama permutation of exact
   order `3` (`N ≠ 1`, `N² ≠ 1`, `N³ = 1`).
2. The simple 4-dimensional matrix algebra `M_2(K)` is symmetric Frobenius under the trace
   `λ_tr` (`δ = 0, B = Bᵀ`), yet the syntactic coordinate functional `λ_{00}(A) = A_{00}` has
   strictly positive Frobenius defect `δ = 2` (`rank = 2`), demonstrating that syntactic
   faithfulness does not imply `δ = 0` even on simple algebras.
-/

/-- General radical-square-zero quiver algebra `K Q / J²` with `n` vertices (`0..n-1`) and
`m` arrows (`n..n+m-1`) having source `src` and target `tgt`. -/
def quiverJ2Alg {K : Type u} [Field K] {n m : ℕ} (src tgt : Fin m → Fin n) : FinAlg K (n + m) where
  struct := fun i j l =>
    if hi : i.val < n then
      if hj : j.val < n then
        if i = j ∧ j = l then 1 else 0
      else
        if j = l ∧ (src ⟨j.val - n, by omega⟩).val = i.val then 1 else 0
    else
      if hj : j.val < n then
        if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val then 1 else 0
      else 0
  one := fun i => if i.val < n then 1 else 0
  mul_assoc_basis := by
    intro i j k l
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · by_cases hk : k.val < n
        · have hL : ∀ t : Fin (n + m),
              (if i = j ∧ j = t then (1 : K) else 0) *
              (if ht : t.val < n then if t = k ∧ k = l then 1 else 0
               else if t = l ∧ (tgt ⟨t.val - n, by omega⟩).val = k.val then 1 else 0) =
              if t = j then (if i = j ∧ j = k ∧ k = l then 1 else 0) else 0 := fun t => by
            by_cases htj : t = j
            · subst htj; simp [hj]; by_cases h1 : i = t <;> simp [h1]
            · simp [htj, Ne.symm htj]
          have hR : ∀ t : Fin (n + m),
              (if ht : t.val < n then if i = t ∧ t = l then (1 : K) else 0
               else if t = l ∧ (src ⟨t.val - n, by omega⟩).val = i.val then 1 else 0) *
              (if j = k ∧ k = t then 1 else 0) =
              if t = k then (if i = j ∧ j = k ∧ k = l then 1 else 0) else 0 := fun t => by
            by_cases htk : t = k
            · subst htk; simp [hk]
              by_cases hjk : j = t
              · subst hjk; by_cases hij : i = j <;> simp [hij]
              · simp [hjk]
            · simp [htk, Ne.symm htk]
          simp only [hi, hj, hk, ↓reduceDIte]
          simp_rw [hL, hR]; simp
        · have hL : ∀ t : Fin (n + m),
              (if i = j ∧ j = t then (1 : K) else 0) *
              (if ht : t.val < n then
                 if k = l ∧ (src ⟨k.val - n, by omega⟩).val = t.val then 1 else 0
               else 0) =
              if t = j then
                if i = j ∧ k = l ∧ (src ⟨k.val - n, by omega⟩).val = j.val then 1 else 0
              else 0 := fun t => by
            by_cases htj : t = j
            · subst htj; simp [hj]; by_cases h1 : i = t <;> simp [h1]
            · simp [htj, Ne.symm htj]
          have hR : ∀ t : Fin (n + m),
              (if ht : t.val < n then if i = t ∧ t = l then (1 : K) else 0
               else if t = l ∧ (src ⟨t.val - n, by omega⟩).val = i.val then 1 else 0) *
              (if k = t ∧ (src ⟨k.val - n, by omega⟩).val = j.val then 1 else 0) =
              if t = k then
                if i = j ∧ k = l ∧ (src ⟨k.val - n, by omega⟩).val = j.val then 1 else 0
              else 0 := fun t => by
            by_cases htk : t = k
            · subst htk; simp only [hk, ↓reduceDIte, ↓reduceIte, true_and]
              by_cases h1 : t = l ∧ (src ⟨t.val - n, by omega⟩).val = j.val
              · rcases h1 with ⟨rfl, hs⟩
                by_cases hij : i = j
                · subst hij; simp [hs]
                · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
                  simp [hs, hij, hne]
              · by_cases htl : t = l
                · have hne : (src ⟨t.val - n, by omega⟩).val ≠ j.val := fun h => h1 ⟨htl, h⟩
                  simp [hne]
                · simp [htl]
            · simp [htk, Ne.symm htk]
          simp only [hi, hj, hk, ↓reduceDIte]
          simp_rw [hL, hR]; simp
      · by_cases hk : k.val < n
        · have hL : ∀ t : Fin (n + m),
              (if j = t ∧ (src ⟨j.val - n, by omega⟩).val = i.val then (1 : K) else 0) *
              (if ht : t.val < n then if t = k ∧ k = l then 1 else 0
               else if t = l ∧ (tgt ⟨t.val - n, by omega⟩).val = k.val then 1 else 0) =
              if t = j then
                if j = l ∧ (src ⟨j.val - n, by omega⟩).val = i.val ∧
                  (tgt ⟨j.val - n, by omega⟩).val = k.val then 1 else 0
              else 0 := fun t => by
            by_cases htj : t = j
            · subst htj; simp [hj]
              by_cases h1 : (src ⟨t.val - n, by omega⟩).val = i.val <;> simp [h1]
            · simp [htj, Ne.symm htj]
          have hR : ∀ t : Fin (n + m),
              (if ht : t.val < n then if i = t ∧ t = l then (1 : K) else 0
               else if t = l ∧ (src ⟨t.val - n, by omega⟩).val = i.val then 1 else 0) *
              (if j = t ∧ (tgt ⟨j.val - n, by omega⟩).val = k.val then 1 else 0) =
              if t = j then
                if j = l ∧ (src ⟨j.val - n, by omega⟩).val = i.val ∧
                  (tgt ⟨j.val - n, by omega⟩).val = k.val then 1 else 0
              else 0 := fun t => by
            by_cases htj : t = j
            · subst htj; simp [hj]
              by_cases h1 : (tgt ⟨t.val - n, by omega⟩).val = k.val <;> simp [h1]
            · simp [htj, Ne.symm htj]
          simp only [hi, hj, hk, ↓reduceDIte]
          simp_rw [hL, hR]
        · simp only [hi, hj, hk, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          apply Finset.sum_eq_zero; intro t _
          by_cases htj : t = j
          · subst htj; simp [hj]
          · simp [Ne.symm htj]
    · by_cases hj : j.val < n
      · by_cases hk : k.val < n
        · have hL : ∀ t : Fin (n + m),
              (if i = t ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val then (1 : K) else 0) *
              (if ht : t.val < n then if t = k ∧ k = l then 1 else 0
               else if t = l ∧ (tgt ⟨t.val - n, by omega⟩).val = k.val then 1 else 0) =
              if t = i then
                if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val ∧ j = k then 1 else 0
              else 0 := fun t => by
            by_cases hti : t = i
            · subst hti; simp only [hi, ↓reduceDIte, ↓reduceIte, true_and]
              by_cases h1 : t = l ∧ (tgt ⟨t.val - n, by omega⟩).val = j.val
              · rcases h1 with ⟨rfl, htgt⟩
                simp only [htgt, ↓reduceIte, true_and, one_mul, Fin.ext_iff]
              · by_cases htl : t = l
                · have hne : (tgt ⟨t.val - n, by omega⟩).val ≠ j.val := fun h => h1 ⟨htl, h⟩
                  simp [hne]
                · simp [htl]
            · simp [hti, Ne.symm hti]
          have hR : ∀ t : Fin (n + m),
              (if ht : t.val < n then
                 if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = t.val then (1 : K) else 0
               else 0) *
              (if j = k ∧ k = t then 1 else 0) =
              if t = k then
                if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val ∧ j = k then 1 else 0
              else 0 := fun t => by
            by_cases htk : t = k
            · subst htk; simp [hk]
              by_cases hjk : j = t
              · subst hjk; simp
              · simp [hjk]
            · simp [htk, Ne.symm htk]
          simp only [hi, hj, hk, ↓reduceDIte]
          simp_rw [hL, hR]; simp
        · simp only [hi, hj, hk, ↓reduceDIte]
          have hL0 : ∀ t : Fin (n + m),
              (if i = t ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val then (1 : K) else 0) *
              (if ht : t.val < n then
                 if k = l ∧ (src ⟨k.val - n, by omega⟩).val = t.val then 1 else 0
               else 0) = 0 := fun t => by
            by_cases hti : t = i
            · subst hti; simp [hi]
            · simp [Ne.symm hti]
          have hR0 : ∀ t : Fin (n + m),
              (if ht : t.val < n then
                 if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = t.val then (1 : K) else 0
               else 0) *
              (if k = t ∧ (src ⟨k.val - n, by omega⟩).val = j.val then 1 else 0) = 0 := fun t => by
            by_cases htk : t = k
            · subst htk; simp [hk]
            · simp [Ne.symm htk]
          simp_rw [hL0, hR0]
      · simp only [hi, hj, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        by_cases hk : k.val < n
        · simp only [hk, ↓reduceDIte]
          symm; apply Finset.sum_eq_zero; intro t _
          by_cases htj : t = j
          · subst htj; simp [hj]
          · simp [Ne.symm htj]
        · simp [hk]
  one_mul_basis := by
    intro j l
    by_cases hj : j.val < n
    · have hterm : ∀ i : Fin (n + m),
          (if i.val < n then (1 : K) else 0) *
          (if hi : i.val < n then if i = j ∧ j = l then 1 else 0
           else if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val then 1 else 0) =
          if i = j then (if j = l then 1 else 0) else 0 := fun i => by
        by_cases hij : i = j
        · subst hij; simp [hj]
        · by_cases hi : i.val < n <;> simp [hi, hij]
      simp only [hj, ↓reduceDIte]
      simp_rw [hterm]; simp
    · let i0 : Fin (n + m) := ⟨(src ⟨j.val - n, by omega⟩).val,
        Nat.lt_of_lt_of_le (src ⟨j.val - n, by omega⟩).isLt (Nat.le_add_right n m)⟩
      have hi0 : i0.val < n := (src ⟨j.val - n, by omega⟩).isLt
      have hterm : ∀ i : Fin (n + m),
          (if i.val < n then (1 : K) else 0) *
          (if hi : i.val < n then
             if j = l ∧ (src ⟨j.val - n, by omega⟩).val = i.val then 1 else 0
           else 0) =
          if i = i0 then (if j = l then 1 else 0) else 0 := fun i => by
        by_cases hEq : i = i0
        · subst hEq; simp [i0, hi0]
        · have hne : (src ⟨j.val - n, by omega⟩).val ≠ i.val := fun h => hEq (Fin.ext h.symm)
          by_cases hi : i.val < n <;> simp [hi, hEq, hne]
      simp only [hj, ↓reduceDIte]
      simp_rw [hterm]; simp
  mul_one_basis := by
    intro i l
    by_cases hi : i.val < n
    · have hterm : ∀ j : Fin (n + m),
          (if hj : j.val < n then if i = j ∧ j = l then (1 : K) else 0
           else if j = l ∧ (src ⟨j.val - n, by omega⟩).val = i.val then 1 else 0) *
          (if j.val < n then 1 else 0) =
          if j = i then (if i = l then 1 else 0) else 0 := fun j => by
        by_cases hji : j = i
        · subst hji; simp [hi]
        · by_cases hj : j.val < n <;> simp [hj, hji, Ne.symm hji]
      simp only [hi, ↓reduceDIte]
      simp_rw [hterm]; simp
    · let j0 : Fin (n + m) := ⟨(tgt ⟨i.val - n, by omega⟩).val,
        Nat.lt_of_lt_of_le (tgt ⟨i.val - n, by omega⟩).isLt (Nat.le_add_right n m)⟩
      have hj0 : j0.val < n := (tgt ⟨i.val - n, by omega⟩).isLt
      have hterm : ∀ j : Fin (n + m),
          (if hj : j.val < n then
             if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = j.val then (1 : K) else 0
           else 0) *
          (if j.val < n then 1 else 0) =
          if j = j0 then (if i = l then 1 else 0) else 0 := fun j => by
        by_cases hEq : j = j0
        · subst hEq; simp [j0, hj0]
        · have hne : (tgt ⟨i.val - n, by omega⟩).val ≠ j.val := fun h => hEq (Fin.ext h.symm)
          by_cases hj : j.val < n <;> simp [hj, hEq, hne]
      simp only [hi, ↓reduceDIte]
      simp_rw [hterm]; simp

lemma quiverJ2Alg_gramMat {K : Type u} [Field K] {n m : ℕ}
    (src tgt : Fin m → Fin n) (lam : Fin (n + m) → K) (i j : Fin (n + m)) :
    gramMat (quiverJ2Alg (K := K) src tgt) lam i j =
      if hi : i.val < n then
        if hj : j.val < n then
          if i = j then lam i else 0
        else
          if (src ⟨j.val - n, by omega⟩).val = i.val then lam j else 0
      else
        if j.val < n then
          if (tgt ⟨i.val - n, by omega⟩).val = j.val then lam i else 0
        else 0 := by
  simp only [gramMat, Matrix.of_apply, quiverJ2Alg]
  by_cases hi' : i.val < n
  · by_cases hj' : j.val < n
    · simp only [hi', hj', ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp only [hi', hj', ↓reduceDIte]
      by_cases hs : (src ⟨j.val - n, by omega⟩).val = i.val
      · simp [hs]
      · simp [hs]
  · by_cases hj' : j.val < n
    · simp only [hi', hj', ↓reduceDIte, ↓reduceIte]
      by_cases ht : (tgt ⟨i.val - n, by omega⟩).val = j.val
      · simp [ht]
      · simp [ht]
    · simp [hi', hj']

lemma quiverJ2Alg_rightMulMat_vertex {K : Type u} [Field K] {n m : ℕ}
    (src tgt : Fin m → Fin n) (v : Fin n) :
    let ev : Fin (n + m) → K := Pi.single ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩ 1
    rightMulMat (quiverJ2Alg (K := K) src tgt) ev =
      Matrix.diagonal (fun i : Fin (n + m) =>
        if hi : i.val < n then if i.val = v.val then 1 else 0
        else if (tgt ⟨i.val - n, by omega⟩).val = v.val then 1 else 0) := by
  dsimp only
  let vidx : Fin (n + m) := ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩
  have hv' : vidx.val < n := v.isLt
  ext i l
  simp only [rightMulMat, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, quiverJ2Alg, Matrix.diagonal_apply]
  change (if hi : i.val < n then
      if hv : vidx.val < n then if i = vidx ∧ vidx = l then 1 else 0
      else if vidx = l ∧ (src ⟨vidx.val - n, by omega⟩).val = i.val then 1 else 0
    else
      if hv : vidx.val < n then if i = l ∧ (tgt ⟨i.val - n, by omega⟩).val = vidx.val then 1 else 0
      else 0) = _
  simp only [hv', ↓reduceDIte]
  by_cases hi' : i.val < n
  · simp only [hi', ↓reduceDIte]
    by_cases hil : i = l
    · subst hil
      by_cases hiv : i.val = v.val
      · have heq : i = vidx := Fin.ext hiv
        subst heq; simp [vidx]
      · have hne : i ≠ vidx := fun h => hiv (congrArg Fin.val h)
        simp [hiv, hne]
    · have hne : ¬ (i = vidx ∧ vidx = l) := fun ⟨h1, h2⟩ => hil (h1.trans h2)
      simp [hil, hne]
  · simp only [hi', ↓reduceDIte]
    by_cases hil : i = l
    · subst hil; simp [vidx]
    · simp [hil]

lemma quiverJ2Alg_leftMulMat_vertex {K : Type u} [Field K] {n m : ℕ}
    (src tgt : Fin m → Fin n) (v : Fin n) :
    let ev : Fin (n + m) → K := Pi.single ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩ 1
    leftMulMat (quiverJ2Alg (K := K) src tgt) ev =
      Matrix.diagonal (fun j : Fin (n + m) =>
        if hj : j.val < n then if j.val = v.val then 1 else 0
        else if (src ⟨j.val - n, by omega⟩).val = v.val then 1 else 0) := by
  dsimp only
  let vidx : Fin (n + m) := ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩
  have hv' : vidx.val < n := v.isLt
  ext l j
  simp only [leftMulMat, Matrix.of_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, quiverJ2Alg, Matrix.diagonal_apply]
  change (if hv : vidx.val < n then
      if hj : j.val < n then if vidx = j ∧ j = l then 1 else 0
      else if j = l ∧ (src ⟨j.val - n, by omega⟩).val = vidx.val then 1 else 0
    else
      if hj : j.val < n then if vidx = l ∧ (tgt ⟨vidx.val - n, by omega⟩).val = j.val then 1 else 0
      else 0) = _
  simp only [hv', ↓reduceDIte]
  by_cases hj' : j.val < n
  · simp only [hj', ↓reduceDIte]
    by_cases hlj : l = j
    · subst hlj
      by_cases hjv : l.val = v.val
      · have heq : l = vidx := Fin.ext hjv
        subst heq; simp [vidx]
      · have hne : vidx ≠ l := fun h => hjv (congrArg Fin.val h).symm
        simp [hj', hjv, hne]
    · have hne : ¬ (vidx = j ∧ j = l) := fun ⟨_, h2⟩ => hlj h2.symm
      simp [hlj, hne]
  · simp only [hj', ↓reduceDIte]
    by_cases hlj : l = j
    · subst hlj; simp [hj', vidx]
    · simp [hlj, Ne.symm hlj]

/-- The 6-dimensional 3-cycle radical-square-zero quiver algebra `K(Ã_2)/J²`.
Basis: `0: e_0, 1: e_1, 2: e_2, 3: a_0 (0→1), 4: a_1 (1→2), 5: a_2 (2→0)`. -/
def cyclicNak3Alg {K : Type u} [Field K] : FinAlg K 6 :=
  quiverJ2Alg (K := K) (n := 3) (m := 3) ![0, 1, 2] ![1, 2, 0]

/-- Arrow-sum functional `λ(a_0) = λ(a_1) = λ(a_2) = 1`, zero on vertices, for `K(Ã_2)/J²`. -/
def cyclicNak3Lam {K : Type u} [Field K] : Fin 6 → K := ![0, 0, 0, 1, 1, 1]

/-- The 4-dimensional matrix algebra `M_2(K)` on basis `0: E_00, 1: E_01, 2: E_10, 3: E_11`. -/
def mat2Alg {K : Type u} [Field K] : FinAlg K 4 where
  struct := fun i j l =>
    if i.val % 2 = j.val / 2 ∧ l.val / 2 = i.val / 2 ∧ l.val % 2 = j.val % 2 then 1 else 0
  one := ![1, 0, 0, 1]
  mul_assoc_basis := by
    intro i j k l
    let tL : Fin 4 := ⟨2 * (i.val / 2) + j.val % 2, by omega⟩
    let tR : Fin 4 := ⟨2 * (j.val / 2) + k.val % 2, by omega⟩
    have hL : ∀ t : Fin 4,
        (if i.val % 2 = j.val / 2 ∧ t.val / 2 = i.val / 2 ∧ t.val % 2 = j.val % 2 then (1 : K) else 0) *
        (if t.val % 2 = k.val / 2 ∧ l.val / 2 = t.val / 2 ∧ l.val % 2 = k.val % 2 then 1 else 0) =
        if t = tL then
          if i.val % 2 = j.val / 2 ∧ j.val % 2 = k.val / 2 ∧
            l.val / 2 = i.val / 2 ∧ l.val % 2 = k.val % 2 then 1 else 0
        else 0 := fun t => by
      by_cases ht : t = tL
      · subst ht
        have h1 : tL.val / 2 = i.val / 2 := by dsimp [tL]; omega
        have h2 : tL.val % 2 = j.val % 2 := by dsimp [tL]; omega
        simp [h1, h2]
        by_cases ha : i.val % 2 = j.val / 2 <;> simp [ha]
      · have hne : ¬ (t.val / 2 = i.val / 2 ∧ t.val % 2 = j.val % 2) := by
          intro ⟨h1, h2⟩; apply ht; apply Fin.ext; dsimp [tL]; omega
        have hne' : ¬ (i.val % 2 = j.val / 2 ∧ t.val / 2 = i.val / 2 ∧ t.val % 2 = j.val % 2) :=
          fun ⟨_, h1, h2⟩ => hne ⟨h1, h2⟩
        simp [ht, hne']
    have hR : ∀ t : Fin 4,
        (if i.val % 2 = t.val / 2 ∧ l.val / 2 = i.val / 2 ∧ l.val % 2 = t.val % 2 then (1 : K) else 0) *
        (if j.val % 2 = k.val / 2 ∧ t.val / 2 = j.val / 2 ∧ t.val % 2 = k.val % 2 then 1 else 0) =
        if t = tR then
          if i.val % 2 = j.val / 2 ∧ j.val % 2 = k.val / 2 ∧
            l.val / 2 = i.val / 2 ∧ l.val % 2 = k.val % 2 then 1 else 0
        else 0 := fun t => by
      by_cases ht : t = tR
      · subst ht
        have h1 : tR.val / 2 = j.val / 2 := by dsimp [tR]; omega
        have h2 : tR.val % 2 = k.val % 2 := by dsimp [tR]; omega
        simp [h1, h2]
        by_cases ha : i.val % 2 = j.val / 2 <;> simp [ha]
        by_cases hb : l.val / 2 = i.val / 2 ∧ l.val % 2 = k.val % 2 <;> simp [hb]
      · have hne : ¬ (t.val / 2 = j.val / 2 ∧ t.val % 2 = k.val % 2) := by
          intro ⟨h1, h2⟩; apply ht; apply Fin.ext; dsimp [tR]; omega
        have hne' : ¬ (j.val % 2 = k.val / 2 ∧ t.val / 2 = j.val / 2 ∧ t.val % 2 = k.val % 2) :=
          fun ⟨_, h1, h2⟩ => hne ⟨h1, h2⟩
        simp [ht, hne']
    simp [hL, hR]
  one_mul_basis := by
    intro j l; fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_four]
  mul_one_basis := by
    intro i l; fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_four]

/-- Trace functional `λ_tr = ![1, 0, 0, 1]` on `M_2(K)`. -/
def mat2TraceLam {K : Type u} [Field K] : Fin 4 → K := ![1, 0, 0, 1]

/-- Top-left entry functional `λ_{00} = Pi.single 0 1` on `M_2(K)`. -/
def mat2E00Lam {K : Type u} [Field K] : Fin 4 → K := Pi.single 0 1

/-- **Main Theorem 8 (`M8`: `cyclic_nakayama_order3_and_m2_non_frobenius_functional`)**:
Over **every** Mathlib `[Field K]`:
1. `cyclicNak3Alg` (`K(Ã_2)/J²`) with `cyclicNak3Lam` is Frobenius (`B * Bᵀ = 1`, `Bᵀ * B = 1`,
   `rank = 6`, `δ = 0`), and its Nakayama matrix `N = Bᵀ * Bᵀ` has exact order `3`
   (`N ≠ 1`, `N ^ 2 ≠ 1`, `N ^ 3 = 1`).
2. `mat2Alg` (`M_2(K)`) with `mat2TraceLam` is symmetric Frobenius (`rank = 4`, `δ = 0`,
   `B = Bᵀ`), whereas `mat2E00Lam` is two-sided syntactically faithful (`IsSyntactic`) yet has
   exact rank `2` and Frobenius defect `δ = 2 > 0`. -/
theorem cyclic_nakayama_order3_and_m2_non_frobenius_functional {K : Type u} [Field K] :
    (let G3 := gramMat (cyclicNak3Alg (K := K)) (cyclicNak3Lam (K := K))
     let N3 := G3ᵀ * G3ᵀ
     (G3 * G3ᵀ = 1 ∧ G3ᵀ * G3 = 1) ∧
     (G3.rank = 6 ∧ frobeniusDefect (cyclicNak3Alg (K := K)) (cyclicNak3Lam (K := K)) = 0) ∧
     (N3 ≠ 1 ∧ N3 ^ 2 ≠ 1 ∧ N3 ^ 3 = 1)) ∧
    (let Gtr := gramMat (mat2Alg (K := K)) (mat2TraceLam (K := K))
     (Gtr.rank = 4 ∧ frobeniusDefect (mat2Alg (K := K)) (mat2TraceLam (K := K)) = 0 ∧
      Gtr = Gtrᵀ) ∧
     (IsSyntactic (mat2Alg (K := K)) (mat2E00Lam (K := K)) ∧
      (gramMat (mat2Alg (K := K)) (mat2E00Lam (K := K))).rank = 2 ∧
      frobeniusDefect (mat2Alg (K := K)) (mat2E00Lam (K := K)) = 2)) := by
  dsimp only
  constructor
  · let G3 := gramMat (cyclicNak3Alg (K := K)) (cyclicNak3Lam (K := K))
    let N3 := G3ᵀ * G3ᵀ
    let σ3 : Fin 6 → Fin 6 := ![3, 4, 5, 1, 2, 0]
    let π3 : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
    have hG3_perm : ∀ i j : Fin 6, G3 i j = if j = σ3 i then 1 else 0 := by
      intro i j
      dsimp only [G3, cyclicNak3Alg]
      rw [quiverJ2Alg_gramMat]
      fin_cases i <;> fin_cases j <;> simp [σ3, cyclicNak3Lam]
    have hperm_mul : ∀ (f g : Fin 6 → Fin 6) (A B : Matrix (Fin 6) (Fin 6) K),
        (∀ i j, A i j = if j = f i then 1 else 0) →
        (∀ i j, B i j = if j = g i then 1 else 0) →
        ∀ i j, (A * B) i j = if j = g (f i) then 1 else 0 := by
      intro f g A B hA hB i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin 6, A i k * B k j =
          if k = f i then (if j = g (f i) then 1 else 0) else 0 := fun k => by
        rw [hA, hB]; by_cases hk : k = f i
        · subst hk; simp
        · simp [hk]
      simp_rw [hterm]; simp
    have hG3T_perm : ∀ i j : Fin 6, G3ᵀ i j = if j = ![5, 3, 4, 0, 1, 2] i then 1 else 0 := by
      intro i j; rw [Matrix.transpose_apply, hG3_perm]
      fin_cases i <;> fin_cases j <;> simp [σ3]
    have hGGt : G3 * G3ᵀ = 1 := by
      ext i j; rw [hperm_mul _ _ _ _ hG3_perm hG3T_perm, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [σ3]
    have hGtG : G3ᵀ * G3 = 1 := by
      ext i j; rw [hperm_mul _ _ _ _ hG3T_perm hG3_perm, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [σ3]
    have hr3 : G3.rank = 6 :=
      le_antisymm (Matrix.rank_le_width G3)
        (by simpa using le_rank_of_submatrix_right_inv G3 id id G3ᵀ (by simpa using hGGt))
    have hd3 : frobeniusDefect (cyclicNak3Alg (K := K)) (cyclicNak3Lam (K := K)) = 0 := by
      show 6 - G3.rank = 0; omega
    have hN3_perm : ∀ i j : Fin 6, N3 i j = if j = π3 i then 1 else 0 := by
      intro i j; dsimp only [N3]; rw [hperm_mul _ _ _ _ hG3T_perm hG3T_perm]
      have hcomp : (![5, 3, 4, 0, 1, 2] : Fin 6 → Fin 6) (![5, 3, 4, 0, 1, 2] i) = π3 i := by
        fin_cases i <;> decide
      rw [hcomp]
    have hN3_sq_perm : ∀ i j : Fin 6, (N3 ^ 2) i j = if j = π3 (π3 i) then 1 else 0 := by
      intro i j; rw [pow_two]; exact hperm_mul _ _ _ _ hN3_perm hN3_perm i j
    have hN1 : N3 ≠ 1 := by
      intro h; have h02 := congrFun (congrFun h 0) 2
      rw [hN3_perm 0 2, Matrix.one_apply] at h02; simp [π3] at h02
    have hN2 : N3 ^ 2 ≠ 1 := by
      intro h; have h01 := congrFun (congrFun h 0) 1
      rw [hN3_sq_perm 0 1, Matrix.one_apply] at h01; simp [π3] at h01
    have hN3_cube : N3 ^ 3 = 1 := by
      ext i j
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ,
        hperm_mul _ _ _ _ hN3_sq_perm hN3_perm, Matrix.one_apply]
      have hfix : π3 (π3 (π3 i)) = i := by fin_cases i <;> decide
      simp only [hfix, eq_comm]
    exact ⟨⟨hGGt, hGtG⟩, ⟨hr3, hd3⟩, ⟨hN1, hN2, hN3_cube⟩⟩
  · let Gtr := gramMat (mat2Alg (K := K)) (mat2TraceLam (K := K))
    have hGtr_sq : Gtr * Gtr = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Gtr, gramMat, mat2Alg, mat2TraceLam, Matrix.mul_apply, Fin.sum_univ_four]
    have hr_tr : Gtr.rank = 4 :=
      le_antisymm (Matrix.rank_le_width Gtr)
        (by simpa using le_rank_of_submatrix_right_inv Gtr id id Gtr (by simpa using hGtr_sq))
    have hd_tr : frobeniusDefect (mat2Alg (K := K)) (mat2TraceLam (K := K)) = 0 := by
      show 4 - Gtr.rank = 0; omega
    have hsym_tr : Gtr = Gtrᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Gtr, gramMat, mat2Alg, mat2TraceLam, Fin.sum_univ_four]
    have hsyn00 : IsSyntactic (mat2Alg (K := K)) (mat2E00Lam (K := K)) := by
      intro X hX
      have h0 := hX (Pi.single 0 1) (Pi.single 0 1)
      have h1 := hX (Pi.single 0 1) (Pi.single 2 1)
      have h2 := hX (Pi.single 1 1) (Pi.single 0 1)
      have h3 := hX (Pi.single 1 1) (Pi.single 2 1)
      simp [assocForm, algEval, algMul, mat2Alg, mat2E00Lam, dotProduct, Fin.sum_univ_four,
        Pi.single_apply] at h0 h1 h2 h3
      ext i; fin_cases i <;> assumption
    let G00 := gramMat (mat2Alg (K := K)) (mat2E00Lam (K := K))
    let U00 : Matrix (Fin 4) (Fin 2) K := Matrix.of fun i r =>
      if (i.val = 0 ∧ r.val = 0) ∨ (i.val = 1 ∧ r.val = 1) then 1 else 0
    let V00 : Matrix (Fin 2) (Fin 4) K := Matrix.of fun r j =>
      if (r.val = 0 ∧ j.val = 0) ∨ (r.val = 1 ∧ j.val = 2) then 1 else 0
    have hfac00 : G00 = U00 * V00 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G00, U00, V00, gramMat, mat2Alg, mat2E00Lam, Matrix.mul_apply,
          Fin.sum_univ_four, Fin.sum_univ_two, Pi.single_apply]
    have hle00 : G00.rank ≤ 2 := (hasRankLe_iff_rank_le G00 2).mp ⟨U00, V00, hfac00⟩
    have hge00 : 2 ≤ G00.rank := by
      apply le_rank_of_submatrix_right_inv G00 ![0, 1] ![0, 2] 1
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G00, gramMat, mat2Alg, mat2E00Lam, Fin.sum_univ_four, Pi.single_apply]
    have hr00 : G00.rank = 2 := le_antisymm hle00 hge00
    have hd00 : frobeniusDefect (mat2Alg (K := K)) (mat2E00Lam (K := K)) = 2 := by
      show 4 - G00.rank = 2; omega
    exact ⟨⟨hr_tr, hd_tr, hsym_tr⟩, ⟨hsyn00, hr00, hd00⟩⟩

/-!
## Section 9a: Radical-Square-Zero Imbalance-Failure Boundary (`M9a`)

For the 6-dimensional radical-square-zero algebra `K(K_2^{loop})/J²` on two vertices with all
four directed arrows `(a_{00}, a_{01}, a_{10}, a_{11})`, the two vertex idempotents have
perfectly balanced Cartan dimensions `rank(M_{e_m}) = rank(L_{e_m}) = 3` (zero Peirce–Cartan
imbalance), yet `rank(B_λ) ≤ 4` for **every** functional `λ`, and the arrow-sum functional
`λ*` is syntactically faithful and attains exact minimal Frobenius defect `δ_min = 2 > 0`.
-/

/-- The 6-dimensional algebra `K(K_2^{loop})/J²`:
basis `0: e_0, 1: e_1, 2: a_{00}, 3: a_{01}, 4: a_{10}, 5: a_{11}`. -/
def k2LoopAlg {K : Type u} [Field K] : FinAlg K 6 :=
  quiverJ2Alg (K := K) (n := 2) (m := 4) ![0, 0, 1, 1] ![0, 1, 0, 1]

/-- Vertex idempotents `e_0, e_1` in `K(K_2^{loop})/J²`. -/
def k2LoopIdemp {K : Type u} [Field K] : Fin 2 → Fin 6 → K :=
  ![Pi.single 0 1, Pi.single 1 1]

/-- Arrow-sum functional `λ* = ![0, 0, 1, 1, 1, 1]` on `K(K_2^{loop})/J²`. -/
def k2LoopLamStar {K : Type u} [Field K] : Fin 6 → K := ![0, 0, 1, 1, 1, 1]

lemma k2Loop_rank_le_four {K : Type u} [Field K] (lam : Fin 6 → K) :
    (gramMat (k2LoopAlg (K := K)) lam).rank ≤ 4 ∧
    2 ≤ frobeniusDefect (k2LoopAlg (K := K)) lam := by
  let G := gramMat (k2LoopAlg (K := K)) lam
  let U : Matrix (Fin 6) (Fin 4) K := Matrix.of fun i r =>
    match i.val, r.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | _, 2 => if 2 ≤ i.val then G i 0 else 0
    | _, 3 => if 2 ≤ i.val then G i 1 else 0
    | _, _ => 0
  let V : Matrix (Fin 4) (Fin 6) K := Matrix.of fun r j =>
    match r.val, j.val with
    | 0, _ => G 0 j
    | 1, _ => G 1 j
    | 2, 0 => 1
    | 3, 1 => 1
    | _, _ => 0
  have hG_zero : ∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val → G i j = 0 := by
    intro i j hi hj
    dsimp only [G, k2LoopAlg]
    rw [quiverJ2Alg_gramMat]
    have hi' : ¬ i.val < 2 := by omega
    have hj' : ¬ j.val < 2 := by omega
    simp only [hi', hj', ↓reduceDIte, ↓reduceIte]
  have hfac : G = U * V := by
    ext i j
    fin_cases i
    · simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
    · simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals
      fin_cases j
      · simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
      · simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
      · rw [hG_zero _ _ (by decide) (by decide)]; simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
      · rw [hG_zero _ _ (by decide) (by decide)]; simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
      · rw [hG_zero _ _ (by decide) (by decide)]; simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
      · rw [hG_zero _ _ (by decide) (by decide)]; simp [U, V, Matrix.mul_apply, Fin.sum_univ_four]
  have hle : G.rank ≤ 4 := (hasRankLe_iff_rank_le G 4).mp ⟨U, V, hfac⟩
  refine ⟨hle, ?_⟩
  show 2 ≤ 6 - G.rank; omega

lemma k2Loop_isSyntactic_lamStar {K : Type u} [Field K] :
    IsSyntactic (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) := by
  intro X hX
  have h0 := hX (Pi.single 0 1) (Pi.single 2 1)
  have h1 := hX (Pi.single 1 1) (Pi.single 5 1)
  have h2 := hX (Pi.single 0 1) (Pi.single 0 1)
  have h3 := hX (Pi.single 0 1) (Pi.single 1 1)
  have h4 := hX (Pi.single 1 1) (Pi.single 0 1)
  have h5 := hX (Pi.single 1 1) (Pi.single 1 1)
  have htri : ∀ (a b : Fin 6),
      assocForm (k2LoopAlg (K := K)) (k2LoopLamStar (K := K))
        (algMul (k2LoopAlg (K := K)) (Pi.single a 1) X) (Pi.single b 1) =
      ∑ t : Fin 6, (∑ j : Fin 6, X j * (k2LoopAlg (K := K)).struct a j t) *
        gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) t b := by
    intro a b
    rw [assocForm_eq_dotProduct_gramMat]
    simp only [Matrix.mulVec_single, dotProduct, algMul, Pi.single_apply, ite_mul,
      one_mul, zero_mul]
    apply Finset.sum_congr rfl; intro t _
    simp [Matrix.col_apply]
  have hGk2 : ∀ t b : Fin 6,
      gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) t b =
      if (t = 0 ∧ (b = 2 ∨ b = 3)) ∨ (t = 1 ∧ (b = 4 ∨ b = 5)) ∨
         ((t = 2 ∨ t = 4) ∧ b = 0) ∨ ((t = 3 ∨ t = 5) ∧ b = 1) then 1 else 0 := by
    intro t b; dsimp only [k2LoopAlg]; rw [quiverJ2Alg_gramMat]
    fin_cases t <;> fin_cases b <;> simp [k2LoopLamStar]
  rw [htri] at h0 h1 h2 h3 h4 h5
  simp only [hGk2, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
  have hL0' : ∀ j t : Fin 6, (k2LoopAlg (K := K)).struct 0 j t =
      if (j = 0 ∧ t = 0) ∨ (j = 2 ∧ t = 2) ∨ (j = 3 ∧ t = 3) then 1 else 0 := by
    intro j t; fin_cases j <;> fin_cases t <;> simp [k2LoopAlg, quiverJ2Alg]
  have hL1' : ∀ j t : Fin 6, (k2LoopAlg (K := K)).struct 1 j t =
      if (j = 1 ∧ t = 1) ∨ (j = 4 ∧ t = 4) ∨ (j = 5 ∧ t = 5) then 1 else 0 := by
    intro j t; fin_cases j <;> fin_cases t <;> simp [k2LoopAlg, quiverJ2Alg]
  simp [hL0', hL1'] at h0 h1 h2 h3 h4 h5
  ext i; fin_cases i <;> assumption

/-- **Main Theorem 9a (`M9a`: `radical_square_zero_imbalance_failure_boundary`)**:
Over **every** Mathlib `[Field K]`:
1. `k2LoopIdemp` is a complete orthogonal idempotent family in `k2LoopAlg` with perfectly balanced
   Peirce ranks `rank(M_{e_m}) = rank(L_{e_m}) = 3` (zero Cartan imbalance);
2. Universal rank ceiling: `∀ lam, (gramMat k2LoopAlg lam).rank ≤ 4 ∧ 2 ≤ frobeniusDefect k2LoopAlg lam`;
3. Tight attainment: `k2LoopLamStar` is `IsSyntactic`, with exact `rank = 4` and `δ_min = 2 > 0`. -/
theorem radical_square_zero_imbalance_failure_boundary {K : Type u} [Field K] :
    IsCompleteOrthIdempotents (k2LoopAlg (K := K)) (k2LoopIdemp (K := K)) ∧
    (∀ m : Fin 2,
      (rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) m)).rank = 3 ∧
      (leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) m)).rank = 3) ∧
    (∀ lam : Fin 6 → K,
      (gramMat (k2LoopAlg (K := K)) lam).rank ≤ 4 ∧
      2 ≤ frobeniusDefect (k2LoopAlg (K := K)) lam) ∧
    (IsSyntactic (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) ∧
     (gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K))).rank = 4 ∧
     frobeniusDefect (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) = 2) := by
  classical
  have hsum : ∑ m : Fin 2, k2LoopIdemp (K := K) m = (k2LoopAlg (K := K)).one := by
    ext i; fin_cases i <;> simp [k2LoopIdemp, k2LoopAlg, quiverJ2Alg, Fin.sum_univ_two]
  have hR0 : rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 0) =
      Matrix.diagonal ![1, 0, 1, 0, 1, 0] := by
    have h := quiverJ2Alg_rightMulMat_vertex (K := K) (n := 2) (m := 4)
      ![0, 0, 1, 1] ![0, 1, 0, 1] 0
    have heq : rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 0) =
        rightMulMat (quiverJ2Alg (K := K) (n := 2) (m := 4) ![0, 0, 1, 1] ![0, 1, 0, 1])
          (Pi.single ⟨(0 : Fin 2).val, Nat.lt_of_lt_of_le (0 : Fin 2).isLt (Nat.le_add_right 2 4)⟩ 1) := rfl
    rw [heq, h]; congr 1; ext i; fin_cases i <;> simp
  have hL0 : leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 0) =
      Matrix.diagonal ![1, 0, 1, 1, 0, 0] := by
    have h := quiverJ2Alg_leftMulMat_vertex (K := K) (n := 2) (m := 4)
      ![0, 0, 1, 1] ![0, 1, 0, 1] 0
    have heq : leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 0) =
        leftMulMat (quiverJ2Alg (K := K) (n := 2) (m := 4) ![0, 0, 1, 1] ![0, 1, 0, 1])
          (Pi.single ⟨(0 : Fin 2).val, Nat.lt_of_lt_of_le (0 : Fin 2).isLt (Nat.le_add_right 2 4)⟩ 1) := rfl
    rw [heq, h]; congr 1; ext i; fin_cases i <;> simp
  have hR1 : rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 1) =
      Matrix.diagonal ![0, 1, 0, 1, 0, 1] := by
    have h := quiverJ2Alg_rightMulMat_vertex (K := K) (n := 2) (m := 4)
      ![0, 0, 1, 1] ![0, 1, 0, 1] 1
    have heq : rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 1) =
        rightMulMat (quiverJ2Alg (K := K) (n := 2) (m := 4) ![0, 0, 1, 1] ![0, 1, 0, 1])
          (Pi.single ⟨(1 : Fin 2).val, Nat.lt_of_lt_of_le (1 : Fin 2).isLt (Nat.le_add_right 2 4)⟩ 1) := rfl
    rw [heq, h]; congr 1; ext i; fin_cases i <;> simp
  have hL1 : leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 1) =
      Matrix.diagonal ![0, 1, 0, 0, 1, 1] := by
    have h := quiverJ2Alg_leftMulMat_vertex (K := K) (n := 2) (m := 4)
      ![0, 0, 1, 1] ![0, 1, 0, 1] 1
    have heq : leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) 1) =
        leftMulMat (quiverJ2Alg (K := K) (n := 2) (m := 4) ![0, 0, 1, 1] ![0, 1, 0, 1])
          (Pi.single ⟨(1 : Fin 2).val, Nat.lt_of_lt_of_le (1 : Fin 2).isLt (Nat.le_add_right 2 4)⟩ 1) := rfl
    rw [heq, h]; congr 1; ext i; fin_cases i <;> simp
  have horth : ∀ m k : Fin 2,
      algMul (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) m) (k2LoopIdemp (K := K) k) =
      if m = k then k2LoopIdemp (K := K) m else 0 := by
    intro m k
    rw [algMul_eq_vecMul_rightMulMat]
    fin_cases m <;> fin_cases k
    · change k2LoopIdemp 0 ᵥ* rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 0) = _
      rw [hR0]; ext l; fin_cases l <;>
        simp [k2LoopIdemp, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
    · change k2LoopIdemp 0 ᵥ* rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 1) = _
      rw [hR1]; ext l; fin_cases l <;>
        simp [k2LoopIdemp, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
    · change k2LoopIdemp 1 ᵥ* rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 0) = _
      rw [hR0]; ext l; fin_cases l <;>
        simp [k2LoopIdemp, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
    · change k2LoopIdemp 1 ᵥ* rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 1) = _
      rw [hR1]; ext l; fin_cases l <;>
        simp [k2LoopIdemp, Matrix.vecMul, dotProduct, Matrix.diagonal_apply]
  have hbal : ∀ m : Fin 2,
      (rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) m)).rank = 3 ∧
      (leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp (K := K) m)).rank = 3 := by
    intro m; fin_cases m
    · change (rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 0)).rank = 3 ∧
        (leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 0)).rank = 3
      rw [hR0, hL0, Matrix.rank_diagonal, Matrix.rank_diagonal]
      constructor
      · rw [Fintype.card_subtype]
        have h : (Finset.univ.filter fun i : Fin 6 => (![(1 : K), 0, 1, 0, 1, 0] i) ≠ 0) =
            {0, 2, 4} := by ext i; fin_cases i <;> simp
        rw [h]; decide
      · rw [Fintype.card_subtype]
        have h : (Finset.univ.filter fun i : Fin 6 => (![(1 : K), 0, 1, 1, 0, 0] i) ≠ 0) =
            {0, 2, 3} := by ext i; fin_cases i <;> simp
        rw [h]; decide
    · change (rightMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 1)).rank = 3 ∧
        (leftMulMat (k2LoopAlg (K := K)) (k2LoopIdemp 1)).rank = 3
      rw [hR1, hL1, Matrix.rank_diagonal, Matrix.rank_diagonal]
      constructor
      · rw [Fintype.card_subtype]
        have h : (Finset.univ.filter fun i : Fin 6 => (![(0 : K), 1, 0, 1, 0, 1] i) ≠ 0) =
            {1, 3, 5} := by ext i; fin_cases i <;> simp
        rw [h]; decide
      · rw [Fintype.card_subtype]
        have h : (Finset.univ.filter fun i : Fin 6 => (![(0 : K), 1, 0, 0, 1, 1] i) ≠ 0) =
            {1, 4, 5} := by ext i; fin_cases i <;> simp
        rw [h]; decide
  have hr4 : (gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K))).rank = 4 := by
    apply le_antisymm (k2Loop_rank_le_four _).1
    apply le_rank_of_submatrix_right_inv _ ![0, 1, 2, 5] ![2, 5, 0, 1] 1
    have hsub : (gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K))).submatrix
        ![0, 1, 2, 5] ![2, 5, 0, 1] = 1 := by
      ext i j; simp only [Matrix.submatrix_apply]
      dsimp only [k2LoopAlg]; rw [quiverJ2Alg_gramMat]
      fin_cases i <;> fin_cases j <;> simp [k2LoopLamStar]
    rw [hsub, Matrix.mul_one]
  have hd2 : frobeniusDefect (k2LoopAlg (K := K)) (k2LoopLamStar (K := K)) = 2 := by
    show 6 - (gramMat (k2LoopAlg (K := K)) (k2LoopLamStar (K := K))).rank = 2; omega
  exact ⟨⟨hsum, horth⟩, hbal, k2Loop_rank_le_four, ⟨k2Loop_isSyntactic_lamStar, hr4, hd2⟩⟩

/-!
## Section 9b: Characteristic-Sensitive `K_{3,1,3}` Poset Boundary — `ZMod 2` vs. Large Fields (`M9b`)

Consider the 7-element 3-layer poset `K_{3,1,3}` with `{p0, p1, p2} < p3 < {p4, p5, p6}`:
- `dim I(K_{3,1,3}, K) = 22`, and the Peirce–Cartan rank cap is `∑_z min(|↓z|, |↑z|) = 10`
  (`δ ≥ 12`).
- Over **any** field `K` with `|K| ≥ 3` (i.e. `∃ c : K, c ≠ 0 ∧ c ≠ 1`, explicitly instantiated
  on native Mathlib `ℚ` and `ZMod 3`), there exists a syntactically faithful functional attaining
  exact rank `10` (`δ_min = 12`).
- Over native Mathlib `ZMod 2`, minimal–maximal syntactic faithfulness (`M6`) forces every entry
  of the `3 × 3` submatrix `(λ(p_i, p_j))_{i∈{0,1,2}, j∈{4,5,6}}` to equal `1 ∈ ZMod 2`, collapsing
  its rank to `1` and capping the middle Peirce block at rank `3` (instead of `4`). Consequently,
  **every** syntactically faithful functional over `ZMod 2` satisfies `rank(B_λ) ≤ 9`
  (`δ ≥ 13 > 12`), and this tightened bound is attained (`rank = 9`, `δ_min = 13`).
-/

/-- The 7-element 3-layer poset `K_{3,1,3}`: `{p0, p1, p2} < p3 < {p4, p5, p6}`. -/
inductive K313Poset : Type
  | p0 | p1 | p2 | p3 | p4 | p5 | p6
  deriving DecidableEq

instance : Fintype K313Poset where
  elems := {.p0, .p1, .p2, .p3, .p4, .p5, .p6}
  complete := fun x => by cases x <;> simp

/-- Layer index `0` for `{p0, p1, p2}`, `1` for `{p3}`, `2` for `{p4, p5, p6}`. -/
def k313Layer : K313Poset → ℕ
  | .p0 | .p1 | .p2 => 0
  | .p3 => 1
  | .p4 | .p5 | .p6 => 2

instance : PartialOrder K313Poset where
  le a b := a = b ∨ k313Layer a < k313Layer b
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (Nat.lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · omega

instance : DecidableRel (· ≤ · : K313Poset → K313Poset → Prop) :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ k313Layer a < k313Layer b))

/-- Large-field optimal syntactic functional on `I(K_{3,1,3}, K)` for `c ∉ {0, 1}`. -/
noncomputable def lamK313Large {K : Type u} [Field K] (c : K) :
    Fin (posetDim K313Poset) → K := fun a =>
  let x := (posetPairOf K313Poset a).1.1
  let y := (posetPairOf K313Poset a).1.2
  if x = .p3 ∧ y = .p3 then 1
  else if k313Layer x = 0 ∧ k313Layer y = 2 then
    if (x = .p1 ∧ y = .p5) ∨ (x = .p2 ∧ y = .p6) then c else 1
  else 0

/-- Explicit `10 × 10` right inverse certifying `rank = 10` for `lamK313Large c` (`c ≠ 0, c ≠ 1`). -/
noncomputable def k313Sub10Inv {K : Type u} [Field K] (c : K) : Matrix (Fin 10) (Fin 10) K :=
  let d : K := (c - 1)⁻¹
  Matrix.of fun i j =>
    if i = j then ![1, c⁻¹, c⁻¹, 1, 1 + 2 * d, d, d, 1, c⁻¹, c⁻¹] i
    else if (i = 4 ∧ (j = 5 ∨ j = 6)) ∨ ((i = 5 ∨ i = 6) ∧ j = 4) then -d
    else 0

/-- Optimal syntactic functional over `ZMod 2` attaining exact rank `9` (`δ_min = 13`) on `I(K_{3,1,3}, ZMod 2)`. -/
noncomputable def lamK313F2 : Fin (posetDim K313Poset) → ZMod 2 := fun a =>
  let x := (posetPairOf K313Poset a).1.1
  let y := (posetPairOf K313Poset a).1.2
  if (k313Layer x = 0 ∧ k313Layer y = 2) ∨ (x = .p0 ∧ y = .p3) ∨ (x = .p3 ∧ y = .p4)
  then 1 else 0

/-- Explicit `9 × 9` inverse over `ZMod 2` certifying `rank = 9` for `lamK313F2`. -/
def k313Sub9Inv : Matrix (Fin 9) (Fin 9) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 4 => 1
    | 3, 5 => 1
    | 4, 3 => 1
    | 5, 3 => 1
    | 5, 5 => 1
    | 6, 6 => 1
    | 7, 7 => 1
    | 8, 8 => 1
    | _, _ => 0

lemma k313_minimal_layer0 (a : K313Poset) (hmin : ∀ u : K313Poset, u ≤ a → u = a) :
    k313Layer a = 0 := by
  cases a with
  | p0 | p1 | p2 => rfl
  | p3 => exact absurd (hmin .p0 (Or.inr (by decide))) (by decide)
  | p4 => exact absurd (hmin .p0 (Or.inr (by decide))) (by decide)
  | p5 => exact absurd (hmin .p0 (Or.inr (by decide))) (by decide)
  | p6 => exact absurd (hmin .p0 (Or.inr (by decide))) (by decide)

lemma k313_maximal_layer2 (b : K313Poset) (hmax : ∀ v : K313Poset, b ≤ v → v = b) :
    k313Layer b = 2 := by
  cases b with
  | p4 | p5 | p6 => rfl
  | p0 => exact absurd (hmax .p4 (Or.inr (by decide))) (by decide)
  | p1 => exact absurd (hmax .p4 (Or.inr (by decide))) (by decide)
  | p2 => exact absurd (hmax .p4 (Or.inr (by decide))) (by decide)
  | p3 => exact absurd (hmax .p4 (Or.inr (by decide))) (by decide)

lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

/-- Explicit `10 × 10` submatrix of `gramMat` for `lamK313Large c`. -/
def k313Sub10Mat {K : Type u} [Field K] (c : K) : Matrix (Fin 10) (Fin 10) K :=
  Matrix.of fun i j =>
    if i = j then ![1, c, c, 1, 1, c, c, 1, c, c] i
    else if (4 ≤ i.val ∧ i.val ≤ 6) ∧ (4 ≤ j.val ∧ j.val ≤ 6) then 1
    else 0

lemma k313_sub10_mul_inv {K : Type u} [Field K] (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    k313Sub10Mat c * k313Sub10Inv c = 1 := by
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hcd' : c * (c - 1)⁻¹ - (c - 1)⁻¹ = 1 := by
    calc c * (c - 1)⁻¹ - (c - 1)⁻¹ = (c - 1) * (c - 1)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hc1'
  ext i j
  by_cases hmid : 4 ≤ i.val ∧ i.val ≤ 6
  · have hsum3 : (k313Sub10Mat c * k313Sub10Inv c) i j =
        k313Sub10Mat c i 4 * k313Sub10Inv c 4 j +
        k313Sub10Mat c i 5 * k313Sub10Inv c 5 j +
        k313Sub10Mat c i 6 * k313Sub10Inv c 6 j := by
      rw [Matrix.mul_apply]
      have hsub : ∑ k : Fin 10, k313Sub10Mat c i k * k313Sub10Inv c k j =
          ∑ k ∈ ({4, 5, 6} : Finset (Fin 10)), k313Sub10Mat c i k * k313Sub10Inv c k j := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hki : i ≠ k := fun h => by subst h; rcases hmid with ⟨h1, h2⟩; omega
        have hnot : ¬ (4 ≤ k.val ∧ k.val ≤ 6) := by
          intro ⟨h1, h2⟩
          have : k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
          rcases this with h | h | h
          · exact hk.1 (Fin.ext h)
          · exact hk.2.1 (Fin.ext h)
          · exact hk.2.2 (Fin.ext h)
        simp [k313Sub10Mat, hki, hnot]
      rw [hsub]
      have h45 : (4 : Fin 10) ∉ ({5, 6} : Finset (Fin 10)) := by decide
      have h56 : (5 : Fin 10) ∉ ({6} : Finset (Fin 10)) := by decide
      rw [Finset.sum_insert h45, Finset.sum_insert h56, Finset.sum_singleton]; ring
    rw [hsum3, Matrix.one_apply]
    have hi_cases : i = 4 ∨ i = 5 ∨ i = 6 := by
      have : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    by_cases h4 : j = 4
    · subst h4
      rcases hi_cases with rfl | rfl | rfl
      · simp [k313Sub10Mat, k313Sub10Inv]; ring
      · simp [k313Sub10Mat, k313Sub10Inv]; linear_combination -hcd'
      · simp [k313Sub10Mat, k313Sub10Inv]; linear_combination -hcd'
    · by_cases h5 : j = 5
      · subst h5
        rcases hi_cases with rfl | rfl | rfl
        · simp [k313Sub10Mat, k313Sub10Inv]
        · simp [k313Sub10Mat, k313Sub10Inv]; linear_combination hcd'
        · simp [k313Sub10Mat, k313Sub10Inv]
      · by_cases h6 : j = 6
        · subst h6
          rcases hi_cases with rfl | rfl | rfl
          · simp [k313Sub10Mat, k313Sub10Inv]
          · simp [k313Sub10Mat, k313Sub10Inv]
          · simp [k313Sub10Mat, k313Sub10Inv]; linear_combination hcd'
        · have hij : i ≠ j := by
            rcases hi_cases with rfl | rfl | rfl
            · exact Ne.symm h4
            · exact Ne.symm h5
            · exact Ne.symm h6
          simp [k313Sub10Inv, hij, h4, h5, h6, Ne.symm h4, Ne.symm h5, Ne.symm h6]
  · rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin 10, k313Sub10Mat c i k * k313Sub10Inv c k j =
        k313Sub10Mat c i i * k313Sub10Inv c i j := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki
        simp [k313Sub10Mat, Ne.symm hki, hmid]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp only [k313Sub10Mat, k313Sub10Inv, Matrix.of_apply, ↓reduceIte]
      fin_cases i <;> first | exact False.elim (hmid (by decide)) | simp [mul_inv_cancel₀ hc0]
    · have hi4 : i ≠ 4 := fun h => hmid (by subst h; decide)
      have hi5 : i ≠ 5 := fun h => hmid (by subst h; decide)
      have hi6 : i ≠ 6 := fun h => hmid (by subst h; decide)
      simp [k313Sub10Inv, hij, hi4, hi5, hi6]

lemma k313_large_field_attainment {K : Type u} [Field K] (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    IsSyntactic (posetAlg (K := K) K313Poset) (lamK313Large c) ∧
    (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).rank = 10 ∧
    frobeniusDefect (posetAlg (K := K) K313Poset) (lamK313Large c) = 12 := by
  have hdim : posetDim K313Poset = 22 := by decide
  have hcap : ∑ z : K313Poset, min (downCard K313Poset z) (upCard K313Poset z) = 10 := by decide
  have hsyn : IsSyntactic (posetAlg (K := K) K313Poset) (lamK313Large c) := by
    rw [(poset_general_criterion (lamK313Large c)).2.1]
    intro a b hab hmin hmax
    have ha : k313Layer a = 0 := k313_minimal_layer0 a hmin
    have hb : k313Layer b = 2 := k313_maximal_layer2 b hmax
    have ha3 : a ≠ .p3 := fun h => by subst h; simp [k313Layer] at ha
    dsimp only [lamK313Large]
    rw [posetPairOf_posetIdx]
    simp only [ha3, false_and, ↓reduceIte, ha, hb, and_self]
    split_ifs <;> [exact hc0; exact one_ne_zero]
  let row10 : Fin 10 → Fin (posetDim K313Poset) := ![
    posetIdx K313Poset .p0 .p0 (by decide),
    posetIdx K313Poset .p1 .p1 (by decide),
    posetIdx K313Poset .p2 .p2 (by decide),
    posetIdx K313Poset .p3 .p3 (by decide),
    posetIdx K313Poset .p0 .p3 (by decide),
    posetIdx K313Poset .p1 .p3 (by decide),
    posetIdx K313Poset .p2 .p3 (by decide),
    posetIdx K313Poset .p0 .p4 (by decide),
    posetIdx K313Poset .p1 .p5 (by decide),
    posetIdx K313Poset .p2 .p6 (by decide)]
  let col10 : Fin 10 → Fin (posetDim K313Poset) := ![
    posetIdx K313Poset .p0 .p4 (by decide),
    posetIdx K313Poset .p1 .p5 (by decide),
    posetIdx K313Poset .p2 .p6 (by decide),
    posetIdx K313Poset .p3 .p3 (by decide),
    posetIdx K313Poset .p3 .p4 (by decide),
    posetIdx K313Poset .p3 .p5 (by decide),
    posetIdx K313Poset .p3 .p6 (by decide),
    posetIdx K313Poset .p4 .p4 (by decide),
    posetIdx K313Poset .p5 .p5 (by decide),
    posetIdx K313Poset .p6 .p6 (by decide)]
  have hS10 : (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).submatrix row10 col10 =
      k313Sub10Mat c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [row10, col10, k313Sub10Mat, posetAlg_gramMat, posetPairOf_posetIdx, lamK313Large,
        k313Layer]
  have hmul10 : (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).submatrix row10 col10 *
      k313Sub10Inv c = 1 := by
    rw [hS10]; exact k313_sub10_mul_inv c hc0 hc1
  have hr10 : (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).rank = 10 :=
    le_antisymm (hcap ▸ (poset_general_criterion (lamK313Large c)).2.2.1)
      (le_rank_of_submatrix_right_inv _ row10 col10 (k313Sub10Inv c) hmul10)
  have hd12 : frobeniusDefect (posetAlg (K := K) K313Poset) (lamK313Large c) = 12 := by
    show posetDim K313Poset - (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).rank = 12
    omega
  exact ⟨hsyn, hr10, hd12⟩

/-- **Main Theorem 9b (`M9b`: `poset_k313_f2_vs_large_field_sharp_boundary`)**:
1. Structural invariants of `I(K_{3,1,3}, K)`: `dim = 22` and Peirce–Cartan rank cap `10` (`δ ≥ 12`).
2. Over **every** `[Field K]` having `c ∈ K` with `c ≠ 0` and `c ≠ 1` (explicitly instantiated on
   native Mathlib `ℚ` and `ZMod 3`), `lamK313Large c` is `IsSyntactic` and attains exact rank `10`
   and Frobenius defect `δ = 12`.
3. Over native Mathlib `ZMod 2`:
   - For **every** functional `lam` with `IsSyntactic (posetAlg (K := ZMod 2) K313Poset) lam`,
     `(gramMat _ lam).rank ≤ 9` and `13 ≤ frobeniusDefect _ lam` (strictly exceeding the
     characteristic-free Peirce bound `12`);
   - `lamK313F2` is `IsSyntactic` and attains exact rank `9` and minimal Frobenius defect `δ_min = 13`. -/
theorem poset_k313_f2_vs_large_field_sharp_boundary :
    (posetDim K313Poset = 22 ∧
      ∑ z : K313Poset, min (downCard K313Poset z) (upCard K313Poset z) = 10) ∧
    (∀ {K : Type u} [Field K] (c : K), c ≠ 0 → c ≠ 1 →
      IsSyntactic (posetAlg (K := K) K313Poset) (lamK313Large c) ∧
      (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).rank = 10 ∧
      frobeniusDefect (posetAlg (K := K) K313Poset) (lamK313Large c) = 12) ∧
    (IsSyntactic (posetAlg (K := ℚ) K313Poset) (lamK313Large (2 : ℚ)) ∧
      (gramMat (posetAlg (K := ℚ) K313Poset) (lamK313Large (2 : ℚ))).rank = 10 ∧
      frobeniusDefect (posetAlg (K := ℚ) K313Poset) (lamK313Large (2 : ℚ)) = 12) ∧
    (IsSyntactic (posetAlg (K := ZMod 3) K313Poset) (lamK313Large (2 : ZMod 3)) ∧
      (gramMat (posetAlg (K := ZMod 3) K313Poset) (lamK313Large (2 : ZMod 3))).rank = 10 ∧
      frobeniusDefect (posetAlg (K := ZMod 3) K313Poset) (lamK313Large (2 : ZMod 3)) = 12) ∧
    ((∀ lam : Fin (posetDim K313Poset) → ZMod 2,
        IsSyntactic (posetAlg (K := ZMod 2) K313Poset) lam →
        (gramMat (posetAlg (K := ZMod 2) K313Poset) lam).rank ≤ 9 ∧
        13 ≤ frobeniusDefect (posetAlg (K := ZMod 2) K313Poset) lam) ∧
      (IsSyntactic (posetAlg (K := ZMod 2) K313Poset) lamK313F2 ∧
        (gramMat (posetAlg (K := ZMod 2) K313Poset) lamK313F2).rank = 9 ∧
        frobeniusDefect (posetAlg (K := ZMod 2) K313Poset) lamK313F2 = 13)) := by
  have hdim : posetDim K313Poset = 22 := by decide
  have hcap : ∑ z : K313Poset, min (downCard K313Poset z) (upCard K313Poset z) = 10 := by decide
  have hLarge : ∀ {K : Type u} [Field K] (c : K), c ≠ 0 → c ≠ 1 →
      IsSyntactic (posetAlg (K := K) K313Poset) (lamK313Large c) ∧
      (gramMat (posetAlg (K := K) K313Poset) (lamK313Large c)).rank = 10 ∧
      frobeniusDefect (posetAlg (K := K) K313Poset) (lamK313Large c) = 12 :=
    fun c hc0 hc1 => k313_large_field_attainment c hc0 hc1
  have hF2_bound : ∀ lam : Fin (posetDim K313Poset) → ZMod 2,
      IsSyntactic (posetAlg (K := ZMod 2) K313Poset) lam →
      (gramMat (posetAlg (K := ZMod 2) K313Poset) lam).rank ≤ 9 ∧
      13 ≤ frobeniusDefect (posetAlg (K := ZMod 2) K313Poset) lam := by
    intro lam hsyn
    have hlayer_le : ∀ x : K313Poset, k313Layer x ≤ 2 := fun x => by cases x <;> decide
    have hall1 : ∀ (a b : K313Poset) (hab : a ≤ b),
        k313Layer a = 0 → k313Layer b = 2 → lam (posetIdx K313Poset a b hab) = 1 := by
      intro a b hab ha hb
      apply zmod2_eq_one_of_ne_zero
      apply ((poset_general_criterion lam).2.1.mp hsyn) a b hab
      · intro u hua
        rcases hua with rfl | hlt
        · rfl
        · omega
      · intro v hbv
        rcases hbv with rfl | hlt
        · rfl
        · have := hlayer_le v; omega
    let G := gramMat (posetAlg (K := ZMod 2) K313Poset) lam
    let blk : K313Poset → Matrix (Fin (posetDim K313Poset)) (Fin (posetDim K313Poset)) (ZMod 2) :=
      fun z => Matrix.of fun a b => if (posetPairOf K313Poset a).1.2 = z then G a b else 0
    have hG_sum : G = ∑ z : K313Poset, blk z := by
      ext a b
      simp [blk, Matrix.sum_apply]
    have hblk_le_1_min : ∀ z : K313Poset, k313Layer z = 0 → (blk z).rank ≤ 1 := by
      intro z hz
      let U : Matrix (Fin (posetDim K313Poset)) (Fin 1) (ZMod 2) :=
        Matrix.of fun a _ => if a = posetIdx K313Poset z z le_rfl then 1 else 0
      let V : Matrix (Fin 1) (Fin (posetDim K313Poset)) (ZMod 2) :=
        Matrix.of fun _ b => G (posetIdx K313Poset z z le_rfl) b
      have hfac : blk z = U * V := by
        ext a b
        simp only [blk, U, V, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
        by_cases ha : (posetPairOf K313Poset a).1.2 = z
        · have ha1 : (posetPairOf K313Poset a).1.1 = z := by
            have hle : (posetPairOf K313Poset a).1.1 ≤ z := ha ▸ (posetPairOf K313Poset a).2
            rcases hle with heq | hlt
            · exact heq
            · omega
          have ha_eq : a = posetIdx K313Poset z z le_rfl := by
            have hsub : posetPairOf K313Poset a = ⟨(z, z), le_rfl⟩ :=
              Subtype.ext (Prod.ext ha1 ha)
            exact ((congrArg (posetEquiv K313Poset) hsub).symm.trans (posetIdx_posetPairOf a)).symm
          simp [ha_eq, posetPairOf_posetIdx]
        · have ha_ne : a ≠ posetIdx K313Poset z z le_rfl := by
            intro h; apply ha; rw [h, posetPairOf_posetIdx]
          simp [ha, ha_ne]
      exact (hasRankLe_iff_rank_le (blk z) 1).mp ⟨U, V, hfac⟩
    have hblk_le_1_max : ∀ z : K313Poset, k313Layer z = 2 → (blk z).rank ≤ 1 := by
      intro z hz
      let U : Matrix (Fin (posetDim K313Poset)) (Fin 1) (ZMod 2) :=
        Matrix.of fun a _ => if (posetPairOf K313Poset a).1.2 = z then G a (posetIdx K313Poset z z le_rfl) else 0
      let V : Matrix (Fin 1) (Fin (posetDim K313Poset)) (ZMod 2) :=
        Matrix.of fun _ b => if b = posetIdx K313Poset z z le_rfl then 1 else 0
      have hfac : blk z = U * V := by
        ext a b
        simp only [blk, U, V, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
        by_cases ha : (posetPairOf K313Poset a).1.2 = z
        · by_cases hb : (posetPairOf K313Poset b).1.1 = z
          · have hb2 : (posetPairOf K313Poset b).1.2 = z := by
              have hle : z ≤ (posetPairOf K313Poset b).1.2 := hb ▸ (posetPairOf K313Poset b).2
              rcases hle with heq | hlt
              · exact heq.symm
              · have := hlayer_le (posetPairOf K313Poset b).1.2; omega
            have hb_eq : b = posetIdx K313Poset z z le_rfl := by
              have hsub : posetPairOf K313Poset b = ⟨(z, z), le_rfl⟩ :=
                Subtype.ext (Prod.ext hb hb2)
              exact ((congrArg (posetEquiv K313Poset) hsub).symm.trans (posetIdx_posetPairOf b)).symm
            simp [ha, hb_eq]
          · have hb_ne : b ≠ posetIdx K313Poset z z le_rfl := by
              intro h; apply hb; rw [h, posetPairOf_posetIdx]
            have hG0 : G a b = 0 := by
              dsimp only [G]; rw [posetAlg_gramMat]
              have hmid : (posetPairOf K313Poset a).1.2 ≠ (posetPairOf K313Poset b).1.1 :=
                fun h => hb (ha.symm.trans h).symm
              simp [hmid]
            simp [ha, hb_ne, hG0]
        · simp [ha]
      exact (hasRankLe_iff_rank_le (blk z) 1).mp ⟨U, V, hfac⟩
    have hblk_p3 : (blk .p3).rank ≤ 3 := by
      let U3 : Matrix (Fin (posetDim K313Poset)) (Fin 3) (ZMod 2) :=
        Matrix.of fun a r =>
          match r.val with
          | 0 => if (posetPairOf K313Poset a).1.1 = .p3 ∧ (posetPairOf K313Poset a).1.2 = .p3 then 1 else 0
          | 1 => if (posetPairOf K313Poset a).1.1 ≠ .p3 ∧ (posetPairOf K313Poset a).1.2 = .p3 then lam a else 0
          | _ => if (posetPairOf K313Poset a).1.1 ≠ .p3 ∧ (posetPairOf K313Poset a).1.2 = .p3 then 1 else 0
      let V3 : Matrix (Fin 3) (Fin (posetDim K313Poset)) (ZMod 2) :=
        Matrix.of fun r b =>
          match r.val with
          | 0 => if (posetPairOf K313Poset b).1.1 = .p3 then lam b else 0
          | 1 => if (posetPairOf K313Poset b).1.1 = .p3 ∧ (posetPairOf K313Poset b).1.2 = .p3 then 1 else 0
          | _ => if (posetPairOf K313Poset b).1.1 = .p3 ∧ (posetPairOf K313Poset b).1.2 ≠ .p3 then 1 else 0
      have hfac3 : blk .p3 = U3 * V3 := by
        ext a b
        simp only [blk, U3, V3, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two]
        by_cases ha2 : (posetPairOf K313Poset a).1.2 = .p3
        · by_cases hb1 : (posetPairOf K313Poset b).1.1 = .p3
          · have hmid : (posetPairOf K313Poset a).1.2 = (posetPairOf K313Poset b).1.1 :=
              ha2.trans hb1.symm
            have hG : G a b = lam (posetIdx K313Poset (posetPairOf K313Poset a).1.1
                (posetPairOf K313Poset b).1.2
                ((posetPairOf K313Poset a).2.trans (hmid ▸ (posetPairOf K313Poset b).2))) := by
              dsimp only [G]; rw [posetAlg_gramMat]; simp [hmid]
            simp only [ha2, ↓reduceIte]
            rw [hG]
            by_cases ha1 : (posetPairOf K313Poset a).1.1 = .p3
            · have hb_eq : posetIdx K313Poset (posetPairOf K313Poset a).1.1
                  (posetPairOf K313Poset b).1.2
                  ((posetPairOf K313Poset a).2.trans (hmid ▸ (posetPairOf K313Poset b).2)) = b := by
                have hsub : posetPairOf K313Poset b =
                    ⟨((posetPairOf K313Poset a).1.1, (posetPairOf K313Poset b).1.2),
                      (posetPairOf K313Poset a).2.trans (hmid ▸ (posetPairOf K313Poset b).2)⟩ :=
                  Subtype.ext (Prod.ext (hb1.trans ha1.symm) rfl)
                exact (congrArg (posetEquiv K313Poset) hsub).symm.trans (posetIdx_posetPairOf b)
              rw [hb_eq]; simp [ha1, hb1]
            · by_cases hb2 : (posetPairOf K313Poset b).1.2 = .p3
              · have ha_eq : posetIdx K313Poset (posetPairOf K313Poset a).1.1
                    (posetPairOf K313Poset b).1.2
                    ((posetPairOf K313Poset a).2.trans (hmid ▸ (posetPairOf K313Poset b).2)) = a := by
                  have hsub : posetPairOf K313Poset a =
                      ⟨((posetPairOf K313Poset a).1.1, (posetPairOf K313Poset b).1.2),
                        (posetPairOf K313Poset a).2.trans (hmid ▸ (posetPairOf K313Poset b).2)⟩ :=
                    Subtype.ext (Prod.ext rfl (ha2.trans hb2.symm))
                  exact (congrArg (posetEquiv K313Poset) hsub).symm.trans (posetIdx_posetPairOf a)
                rw [ha_eq]; simp [ha1, hb1, hb2]
              · have hla : k313Layer (posetPairOf K313Poset a).1.1 = 0 := by
                  have hle : (posetPairOf K313Poset a).1.1 ≤ .p3 :=
                    ha2 ▸ (posetPairOf K313Poset a).2
                  rcases hle with heq | hlt
                  · exact False.elim (ha1 heq)
                  · have h3 : k313Layer .p3 = 1 := rfl
                    rw [h3] at hlt; omega
                have hlb : k313Layer (posetPairOf K313Poset b).1.2 = 2 := by
                  have hle : .p3 ≤ (posetPairOf K313Poset b).1.2 :=
                    hb1 ▸ (posetPairOf K313Poset b).2
                  rcases hle with heq | hlt
                  · exact False.elim (hb2 heq.symm)
                  · have h3 : k313Layer .p3 = 1 := rfl
                    rw [h3] at hlt
                    have := hlayer_le (posetPairOf K313Poset b).1.2; omega
                rw [hall1 _ _ _ hla hlb]
                simp [ha1, hb1, hb2]
          · have hG0 : G a b = 0 := by
              dsimp only [G]; rw [posetAlg_gramMat]
              have hmid : (posetPairOf K313Poset a).1.2 ≠ (posetPairOf K313Poset b).1.1 :=
                fun h => hb1 (ha2.symm.trans h).symm
              simp [hmid]
            simp [ha2, hb1, hG0]
        · simp [ha2]
      exact (hasRankLe_iff_rank_le (blk .p3) 3).mp ⟨U3, V3, hfac3⟩
    have hrank_le : G.rank ≤ 9 := by
      rw [hG_sum]
      refine (rank_finset_sum_le Finset.univ blk).trans ?_
      have huniv : (Finset.univ : Finset K313Poset) =
          {.p0, .p1, .p2, .p3, .p4, .p5, .p6} := by decide
      rw [huniv]
      have hsum_eq : ∑ z ∈ ({.p0, .p1, .p2, .p3, .p4, .p5, .p6} : Finset K313Poset), (blk z).rank =
          (blk .p0).rank + ((blk .p1).rank + ((blk .p2).rank + ((blk .p3).rank +
            ((blk .p4).rank + ((blk .p5).rank + (blk .p6).rank))))) := by
        simp
      rw [hsum_eq]
      have h0 := hblk_le_1_min .p0 rfl
      have h1 := hblk_le_1_min .p1 rfl
      have h2 := hblk_le_1_min .p2 rfl
      have h4 := hblk_le_1_max .p4 rfl
      have h5 := hblk_le_1_max .p5 rfl
      have h6 := hblk_le_1_max .p6 rfl
      omega
    refine ⟨hrank_le, ?_⟩
    show 13 ≤ posetDim K313Poset - G.rank; omega
  have hF2_syn : IsSyntactic (posetAlg (K := ZMod 2) K313Poset) lamK313F2 := by
    rw [(poset_general_criterion lamK313F2).2.1]
    intro a b hab hmin hmax
    have ha := k313_minimal_layer0 a hmin
    have hb := k313_maximal_layer2 b hmax
    simp [lamK313F2, posetPairOf_posetIdx, ha, hb]
  let row9 : Fin 9 → Fin (posetDim K313Poset) := ![
    posetIdx K313Poset .p0 .p0 (by decide),
    posetIdx K313Poset .p1 .p1 (by decide),
    posetIdx K313Poset .p2 .p2 (by decide),
    posetIdx K313Poset .p3 .p3 (by decide),
    posetIdx K313Poset .p0 .p3 (by decide),
    posetIdx K313Poset .p1 .p3 (by decide),
    posetIdx K313Poset .p0 .p4 (by decide),
    posetIdx K313Poset .p1 .p5 (by decide),
    posetIdx K313Poset .p2 .p6 (by decide)]
  let col9 : Fin 9 → Fin (posetDim K313Poset) := ![
    posetIdx K313Poset .p0 .p4 (by decide),
    posetIdx K313Poset .p1 .p5 (by decide),
    posetIdx K313Poset .p2 .p6 (by decide),
    posetIdx K313Poset .p3 .p3 (by decide),
    posetIdx K313Poset .p3 .p4 (by decide),
    posetIdx K313Poset .p3 .p5 (by decide),
    posetIdx K313Poset .p4 .p4 (by decide),
    posetIdx K313Poset .p5 .p5 (by decide),
    posetIdx K313Poset .p6 .p6 (by decide)]
  let S9 : Matrix (Fin 9) (Fin 9) (ZMod 2) := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
    | 3, 4 => 1
    | 4, 3 => 1 | 4, 4 => 1 | 4, 5 => 1
    | 5, 4 => 1 | 5, 5 => 1
    | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1
    | _, _ => 0
  have hS9 : (gramMat (posetAlg (K := ZMod 2) K313Poset) lamK313F2).submatrix row9 col9 = S9 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [row9, col9, S9, posetAlg_gramMat, posetPairOf_posetIdx, lamK313F2, k313Layer]
  have hmul9 : (gramMat (posetAlg (K := ZMod 2) K313Poset) lamK313F2).submatrix row9 col9 *
      k313Sub9Inv = 1 := by
    rw [hS9]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hF2_rank : (gramMat (posetAlg (K := ZMod 2) K313Poset) lamK313F2).rank = 9 :=
    le_antisymm (hF2_bound lamK313F2 hF2_syn).1
      (le_rank_of_submatrix_right_inv _ row9 col9 k313Sub9Inv hmul9)
  have hF2_def : frobeniusDefect (posetAlg (K := ZMod 2) K313Poset) lamK313F2 = 13 := by
    show posetDim K313Poset - (gramMat (posetAlg (K := ZMod 2) K313Poset) lamK313F2).rank = 13
    omega
  exact ⟨⟨hdim, hcap⟩, hLarge,
    k313_large_field_attainment (2 : ℚ) (by norm_num) (by norm_num),
    k313_large_field_attainment (2 : ZMod 3) (by decide) (by decide),
    ⟨hF2_bound, ⟨hF2_syn, hF2_rank, hF2_def⟩⟩⟩

end FrobeniusWfaDefect
