module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Hilbert–Schmidt & Entrywise-$\ell^1$ Arveson Hyperreflexivity of Finite CSL Operator Algebras

This Mathlib-native v4.0 module (`R26`, Case `47-2`) formalizes the cross-domain bridge
`47L35 -> 06A07 / 05C70` connecting Arveson hyperreflexivity of finite Commutative Subspace
Lattice (CSL) operator algebras `𝒜(P) = Alg 𝒪(P) ⊆ M_P(K)` to the fractional 2-dimension
`dim₂*(P)` / fractional biclique cover number `bc*(H(P))` of finite posets:

- **Section 1 & Section 2 (`M1`)**: Finite CSL operator algebras `cslSubalgebra P K`, coordinate
  projections, exact CSL invariance `mem_cslSubalgebra_iff_invariant_ideals`, universal `cslProj`
  optimality (`distToCSL_min_all_norms`), and exact `ℓ^∞ → ℓ^∞` / `ℓ^1 → ℓ^1` Arveson distance
  equality `d_{∞→∞}(T, 𝒜(P)) = β_{∞→∞}(T, 𝒪(P))` and `d_{1→1}(T, 𝒜(P)) = β_{1→1}(T, 𝒪(P))`
  (yielding `κ_{∞→∞}(P) = κ_{1→1}(P) = 1` whenever `|P| ≥ 2`) (`csl_linf_l1_arveson_exact`).
- **Section 3 (`M2`)**: Weak duality (`hs_l1_hyperreflexivity_weak_duality`), exact
  biclique-to-order-ideal collapse `dim₂*(P) = bc*(H(P))` (`dim2Star_eq_fractionalBicliqueCover`),
  Hahn–Banach Farkas alternative (`farkas_primal_or_dual` via `geometric_hahn_banach_point_closed`),
  and unconditional strong LP minimax duality with coupled extremal operator attainment
  `T^*_{ij} = √(W^*_{ij})` and `M^*_{ij} = W^*_{ij}` (`csl_hs_l1_strong_minimax_duality`).
- **Section 4 (`M3`, `M4`)**: Exact closed forms for chains / nest algebras `𝒯_n` (`n - 1`,
  `csl_chain_hs_exact`) and antichains / diagonal algebras `𝒟_n` (`4 - 2/⌈n/2⌉ < 4`,
  `csl_antichain_hs_exact`), establishing the Nest–Diagonal norm inversion.
- **Section 5 (`M5`)**: Boolean cubes `B_k` (`= k`), Dushnik–Miller standard examples `S_k`
  (`k ≥ 3`: `= k`), and the sharp `S_2` jump (`3 > 2`).
- **Section 6 (`M6`)**: Exact ordinal-sum law `dim₂*(P ⊕ Q) = dim₂*(P) + dim₂*(Q) + 1[⊤_P ∧ ⊥_Q]`
  (`csl_ordinal_sum_exact`) & closed form for all block upper-triangular algebras `𝒯(n₁, …, n_r)`
  (`block_upper_triangular_hs_exact`).
- **Section 7 (`M7`)**: Kronecker tensor-product subadditivity for `H(P × Q)` & dual-endpoint
  exact additivity (`kroneckerProd_mem_cslAlg`, `csl_tensor_product_subadditivity_and_endpoint_equality`).
- **Section 8 (`M8`)**: Adjoint transposition `𝒜(P)* = 𝒜(P^op)`, self-duality
  `dim₂*(P^op) = dim₂*(P)`, `|P| ≥ 3 → dim₂*(P) ≥ 2`, and `C_2` rigidity (`csl_hs_c2_rigidity`).
- **Section 9 (`M9`, `M10`)**: Strict tensor subadditivity (`A_2 × A_2 = 3`, `A_2 × A_3 = 10/3`),
  sharp one-endpoint boundary (`V × A_3 = 9/2 < 5`), exact/unbounded Sperner integrality gaps via
  Mathlib's `IsAntichain.sperner` (`csl_sperner_integrality_gap_exact_and_unbounded`), universal
  order-embedding monotonicity (`dim2Star_le_of_orderEmbedding`), and two-sided same-side-bottom
  separation (`csl_tensor_same_side_bottom_dichotomy`: `V × W_4 = 9/2 < 5` vs. `V × V = 4`).
-/

@[expose] public section

open Matrix Finset Classical Pointwise

namespace CSLHyperreflexivity

/-! ## Section 1: Finite Posets, Order Ideals, CSL Operator Algebras, and Matrix Norms -/

section CSLBasics

/-- Helper maximum of a nonnegative function over a `Finset` (returning `0` on `∅`). -/
noncomputable def finsetMax0 {α K : Type*} [LinearOrder K] [Zero K]
    (s : Finset α) (f : α → K) : K :=
  if h : s.Nonempty then s.sup' h f else 0

lemma finsetMax0_nonneg {α K : Type*} [LinearOrder K] [Zero K]
    {s : Finset α} {f : α → K} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ finsetMax0 s f := by
  unfold finsetMax0
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact le_trans (hf x hx) (Finset.le_sup' f hx)
  · exact le_rfl

lemma le_finsetMax0 {α K : Type*} [LinearOrder K] [Zero K]
    {s : Finset α} {f : α → K} {x : α} (hx : x ∈ s) :
    f x ≤ finsetMax0 s f := by
  unfold finsetMax0
  have hne : s.Nonempty := ⟨x, hx⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' f hx

lemma finsetMax0_le {α K : Type*} [LinearOrder K] [Zero K]
    {s : Finset α} {f : α → K} {c : K} (hc : 0 ≤ c) (hf : ∀ x ∈ s, f x ≤ c) :
    finsetMax0 s f ≤ c := by
  unfold finsetMax0
  split_ifs with h
  · exact Finset.sup'_le h f hf
  · exact hc

/-- Forbidden pairs `F(P) = {(i, j) ∈ P × P : ¬ (i ≤ j)}` of a finite poset `P`. -/
noncomputable def forbidPairs (P : Type*) [Fintype P] [PartialOrder P] : Finset (P × P) :=
  Finset.univ.filter (fun p : P × P => ¬ p.1 ≤ p.2)

/-- Lattice `𝒪(P)` of all order ideals (lower sets) of a finite poset `P`. -/
noncomputable def allIdeals (P : Type*) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  Finset.univ.filter (fun I : Finset P => IsLowerSet (I : Set P))

/-- Proper nonempty order ideals `𝒪*(P) = 𝒪(P) \ {∅, P}` of a finite poset `P`. -/
noncomputable def properIdeals (P : Type*) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  Finset.univ.filter (fun I : Finset P => IsLowerSet (I : Set P) ∧ I.Nonempty ∧ I ≠ Finset.univ)

lemma mem_forbidPairs_iff {P : Type*} [Fintype P] [PartialOrder P] {p : P × P} :
    p ∈ forbidPairs P ↔ ¬ p.1 ≤ p.2 := by
  simp [forbidPairs]

lemma mem_allIdeals_iff {P : Type*} [Fintype P] [PartialOrder P] {I : Finset P} :
    I ∈ allIdeals P ↔ IsLowerSet (I : Set P) := by
  simp [allIdeals]

lemma mem_properIdeals_iff {P : Type*} [Fintype P] [PartialOrder P] {I : Finset P} :
    I ∈ properIdeals P ↔ IsLowerSet (I : Set P) ∧ I.Nonempty ∧ I ≠ Finset.univ := by
  simp [properIdeals]

/-- The CSL operator algebra `𝒜(P) = {A ∈ M_P(K) : ∀ i j, ¬ (i ≤ j) → A i j = 0}`. -/
def cslAlg (P : Type*) [PartialOrder P] (K : Type*) [Zero K] : Set (Matrix P P K) :=
  { A : Matrix P P K | ∀ i j : P, ¬ i ≤ j → A i j = 0 }

/-- `𝒜(P)` as a genuine Mathlib unital `Subalgebra K (Matrix P P K)`. -/
def cslSubalgebra (P : Type*) [Fintype P] [DecidableEq P] [PartialOrder P]
    (K : Type*) [CommRing K] : Subalgebra K (Matrix P P K) where
  carrier := cslAlg P K
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i ≤ k
    · have hkj : ¬ k ≤ j := fun h => hij (le_trans hik h)
      rw [hB k j hkj, mul_zero]
    · rw [hA i k hik, zero_mul]
  one_mem' i j hij := by
    have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    simp [hne]
  add_mem' {A B} hA hB i j hij := by
    simp [hA i j hij, hB i j hij]
  zero_mem' i j _ := rfl
  algebraMap_mem' r i j hij := by
    have hne : i ≠ j := fun h => hij (h ▸ le_rfl)
    simp [Algebra.algebraMap_eq_smul_one, hne]

/-- Coordinate orthogonal projection `P_I` onto `span {e_j : j ∈ I}` in `M_P(K)`. -/
noncomputable def coordProj {P K : Type*} [Zero K] [One K] (I : Finset P) : Matrix P P K :=
  Matrix.diagonal (fun i : P => if i ∈ I then 1 else 0)

/-- Exact entry formula for the compression `(1 - P_I) * T * P_I`: retains entry `(i, j)` iff
`i ∉ I ∧ j ∈ I`, and zeroes all other entries. -/
lemma compress_entry {P K : Type*} [Fintype P] [CommRing K]
    (I : Finset P) (T : Matrix P P K) (i j : P) :
    ((((1 : Matrix P P K) - coordProj I) * T * coordProj I) : Matrix P P K) i j =
      if i ∉ I ∧ j ∈ I then T i j else 0 := by
  have h1 : ((1 : Matrix P P K) - coordProj I) =
      Matrix.diagonal (fun x : P => if x ∉ I then (1 : K) else 0) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.one_apply, coordProj, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a ∈ I <;> simp [ha]
    · simp [hab]
  rw [h1, coordProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i ∉ I <;> by_cases hj : j ∈ I <;> simp [hi, hj]

/-- **CSL Invariance Characterization (`47L35`)**:
A matrix `A ∈ M_P(K)` belongs to `𝒜(P)` if and only if every order-ideal coordinate subspace `M_I`
(`I ∈ 𝒪(P)`) is invariant under `A`, i.e., `(1 - P_I) A P_I = 0`. -/
theorem mem_cslAlg_iff_invariant_ideals {P K : Type*} [Fintype P] [PartialOrder P] [CommRing K]
    (A : Matrix P P K) :
    A ∈ cslAlg P K ↔ ∀ I ∈ allIdeals P, ((1 : Matrix P P K) - coordProj I) * A * coordProj I = 0 := by
  constructor
  · intro hA I hI
    have hI_low : IsLowerSet (I : Set P) := mem_allIdeals_iff.mp hI
    ext i j
    rw [compress_entry, Matrix.zero_apply]
    split_ifs with h
    · apply hA i j
      intro hle
      exact h.1 (hI_low hle h.2)
    · rfl
  · intro hinv i j hij
    let I : Finset P := Finset.univ.filter (fun x : P => ¬ i ≤ x)
    have hI_low : IsLowerSet (I : Set P) := by
      intro a b hab ha
      simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact fun hib => ha (le_trans hib hab)
    have hI_mem : I ∈ allIdeals P := mem_allIdeals_iff.mpr hI_low
    have hzero := congrFun (congrFun (hinv I hI_mem) i) j
    rw [compress_entry, Matrix.zero_apply] at hzero
    have hi : i ∉ I := by simp [I]
    have hj : j ∈ I := by simp [I, hij]
    simpa [hi, hj] using hzero

/-- `cslSubalgebra P K` is literally the reflexive operator algebra `Alg 𝒪(P)` of all matrices
leaving every order-ideal coordinate subspace `M_I` (`I ∈ 𝒪(P)`) invariant. -/
theorem mem_cslSubalgebra_iff_invariant_ideals {P K : Type*} [Fintype P] [DecidableEq P]
    [PartialOrder P] [CommRing K] (A : Matrix P P K) :
    A ∈ cslSubalgebra P K ↔ ∀ I ∈ allIdeals P, ((1 : Matrix P P K) - coordProj I) * A * coordProj I = 0 := by
  convert mem_cslAlg_iff_invariant_ideals A; exact Iff.rfl

/-- Exact orthogonal / entrywise projection of `T ∈ M_P(K)` onto `𝒜(P)`: zeroes `F(P)`. -/
noncomputable def cslProj {P K : Type*} [PartialOrder P] [Zero K] (T : Matrix P P K) :
    Matrix P P K :=
  fun i j => if i ≤ j then T i j else 0

lemma cslProj_mem {P K : Type*} [PartialOrder P] [Zero K] (T : Matrix P P K) :
    cslProj T ∈ cslAlg P K := by
  intro i j hij
  simp [cslProj, hij]

lemma sub_cslProj_apply {P K : Type*} [PartialOrder P] [AddGroup K]
    (T : Matrix P P K) (i j : P) :
    (T - cslProj T) i j = if ¬ i ≤ j then T i j else 0 := by
  simp only [Matrix.sub_apply, cslProj]
  by_cases h : i ≤ j <;> simp [h]

section MatrixNorms

variable {P K : Type*} [Fintype P] [PartialOrder P]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Induced `ℓ^∞ → ℓ^∞` (maximum absolute row-sum) operator norm on `M_P(K)`. -/
noncomputable def rowSumNorm (M : Matrix P P K) : K :=
  finsetMax0 Finset.univ (fun i : P => ∑ j : P, |M i j|)

/-- Induced `ℓ^1 → ℓ^1` (maximum absolute column-sum) operator norm on `M_P(K)`. -/
noncomputable def colSumNorm (M : Matrix P P K) : K :=
  finsetMax0 Finset.univ (fun j : P => ∑ i : P, |M i j|)

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖M‖_HS² = ∑_{i,j} M_{ij}²`. -/
def hsNormSq (M : Matrix P P K) : K :=
  ∑ i : P, ∑ j : P, (M i j) ^ 2

/-- Entrywise `ℓ¹` norm `‖M‖_{ℓ¹} = ∑_{i,j} |M_{ij}|`. -/
def entryL1Norm (M : Matrix P P K) : K :=
  ∑ i : P, ∑ j : P, |M i j|

/-- Squared Hilbert–Schmidt distance `d_HS(T, 𝒜(P))² = ∑_{(i,j) ∈ F(P)} T_{ij}²`. -/
noncomputable def distToCSL_hsSq (T : Matrix P P K) : K :=
  hsNormSq (T - cslProj T)

/-- Entrywise `ℓ¹` distance `d_{ℓ¹}(T, 𝒜(P)) = ∑_{(i,j) ∈ F(P)} |T_{ij}|`. -/
noncomputable def distToCSL_l1 (T : Matrix P P K) : K :=
  entryL1Norm (T - cslProj T)

/-- Arveson `ℓ^∞ → ℓ^∞` compression seminorm `β_{∞→∞}(T, 𝒪(P)) = max_{I ∈ 𝒪(P)} ‖(1 - P_I) T P_I‖_{∞→∞}`. -/
noncomputable def beta_linf (T : Matrix P P K) : K :=
  finsetMax0 (allIdeals P) (fun I => rowSumNorm ((1 - coordProj I) * T * coordProj I))

/-- Arveson `ℓ^1 → ℓ^1` compression seminorm `β_{1→1}(T, 𝒪(P)) = max_{I ∈ 𝒪(P)} ‖(1 - P_I) T P_I‖_{1→1}`. -/
noncomputable def beta_l1op (T : Matrix P P K) : K :=
  finsetMax0 (allIdeals P) (fun I => colSumNorm ((1 - coordProj I) * T * coordProj I))

/-- Arveson squared Hilbert–Schmidt compression seminorm `β_HS(T, 𝒪(P))²`. -/
noncomputable def beta_hsSq (T : Matrix P P K) : K :=
  finsetMax0 (allIdeals P) (fun I => hsNormSq ((1 - coordProj I) * T * coordProj I))

/-- Arveson entrywise-`ℓ¹` compression seminorm `β_{ℓ¹}(T, 𝒪(P))`. -/
noncomputable def beta_l1 (T : Matrix P P K) : K :=
  finsetMax0 (allIdeals P) (fun I => entryL1Norm ((1 - coordProj I) * T * coordProj I))

omit [PartialOrder P] [LinearOrder K] [IsStrictOrderedRing K] in
lemma hsNormSq_compress (I : Finset P) (T : Matrix P P K) :
    hsNormSq ((1 - coordProj I) * T * coordProj I) =
      ∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (T i j) ^ 2 else 0 := by
  simp only [hsNormSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [compress_entry]
  split_ifs <;> simp

omit [PartialOrder P] in
lemma entryL1Norm_compress (I : Finset P) (T : Matrix P P K) :
    entryL1Norm ((1 - coordProj I) * T * coordProj I) =
      ∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then |T i j| else 0 := by
  simp only [entryL1Norm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [compress_entry]
  split_ifs <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma distToCSL_hsSq_eq (T : Matrix P P K) :
    distToCSL_hsSq T = ∑ i : P, ∑ j : P, if ¬ i ≤ j then (T i j) ^ 2 else 0 := by
  simp only [distToCSL_hsSq, hsNormSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_cslProj_apply]
  split_ifs <;> simp

lemma distToCSL_l1_eq (T : Matrix P P K) :
    distToCSL_l1 T = ∑ i : P, ∑ j : P, if ¬ i ≤ j then |T i j| else 0 := by
  simp only [distToCSL_l1, entryL1Norm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_cslProj_apply]
  split_ifs <;> simp

/-- `cslProj T` achieves the exact minimum distance to `𝒜(P)` in HS, entrywise `ℓ¹`,
induced `ℓ^∞ → ℓ^∞`, and induced `ℓ^1 → ℓ^1` norms simultaneously. -/
lemma distToCSL_min_all_norms (T : Matrix P P K) {A : Matrix P P K} (hA : A ∈ cslAlg P K) :
    distToCSL_hsSq T ≤ hsNormSq (T - A) ∧
    distToCSL_l1 T ≤ entryL1Norm (T - A) ∧
    rowSumNorm (T - cslProj T) ≤ rowSumNorm (T - A) ∧
    colSumNorm (T - cslProj T) ≤ colSumNorm (T - A) := by
  have hle_entry_abs : ∀ i j : P, |(T - cslProj T) i j| ≤ |(T - A) i j| := by
    intro i j
    rw [sub_cslProj_apply]
    by_cases h : i ≤ j
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, Matrix.sub_apply, hA i j h, sub_zero, le_rfl]
  have hle_entry_sq : ∀ i j : P, ((T - cslProj T) i j) ^ 2 ≤ ((T - A) i j) ^ 2 := by
    intro i j
    rw [sub_cslProj_apply]
    by_cases h : i ≤ j
    · simp [h, sq_nonneg]
    · simp only [h, not_false_eq_true, ↓reduceIte, Matrix.sub_apply, hA i j h, sub_zero, le_rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle_entry_sq i j
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle_entry_abs i j
  · apply finsetMax0_le (finsetMax0_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    intro i _
    exact le_trans (Finset.sum_le_sum fun j _ => hle_entry_abs i j)
      (le_finsetMax0 (f := fun i' => ∑ j : P, |(T - A) i' j|) (Finset.mem_univ i))
  · apply finsetMax0_le (finsetMax0_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
    intro j _
    exact le_trans (Finset.sum_le_sum fun i _ => hle_entry_abs i j)
      (le_finsetMax0 (f := fun j' => ∑ i : P, |(T - A) i j'|) (Finset.mem_univ j))

end MatrixNorms

end CSLBasics

/-! ## Section 2: Theorem 1 — Exact `ℓ^∞ → ℓ^∞` and `ℓ^1 → ℓ^1` Arveson Distance Formula -/

section LinfL1Exact

variable {P K : Type*} [Fintype P] [PartialOrder P]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Theorem 1 (Exact `ℓ^∞ → ℓ^∞` and `ℓ^1 → ℓ^1` Arveson Distance Formula for ALL Finite Posets)**:
For EVERY finite poset `P`, EVERY linearly ordered field `K`, and EVERY matrix `T ∈ M_P(K)`:
1. `cslProj T ∈ 𝒜(P)` achieves `‖T - cslProj T‖_{∞→∞} = β_{∞→∞}(T, 𝒪(P))`, and for every `A ∈ 𝒜(P)`,
   `β_{∞→∞}(T, 𝒪(P)) ≤ ‖T - A‖_{∞→∞}` (hence `κ_{∞→∞}(P) = 1` whenever `|P| ≥ 2`, while both sides vanish at `|P| ≤ 1`);
2. Dually, `‖T - cslProj T‖_{1→1} = β_{1→1}(T, 𝒪(P))`, and for every `A ∈ 𝒜(P)`,
   `β_{1→1}(T, 𝒪(P)) ≤ ‖T - A‖_{1→1}` (hence `κ_{1→1}(P) = 1` whenever `|P| ≥ 2`, while both sides vanish at `|P| ≤ 1`). -/
theorem csl_linf_l1_arveson_exact (T : Matrix P P K) :
    cslProj T ∈ cslAlg P K ∧
    (rowSumNorm (T - cslProj T) = beta_linf T ∧
      ∀ A ∈ cslAlg P K, beta_linf T ≤ rowSumNorm (T - A)) ∧
    (colSumNorm (T - cslProj T) = beta_l1op T ∧
      ∀ A ∈ cslAlg P K, beta_l1op T ≤ colSumNorm (T - A)) := by
  have hmem := cslProj_mem T
  have hbeta_le_row : beta_linf T ≤ rowSumNorm (T - cslProj T) := by
    apply finsetMax0_le (finsetMax0_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    intro I hI
    simp only [allIdeals, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    apply finsetMax0_le (finsetMax0_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    intro i _
    refine le_trans ?_ (le_finsetMax0 (f := fun i' => ∑ j : P, |(T - cslProj T) i' j|) (Finset.mem_univ i))
    refine Finset.sum_le_sum fun j _ => ?_
    rw [compress_entry, sub_cslProj_apply]
    by_cases hc : i ∉ I ∧ j ∈ I
    · have hnotle : ¬ i ≤ j := fun hle => hc.1 (hI hle hc.2)
      simp [hc, hnotle]
    · simp [hc]
  have hrow_le_beta : rowSumNorm (T - cslProj T) ≤ beta_linf T := by
    apply finsetMax0_le (finsetMax0_nonneg fun I _ =>
      finsetMax0_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    intro i _
    -- Co-upset ideal `I_i = {j : ¬ i ≤ j} ∈ 𝒪(P)` captures the entire forbidden part of row `i`!
    let Ii : Finset P := Finset.univ.filter (fun j : P => ¬ i ≤ j)
    have hIi_low : IsLowerSet (Ii : Set P) := by
      intro a b hab ha
      simp only [Finset.mem_coe, Ii, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact fun hib => ha (le_trans hib hab)
    have hIi_mem : Ii ∈ allIdeals P := mem_allIdeals_iff.mpr hIi_low
    let Mi : Matrix P P K := ((1 : Matrix P P K) - coordProj Ii) * T * coordProj Ii
    have hrow_eq : ∑ j : P, |(T - cslProj T) i j| = ∑ j : P, |Mi i j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_cslProj_apply, show Mi i j = if i ∉ Ii ∧ j ∈ Ii then T i j else 0 from compress_entry Ii T i j]
      have hi_not : i ∉ Ii := by simp [Ii]
      have hj_iff : j ∈ Ii ↔ ¬ i ≤ j := by simp [Ii]
      by_cases h : ¬ i ≤ j
      · simp [h, hi_not, hj_iff.mpr h]
      · simp [h, hi_not, show j ∉ Ii from fun hm => h (hj_iff.mp hm)]
    rw [hrow_eq]
    exact le_trans
      (le_finsetMax0 (f := fun i' => ∑ j : P, |Mi i' j|) (Finset.mem_univ i))
      (le_finsetMax0 (f := fun I => rowSumNorm (((1 : Matrix P P K) - coordProj I) * T * coordProj I)) hIi_mem)
  have hrow_eq : rowSumNorm (T - cslProj T) = beta_linf T :=
    le_antisymm hrow_le_beta hbeta_le_row
  have hbeta_le_col : beta_l1op T ≤ colSumNorm (T - cslProj T) := by
    apply finsetMax0_le (finsetMax0_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
    intro I hI
    simp only [allIdeals, Finset.mem_filter, Finset.mem_univ, true_and] at hI
    apply finsetMax0_le (finsetMax0_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
    intro j _
    refine le_trans ?_ (le_finsetMax0 (f := fun j' => ∑ i : P, |(T - cslProj T) i j'|) (Finset.mem_univ j))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [compress_entry, sub_cslProj_apply]
    by_cases hc : i ∉ I ∧ j ∈ I
    · have hnotle : ¬ i ≤ j := fun hle => hc.1 (hI hle hc.2)
      simp [hc, hnotle]
    · simp [hc]
  have hcol_le_beta : colSumNorm (T - cslProj T) ≤ beta_l1op T := by
    apply finsetMax0_le (finsetMax0_nonneg fun I _ =>
      finsetMax0_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
    intro j _
    -- Principal ideal `J_j = {i : i ≤ j} ∈ 𝒪(P)` captures the entire forbidden part of column `j`!
    let Jj : Finset P := Finset.univ.filter (fun i : P => i ≤ j)
    have hJj_low : IsLowerSet (Jj : Set P) := by
      intro a b hab ha
      simp only [Finset.mem_coe, Jj, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact le_trans hab ha
    have hJj_mem : Jj ∈ allIdeals P := mem_allIdeals_iff.mpr hJj_low
    let Mj : Matrix P P K := ((1 : Matrix P P K) - coordProj Jj) * T * coordProj Jj
    have hcol_eq : ∑ i : P, |(T - cslProj T) i j| = ∑ i : P, |Mj i j| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_cslProj_apply, show Mj i j = if i ∉ Jj ∧ j ∈ Jj then T i j else 0 from compress_entry Jj T i j]
      have hj_in : j ∈ Jj := by simp [Jj]
      have hi_iff : i ∉ Jj ↔ ¬ i ≤ j := by simp [Jj]
      by_cases h : ¬ i ≤ j
      · simp [h, hj_in, hi_iff.mpr h]
      · simp [h, hj_in, show i ∈ Jj from by simp [Jj]; exact not_not.mp h]
    rw [hcol_eq]
    exact le_trans
      (le_finsetMax0 (f := fun j' => ∑ i : P, |Mj i j'|) (Finset.mem_univ j))
      (le_finsetMax0 (f := fun I => colSumNorm (((1 : Matrix P P K) - coordProj I) * T * coordProj I)) hJj_mem)
  have hcol_eq : colSumNorm (T - cslProj T) = beta_l1op T :=
    le_antisymm hcol_le_beta hbeta_le_col
  refine ⟨hmem, ⟨hrow_eq, fun A hA => ?_⟩, ⟨hcol_eq, fun A hA => ?_⟩⟩
  · rw [← hrow_eq]; exact (distToCSL_min_all_norms T hA).2.2.1
  · rw [← hcol_eq]; exact (distToCSL_min_all_norms T hA).2.2.2

end LinfL1Exact

/-! ## Section 3: Theorem 2 — Biclique-to-Order-Ideal Collapse, Weak Duality & Unconditional Strong LP / Farkas Duality -/

section MinimaxDuality

/-- A fractional 2-realizer of a finite poset `P` over an ordered field `K`: nonnegative weights
on proper nonempty order ideals `𝒪*(P)` covering every forbidden pair `(i, j) ∈ F(P)` with
total weight `≥ 1`. -/
def IsFrac2Realizer (P : Type*) [Fintype P] [PartialOrder P] {K : Type*} [LinearOrder K] [Semiring K]
    (lam : Finset P → K) : Prop :=
  (∀ I ∈ properIdeals P, 0 ≤ lam I) ∧
  (∀ i j : P, ¬ i ≤ j →
    (1 : K) ≤ ∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0)

/-- A biclique `(A, B)` in the non-comparability bipartite graph `H(P) = (P, P, F(P))`:
every `i ∈ A` and `j ∈ B` satisfies `¬ (i ≤ j)`. -/
def IsForbidBiclique (P : Type*) [PartialOrder P] (A B : Finset P) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, ¬ i ≤ j

/-- All forbidden bicliques of `H(P)`. -/
noncomputable def allForbidBicliques (P : Type*) [Fintype P] [PartialOrder P] :
    Finset (Finset P × Finset P) :=
  Finset.univ.filter (fun p : Finset P × Finset P => IsForbidBiclique P p.1 p.2)

/-- A fractional biclique cover of the non-comparability bipartite graph `H(P)` (Watts 2001/2006). -/
def IsFracBicliqueCover (P : Type*) [Fintype P] [PartialOrder P] {K : Type*} [LinearOrder K] [Semiring K]
    (mu : Finset P × Finset P → K) : Prop :=
  (∀ b ∈ allForbidBicliques P, 0 ≤ mu b) ∧
  (∀ i j : P, ¬ i ≤ j →
    (1 : K) ≤ ∑ b ∈ allForbidBicliques P, if i ∈ b.1 ∧ j ∈ b.2 then mu b else 0)

/-- Dual packing weight matrix `W : P → P → K` supported on `F(P)` with total weight `≤ 1` on
every order-ideal cut rectangle `B_I = (P \ I) × I`. -/
def IsDualWeight (P : Type*) [Fintype P] [PartialOrder P] {K : Type*} [LinearOrder K] [Semiring K]
    (W : P → P → K) : Prop :=
  (∀ i j : P, 0 ≤ W i j) ∧
  (∀ i j : P, i ≤ j → W i j = 0) ∧
  (∀ I ∈ properIdeals P,
    ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then W i j else 0) ≤ (1 : K))

/-- Fractional 2-dimension `dim₂*(P)` of a finite poset `P` (over `ℝ`). -/
noncomputable def dim2Star (P : Type*) [Fintype P] [PartialOrder P] : ℝ :=
  sInf { v : ℝ | ∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ v = ∑ I ∈ properIdeals P, lam I }

/-- Fractional biclique cover number `bc*(H(P))` of the non-comparability bipartite graph `H(P)`. -/
noncomputable def fractionalBicliqueCover (P : Type*) [Fintype P] [PartialOrder P] : ℝ :=
  sInf { v : ℝ | ∃ mu : Finset P × Finset P → ℝ,
    IsFracBicliqueCover P mu ∧ v = ∑ b ∈ allForbidBicliques P, mu b }

/-- Dual packing supremum `max { ∑_{i,j} W_{ij} : IsDualWeight P W }`. -/
noncomputable def dualPackingSup (P : Type*) [Fintype P] [PartialOrder P] : ℝ :=
  sSup { v : ℝ | ∃ W : P → P → ℝ, IsDualWeight P W ∧ v = ∑ i : P, ∑ j : P, W i j }

/-- Squared Hilbert–Schmidt Arveson hyperreflexivity constant `κ_HS(P)²` of `𝒜(P) ⊆ M_P(ℝ)`. -/
noncomputable def hsHyperrefSq (P : Type*) [Fintype P] [PartialOrder P] : ℝ :=
  if (forbidPairs P).Nonempty then
    sSup { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_hsSq T ∧ r = distToCSL_hsSq T / beta_hsSq T }
  else 0

/-- Entrywise-`ℓ¹` Arveson hyperreflexivity constant `κ_{ℓ¹}(P)` of `𝒜(P) ⊆ M_P(ℝ)`. -/
noncomputable def l1Hyperref (P : Type*) [Fintype P] [PartialOrder P] : ℝ :=
  if (forbidPairs P).Nonempty then
    sSup { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_l1 T ∧ r = distToCSL_l1 T / beta_l1 T }
  else 0

/-- Every forbidden pair `(i, j)` (`¬ i ≤ j`) is separated by the proper nonempty ideal
`I_i = {x : ¬ i ≤ x} ∈ 𝒪*(P)`. -/
lemma exists_properIdeal_separating {P : Type*} [Fintype P] [PartialOrder P]
    {i j : P} (hij : ¬ i ≤ j) :
    ∃ I ∈ properIdeals P, i ∉ I ∧ j ∈ I := by
  let I : Finset P := Finset.univ.filter (fun x : P => ¬ i ≤ x)
  have hlow : IsLowerSet (I : Set P) := by
    intro a b hab ha
    simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact fun hib => ha (le_trans hib hab)
  have hj : j ∈ I := by simp [I, hij]
  have hi : i ∉ I := by simp [I]
  have hne : I.Nonempty := ⟨j, hj⟩
  have hne_univ : I ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, hne, hne_univ⟩, hi, hj⟩

/-- **Theorem 2a (Weak Duality over Arbitrary Linearly Ordered Fields `K`)**:
For EVERY finite poset `P`, EVERY linearly ordered field `K`, EVERY fractional 2-realizer `lam`,
and EVERY matrix `T ∈ M_P(K)`:
1. `d_HS(T, 𝒜(P))² ≤ (∑_{I ∈ 𝒪*(P)} lam I) * β_HS(T, 𝒪(P))²`;
2. `d_{ℓ¹}(T, 𝒜(P)) ≤ (∑_{I ∈ 𝒪*(P)} lam I) * β_{ℓ¹}(T, 𝒪(P))`;
3. For every dual weight `W` (`IsDualWeight P W`), `∑_{i,j} W_{ij} ≤ ∑_{I ∈ 𝒪*(P)} lam I`. -/
theorem hs_l1_hyperreflexivity_weak_duality {P K : Type*} [Fintype P] [PartialOrder P]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {lam : Finset P → K} (hlam : IsFrac2Realizer P lam) :
    (∀ T : Matrix P P K,
      distToCSL_hsSq T ≤ (∑ I ∈ properIdeals P, lam I) * beta_hsSq T) ∧
    (∀ T : Matrix P P K,
      distToCSL_l1 T ≤ (∑ I ∈ properIdeals P, lam I) * beta_l1 T) ∧
    (∀ W : P → P → K, IsDualWeight P W →
      ∑ i : P, ∑ j : P, W i j ≤ ∑ I ∈ properIdeals P, lam I) := by
  have hcore : ∀ (w : P → P → K) (B : K),
      (∀ i j, 0 ≤ w i j) → (∀ i j, i ≤ j → w i j = 0) →
      (∀ I ∈ properIdeals P, ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then w i j else 0) ≤ B) →
      ∑ i : P, ∑ j : P, w i j ≤ (∑ I ∈ properIdeals P, lam I) * B := by
    intro w B hw_nn hw_zero hB
    have h1 : ∑ i : P, ∑ j : P, w i j ≤
        ∑ i : P, ∑ j : P, w i j * (∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hle : i ≤ j
      · simp [hw_zero i j hle]
      · have hcov := hlam.2 i j hle
        calc w i j = w i j * 1 := (mul_one _).symm
          _ ≤ w i j * _ := mul_le_mul_of_nonneg_left hcov (hw_nn i j)
    have h2 : (∑ i : P, ∑ j : P, w i j * (∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0)) =
        ∑ I ∈ properIdeals P, lam I * (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then w i j else 0) := by
      have hA : (∑ i : P, ∑ j : P, w i j * (∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0)) =
          ∑ i : P, ∑ I ∈ properIdeals P, ∑ j : P, w i j * (if i ∉ I ∧ j ∈ I then lam I else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hA, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have h3 : (∑ I ∈ properIdeals P, lam I * (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then w i j else 0)) ≤
        ∑ I ∈ properIdeals P, lam I * B :=
      Finset.sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (hB I hI) (hlam.1 I hI)
    rw [← Finset.sum_mul] at h3
    exact le_trans h1 (h2 ▸ h3)
  refine ⟨fun T => ?_, fun T => ?_, fun W hW => ?_⟩
  · rw [distToCSL_hsSq_eq]
    apply hcore (fun i j => if ¬ i ≤ j then (T i j) ^ 2 else 0) (beta_hsSq T)
    · intro i j; split_ifs <;> positivity
    · intro i j hle; simp [hle]
    · intro I hI
      have hI_low : IsLowerSet (I : Set P) := (mem_properIdeals_iff.mp hI).1
      have hI_all : I ∈ allIdeals P := mem_allIdeals_iff.mpr hI_low
      have heq : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (if ¬ i ≤ j then (T i j) ^ 2 else 0) else 0) =
          hsNormSq (((1 : Matrix P P K) - coordProj I) * T * coordProj I) := by
        rw [hsNormSq_compress]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : i ∉ I ∧ j ∈ I
        · have hnotle : ¬ i ≤ j := fun hle => hc.1 (hI_low hle hc.2)
          simp [hc, hnotle]
        · simp [hc]
      rw [heq]
      exact le_finsetMax0 (f := fun J => hsNormSq (((1 : Matrix P P K) - coordProj J) * T * coordProj J)) hI_all
  · rw [distToCSL_l1_eq]
    apply hcore (fun i j => if ¬ i ≤ j then |T i j| else 0) (beta_l1 T)
    · intro i j; split_ifs <;> positivity
    · intro i j hle; simp [hle]
    · intro I hI
      have hI_low : IsLowerSet (I : Set P) := (mem_properIdeals_iff.mp hI).1
      have hI_all : I ∈ allIdeals P := mem_allIdeals_iff.mpr hI_low
      have heq : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (if ¬ i ≤ j then |T i j| else 0) else 0) =
          entryL1Norm (((1 : Matrix P P K) - coordProj I) * T * coordProj I) := by
        rw [entryL1Norm_compress]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hc : i ∉ I ∧ j ∈ I
        · have hnotle : ¬ i ≤ j := fun hle => hc.1 (hI_low hle hc.2)
          simp [hc, hnotle]
        · simp [hc]
      rw [heq]
      exact le_finsetMax0 (f := fun J => entryL1Norm (((1 : Matrix P P K) - coordProj J) * T * coordProj J)) hI_all
  · simpa only [mul_one] using hcore W 1 hW.1 hW.2.1 hW.2.2

/-- **Theorem 2b (Exact Biclique-to-Order-Ideal Collapse: `dim₂*(P) = bc*(H(P))`)**:
For EVERY finite poset `P`, every biclique `A × B ⊆ F(P)` of the non-comparability bipartite graph
`H(P) = (P, P, F(P))` is contained in the order-ideal cut `(P \ I) × I` where `I = ↓B ∈ 𝒪(P)`.
Consequently, pushing any fractional biclique cover forward along `B ↦ ↓B` yields a fractional
2-realizer of no greater total weight, and conversely every order-ideal cut is a forbidden biclique,
proving `dim2Star P = fractionalBicliqueCover P` unconditionally for EVERY finite poset `P`. -/
theorem dim2Star_eq_fractionalBicliqueCover (P : Type*) [Fintype P] [PartialOrder P] :
    dim2Star P = fractionalBicliqueCover P := by
  have h1 : { v : ℝ | ∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ v = ∑ I ∈ properIdeals P, lam I }.Nonempty := by
    refine ⟨(properIdeals P).card, fun _ => 1, ⟨fun _ _ => zero_le_one, fun i j hij => ?_⟩, by simp⟩
    obtain ⟨I, hI, hi, hj⟩ := exists_properIdeal_separating hij
    have hle : (1 : ℝ) = (if i ∉ I ∧ j ∈ I then (1 : ℝ) else 0) := by simp [hi, hj]
    calc (1 : ℝ) = (if i ∉ I ∧ j ∈ I then (1 : ℝ) else 0) := hle
      _ ≤ ∑ J ∈ properIdeals P, (if i ∉ J ∧ j ∈ J then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun J => if i ∉ J ∧ j ∈ J then (1 : ℝ) else 0)
          (fun J _ => by split_ifs <;> norm_num) hI
  have h2 : { v : ℝ | ∃ mu : Finset P × Finset P → ℝ,
      IsFracBicliqueCover P mu ∧ v = ∑ b ∈ allForbidBicliques P, mu b }.Nonempty := by
    refine ⟨(allForbidBicliques P).card, fun _ => 1, ⟨fun _ _ => zero_le_one, fun i j hij => ?_⟩, by simp⟩
    obtain ⟨I, hI, hi, hj⟩ := exists_properIdeal_separating hij
    have hlow : IsLowerSet (I : Set P) := (mem_properIdeals_iff.mp hI).1
    have hb_mem : (Iᶜ, I) ∈ allForbidBicliques P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb hle => ?_⟩
      exact (Finset.mem_compl.mp ha) (hlow hle hb)
    have hle : (1 : ℝ) = (if i ∈ Iᶜ ∧ j ∈ I then (1 : ℝ) else 0) := by simp [hi, hj]
    calc (1 : ℝ) = (if i ∈ Iᶜ ∧ j ∈ I then (1 : ℝ) else 0) := hle
      _ ≤ ∑ b ∈ allForbidBicliques P, (if i ∈ b.1 ∧ j ∈ b.2 then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun b : Finset P × Finset P => if i ∈ b.1 ∧ j ∈ b.2 then (1 : ℝ) else 0)
          (fun b _ => by split_ifs <;> norm_num) hb_mem
  have hbdd1 : BddBelow { v : ℝ | ∃ lam : Finset P → ℝ,
      IsFrac2Realizer P lam ∧ v = ∑ I ∈ properIdeals P, lam I } :=
    ⟨0, by rintro _ ⟨lam, hlam, rfl⟩; exact Finset.sum_nonneg hlam.1⟩
  have hbdd2 : BddBelow { v : ℝ | ∃ mu : Finset P × Finset P → ℝ,
      IsFracBicliqueCover P mu ∧ v = ∑ b ∈ allForbidBicliques P, mu b } :=
    ⟨0, by rintro _ ⟨mu, hmu, rfl⟩; exact Finset.sum_nonneg hmu.1⟩
  apply le_antisymm
  · -- `dim2Star P ≤ fractionalBicliqueCover P`: collapse each biclique `(A, B)` to `I = ↓B`!
    apply le_csInf h2
    rintro v ⟨mu, hmu, rfl⟩
    let downClose : Finset P → Finset P := fun B => Finset.univ.filter (fun x : P => ∃ y ∈ B, x ≤ y)
    let lam : Finset P → ℝ := fun I =>
      ∑ b ∈ (allForbidBicliques P).filter (fun b => downClose b.2 = I), mu b
    have hlam_nn : ∀ I ∈ properIdeals P, 0 ≤ lam I := fun I _ =>
      Finset.sum_nonneg fun b hb => hmu.1 b (Finset.mem_filter.mp hb).1
    have hlam_cov : ∀ i j : P, ¬ i ≤ j →
        (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0 := by
      intro i j hij
      have hcov := hmu.2 i j hij
      refine le_trans hcov ?_
      -- Rewrite RHS as a sum over `b ∈ allForbidBicliques P` via the fiber map `b ↦ downClose b.2`!
      have hfib : (∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0) =
          ∑ b ∈ allForbidBicliques P,
            if downClose b.2 ∈ properIdeals P ∧ i ∉ downClose b.2 ∧ j ∈ downClose b.2 then mu b else 0 := by
        simp only [lam]
        trans ∑ I ∈ properIdeals P, ∑ b ∈ allForbidBicliques P,
            if downClose b.2 = I ∧ i ∉ I ∧ j ∈ I then mu b else 0
        · refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hc : i ∉ I ∧ j ∈ I
          · rw [ite_eq_left hc, Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => by simp [hc]
          · rw [ite_eq_right hc]
            exact (Finset.sum_eq_zero fun b _ => by simp [hc]).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hI : downClose b.2 ∈ properIdeals P
          · rw [Finset.sum_eq_single (downClose b.2)]
            · simp [hI]
            · intro I _ hne; simp [hne.symm]
            · intro h; exact absurd hI h
          · simp only [hI, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero fun I hImem => ?_
            have hne : downClose b.2 ≠ I := fun heq => hI (heq ▸ hImem)
            simp [hne]
      rw [hfib]
      refine Finset.sum_le_sum fun b hb => ?_
      by_cases hmem : i ∈ b.1 ∧ j ∈ b.2
      · have hfb : IsForbidBiclique P b.1 b.2 := (Finset.mem_filter.mp hb).2
        have hj_in : j ∈ downClose b.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hmem.2, le_rfl⟩
        have hi_not : i ∉ downClose b.2 := by
          intro hi_in
          rcases (Finset.mem_filter.mp hi_in).2 with ⟨y, hy, hiy⟩
          exact hfb i hmem.1 y hy hiy
        have hlow : IsLowerSet (downClose b.2 : Set P) := by
          intro x y hxy hx
          simp only [Finset.mem_coe, downClose, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx with ⟨z, hz, hxz⟩
          exact ⟨z, hz, le_trans hxy hxz⟩
        have hprop : downClose b.2 ∈ properIdeals P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, ⟨j, hj_in⟩,
            fun hu => hi_not (hu ▸ Finset.mem_univ i)⟩
        simp [hmem, hprop, hi_not, hj_in]
      · simp only [hmem, ↓reduceIte]
        split_ifs
        · exact hmu.1 b hb
        · exact le_rfl
    have hsum_le : ∑ I ∈ properIdeals P, lam I ≤ ∑ b ∈ allForbidBicliques P, mu b := by
      have heq_sum : ∑ I ∈ properIdeals P, lam I =
          ∑ b ∈ allForbidBicliques P, if downClose b.2 ∈ properIdeals P then mu b else 0 := by
        simp only [lam]
        trans ∑ I ∈ properIdeals P, ∑ b ∈ allForbidBicliques P,
            if downClose b.2 = I then mu b else 0
        · refine Finset.sum_congr rfl fun I _ => by rw [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hI : downClose b.2 ∈ properIdeals P
          · rw [Finset.sum_eq_single (downClose b.2)]
            · simp [hI]
            · intro I _ hne; simp [hne.symm]
            · intro h; exact absurd hI h
          · simp only [hI, ↓reduceIte]
            refine Finset.sum_eq_zero fun I hImem => ?_
            have hne : downClose b.2 ≠ I := fun heq => hI (heq ▸ hImem)
            simp [hne]
      rw [heq_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      split_ifs
      · exact le_rfl
      · exact hmu.1 b hb
    exact le_trans (csInf_le hbdd1 ⟨lam, ⟨hlam_nn, hlam_cov⟩, rfl⟩) hsum_le
  · -- `fractionalBicliqueCover P ≤ dim2Star P`: every order-ideal cut `(Iᶜ, I)` is a forbidden biclique!
    apply le_csInf h1
    rintro v ⟨lam, hlam, rfl⟩
    let cutEmb : Finset P → Finset P × Finset P := fun I => (Iᶜ, I)
    have hcut_inj : Function.Injective cutEmb := fun I₁ I₂ h => congrArg Prod.snd h
    have hcut_mem : ∀ I ∈ properIdeals P, cutEmb I ∈ allForbidBicliques P := by
      intro I hI
      have hlow : IsLowerSet (I : Set P) := (Finset.mem_filter.mp hI).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb hle => ?_⟩
      exact (Finset.mem_compl.mp ha) (hlow hle hb)
    let mu : Finset P × Finset P → ℝ := fun b =>
      if b.1 = b.2ᶜ ∧ b.2 ∈ properIdeals P then lam b.2 else 0
    have hmu_nn : ∀ b ∈ allForbidBicliques P, 0 ≤ mu b := by
      intro b _
      simp only [mu]
      split_ifs with hc
      · exact hlam.1 b.2 hc.2
      · exact le_rfl
    have hsub_img : (properIdeals P).image cutEmb ⊆ allForbidBicliques P := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨I, hI, rfl⟩
      exact hcut_mem I hI
    have hmu_zero_outside : ∀ b ∈ allForbidBicliques P, b ∉ (properIdeals P).image cutEmb → mu b = 0 := by
      intro b _ hnot
      simp only [mu]
      split_ifs with hc
      · exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨b.2, hc.2, ?_⟩
        exact Prod.ext hc.1.symm rfl
      · rfl
    have hmu_cov : ∀ i j : P, ¬ i ≤ j →
        (1 : ℝ) ≤ ∑ b ∈ allForbidBicliques P, if i ∈ b.1 ∧ j ∈ b.2 then mu b else 0 := by
      intro i j hij
      refine le_trans (hlam.2 i j hij) ?_
      have hsum_eq : (∑ b ∈ allForbidBicliques P, if i ∈ b.1 ∧ j ∈ b.2 then mu b else 0) =
          ∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0 := by
        rw [← Finset.sum_subset hsub_img (fun b hb hnot => by simp [hmu_zero_outside b hb hnot])]
        rw [Finset.sum_image (fun I₁ _ I₂ _ h => hcut_inj h)]
        refine Finset.sum_congr rfl fun I hI => ?_
        simp [cutEmb, mu, hI]
      exact le_of_eq hsum_eq.symm
    have hsum_mu : ∑ b ∈ allForbidBicliques P, mu b = ∑ I ∈ properIdeals P, lam I := by
      rw [← Finset.sum_subset hsub_img hmu_zero_outside]
      rw [Finset.sum_image (fun I₁ _ I₂ _ h => hcut_inj h)]
      refine Finset.sum_congr rfl fun I hI => ?_
      simp [cutEmb, mu, hI]
    rw [← hsum_mu]
    exact csInf_le hbdd2 ⟨mu, ⟨hmu_nn, hmu_cov⟩, rfl⟩

/-- **Farkas / Hahn–Banach Separation Dichotomy for Order-Ideal Cuts**:
Whenever `F(P)` is nonempty and `c > 0`, EITHER there exists a fractional 2-realizer of total
weight `≤ c`, OR there exists a dual packing weight `W` of total weight strictly greater than `c`. -/
lemma farkas_primal_or_dual {P : Type*} [Fintype P] [PartialOrder P]
    (hF : (forbidPairs P).Nonempty) {c : ℝ} (hc : 0 < c) :
    (∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ ∑ I ∈ properIdeals P, lam I ≤ c) ∨
    (∃ W : P → P → ℝ, IsDualWeight P W ∧ c < ∑ i : P, ∑ j : P, W i j) := by
  let E := { p : P × P // ¬ p.1 ≤ p.2 }
  let S := { I : Finset P // I ∈ properIdeals P }
  have hS_ne : Nonempty S := by
    obtain ⟨⟨i₀, j₀⟩, hmem⟩ := hF
    have hij : ¬ i₀ ≤ j₀ := (Finset.mem_filter.mp hmem).2
    obtain ⟨I, hI, _, _⟩ := exists_properIdeal_separating hij
    exact ⟨⟨I, hI⟩⟩
  let v : S → (E → ℝ) := fun I e => if e.1.1 ∉ I.1 ∧ e.1.2 ∈ I.1 then 1 else 0
  let K : Set (E → ℝ) := convexHull ℝ (Set.range v)
  let N : Set (E → ℝ) := { z : E → ℝ | ∀ e : E, z e ≤ 0 }
  let D : Set (E → ℝ) := K + N
  have hK_comp : IsCompact K := (Set.finite_range v).isCompact_convexHull ℝ
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hN_closed : IsClosed N := by
    have hEq : N = ⋂ e : E, (fun z : E → ℝ => z e) ⁻¹' Set.Iic 0 := by
      ext z; simp [N]
    rw [hEq]
    exact isClosed_iInter fun e => isClosed_Iic.preimage (continuous_apply e)
  have hN_conv : Convex ℝ N := by
    intro x hx y hy a b ha hb _ e
    have h1 : a * x e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (hx e)
    have h2 : b * y e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hy e)
    change a * x e + b * y e ≤ 0
    linarith
  have hD_conv : Convex ℝ D := hK_conv.add hN_conv
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hlim
    have hchoose : ∀ n, ∃ k ∈ K, ∃ z ∈ N, k + z = u n := fun n => by
      rcases Set.mem_add.mp (hu n) with ⟨k, hk, z, hz, hkz⟩
      exact ⟨k, hk, z, hz, hkz⟩
    choose k hk z hz hkz using hchoose
    obtain ⟨k₀, hk₀, φ, hφ_mono, hk_lim⟩ := hK_comp.tendsto_subseq hk
    have hu_sub : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hz_eq : (z ∘ φ) = fun n => u (φ n) - k (φ n) := by
      funext n; simp [Function.comp, ← hkz (φ n)]
    have hz_lim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds (x - k₀)) := by
      rw [hz_eq]; exact hu_sub.sub hk_lim
    have hz₀ : x - k₀ ∈ N := hN_closed.mem_of_tendsto hz_lim (Filter.Eventually.of_forall fun n => hz (φ n))
    exact Set.mem_add.mpr ⟨k₀, hk₀, x - k₀, hz₀, add_sub_cancel k₀ x⟩
  let pc : E → ℝ := fun _ => c⁻¹
  by_cases hmem : pc ∈ D
  · left
    rcases Set.mem_add.mp hmem with ⟨y, hy, z, hz, hyz⟩
    obtain ⟨ι, _, w, a, hw₀, hw₁, ha, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hy
    choose idx hidx using ha
    let lam : Finset P → ℝ := fun I =>
      c * ∑ i ∈ Finset.univ.filter (fun i : ι => (idx i).1 = I), w i
    have hlam_nn : ∀ I ∈ properIdeals P, 0 ≤ lam I := fun I _ =>
      mul_nonneg hc.le (Finset.sum_nonneg fun i _ => hw₀ i)
    have hlam_sum : ∑ I ∈ properIdeals P, lam I = c := by
      simp only [lam, ← Finset.mul_sum]
      have hpart : (∑ I ∈ properIdeals P, ∑ i ∈ Finset.univ.filter (fun i : ι => (idx i).1 = I), w i) =
          ∑ i : ι, w i := by
        trans ∑ I ∈ properIdeals P, ∑ i : ι, if (idx i).1 = I then w i else 0
        · refine Finset.sum_congr rfl fun I _ => by rw [Finset.sum_filter]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (idx i).1]
          · simp
          · intro I _ hne; simp [hne.symm]
          · intro h; exact absurd (idx i).2 h
      rw [hpart, hw₁, mul_one]
    have hlam_cov : ∀ i j : P, ¬ i ≤ j →
        (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0 := by
      intro i j hij
      let e : E := ⟨(i, j), hij⟩
      have hcov_eq : (∑ I ∈ properIdeals P, if i ∉ I ∧ j ∈ I then lam I else 0) =
          c * (∑ k : ι, w k • a k) e := by
        simp only [lam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        trans ∑ I ∈ properIdeals P, ∑ k : ι,
            if (idx k).1 = I ∧ i ∉ I ∧ j ∈ I then c * w k else 0
        · refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hc' : i ∉ I ∧ j ∈ I
          · have hhc' : (i ∉ I ∧ j ∈ I) = True := eq_true hc'
            simp only [hhc', ↓reduceIte, and_true, Finset.sum_filter]
          · have hhc' : (i ∉ I ∧ j ∈ I) = False := eq_false hc'
            simp only [hhc', ↓reduceIte, and_false, Finset.sum_const_zero]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (idx k).1]
          · rw [← hidx k]
            simp only [v, e, true_and]
            split_ifs <;> ring
          · intro I _ hne; simp [hne.symm]
          · intro h; exact absurd (idx k).2 h
      rw [hcov_eq]
      have hye : (∑ k : ι, w k • a k) e + z e = c⁻¹ := congrFun hyz e
      have hze : z e ≤ 0 := hz e
      have hge : c⁻¹ ≤ (∑ k : ι, w k • a k) e := by linarith
      have hmul := mul_le_mul_of_nonneg_left hge hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at hmul
    exact ⟨lam, ⟨hlam_nn, hlam_cov⟩, hlam_sum.le⟩
  · right
    obtain ⟨f₀, u₀, hpc_lt, hfu_gt⟩ := geometric_hahn_banach_point_closed hD_conv hD_closed hmem
    let f : (E → ℝ) →L[ℝ] ℝ := -f₀
    let u : ℝ := -u₀
    have hfu_lt : ∀ b ∈ D, f b < u := fun b hb => neg_lt_neg (hfu_gt b hb)
    have hpc_gt : u < f pc := neg_lt_neg hpc_lt
    let coord : E → ℝ := fun e => f (Pi.single e 1)
    have hf_eq : ∀ x : E → ℝ, f x = ∑ e : E, x e * coord e := by
      intro x
      have hx : x = ∑ e : E, x e • Pi.single e (1 : ℝ) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]
    obtain ⟨I₀⟩ := hS_ne
    have hv_in_K : ∀ I : S, v I ∈ K := fun I => subset_convexHull ℝ (Set.range v) ⟨I, rfl⟩
    have hv_in_D : ∀ I : S, v I ∈ D := fun I =>
      Set.mem_add.mpr ⟨v I, hv_in_K I, 0, fun _ => le_rfl, add_zero _⟩
    have hcoord_nn : ∀ e : E, 0 ≤ coord e := by
      intro e
      by_contra hneg
      push Not at hneg
      let t : ℝ := (u - f (v I₀) + 1) / (-coord e)
      have hfu0 : f (v I₀) < u := hfu_lt (v I₀) (hv_in_D I₀)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have hz_mem : (-t) • Pi.single e (1 : ℝ) ∈ N := by
        intro e'
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have hx_mem : v I₀ + (-t) • Pi.single e (1 : ℝ) ∈ D :=
        Set.mem_add.mpr ⟨v I₀, hv_in_K I₀, _, hz_mem, rfl⟩
      have hlt := hfu_lt _ hx_mem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have ht_mul : (-t) * coord e = u - f (v I₀) + 1 := by
        simp only [t]
        have hne : coord e ≠ 0 := hneg.ne
        field_simp [hne]
      linarith
    have hu_pos : 0 < u := by
      have hlt := hfu_lt (v I₀) (hv_in_D I₀)
      have hnn : 0 ≤ f (v I₀) := by
        rw [hf_eq]
        refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (hcoord_nn e)
        simp only [v]; split_ifs <;> norm_num
      linarith
    let W : P → P → ℝ := fun i j => if h : ¬ i ≤ j then coord ⟨(i, j), h⟩ / u else 0
    have hW_nn : ∀ i j, 0 ≤ W i j := by
      intro i j
      by_cases h : ¬ i ≤ j
      · simp only [W, h]
        exact div_nonneg (hcoord_nn _) hu_pos.le
      · simp only [W, h]
        exact le_rfl
    have hW_zero : ∀ i j, i ≤ j → W i j = 0 := fun i j hle => by
      simp [W, hle]
    have hW_cut : ∀ I ∈ properIdeals P,
        ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then W i j else 0) ≤ 1 := by
      intro I hI
      have hI_low : IsLowerSet (I : Set P) := (Finset.mem_filter.mp hI).2.1
      have hsum_E : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W i j else 0) =
          f (v ⟨I, hI⟩) / u := by
        rw [hf_eq, div_eq_mul_inv, Finset.sum_mul]
        rw [← Finset.sum_product', Finset.univ_product_univ]
        have hprod_eq : (∑ p : P × P, if p.1 ∉ I ∧ p.2 ∈ I then W p.1 p.2 else 0) =
            ∑ e : E, v ⟨I, hI⟩ e * coord e * u⁻¹ := by
          have hsub : (Finset.univ.filter (fun p : P × P => ¬ p.1 ≤ p.2)) ⊆ Finset.univ :=
            Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun p _ hnot => by
            have hle : p.1 ≤ p.2 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              exact hnot
            simp [W, hle])]
          refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : E)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
          · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
          · intro p hp
            have hnotle : ¬ p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
            simp only [W, v, div_eq_mul_inv]
            rw [dite_eq_left hnotle]
            split_ifs <;> ring
        exact hprod_eq
      rw [hsum_E, div_le_one hu_pos]
      exact (hfu_lt (v ⟨I, hI⟩) (hv_in_D ⟨I, hI⟩)).le
    have hW_sum : c < ∑ i : P, ∑ j : P, W i j := by
      have hsum_E : ∑ i : P, ∑ j : P, W i j = (∑ e : E, coord e) / u := by
        rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_product', Finset.univ_product_univ]
        have hsub : (Finset.univ.filter (fun p : P × P => ¬ p.1 ≤ p.2)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun p _ hnot => by
          have hle : p.1 ≤ p.2 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            exact hnot
          simp [W, hle])]
        refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : E)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
        · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
        · intro p hp
          have hnotle : ¬ p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
          simp only [W, div_eq_mul_inv]
          rw [dite_eq_left hnotle]
      have hpc_eq : f pc = c⁻¹ * ∑ e : E, coord e := by
        rw [hf_eq, Finset.mul_sum]
      rw [hsum_E, lt_div_iff₀ hu_pos]
      have h1 : u < c⁻¹ * ∑ e : E, coord e := hpc_eq ▸ hpc_gt
      have h2 := mul_lt_mul_of_pos_left h1 hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2
    exact ⟨W, ⟨hW_nn, hW_zero, hW_cut⟩, hW_sum⟩

/-- Helper: primal fractional 2-realizer value set is nonempty and bounded below by `0`. -/
lemma dim2Star_set_nonempty_bddBelow (P : Type*) [Fintype P] [PartialOrder P] :
    { v : ℝ | ∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ v = ∑ I ∈ properIdeals P, lam I }.Nonempty ∧
    BddBelow { v : ℝ | ∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ v = ∑ I ∈ properIdeals P, lam I } := by
  refine ⟨⟨(properIdeals P).card, fun _ => 1, ⟨fun _ _ => zero_le_one, fun i j hij => ?_⟩, by simp⟩,
    ⟨0, by rintro _ ⟨lam, hlam, rfl⟩; exact Finset.sum_nonneg hlam.1⟩⟩
  obtain ⟨I, hI, hi, hj⟩ := exists_properIdeal_separating hij
  calc (1 : ℝ) = (if i ∉ I ∧ j ∈ I then (1 : ℝ) else 0) := by simp [hi, hj]
    _ ≤ ∑ J ∈ properIdeals P, if i ∉ J ∧ j ∈ J then (1 : ℝ) else 0 :=
      Finset.single_le_sum (f := fun J => if i ∉ J ∧ j ∈ J then (1 : ℝ) else 0)
        (fun J _ => by split_ifs <;> norm_num) hI

/-- Helper: dual packing weight value set is nonempty and bounded above by `|𝒪*(P)|`. -/
lemma dualPackingSup_set_nonempty_bddAbove (P : Type*) [Fintype P] [PartialOrder P] :
    { v : ℝ | ∃ W : P → P → ℝ, IsDualWeight P W ∧ v = ∑ i : P, ∑ j : P, W i j }.Nonempty ∧
    BddAbove { v : ℝ | ∃ W : P → P → ℝ, IsDualWeight P W ∧ v = ∑ i : P, ∑ j : P, W i j } := by
  refine ⟨⟨0, fun _ _ => 0, ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩, by simp⟩, ?_⟩
  obtain ⟨v₀, lam₀, hlam₀, rfl⟩ := (dim2Star_set_nonempty_bddBelow P).1
  refine ⟨∑ I ∈ properIdeals P, lam₀ I, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact (hs_l1_hyperreflexivity_weak_duality hlam₀).2.2 W hW

lemma dim2Star_le_of_realizer {P : Type*} [Fintype P] [PartialOrder P]
    {lam : Finset P → ℝ} (hlam : IsFrac2Realizer P lam) :
    dim2Star P ≤ ∑ I ∈ properIdeals P, lam I :=
  csInf_le (dim2Star_set_nonempty_bddBelow P).2 ⟨lam, hlam, rfl⟩

lemma le_dualPackingSup_of_dual {P : Type*} [Fintype P] [PartialOrder P]
    {W : P → P → ℝ} (hW : IsDualWeight P W) :
    ∑ i : P, ∑ j : P, W i j ≤ dualPackingSup P :=
  le_csSup (dualPackingSup_set_nonempty_bddAbove P).2 ⟨W, hW, rfl⟩

lemma dualPackingSup_le_dim2Star (P : Type*) [Fintype P] [PartialOrder P] :
    dualPackingSup P ≤ dim2Star P := by
  apply csSup_le (dualPackingSup_set_nonempty_bddAbove P).1
  rintro _ ⟨W, hW, rfl⟩
  apply le_csInf (dim2Star_set_nonempty_bddBelow P).1
  rintro _ ⟨lam, hlam, rfl⟩
  exact (hs_l1_hyperreflexivity_weak_duality hlam).2.2 W hW

lemma le_dim2Star_of_dual {P : Type*} [Fintype P] [PartialOrder P]
    {W : P → P → ℝ} (hW : IsDualWeight P W) :
    ∑ i : P, ∑ j : P, W i j ≤ dim2Star P :=
  le_trans (le_dualPackingSup_of_dual hW) (dualPackingSup_le_dim2Star P)

/-- **Exact Primal–Dual Equality Criterion**:
Any matched primal realizer `lam` and dual weight `W` of common value `v` certify `dim₂*(P) = v`. -/
lemma dim2Star_eq_of_primal_dual {P : Type*} [Fintype P] [PartialOrder P] {v : ℝ}
    {lam : Finset P → ℝ} (hlam : IsFrac2Realizer P lam) (hlam_val : ∑ I ∈ properIdeals P, lam I = v)
    {W : P → P → ℝ} (hW : IsDualWeight P W) (hW_val : ∑ i : P, ∑ j : P, W i j = v) :
    dim2Star P = v :=
  le_antisymm (hlam_val ▸ dim2Star_le_of_realizer hlam) (hW_val ▸ le_dim2Star_of_dual hW)

private lemma continuous_finset_sum_real {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Theorem 2c (UNCONDITIONAL Strong LP / Farkas Minimax Duality for EVERY Finite Poset `P`)**:
For EVERY finite poset `P`:
1. `hsHyperrefSq P = dim2Star P` (`κ_HS(P)² = dim₂*(P)`);
2. `l1Hyperref P = dim2Star P` (`κ_{ℓ¹}(P) = dim₂*(P)`);
3. `fractionalBicliqueCover P = dim2Star P` (`bc*(H(P)) = dim₂*(P)`);
4. `dualPackingSup P = dim2Star P`;
5. **Exact Primal Attainment**: `∃ lam*, IsFrac2Realizer P lam* ∧ ∑ I ∈ properIdeals P, lam* I = dim2Star P`;
6. **Exact Dual & Extremal Operator Attainment**: `∃ W*, IsDualWeight P W* ∧ ∑ i, ∑ j, W* i j = dim2Star P`,
   and whenever `F(P)` is nonempty, `T* i j := √(W* i j)` achieves `distToCSL_hsSq T* / beta_hsSq T* = dim2Star P`
   and `W*` achieves `distToCSL_l1 W* / beta_l1 W* = dim2Star P`. -/
theorem csl_hs_l1_strong_minimax_duality (P : Type*) [Fintype P] [PartialOrder P] :
    hsHyperrefSq P = dim2Star P ∧
    l1Hyperref P = dim2Star P ∧
    fractionalBicliqueCover P = dim2Star P ∧
    dualPackingSup P = dim2Star P ∧
    (∃ lam : Finset P → ℝ, IsFrac2Realizer P lam ∧ ∑ I ∈ properIdeals P, lam I = dim2Star P) ∧
    (∃ W : P → P → ℝ, IsDualWeight P W ∧ ∑ i : P, ∑ j : P, W i j = dim2Star P) ∧
    ((forbidPairs P).Nonempty →
      ∃ W : P → P → ℝ, IsDualWeight P W ∧ (∑ i : P, ∑ j : P, W i j = dim2Star P) ∧
        let T : Matrix P P ℝ := Matrix.of fun i j => Real.sqrt (W i j)
        let M : Matrix P P ℝ := Matrix.of W
        0 < beta_hsSq T ∧ distToCSL_hsSq T / beta_hsSq T = dim2Star P ∧
        0 < beta_l1 M ∧ distToCSL_l1 M / beta_l1 M = dim2Star P) := by
  have hbc : fractionalBicliqueCover P = dim2Star P := (dim2Star_eq_fractionalBicliqueCover P).symm
  by_cases hF : (forbidPairs P).Nonempty
  · -- Case 1: `F(P)` is nonempty (`dim2Star P ≥ 1 > 0`).
    have ⟨⟨i₀, j₀⟩, hmem₀⟩ := hF
    have hij₀ : ¬ i₀ ≤ j₀ := mem_forbidPairs_iff.mp hmem₀
    let W₀ : P → P → ℝ := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
    have hW₀ : IsDualWeight P W₀ := by
      refine ⟨fun i j => by simp only [W₀]; split_ifs <;> norm_num,
        fun i j hle => ?_,
        fun I _ => ?_⟩
      · simp only [W₀]
        split_ifs with h
        · exact absurd (h.1 ▸ h.2 ▸ hle) hij₀
        · rfl
      · have hsum : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W₀ i j else 0) =
            if i₀ ∉ I ∧ j₀ ∈ I then 1 else 0 := by
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [W₀]
            · intro j _ hj; simp [W₀, hj]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [W₀, hi]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hsum]; split_ifs <;> norm_num
    have hW₀_sum : ∑ i : P, ∑ j : P, W₀ i j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [W₀]
        · intro j _ hj; simp [W₀, hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro i _ hi; refine Finset.sum_eq_zero fun j _ => by simp [W₀, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hdual_ge1 : 1 ≤ dualPackingSup P := hW₀_sum ▸ le_dualPackingSup_of_dual hW₀
    -- Strong duality `dualPackingSup P = dim2Star P` via `farkas_primal_or_dual`!
    have hstrong : dualPackingSup P = dim2Star P := by
      apply le_antisymm (dualPackingSup_le_dim2Star P)
      by_contra hlt
      push Not at hlt
      let c : ℝ := (dualPackingSup P + dim2Star P) / 2
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      rcases farkas_primal_or_dual hF hc_pos with ⟨lam, hlam, hle⟩ | ⟨W, hW, hgt⟩
      · have := dim2Star_le_of_realizer hlam; dsimp only [c] at hle; linarith
      · have := le_dualPackingSup_of_dual hW; dsimp only [c] at hgt; linarith
    -- Exact primal attainment via compactness on `[0, dim2Star P + 1]^S`
    have hprimal_att : ∃ lam : Finset P → ℝ,
        IsFrac2Realizer P lam ∧ ∑ I ∈ properIdeals P, lam I = dim2Star P := by
      let S := { I : Finset P // I ∈ properIdeals P }
      let M : ℝ := dim2Star P + 1
      let Pset : Set (S → ℝ) :=
        { x : S → ℝ | (∀ I : S, 0 ≤ x I ∧ x I ≤ M) ∧
            (∀ i j : P, ¬ i ≤ j → 1 ≤ ∑ I : S, if i ∉ I.1 ∧ j ∈ I.1 then x I else 0) }
      have hP_ne : Pset.Nonempty := by
        have hlt : dim2Star P < M := by simp [M]
        obtain ⟨v, ⟨lam, hlam, rfl⟩, hv⟩ := exists_lt_of_csInf_lt (dim2Star_set_nonempty_bddBelow P).1 hlt
        refine ⟨fun I => lam I.1, fun I => ⟨hlam.1 I.1 I.2, ?_⟩, fun i j hij => ?_⟩
        · exact le_trans (Finset.single_le_sum hlam.1 I.2) hv.le
        · refine le_trans (hlam.2 i j hij) (le_of_eq ?_)
          exact (Finset.sum_attach (properIdeals P) (fun I => if i ∉ I ∧ j ∈ I then lam I else 0)).symm
      have hP_comp : IsCompact Pset := by
        have hbox : IsCompact (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) M) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hclosed : IsClosed Pset := by
          have h1 : IsClosed (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) M) := hbox.isClosed
          have h2 : IsClosed { x : S → ℝ | ∀ i j : P, ¬ i ≤ j →
              1 ≤ ∑ I : S, if i ∉ I.1 ∧ j ∈ I.1 then x I else 0 } := by
            have hEq : { x : S → ℝ | ∀ i j : P, ¬ i ≤ j →
                1 ≤ ∑ I : S, if i ∉ I.1 ∧ j ∈ I.1 then x I else 0 } =
                ⋂ (i : P) (j : P) (_ : ¬ i ≤ j),
                  (fun x : S → ℝ => ∑ I : S, if i ∉ I.1 ∧ j ∈ I.1 then x I else 0) ⁻¹' Set.Ici 1 := by
              ext x; simp
            rw [hEq]
            refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
            refine isClosed_Ici.preimage (continuous_finset_sum_real Finset.univ
              (fun (I : S) (x : S → ℝ) => if i ∉ I.1 ∧ j ∈ I.1 then x I else 0) fun I _ => ?_)
            by_cases hc : i ∉ I.1 ∧ j ∈ I.1
            · simp only [hc]; exact continuous_apply I
            · simp only [hc]; exact continuous_const
          have hEq : Pset = (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) M) ∩
              { x : S → ℝ | ∀ i j : P, ¬ i ≤ j →
                1 ≤ ∑ I : S, if i ∉ I.1 ∧ j ∈ I.1 then x I else 0 } := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
              Set.mem_ofPred_eq, Pset]
          rw [hEq]
          exact h1.inter h2
        exact hbox.of_isClosed_subset hclosed (fun x hx I _ => hx.1 I)
      have hcont : ContinuousOn (fun x : S → ℝ => ∑ I : S, x I) Pset :=
        (continuous_finset_sum_real Finset.univ (fun (I : S) (x : S → ℝ) => x I)
          fun I _ => continuous_apply I).continuousOn
      obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := hP_comp.exists_isMinOn hP_ne hcont
      let lam : Finset P → ℝ := fun I => if h : I ∈ properIdeals P then xstar ⟨I, h⟩ else 0
      have hlam_sum : ∑ I ∈ properIdeals P, lam I = ∑ I : S, xstar I := by
        rw [← Finset.sum_attach (properIdeals P) lam]
        refine Finset.sum_congr rfl fun I _ => by simp [lam, I.2]
      have hlam : IsFrac2Realizer P lam := by
        refine ⟨fun I hI => by simp [lam, hI, (hxstar_mem.1 ⟨I, hI⟩).1], fun i j hij => ?_⟩
        refine le_trans (hxstar_mem.2 i j hij) (le_of_eq ?_)
        rw [← Finset.sum_attach (properIdeals P) (fun I => if i ∉ I ∧ j ∈ I then lam I else 0)]
        refine Finset.sum_congr rfl fun I _ => by simp [lam, I.2]
      refine ⟨lam, hlam, le_antisymm ?_ (dim2Star_le_of_realizer hlam)⟩
      rw [hlam_sum]
      by_contra hgt
      push Not at hgt
      have hmin_lt : dim2Star P < min (∑ I : S, xstar I) M :=
        lt_min hgt (by simp [M])
      obtain ⟨v, ⟨lam', hlam', rfl⟩, hv⟩ :=
        exists_lt_of_csInf_lt (dim2Star_set_nonempty_bddBelow P).1 hmin_lt
      have hv_lt_M : ∑ I ∈ properIdeals P, lam' I < M := lt_of_lt_of_le hv (min_le_right _ _)
      have hv_lt_x : ∑ I ∈ properIdeals P, lam' I < ∑ I : S, xstar I := lt_of_lt_of_le hv (min_le_left _ _)
      let x' : S → ℝ := fun I => lam' I.1
      have hx'_mem : x' ∈ Pset := by
        refine ⟨fun I => ⟨hlam'.1 I.1 I.2, le_trans (Finset.single_le_sum hlam'.1 I.2) hv_lt_M.le⟩,
          fun i j hij => ?_⟩
        refine le_trans (hlam'.2 i j hij) (le_of_eq ?_)
        exact (Finset.sum_attach (properIdeals P) (fun I => if i ∉ I ∧ j ∈ I then lam' I else 0)).symm
      have hx'_ge : ∑ I : S, xstar I ≤ ∑ I : S, x' I := hxstar_min hx'_mem
      have hx'_sum : ∑ I : S, x' I = ∑ I ∈ properIdeals P, lam' I :=
        Finset.sum_attach (properIdeals P) lam'
      linarith
    -- Exact dual attainment via compactness on `[0, 1]^(P × P)`
    have hdual_att : ∃ W : P → P → ℝ, IsDualWeight P W ∧ ∑ i : P, ∑ j : P, W i j = dim2Star P := by
      let Dset : Set (P × P → ℝ) :=
        { w : P × P → ℝ | (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧
            (∀ p : P × P, p.1 ≤ p.2 → w p = 0) ∧
            (∀ I ∈ properIdeals P, ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then w (i, j) else 0) ≤ 1) }
      have hD_ne : Dset.Nonempty :=
        ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun _ _ => by simp⟩
      have hD_comp : IsCompact Dset := by
        have hbox : IsCompact (Set.pi Set.univ fun _ : P × P => Set.Icc (0 : ℝ) 1) :=
          isCompact_univ_pi fun _ => isCompact_Icc
        have hclosed : IsClosed Dset := by
          have h1 : IsClosed (Set.pi Set.univ fun _ : P × P => Set.Icc (0 : ℝ) 1) := hbox.isClosed
          have h2 : IsClosed { w : P × P → ℝ | ∀ p : P × P, p.1 ≤ p.2 → w p = 0 } := by
            have hEq : { w : P × P → ℝ | ∀ p : P × P, p.1 ≤ p.2 → w p = 0 } =
                ⋂ (p : P × P) (_ : p.1 ≤ p.2), (fun w : P × P → ℝ => w p) ⁻¹' {0} := by
              ext w; simp
            rw [hEq]
            exact isClosed_iInter fun p => isClosed_iInter fun _ =>
              isClosed_singleton.preimage (continuous_apply p)
          have h3 : IsClosed { w : P × P → ℝ | ∀ I ∈ properIdeals P,
              ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then w (i, j) else 0) ≤ 1 } := by
            have hEq : { w : P × P → ℝ | ∀ I ∈ properIdeals P,
                ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then w (i, j) else 0) ≤ 1 } =
                ⋂ (I : Finset P) (_ : I ∈ properIdeals P),
                  (fun w : P × P → ℝ => ∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then w (i, j) else 0) ⁻¹'
                    Set.Iic 1 := by
              ext w; simp
            rw [hEq]
            refine isClosed_iInter fun I => isClosed_iInter fun _ =>
              isClosed_Iic.preimage (continuous_finset_sum_real Finset.univ
                (fun (i : P) (w : P × P → ℝ) => ∑ j : P, if i ∉ I ∧ j ∈ I then w (i, j) else 0) fun i _ =>
                continuous_finset_sum_real Finset.univ
                  (fun (j : P) (w : P × P → ℝ) => if i ∉ I ∧ j ∈ I then w (i, j) else 0) fun j _ => ?_)
            by_cases hc : i ∉ I ∧ j ∈ I
            · simp only [hc]; exact continuous_apply (i, j)
            · simp only [hc]; exact continuous_const
          have hEq : Dset = (Set.pi Set.univ fun _ : P × P => Set.Icc (0 : ℝ) 1) ∩
              { w : P × P → ℝ | ∀ p : P × P, p.1 ≤ p.2 → w p = 0 } ∩
              { w : P × P → ℝ | ∀ I ∈ properIdeals P,
                ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then w (i, j) else 0) ≤ 1 } := by
            ext w
            simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
              Set.mem_ofPred_eq, Dset, and_assoc]
          rw [hEq]
          exact (h1.inter h2).inter h3
        exact hbox.of_isClosed_subset hclosed (fun w hw p _ => hw.1 p)
      have hcont : ContinuousOn (fun w : P × P → ℝ => ∑ i : P, ∑ j : P, w (i, j)) Dset :=
        (continuous_finset_sum_real Finset.univ (fun (i : P) (w : P × P → ℝ) => ∑ j : P, w (i, j)) fun i _ =>
          continuous_finset_sum_real Finset.univ (fun (j : P) (w : P × P → ℝ) => w (i, j))
            fun j _ => continuous_apply (i, j)).continuousOn
      obtain ⟨wstar, hwstar_mem, hwstar_max⟩ := hD_comp.exists_isMaxOn hD_ne hcont
      let W : P → P → ℝ := fun i j => wstar (i, j)
      have hW : IsDualWeight P W :=
        ⟨fun i j => (hwstar_mem.1 (i, j)).1, fun i j hle => hwstar_mem.2.1 (i, j) hle,
          hwstar_mem.2.2⟩
      refine ⟨W, hW, le_antisymm (le_dim2Star_of_dual hW) ?_⟩
      rw [← hstrong]
      apply csSup_le (dualPackingSup_set_nonempty_bddAbove P).1
      rintro _ ⟨W', hW', rfl⟩
      let w' : P × P → ℝ := fun p => W' p.1 p.2
      have hw'_mem : w' ∈ Dset := by
        refine ⟨fun p => ⟨hW'.1 p.1 p.2, ?_⟩, fun p hle => hW'.2.1 p.1 p.2 hle, hW'.2.2⟩
        by_cases hle : p.1 ≤ p.2
        · simp [w', hW'.2.1 p.1 p.2 hle]
        · obtain ⟨I, hI, hi, hj⟩ := exists_properIdeal_separating hle
          have h1 : W' p.1 p.2 = if p.1 ∉ I ∧ p.2 ∈ I then W' p.1 p.2 else 0 := by simp [hi, hj]
          have h2 : (if p.1 ∉ I ∧ p.2 ∈ I then W' p.1 p.2 else 0) ≤
              ∑ j : P, (if p.1 ∉ I ∧ j ∈ I then W' p.1 j else 0) :=
            Finset.single_le_sum (f := fun j => if p.1 ∉ I ∧ j ∈ I then W' p.1 j else 0)
              (fun j _ => by split_ifs <;> [exact hW'.1 _ _; exact le_rfl]) (Finset.mem_univ p.2)
          have h3 : (∑ j : P, if p.1 ∉ I ∧ j ∈ I then W' p.1 j else 0) ≤
              ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then W' i j else 0) :=
            Finset.single_le_sum (f := fun i => ∑ j : P, if i ∉ I ∧ j ∈ I then W' i j else 0)
              (fun i _ => Finset.sum_nonneg fun j _ => by
                split_ifs <;> [exact hW'.1 _ _; exact le_rfl]) (Finset.mem_univ p.1)
          calc w' p = W' p.1 p.2 := rfl
            _ = (if p.1 ∉ I ∧ p.2 ∈ I then W' p.1 p.2 else 0) := h1
            _ ≤ ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then W' i j else 0) := le_trans h2 h3
            _ ≤ 1 := hW'.2.2 I hI
      exact hwstar_max hw'_mem
    obtain ⟨lamstar, hlamstar, hlamstar_val⟩ := hprimal_att
    obtain ⟨Wstar, hWstar, hWstar_val⟩ := hdual_att
    -- Construct the exact HS extremal matrix `T*(i, j) = √(W*(i, j))`!
    let Tstar : Matrix P P ℝ := Matrix.of fun i j => Real.sqrt (Wstar i j)
    have hTstar_dist : distToCSL_hsSq Tstar = dim2Star P := by
      rw [distToCSL_hsSq_eq, ← hWstar_val]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : i ≤ j
      · simp [hle, hWstar.2.1 i j hle]
      · simp [hle, Tstar, Real.sq_sqrt (hWstar.1 i j)]
    have hTstar_beta_le1 : beta_hsSq Tstar ≤ 1 := by
      apply finsetMax0_le zero_le_one
      intro I hI
      rw [hsNormSq_compress]
      by_cases hne : I.Nonempty
      · by_cases hu : I ≠ Finset.univ
        · have hI_prop : I ∈ properIdeals P :=
            mem_properIdeals_iff.mpr ⟨mem_allIdeals_iff.mp hI, hne, hu⟩
          have heq : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (Tstar i j) ^ 2 else 0) =
              ∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then Wstar i j else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> [exact Real.sq_sqrt (hWstar.1 i j); rfl]
          rw [heq]
          exact hWstar.2.2 I hI_prop
        · push Not at hu
          have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (Tstar i j) ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hu]
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (Tstar i j) ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hne]
        linarith
    have hTstar_beta_pos : 0 < beta_hsSq Tstar := by
      have hweak := (hs_l1_hyperreflexivity_weak_duality hlamstar).1 Tstar
      rw [hTstar_dist, hlamstar_val] at hweak
      have hdim_pos : 0 < dim2Star P := by linarith
      have hbeta_nn : 0 ≤ beta_hsSq Tstar :=
        finsetMax0_nonneg fun I _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      by_contra hle
      push Not at hle
      have h0 : beta_hsSq Tstar = 0 := le_antisymm hle hbeta_nn
      rw [h0, mul_zero] at hweak
      linarith
    have hTstar_ratio : distToCSL_hsSq Tstar / beta_hsSq Tstar = dim2Star P := by
      have hle : distToCSL_hsSq Tstar / beta_hsSq Tstar ≤ dim2Star P := by
        rw [div_le_iff₀ hTstar_beta_pos, ← hlamstar_val]
        exact (hs_l1_hyperreflexivity_weak_duality hlamstar).1 Tstar
      have hge : dim2Star P ≤ distToCSL_hsSq Tstar / beta_hsSq Tstar := by
        rw [le_div_iff₀ hTstar_beta_pos, hTstar_dist]
        have hdim_pos : 0 < dim2Star P := by linarith
        nlinarith
      exact le_antisymm hle hge
    -- Same for `ℓ¹` using `Mstar := Matrix.of Wstar` directly as the matrix!
    let Mstar : Matrix P P ℝ := Matrix.of Wstar
    have hWstar_l1_dist : distToCSL_l1 Mstar = dim2Star P := by
      rw [distToCSL_l1_eq, ← hWstar_val]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hle : i ≤ j
      · simp [hle, hWstar.2.1 i j hle]
      · simp [Mstar, hle, abs_of_nonneg (hWstar.1 i j)]
    have hWstar_l1_beta_le1 : beta_l1 Mstar ≤ 1 := by
      apply finsetMax0_le zero_le_one
      intro I hI
      rw [entryL1Norm_compress]
      by_cases hne : I.Nonempty
      · by_cases hu : I ≠ Finset.univ
        · have hI_prop : I ∈ properIdeals P :=
            mem_properIdeals_iff.mpr ⟨mem_allIdeals_iff.mp hI, hne, hu⟩
          have heq : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then |Mstar i j| else 0) =
              ∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then Wstar i j else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> [exact abs_of_nonneg (hWstar.1 i j); rfl]
          rw [heq]
          exact hWstar.2.2 I hI_prop
        · push Not at hu
          have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then |Mstar i j| else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hu]
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then |Mstar i j| else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hne]
        linarith
    have hWstar_l1_beta_pos : 0 < beta_l1 Mstar := by
      have hweak := (hs_l1_hyperreflexivity_weak_duality hlamstar).2.1 Mstar
      rw [hWstar_l1_dist, hlamstar_val] at hweak
      have hdim_pos : 0 < dim2Star P := by linarith
      have hbeta_nn : 0 ≤ beta_l1 Mstar :=
        finsetMax0_nonneg fun I _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      by_contra hle
      push Not at hle
      have h0 : beta_l1 Mstar = 0 := le_antisymm hle hbeta_nn
      rw [h0, mul_zero] at hweak
      linarith
    have hWstar_l1_ratio : distToCSL_l1 Mstar / beta_l1 Mstar = dim2Star P := by
      have hle : distToCSL_l1 Mstar / beta_l1 Mstar ≤ dim2Star P := by
        rw [div_le_iff₀ hWstar_l1_beta_pos, ← hlamstar_val]
        exact (hs_l1_hyperreflexivity_weak_duality hlamstar).2.1 Mstar
      have hge : dim2Star P ≤ distToCSL_l1 Mstar / beta_l1 Mstar := by
        rw [le_div_iff₀ hWstar_l1_beta_pos, hWstar_l1_dist]
        have hdim_pos : 0 < dim2Star P := by linarith
        nlinarith
      exact le_antisymm hle hge
    have hhs_eq : hsHyperrefSq P = dim2Star P := by
      simp only [hsHyperrefSq, hF, ↓reduceIte]
      have hne_s : { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_hsSq T ∧ r = distToCSL_hsSq T / beta_hsSq T }.Nonempty :=
        ⟨dim2Star P, Tstar, hTstar_beta_pos, hTstar_ratio.symm⟩
      have hbdd_s : BddAbove { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_hsSq T ∧ r = distToCSL_hsSq T / beta_hsSq T } := by
        refine ⟨dim2Star P, ?_⟩
        rintro _ ⟨T, hpos, rfl⟩
        rw [div_le_iff₀ hpos, ← hlamstar_val]
        exact (hs_l1_hyperreflexivity_weak_duality hlamstar).1 T
      exact le_antisymm (csSup_le hne_s fun r ⟨T, hpos, hr⟩ => by
          rw [hr, div_le_iff₀ hpos, ← hlamstar_val]
          exact (hs_l1_hyperreflexivity_weak_duality hlamstar).1 T)
        (le_csSup hbdd_s ⟨Tstar, hTstar_beta_pos, hTstar_ratio.symm⟩)
    have hl1_eq : l1Hyperref P = dim2Star P := by
      simp only [l1Hyperref, hF, ↓reduceIte]
      have hne_s : { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_l1 T ∧ r = distToCSL_l1 T / beta_l1 T }.Nonempty :=
        ⟨dim2Star P, Mstar, hWstar_l1_beta_pos, hWstar_l1_ratio.symm⟩
      have hbdd_s : BddAbove { r : ℝ | ∃ T : Matrix P P ℝ, 0 < beta_l1 T ∧ r = distToCSL_l1 T / beta_l1 T } := by
        refine ⟨dim2Star P, ?_⟩
        rintro _ ⟨T, hpos, rfl⟩
        rw [div_le_iff₀ hpos, ← hlamstar_val]
        exact (hs_l1_hyperreflexivity_weak_duality hlamstar).2.1 T
      exact le_antisymm (csSup_le hne_s fun r ⟨T, hpos, hr⟩ => by
          rw [hr, div_le_iff₀ hpos, ← hlamstar_val]
          exact (hs_l1_hyperreflexivity_weak_duality hlamstar).2.1 T)
        (le_csSup hbdd_s ⟨Mstar, hWstar_l1_beta_pos, hWstar_l1_ratio.symm⟩)
    exact ⟨hhs_eq, hl1_eq, hbc, hstrong, ⟨lamstar, hlamstar, hlamstar_val⟩,
      ⟨Wstar, hWstar, hWstar_val⟩,
      fun _ => ⟨Wstar, hWstar, hWstar_val, hTstar_beta_pos, hTstar_ratio,
        hWstar_l1_beta_pos, hWstar_l1_ratio⟩⟩
  · -- Case 2: `F(P) = ∅` (`∀ i j, i ≤ j`, so `|P| ≤ 1`): every invariant is `0`!
    have hall_le : ∀ i j : P, i ≤ j := by
      intro i j
      by_contra h
      exact hF ⟨(i, j), mem_forbidPairs_iff.mpr h⟩
    have hlam0 : IsFrac2Realizer P (0 : Finset P → ℝ) :=
      ⟨fun _ _ => le_rfl, fun i j hij => absurd (hall_le i j) hij⟩
    have hW0 : IsDualWeight P (0 : P → P → ℝ) :=
      ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
    have hdim0 : dim2Star P = 0 := dim2Star_eq_of_primal_dual hlam0 (by simp) hW0 (by simp)
    have hdual0 : dualPackingSup P = 0 :=
      le_antisymm (hdim0 ▸ dualPackingSup_le_dim2Star P) (by simpa using le_dualPackingSup_of_dual hW0)
    refine ⟨by simp [hsHyperrefSq, hF, hdim0], by simp [l1Hyperref, hF, hdim0],
      hbc, by rw [hdual0, hdim0], ⟨0, hlam0, by simp [hdim0]⟩,
      ⟨0, hW0, by simp [hdim0]⟩, fun h => absurd h hF⟩

private lemma dim2Star_le_of_orderIso {A B : Type*} [Fintype A] [PartialOrder A]
    [Fintype B] [PartialOrder B] (f : A ≃o B) : dim2Star A ≤ dim2Star B := by
  obtain ⟨lamB, hlamB, hlamB_val⟩ := (csl_hs_l1_strong_minimax_duality B).2.2.2.2.1
  let mapI : Finset A → Finset B := fun I => I.map f.toEquiv.toEmbedding
  let lamA : Finset A → ℝ := fun I => lamB (mapI I)
  have hmap_mem : ∀ I ∈ properIdeals A, mapI I ∈ properIdeals B := by
    intro I hI
    rcases mem_properIdeals_iff.mp hI with ⟨hlow, ⟨a₀, ha₀⟩, hne_u⟩
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨f a₀, Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩⟩, ?_⟩
    · intro x y hxy hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨f.symm y, ?_, f.apply_symm_apply y⟩)
      have hle' : f.symm y ≤ a := by
        rw [← f.le_iff_le, f.apply_symm_apply]; exact hxy
      exact hlow hle' ha
    · intro hu
      apply hne_u
      ext a; simp only [Finset.mem_univ, iff_true]
      have : f a ∈ mapI I := hu ▸ Finset.mem_univ (f a)
      rcases Finset.mem_map.mp this with ⟨a', ha', heq⟩
      exact f.injective heq ▸ ha'
  have hmap_inj : Function.Injective mapI := fun I₁ I₂ h => by
    ext a
    have := Finset.ext_iff.mp h (f a)
    simpa [mapI] using this
  have hbij : (properIdeals A).image mapI = properIdeals B := by
    ext J
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact hmap_mem I hI
    · intro hJ
      let I := J.map f.symm.toEquiv.toEmbedding
      have hI_eq : mapI I = J := by ext b; simp [mapI, I]
      have hI_mem : I ∈ properIdeals A := by
        rcases mem_properIdeals_iff.mp hJ with ⟨hlow, ⟨b₀, hb₀⟩, hne_u⟩
        refine mem_properIdeals_iff.mpr ⟨?_,
          ⟨f.symm b₀, Finset.mem_map.mpr ⟨b₀, hb₀, rfl⟩⟩, ?_⟩
        · intro x y hxy hx
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨b, hb, rfl⟩
          refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨f y, ?_, f.symm_apply_apply y⟩)
          have hle' : f y ≤ b := by
            rw [← f.symm.le_iff_le, f.symm_apply_apply]; exact hxy
          exact hlow hle' hb
        · intro hu
          apply hne_u
          ext b; simp only [Finset.mem_univ, iff_true]
          have : f.symm b ∈ I := hu ▸ Finset.mem_univ (f.symm b)
          rcases Finset.mem_map.mp this with ⟨b', hb', heq⟩
          exact f.symm.injective heq ▸ hb'
      exact ⟨I, hI_mem, hI_eq⟩
  have hlamA : IsFrac2Realizer A lamA := by
    refine ⟨fun I hI => hlamB.1 (mapI I) (hmap_mem I hI), fun i j hij => ?_⟩
    have hfij : ¬ f i ≤ f j := fun h => hij (f.le_iff_le.mp h)
    refine le_trans (hlamB.2 (f i) (f j) hfij) (le_of_eq ?_)
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => hmap_inj h)]
    refine Finset.sum_congr rfl fun I _ => by simp [lamA, mapI]
  have hsum_eq : ∑ I ∈ properIdeals A, lamA I = ∑ J ∈ properIdeals B, lamB J := by
    rw [← hbij, Finset.sum_image (fun _ _ _ _ h => hmap_inj h)]
  rw [← hlamB_val, ← hsum_eq]
  exact dim2Star_le_of_realizer hlamA

/-- Order-isomorphism invariance of `dim2Star`: `P ≃o Q → dim₂*(P) = dim₂*(Q)`. -/
theorem dim2Star_congr {P Q : Type*} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]
    (e : P ≃o Q) : dim2Star P = dim2Star Q :=
  le_antisymm (dim2Star_le_of_orderIso e) (dim2Star_le_of_orderIso e.symm)

end MinimaxDuality

/-! ## Section 4: Theorems 3 & 4 — Chains `C_n` (Nest Algebras), Antichains `A_n` (Diagonal Algebras),
and Exact Nest–Diagonal Norm Inversion -/

section ChainsAndAntichains

/-- **Theorem 3 (Chains `C_n` / Upper-Triangular Nest Algebras `𝒯_n`)**:
For EVERY `n ≥ 1`, `dim₂*(C_n) = κ_HS(𝒯_n)² = κ_{ℓ¹}(𝒯_n) = n - 1` (growing linearly to `∞`,
inverting Arveson's uniform operator-norm constant `κ_2(𝒯_n) = 1`). -/
theorem csl_chain_hs_exact (n : ℕ) (hn : 1 ≤ n) :
    dim2Star (Fin n) = (n - 1 : ℝ) ∧
    hsHyperrefSq (Fin n) = (n - 1 : ℝ) ∧
    l1Hyperref (Fin n) = (n - 1 : ℝ) := by
  have hstrong := csl_hs_l1_strong_minimax_duality (Fin n)
  suffices hdim : dim2Star (Fin n) = (n - 1 : ℝ) by
    exact ⟨hdim, hstrong.1.trans hdim, hstrong.2.1.trans hdim⟩
  -- Primal: weight `1` on each of the `n - 1` prefix ideals `I_k = {x : x.val ≤ k}` (`k < n - 1`).
  let prefIdeal : Fin (n - 1) → Finset (Fin n) :=
    fun k => Finset.univ.filter (fun x : Fin n => x.val ≤ k.val)
  have hpref_mem : ∀ k : Fin (n - 1), prefIdeal k ∈ properIdeals (Fin n) := by
    intro k
    have hk := k.isLt
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨⟨0, by omega⟩, by simp [prefIdeal]⟩, ?_⟩
    · intro a b hab ha
      simp only [Finset.mem_coe, prefIdeal, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact le_trans hab ha
    · intro hu
      have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ prefIdeal k := hu ▸ Finset.mem_univ _
      simp only [prefIdeal, Finset.mem_filter, Finset.mem_univ, true_and] at hlast
      omega
  have hpref_inj : Function.Injective prefIdeal := by
    intro k₁ k₂ heq
    have h1 := k₁.isLt; have h2 := k₂.isLt
    have hle1 : k₁.val ≤ k₂.val := by
      have hm : (⟨k₁.val, by omega⟩ : Fin n) ∈ prefIdeal k₁ := by simp [prefIdeal]
      rw [heq] at hm; simpa [prefIdeal] using hm
    have hle2 : k₂.val ≤ k₁.val := by
      have hm : (⟨k₂.val, by omega⟩ : Fin n) ∈ prefIdeal k₂ := by simp [prefIdeal]
      rw [← heq] at hm; simpa [prefIdeal] using hm
    exact Fin.ext (by omega)
  let lam : Finset (Fin n) → ℝ := fun I => if I ∈ Finset.univ.image prefIdeal then 1 else 0
  have hlam : IsFrac2Realizer (Fin n) lam := by
    refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun i j hij => ?_⟩
    have hjlt : j.val < i.val := by
      have : ¬ i.val ≤ j.val := hij; omega
    have hj_lt_nm1 : j.val < n - 1 := by have := i.isLt; omega
    let k : Fin (n - 1) := ⟨j.val, hj_lt_nm1⟩
    have hIk : prefIdeal k ∈ properIdeals (Fin n) := hpref_mem k
    have hi_not : i ∉ prefIdeal k := by simp [prefIdeal, k]; omega
    have hj_in : j ∈ prefIdeal k := by simp [prefIdeal, k]
    have hlam_k : lam (prefIdeal k) = 1 := by simp [lam]
    have h1 : (1 : ℝ) = if i ∉ prefIdeal k ∧ j ∈ prefIdeal k then lam (prefIdeal k) else 0 := by
      simp [hi_not, hj_in, hlam_k]
    have hle_sum : (if i ∉ prefIdeal k ∧ j ∈ prefIdeal k then lam (prefIdeal k) else 0) ≤
        ∑ I ∈ properIdeals (Fin n), if i ∉ I ∧ j ∈ I then lam I else 0 := by
      refine Finset.single_le_sum (f := fun I => if i ∉ I ∧ j ∈ I then lam I else 0) (fun I _ => ?_) hIk
      split_ifs
      · simp only [lam]; split_ifs <;> norm_num
      · exact le_rfl
    convert h1.le.trans hle_sum
  have hlam_val : ∑ I ∈ properIdeals (Fin n), lam I = (n - 1 : ℝ) := by
    have hsub : Finset.univ.image prefIdeal ⊆ properIdeals (Fin n) := by
      intro I hI; rcases Finset.mem_image.mp hI with ⟨k, _, rfl⟩; exact hpref_mem k
    rw [← Finset.sum_subset hsub (fun I _ hnot => by simp only [lam, hnot, ↓reduceIte])]
    rw [Finset.sum_image (fun _ _ _ _ h => hpref_inj h)]
    have h1 : ∑ k : Fin (n - 1), lam (prefIdeal k) = ∑ _k : Fin (n - 1), (1 : ℝ) :=
      Finset.sum_congr rfl fun k _ => by simp [lam]
    rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
  -- Dual: weight `1` on the `n - 1` immediate subdiagonal pairs `(k + 1, k)`.
  let W : Fin n → Fin n → ℝ := fun i j => if i.val = j.val + 1 then 1 else 0
  have hW : IsDualWeight (Fin n) W := by
    refine ⟨fun _ _ => by simp only [W]; split_ifs <;> norm_num,
      fun i j hle => by
        simp only [W]; split_ifs with h
        · have : i.val ≤ j.val := hle; omega
        · rfl,
      fun I hI => ?_⟩
    have hlow : IsLowerSet (I : Set (Fin n)) := (mem_properIdeals_iff.mp hI).1
    -- At most ONE subdiagonal pair `(k + 1, k)` can cross any lower set `I`!
    have huniq : ∀ j₁ j₂ : Fin n,
        (∃ i₁ : Fin n, i₁ ∉ I ∧ j₁ ∈ I ∧ i₁.val = j₁.val + 1) →
        (∃ i₂ : Fin n, i₂ ∉ I ∧ j₂ ∈ I ∧ i₂.val = j₂.val + 1) → j₁ = j₂ := by
      rintro j₁ j₂ ⟨i₁, hi₁, hj₁, heq₁⟩ ⟨i₂, hi₂, hj₂, heq₂⟩
      by_contra hne
      have hval_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hle : i₁ ≤ j₂ := Fin.le_def.mpr (by omega)
        exact hi₁ (hlow hle hj₂)
      · have hle : i₂ ≤ j₁ := Fin.le_def.mpr (by omega)
        exact hi₂ (hlow hle hj₁)
    by_cases hex : ∃ j₀ : Fin n, ∃ i₀ : Fin n, i₀ ∉ I ∧ j₀ ∈ I ∧ i₀.val = j₀.val + 1
    · obtain ⟨j₀, i₀, hi₀, hj₀, heq₀⟩ := hex
      have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∈ I then W i j else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [W, hi₀, hj₀, heq₀]
          · intro j _ hj; simp only [W]; split_ifs with h1 h2
            · exfalso; exact hj (Fin.ext (by omega))
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [W]; split_ifs with h1 h2
          · exfalso
            have hj_eq : j = j₀ := huniq j j₀ ⟨i, h1.1, h1.2, h2⟩ ⟨i₀, hi₀, hj₀, heq₀⟩
            exact hi (Fin.ext (by rw [h2, hj_eq, heq₀]))
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ i₀) h
      convert hsum_eq.le
    · have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, if i ∉ I ∧ j ∈ I then W i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp only [W]; split_ifs with h1 h2
        · exact absurd ⟨j, i, h1.1, h1.2, h2⟩ hex
        · rfl
        · rfl
      convert (hsum_eq.le.trans zero_le_one)
  have hW_val : ∑ i : Fin n, ∑ j : Fin n, W i j = (n - 1 : ℝ) := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, W i j) = if 0 < i.val then 1 else 0 := by
      intro i
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceIte]
        let j₀ : Fin n := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · simp [W, j₀]; omega
        · intro j _ hj; simp only [W]; split_ifs with h
          · exfalso; exact hj (Fin.ext (by simp [j₀]; omega))
          · rfl
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [W]; split_ifs with h
        · omega
        · rfl
    simp_rw [hrow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun i : Fin n => 0 < i.val)).card = n - 1 := by
      have hcompl : Finset.univ.filter (fun i : Fin n => 0 < i.val) = Finset.univ.erase ⟨0, by omega⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro h hi; subst hi; simp at h
        · intro h; exact Nat.pos_of_ne_zero (fun hv => h (Fin.ext hv))
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hcard, Nat.cast_sub hn, Nat.cast_one]
  exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

/-- Discrete antichain poset `A_n` on `Fin n` (`x ≤ y ↔ x = y`). -/
structure AntichainPoset (n : ℕ) where
  val : Fin n
deriving DecidableEq

instance (n : ℕ) : Fintype (AntichainPoset n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := AntichainPoset.mk
      invFun := AntichainPoset.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (n : ℕ) : PartialOrder (AntichainPoset n) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

/-- **Theorem 4 (Antichains `A_n` / Diagonal Algebras `𝒟_n` — Exact Closed Form & Uniform Bound `< 4`)**:
For EVERY `n ≥ 2`, letting `a := n / 2` (`⌊n/2⌋`) and `b := n - n / 2` (`⌈n/2⌉`):
1. `dim₂*(A_n) = κ_HS(𝒟_n)² = κ_{ℓ¹}(𝒟_n) = n(n - 1) / (⌊n/2⌋ · ⌈n/2⌉)`;
2. `dim₂*(A_n) = 4 - 2 / ⌈n/2⌉ < 4` (uniformly bounded across ALL `n ≥ 2`, strictly inverting
   chains `κ_HS(𝒯_n)² = n - 1 → ∞`). -/
theorem csl_antichain_hs_exact (n : ℕ) (hn : 2 ≤ n) :
    let a : ℕ := n / 2
    let b : ℕ := n - n / 2
    dim2Star (AntichainPoset n) = ((n : ℝ) * ((n : ℝ) - 1)) / ((a : ℝ) * (b : ℝ)) ∧
    dim2Star (AntichainPoset n) = 4 - 2 / (b : ℝ) ∧
    dim2Star (AntichainPoset n) < 4 ∧
    hsHyperrefSq (AntichainPoset n) = 4 - 2 / (b : ℝ) ∧
    l1Hyperref (AntichainPoset n) = 4 - 2 / (b : ℝ) := by
  intro a b
  have ha_pos : 1 ≤ a := by omega
  have hb_pos : 1 ≤ b := by omega
  have hab_sum : a + b = n := by omega
  have ha_real : (0 : ℝ) < a := by exact_mod_cast ha_pos
  have hb_real : (0 : ℝ) < b := by exact_mod_cast hb_pos
  have hstrong := csl_hs_l1_strong_minimax_duality (AntichainPoset n)
  -- Check the exact algebraic simplification `n(n - 1)/(a*b) = 4 - 2/b` for both even and odd `n`!
  have halg : ((n : ℝ) * ((n : ℝ) - 1)) / ((a : ℝ) * (b : ℝ)) = 4 - 2 / (b : ℝ) := by
    have hcase : n = 2 * b ∨ n = 2 * b - 1 := by omega
    rcases hcase with heven | hodd
    · have ha_eq : a = b := by omega
      have hn_r : (n : ℝ) = 2 * (b : ℝ) := by exact_mod_cast heven
      have ha_r : (a : ℝ) = (b : ℝ) := by exact_mod_cast ha_eq
      rw [hn_r, ha_r]
      field_simp [hb_real.ne']
      ring
    · have ha_eq : a + 1 = b := by omega
      have hn_r : (n : ℝ) = 2 * (b : ℝ) - 1 := by
        have : n + 1 = 2 * b := by omega
        have h' : (n : ℝ) + 1 = 2 * (b : ℝ) := by exact_mod_cast this
        linarith
      have ha_r : (a : ℝ) = (b : ℝ) - 1 := by
        have h' : (a : ℝ) + 1 = (b : ℝ) := by exact_mod_cast ha_eq
        linarith
      rw [hn_r, ha_r]
      have hb1 : (b : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hb_real.ne', hb1]
      ring
  have hlt4 : 4 - 2 / (b : ℝ) < 4 := by
    have : 0 < 2 / (b : ℝ) := div_pos (by norm_num) hb_real
    linarith
  -- Every nonempty proper subset of `AntichainPoset n` is a proper order ideal!
  have hcard_all : Fintype.card (AntichainPoset n) = n := by
    rw [Fintype.card_congr ⟨AntichainPoset.val, AntichainPoset.mk, fun _ => rfl, fun _ => rfl⟩,
      Fintype.card_fin]
  have hprop_iff : ∀ I : Finset (AntichainPoset n),
      I ∈ properIdeals (AntichainPoset n) ↔ I.Nonempty ∧ I ≠ Finset.univ := by
    intro I
    simp only [properIdeals, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun x y hxy hx => ?_, h⟩
      have heq : y = x := hxy
      exact heq ▸ hx
  -- Primal: uniform weight `c := (n*(n-1)) / (a * b * Nat.choose n a)` on every `a`-element subset!
  let S_a : Finset (Finset (AntichainPoset n)) := Finset.powersetCard a Finset.univ
  have hSa_card : S_a.card = Nat.choose n a := by
    simp [S_a, Finset.card_powersetCard, hcard_all]
  have hSa_sub : S_a ⊆ properIdeals (AntichainPoset n) := by
    intro I hI
    rw [hprop_iff]
    have hc : I.card = a := (Finset.mem_powersetCard.mp hI).2
    refine ⟨Finset.card_pos.mp (by omega), fun hu => ?_⟩
    rw [hu, Finset.card_univ, hcard_all] at hc
    omega
  have hchoose_pos : 0 < Nat.choose n a := Nat.choose_pos (by omega)
  have hchoose_r : (0 : ℝ) < (Nat.choose n a : ℝ) := by exact_mod_cast hchoose_pos
  let w_primal : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / ((a : ℝ) * (b : ℝ) * (Nat.choose n a : ℝ))
  let lam : Finset (AntichainPoset n) → ℝ := fun I => if I ∈ S_a then w_primal else 0
  have hw_nn : 0 ≤ w_primal := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    positivity
  have hlam : IsFrac2Realizer (AntichainPoset n) lam := by
    refine ⟨fun I _ => by simp only [lam]; split_ifs <;> [exact hw_nn; exact le_rfl], fun i j hij => ?_⟩
    have hne : i ≠ j := hij
    -- Count `I ∈ S_a` with `i ∉ I ∧ j ∈ I`: exact bijection with `(a - 1)`-subsets of `univ \ {i, j}`!
    let Uij : Finset (AntichainPoset n) := (Finset.univ.erase i).erase j
    have hUij_card : Uij.card = n - 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, hcard_all]
      omega
    have hcut_card : (S_a.filter (fun I => i ∉ I ∧ j ∈ I)).card = Nat.choose (n - 2) (a - 1) := by
      have hbij : (S_a.filter (fun I => i ∉ I ∧ j ∈ I)) =
          (Finset.powersetCard (a - 1) Uij).image (fun T => insert j T) := by
        ext I
        simp only [Finset.mem_filter, S_a, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hcard, hi, hj⟩
          refine ⟨I.erase j, ⟨?_, ?_⟩, Finset.insert_erase hj⟩
          · intro x hx
            have hx_ne_j : x ≠ j := (Finset.mem_erase.mp hx).1
            have hx_in_I : x ∈ I := (Finset.mem_erase.mp hx).2
            have hx_ne_i : x ≠ i := fun h => hi (h ▸ hx_in_I)
            exact Finset.mem_erase.mpr ⟨hx_ne_j, Finset.mem_erase.mpr ⟨hx_ne_i, Finset.mem_univ x⟩⟩
          · rw [Finset.card_erase_of_mem hj, hcard]
        · rintro ⟨T, ⟨hT_sub, hT_card⟩, rfl⟩
          have hj_not_T : j ∉ T := fun h => (Finset.mem_erase.mp (hT_sub h)).1 rfl
          have hi_not_T : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT_sub h)).2).1 rfl
          refine ⟨?_, ?_, Finset.mem_insert_self j T⟩
          · rw [Finset.card_insert_of_notMem hj_not_T, hT_card]; omega
          · intro hi_in
            rcases Finset.mem_insert.mp hi_in with rfl | h
            · exact hne rfl
            · exact hi_not_T h
      rw [hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, hUij_card]
      · intro T₁ hT₁ T₂ hT₂ heq
        have hj₁ : j ∉ T₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
        have hj₂ : j ∉ T₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
        have h1 : (insert j T₁).erase j = T₁ := Finset.erase_insert hj₁
        have h2 : (insert j T₂).erase j = T₂ := Finset.erase_insert hj₂
        dsimp only at heq
        rw [← h1, ← h2, heq]
    -- Exact binomial identity: `C(n, a) * a * b = n * (n - 1) * C(n - 2, a - 1)`!
    have hbinom_nat : Nat.choose n a * a * b = n * (n - 1) * Nat.choose (n - 2) (a - 1) := by
      have h1 : n * Nat.choose (n - 1) (a - 1) = a * Nat.choose n a := by
        have := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
        have hn' : n - 1 + 1 = n := by omega
        have ha' : a - 1 + 1 = a := by omega
        rw [hn', ha'] at this
        linarith
      have h2 : (n - 1) * Nat.choose (n - 2) (a - 1) = b * Nat.choose (n - 1) (a - 1) := by
        have := Nat.choose_succ_right_eq (n - 1) (a - 1)
        --Wait: `C(n-1, a-1) * ((n-1) - (a-1)) = C(n-1, a) * a` — use `Nat.choose_symm` + `add_one_mul_choose_eq`!
        have hsym1 : Nat.choose (n - 1) (a - 1) = Nat.choose (n - 1) b := by
          have : n - 1 - (a - 1) = b := by omega
          rw [← this, Nat.choose_symm (by omega)]
        have hsym2 : Nat.choose (n - 2) (a - 1) = Nat.choose (n - 2) (b - 1) := by
          have : n - 2 - (a - 1) = b - 1 := by omega
          rw [← this, Nat.choose_symm (by omega)]
        rw [hsym1, hsym2]
        have h3 := Nat.add_one_mul_choose_eq (n - 2) (b - 1)
        have hn2 : n - 2 + 1 = n - 1 := by omega
        have hb1 : b - 1 + 1 = b := by omega
        rw [hn2, hb1] at h3
        linarith
      calc Nat.choose n a * a * b
          = (a * Nat.choose n a) * b := by ring
        _ = (n * Nat.choose (n - 1) (a - 1)) * b := by rw [h1]
        _ = n * (b * Nat.choose (n - 1) (a - 1)) := by ring
        _ = n * ((n - 1) * Nat.choose (n - 2) (a - 1)) := by rw [← h2]
        _ = n * (n - 1) * Nat.choose (n - 2) (a - 1) := by ring
    have hbinom_r : (Nat.choose n a : ℝ) * (a : ℝ) * (b : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (a - 1) : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hbinom_nat
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
      exact hcast
    have hcov_eq : (∑ I ∈ properIdeals (AntichainPoset n), if i ∉ I ∧ j ∈ I then lam I else 0) = 1 := by
      rw [← Finset.sum_subset hSa_sub (fun I _ hnot => by simp [lam, hnot])]
      have hfilt : (∑ I ∈ S_a, if i ∉ I ∧ j ∈ I then lam I else 0) =
          ∑ _I ∈ S_a.filter (fun I => i ∉ I ∧ j ∈ I), w_primal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I hI => by simp [lam, hI]
      rw [hfilt, Finset.sum_const, hcut_card, nsmul_eq_mul]
      simp only [w_primal]
      field_simp [ha_real.ne', hb_real.ne', hchoose_r.ne']
      linarith
    convert le_of_eq hcov_eq.symm
  have hlam_val : ∑ I ∈ properIdeals (AntichainPoset n), lam I =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((a : ℝ) * (b : ℝ)) := by
    rw [← Finset.sum_subset hSa_sub (fun I _ hnot => by simp [lam, hnot])]
    have h1 : ∑ I ∈ S_a, lam I = ∑ _I ∈ S_a, w_primal :=
      Finset.sum_congr rfl fun I hI => by simp [lam, hI]
    rw [h1, Finset.sum_const, hSa_card, nsmul_eq_mul]
    simp only [w_primal]
    field_simp [ha_real.ne', hb_real.ne', hchoose_r.ne']
  -- Dual: uniform weight `1 / (a * b)` on all `n(n - 1)` off-diagonal pairs `(i, j)` (`i ≠ j`)!
  let W : AntichainPoset n → AntichainPoset n → ℝ := fun i j => if i ≠ j then 1 / ((a : ℝ) * (b : ℝ)) else 0
  have hW : IsDualWeight (AntichainPoset n) W := by
    refine ⟨fun i j => by simp only [W]; split_ifs <;> positivity,
      fun i j hle => by
        have heq : i = j := hle
        simp [W, heq],
      fun I _ => ?_⟩
    have hcut_eq : (∑ i : AntichainPoset n, ∑ j : AntichainPoset n, if i ∉ I ∧ j ∈ I then W i j else 0) =
        ((n - I.card : ℕ) : ℝ) * (I.card : ℝ) / ((a : ℝ) * (b : ℝ)) := by
      have hinner : ∀ i : AntichainPoset n,
          (∑ j : AntichainPoset n, if i ∉ I ∧ j ∈ I then W i j else 0) =
            if i ∉ I then (I.card : ℝ) * (1 / ((a : ℝ) * (b : ℝ))) else 0 := by
        intro i
        by_cases hi : i ∉ I
        · have hhi : (i ∉ I) = True := eq_true hi
          simp only [hhi, true_and, ↓reduceIte]
          have hsub : I ⊆ Finset.univ := Finset.subset_univ I
          rw [← Finset.sum_subset hsub (fun j _ hj => by simp [hj])]
          have hconst : ∑ j ∈ I, (if j ∈ I then W i j else 0) = ∑ _j ∈ I, (1 / ((a : ℝ) * (b : ℝ))) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : i ≠ j := fun h => hi (h ▸ hj)
            simp [W, hj, hne]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
        · simp [hi]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_not : (Finset.univ.filter (fun i : AntichainPoset n => i ∉ I)).card = n - I.card := by
        have hEq : Finset.univ.filter (fun i : AntichainPoset n => i ∉ I) = Iᶜ := by
          ext i; simp
        rw [hEq, Finset.card_compl, hcard_all]
      rw [hcard_not]
      ring
    have hcut_le : ((n - I.card : ℕ) : ℝ) * (I.card : ℝ) / ((a : ℝ) * (b : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos ha_real hb_real)]
      -- Classic AM-GM / quadratic bound: `(n - k) * k ≤ a * b` for all `0 ≤ k ≤ n`!
      have hk_le : I.card ≤ n := by
        calc I.card ≤ Fintype.card (AntichainPoset n) := Finset.card_le_univ I
          _ = n := hcard_all
      have hquad_nat : (n - I.card) * I.card ≤ a * b := by
        have hdiff : (n - I.card : ℤ) * (I.card : ℤ) ≤ (a : ℤ) * (b : ℤ) := by
          have h1 : (n - I.card : ℤ) + (I.card : ℤ) = (n : ℤ) := by omega
          have h2 : (a : ℤ) + (b : ℤ) = (n : ℤ) := by omega
          have h3 : (b : ℤ) - (a : ℤ) = 0 ∨ (b : ℤ) - (a : ℤ) = 1 := by omega
          rcases h3 with h0 | h1'
          · nlinarith [sq_nonneg ((n - I.card : ℤ) - (I.card : ℤ))]
          · have hodd_diff : ((n - I.card : ℤ) - (I.card : ℤ)) ^ 2 ≥ 1 := by
              have hne0 : (n - I.card : ℤ) - (I.card : ℤ) ≠ 0 := by omega
              nlinarith [abs_pos.mpr hne0, sq_abs ((n - I.card : ℤ) - (I.card : ℤ)),
                Int.one_le_abs hne0]
            nlinarith
        exact_mod_cast hdiff
      exact_mod_cast hquad_nat
    convert hcut_eq.le.trans hcut_le
  have hW_val : ∑ i : AntichainPoset n, ∑ j : AntichainPoset n, W i j =
      ((n : ℝ) * ((n : ℝ) - 1)) / ((a : ℝ) * (b : ℝ)) := by
    have hrow : ∀ i : AntichainPoset n,
        ∑ j : AntichainPoset n, W i j = ((n : ℝ) - 1) * (1 / ((a : ℝ) * (b : ℝ))) := by
      intro i
      have hsub : Finset.univ.erase i ⊆ Finset.univ := Finset.erase_subset i Finset.univ
      rw [← Finset.sum_subset hsub (fun j _ hj => by
        have heq : j = i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj; exact hj
        simp [W, heq])]
      have hconst : ∑ j ∈ Finset.univ.erase i, W i j =
          ∑ _j ∈ Finset.univ.erase i, (1 / ((a : ℝ) * (b : ℝ))) :=
        Finset.sum_congr rfl fun j hj => by simp [W, (Finset.mem_erase.mp hj).1.symm]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, hcard_all, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, hcard_all, nsmul_eq_mul]
    ring
  have hdim := dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val
  refine ⟨hdim, hdim.trans halg, by rw [hdim, halg]; exact hlt4,
    hstrong.1.trans (hdim.trans halg), hstrong.2.1.trans (hdim.trans halg)⟩

end ChainsAndAntichains

/-! ## Section 5: Theorem 5 — Boolean Cubes `B_k` and Dushnik–Miller Standard Examples `S_k` -/

section BooleanCubesAndStandardExamples

/-- Boolean cube poset `B_k = ({0, 1}^k, ≤)` with coordinatewise order. -/
abbrev BoolCube (k : ℕ) := Fin k → Fin 2

/-- **Theorem 5a (Boolean Cubes `B_k`)**:
For EVERY `k : ℕ`, `dim₂*(B_k) = κ_HS(𝒜(B_k))² = κ_{ℓ¹}(𝒜(B_k)) = k`.
The `k` coordinate lower half-spaces form an optimal primal realizer and the `k`
atom–coatom pairs `(e_r, c_r)` form an optimal dual packing. -/
theorem csl_boolean_cube_hs_exact (k : ℕ) :
    dim2Star (BoolCube k) = (k : ℝ) ∧
    hsHyperrefSq (BoolCube k) = (k : ℝ) ∧
    l1Hyperref (BoolCube k) = (k : ℝ) := by
  have hstrong := csl_hs_l1_strong_minimax_duality (BoolCube k)
  suffices hdim : dim2Star (BoolCube k) = (k : ℝ) by
    exact ⟨hdim, hstrong.1.trans hdim, hstrong.2.1.trans hdim⟩
  -- Coordinate lower half-space `H r = {x : x r = 0}`
  let H : Fin k → Finset (BoolCube k) := fun r => Finset.univ.filter (fun x : BoolCube k => x r = 0)
  have hH_mem : ∀ r : Fin k, H r ∈ properIdeals (BoolCube k) := by
    intro r
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨fun _ => 0, by simp [H]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, H, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hle : (y r).val ≤ (x r).val := hxy r
      rw [hx] at hle
      exact Fin.ext (by simp at hle; omega)
    · intro hu
      have h1 : (fun _ : Fin k => (1 : Fin 2)) ∈ H r := hu ▸ Finset.mem_univ _
      simp [H] at h1
  have hH_inj : Function.Injective H := by
    intro r₁ r₂ heq
    by_contra hne
    let x : BoolCube k := fun t => if t = r₁ then 1 else 0
    have hx2 : x ∈ H r₂ := by simp [H, x, Ne.symm hne]
    rw [← heq] at hx2
    simp [H, x] at hx2
  let lam : Finset (BoolCube k) → ℝ := fun I => if I ∈ Finset.univ.image H then 1 else 0
  have hlam : IsFrac2Realizer (BoolCube k) lam := by
    refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun x y hxy => ?_⟩
    have hex : ∃ r : Fin k, ¬ x r ≤ y r := by
      by_contra hall
      push Not at hall
      exact hxy hall
    obtain ⟨r, hr⟩ := hex
    have hxr : x r = 1 := by
      have h1 := (x r).isLt; have h2 := (y r).isLt
      have h3 : ¬ (x r).val ≤ (y r).val := hr
      exact Fin.ext (by omega)
    have hyr : y r = 0 := by
      have h1 := (x r).isLt; have h2 := (y r).isLt
      have h3 : ¬ (x r).val ≤ (y r).val := hr
      exact Fin.ext (by omega)
    have hx_not : x ∉ H r := by simp [H, hxr]
    have hy_in : y ∈ H r := by simp [H, hyr]
    have h1 : (1 : ℝ) = if x ∉ H r ∧ y ∈ H r then lam (H r) else 0 := by
      simp [hx_not, hy_in, lam]
    have hle_sum : (if x ∉ H r ∧ y ∈ H r then lam (H r) else 0) ≤
        ∑ I ∈ properIdeals (BoolCube k), if x ∉ I ∧ y ∈ I then lam I else 0 := by
      refine Finset.single_le_sum (f := fun I => if x ∉ I ∧ y ∈ I then lam I else 0) (fun I _ => ?_) (hH_mem r)
      split_ifs
      · simp only [lam]; split_ifs <;> norm_num
      · exact le_rfl
    convert h1.le.trans hle_sum
  have hlam_val : ∑ I ∈ properIdeals (BoolCube k), lam I = (k : ℝ) := by
    have hsub : Finset.univ.image H ⊆ properIdeals (BoolCube k) := by
      intro I hI; rcases Finset.mem_image.mp hI with ⟨r, _, rfl⟩; exact hH_mem r
    rw [← Finset.sum_subset hsub (fun I _ hnot => by simp only [lam, hnot, ↓reduceIte])]
    rw [Finset.sum_image (fun _ _ _ _ h => hH_inj h)]
    have h1 : ∑ r : Fin k, lam (H r) = ∑ _r : Fin k, (1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by simp [lam]
    rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  -- Dual: weight `1` on the `k` atom–coatom pairs `(atom r, coatom r)`.
  let atom : Fin k → BoolCube k := fun r t => if t = r then 1 else 0
  let coatom : Fin k → BoolCube k := fun r t => if t = r then 0 else 1
  have hatom_inj : Function.Injective atom := by
    intro r₁ r₂ h
    by_contra hne
    have := congrFun h r₁
    simp [atom, hne] at this
  have hatom_le_coatom : ∀ r s : Fin k, r ≠ s → atom r ≤ coatom s := by
    intro r s hrs t
    simp only [atom, coatom]
    by_cases h1 : t = r
    · subst h1; simp [hrs]
    · simp [h1]
  have hatom_not_le_coatom : ∀ r : Fin k, ¬ atom r ≤ coatom r := by
    intro r hle
    have := hle r
    simp [atom, coatom] at this
  let W : BoolCube k → BoolCube k → ℝ :=
    fun x y => if ∃ r : Fin k, x = atom r ∧ y = coatom r then 1 else 0
  have hW : IsDualWeight (BoolCube k) W := by
    refine ⟨fun _ _ => by simp only [W]; split_ifs <;> norm_num,
      fun x y hle => by
        simp only [W]; split_ifs with h
        · obtain ⟨r, rfl, rfl⟩ := h
          exact absurd hle (hatom_not_le_coatom r)
        · rfl,
      fun I hI => ?_⟩
    have hlow : IsLowerSet (I : Set (BoolCube k)) := (mem_properIdeals_iff.mp hI).1
    have huniq : ∀ r₁ r₂ : Fin k,
        (atom r₁ ∉ I ∧ coatom r₁ ∈ I) → (atom r₂ ∉ I ∧ coatom r₂ ∈ I) → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      by_contra hne
      exact h1.1 (hlow (hatom_le_coatom r₁ r₂ hne) h2.2)
    by_cases hex : ∃ r : Fin k, atom r ∉ I ∧ coatom r ∈ I
    · obtain ⟨r₀, hr₀⟩ := hex
      have hsum_eq : (∑ x : BoolCube k, ∑ y : BoolCube k, if x ∉ I ∧ y ∈ I then W x y else 0) = 1 := by
        rw [Finset.sum_eq_single (atom r₀)]
        · rw [Finset.sum_eq_single (coatom r₀)]
          · simp only [hr₀.1, not_false_eq_true, hr₀.2, and_self, ↓reduceIte, W]
            exact ite_eq_left ⟨r₀, rfl, rfl⟩
          · intro y _ hy
            simp only [W]; split_ifs with h1 h2
            · obtain ⟨r, hr1, rfl⟩ := h2
              exact absurd (congrArg coatom (hatom_inj hr1).symm) hy
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ (coatom r₀)) h
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [W]; split_ifs with h1 h2
          · obtain ⟨r, rfl, rfl⟩ := h2
            have hreq : r = r₀ := huniq r r₀ h1 hr₀
            exact absurd (congrArg atom hreq) hx
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ (atom r₀)) h
      convert hsum_eq.le
    · have hsum_eq : (∑ x : BoolCube k, ∑ y : BoolCube k, if x ∉ I ∧ y ∈ I then W x y else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp only [W]; split_ifs with h1 h2
        · obtain ⟨r, rfl, rfl⟩ := h2
          exact absurd ⟨r, h1⟩ hex
        · rfl
        · rfl
      convert (hsum_eq.le.trans zero_le_one)
  have hW_val : ∑ x : BoolCube k, ∑ y : BoolCube k, W x y = (k : ℝ) := by
    have hrow : ∀ x : BoolCube k, (∑ y : BoolCube k, W x y) =
        if ∃ r : Fin k, x = atom r then 1 else 0 := by
      intro x
      by_cases hx : ∃ r : Fin k, x = atom r
      · obtain ⟨r, rfl⟩ := hx
        have htr : (∃ s : Fin k, atom r = atom s) := ⟨r, rfl⟩
        simp only [htr, ↓reduceIte]
        rw [Finset.sum_eq_single (coatom r)]
        · simp only [W]; exact ite_eq_left ⟨r, rfl, rfl⟩
        · intro y _ hy
          simp only [W]; split_ifs with h
          · obtain ⟨s, hs1, rfl⟩ := h
            exact absurd (congrArg coatom (hatom_inj hs1).symm) hy
          · rfl
        · intro h; exact absurd (Finset.mem_univ (coatom r)) h
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [W]; split_ifs with h
        · obtain ⟨r, hr, _⟩ := h; exact absurd ⟨r, hr⟩ hx
        · rfl
    simp_rw [hrow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hEq : Finset.univ.filter (fun x : BoolCube k => ∃ r : Fin k, x = atom r) =
        Finset.univ.image atom := by
      ext x; simp [eq_comm]
    rw [hEq, Finset.card_image_of_injective _ hatom_inj, Finset.card_fin]
  exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

/-- Dushnik–Miller standard example poset `S_k` on `2k` elements: minimal elements `a_i`
(`isTop = false`) and maximal elements `b_j` (`isTop = true`) with `a_i < b_j ↔ i ≠ j`. -/
structure StdExample (k : ℕ) where
  isTop : Bool
  idx : Fin k
deriving DecidableEq

instance (k : ℕ) : Fintype (StdExample k) :=
  Fintype.ofEquiv (Bool × Fin k)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.isTop, x.idx)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance (k : ℕ) : PartialOrder (StdExample k) where
  le x y := x = y ∨ (x.isTop = false ∧ y.isTop = true ∧ x.idx ≠ y.idx)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | ⟨hx, hy, _⟩) (rfl | ⟨hy', hz, _⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz, ‹_›⟩
    · exact Or.inr ⟨hx, hy, ‹_›⟩
    · rw [hy] at hy'; cases hy'
  le_antisymm := by
    intro x y h1 h2
    rcases h1 with rfl | ⟨hx, hy, _⟩
    · rfl
    · rcases h2 with rfl | ⟨hy', _, _⟩
      · rfl
      · rw [hy] at hy'; cases hy'

/-- **Theorem 5b (Dushnik–Miller Standard Examples `S_k`, `k ≥ 3`)**:
For EVERY `k ≥ 3`, `dim₂*(S_k) = κ_HS(𝒜(S_k))² = κ_{ℓ¹}(𝒜(S_k)) = k` (matching the classical
Dushnik–Miller order dimension `dim(S_k) = k`, Trotter 1992). -/
theorem csl_standard_example_hs_exact (k : ℕ) (hk : 3 ≤ k) :
    dim2Star (StdExample k) = (k : ℝ) ∧
    hsHyperrefSq (StdExample k) = (k : ℝ) ∧
    l1Hyperref (StdExample k) = (k : ℝ) := by
  have hstrong := csl_hs_l1_strong_minimax_duality (StdExample k)
  suffices hdim : dim2Star (StdExample k) = (k : ℝ) by
    exact ⟨hdim, hstrong.1.trans hdim, hstrong.2.1.trans hdim⟩
  let a : Fin k → StdExample k := fun i => ⟨false, i⟩
  let b : Fin k → StdExample k := fun i => ⟨true, i⟩
  -- Primal: `k` ideals `I_r = {a_i : i ≠ r} ∪ {b_r}`, each weight `1`.
  let Ir : Fin k → Finset (StdExample k) := fun r =>
    Finset.univ.filter (fun x : StdExample k => (x.isTop = false ∧ x.idx ≠ r) ∨ (x.isTop = true ∧ x.idx = r))
  have hIr_mem : ∀ r : Fin k, Ir r ∈ properIdeals (StdExample k) := by
    intro r
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨b r, by simp [Ir, b]⟩, ?_⟩
    · intro x y hxy hx
      rcases hxy with rfl | ⟨hyf, hxt, hne⟩
      · exact hx
      · simp only [Finset.mem_coe, Ir, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨hxf, _⟩ | ⟨_, hxr⟩
        · rw [hxt] at hxf; cases hxf
        · exact Or.inl ⟨hyf, hxr ▸ hne⟩
    · intro hu
      have ha_in : a r ∈ Ir r := hu ▸ Finset.mem_univ _
      simp [Ir, a] at ha_in
  have hIr_inj : Function.Injective Ir := by
    intro r₁ r₂ heq
    have hb1 : b r₁ ∈ Ir r₁ := by simp [Ir, b]
    rw [heq] at hb1
    simp [Ir, b] at hb1
    exact hb1
  let lam : Finset (StdExample k) → ℝ := fun I => if I ∈ Finset.univ.image Ir then 1 else 0
  have hlam : IsFrac2Realizer (StdExample k) lam := by
    refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun x y hxy => ?_⟩
    have hsep : ∃ r : Fin k, x ∉ Ir r ∧ y ∈ Ir r := by
      rcases x with ⟨xt, xi⟩; rcases y with ⟨yt, yi⟩
      cases xt <;> cases yt
      · -- `(a_xi, a_yi)` with `xi ≠ yi`: separated by `Ir xi`
        have hne : xi ≠ yi := fun h => hxy (Or.inl (by simp [h]))
        exact ⟨xi, by simp [Ir], by simp [Ir, Ne.symm hne]⟩
      · -- `(a_xi, b_yi)` with `¬ a_xi ≤ b_yi` forces `xi = yi`: separated by `Ir xi`
        have heq : xi = yi := by
          by_contra hne
          exact hxy (Or.inr ⟨rfl, rfl, hne⟩)
        exact ⟨xi, by simp [Ir], by simp [Ir, heq]⟩
      · -- `(b_xi, a_yi)`: pick `r ≠ xi` and `r ≠ yi` (exists since `k ≥ 3`!)
        have hcard_lt : ({xi, yi} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
          have h1 : ({xi, yi} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_fin]
          omega
        obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        have hr1 : r ≠ xi := fun h => hr_not (by simp [h])
        have hr2 : r ≠ yi := fun h => hr_not (by simp [h])
        exact ⟨r, by simp [Ir, Ne.symm hr1], by simp [Ir, Ne.symm hr2]⟩
      · -- `(b_xi, b_yi)` with `xi ≠ yi`: separated by `Ir yi`
        have hne : xi ≠ yi := fun h => hxy (Or.inl (by simp [h]))
        exact ⟨yi, by simp [Ir, hne], by simp [Ir]⟩
    obtain ⟨r, hx_not, hy_in⟩ := hsep
    have h1 : (1 : ℝ) = if x ∉ Ir r ∧ y ∈ Ir r then lam (Ir r) else 0 := by
      simp [hx_not, hy_in, lam]
    have hle_sum : (if x ∉ Ir r ∧ y ∈ Ir r then lam (Ir r) else 0) ≤
        ∑ I ∈ properIdeals (StdExample k), if x ∉ I ∧ y ∈ I then lam I else 0 := by
      refine Finset.single_le_sum (f := fun I => if x ∉ I ∧ y ∈ I then lam I else 0) (fun I _ => ?_) (hIr_mem r)
      split_ifs
      · simp only [lam]; split_ifs <;> norm_num
      · exact le_rfl
    convert h1.le.trans hle_sum
  have hlam_val : ∑ I ∈ properIdeals (StdExample k), lam I = (k : ℝ) := by
    have hsub : Finset.univ.image Ir ⊆ properIdeals (StdExample k) := by
      intro I hI; rcases Finset.mem_image.mp hI with ⟨r, _, rfl⟩; exact hIr_mem r
    rw [← Finset.sum_subset hsub (fun I _ hnot => by simp only [lam, hnot, ↓reduceIte])]
    rw [Finset.sum_image (fun _ _ _ _ h => hIr_inj h)]
    have h1 : ∑ r : Fin k, lam (Ir r) = ∑ _r : Fin k, (1 : ℝ) :=
      Finset.sum_congr rfl fun r _ => by simp [lam]
    rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  -- Dual: weight `1` on the `k` critical pairs `(a_r, b_r)`.
  let W : StdExample k → StdExample k → ℝ :=
    fun x y => if ∃ r : Fin k, x = a r ∧ y = b r then 1 else 0
  have ha_inj : Function.Injective a := fun r₁ r₂ h => by cases h; rfl
  have hW : IsDualWeight (StdExample k) W := by
    refine ⟨fun _ _ => by simp only [W]; split_ifs <;> norm_num,
      fun x y hle => by
        simp only [W]; split_ifs with h
        · obtain ⟨r, rfl, rfl⟩ := h
          rcases hle with h1 | ⟨_, _, hne⟩
          · simp [a, b] at h1
          · exact False.elim (hne rfl)
        · rfl,
      fun I hI => ?_⟩
    have hlow : IsLowerSet (I : Set (StdExample k)) := (mem_properIdeals_iff.mp hI).1
    have huniq : ∀ r₁ r₂ : Fin k, (a r₁ ∉ I ∧ b r₁ ∈ I) → (a r₂ ∉ I ∧ b r₂ ∈ I) → r₁ = r₂ := by
      intro r₁ r₂ h1 h2
      by_contra hne
      have hle : a r₁ ≤ b r₂ := Or.inr ⟨rfl, rfl, hne⟩
      exact h1.1 (hlow hle h2.2)
    by_cases hex : ∃ r : Fin k, a r ∉ I ∧ b r ∈ I
    · obtain ⟨r₀, hr₀⟩ := hex
      have hsum_eq : (∑ x : StdExample k, ∑ y : StdExample k, if x ∉ I ∧ y ∈ I then W x y else 0) = 1 := by
        rw [Finset.sum_eq_single (a r₀)]
        · rw [Finset.sum_eq_single (b r₀)]
          · simp only [hr₀.1, not_false_eq_true, hr₀.2, and_self, ↓reduceIte, W]
            exact ite_eq_left ⟨r₀, rfl, rfl⟩
          · intro y _ hy
            simp only [W]; split_ifs with h1 h2
            · obtain ⟨r, hr1, rfl⟩ := h2
              exact absurd (congrArg b (ha_inj hr1).symm) hy
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ (b r₀)) h
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ => ?_
          simp only [W]; split_ifs with h1 h2
          · obtain ⟨r, rfl, rfl⟩ := h2
            exact absurd (congrArg a (huniq r r₀ h1 hr₀)) hx
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ (a r₀)) h
      convert hsum_eq.le
    · have hsum_eq : (∑ x : StdExample k, ∑ y : StdExample k, if x ∉ I ∧ y ∈ I then W x y else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        simp only [W]; split_ifs with h1 h2
        · obtain ⟨r, rfl, rfl⟩ := h2
          exact absurd ⟨r, h1⟩ hex
        · rfl
        · rfl
      convert (hsum_eq.le.trans zero_le_one)
  have hW_val : ∑ x : StdExample k, ∑ y : StdExample k, W x y = (k : ℝ) := by
    have hrow : ∀ x : StdExample k, (∑ y : StdExample k, W x y) =
        if ∃ r : Fin k, x = a r then 1 else 0 := by
      intro x
      by_cases hx : ∃ r : Fin k, x = a r
      · obtain ⟨r, rfl⟩ := hx
        have htr : (∃ s : Fin k, a r = a s) := ⟨r, rfl⟩
        simp only [htr, ↓reduceIte]
        rw [Finset.sum_eq_single (b r)]
        · simp only [W]; exact ite_eq_left ⟨r, rfl, rfl⟩
        · intro y _ hy
          simp only [W]; split_ifs with h
          · obtain ⟨s, hs1, rfl⟩ := h
            exact absurd (congrArg b (ha_inj hs1).symm) hy
          · rfl
        · intro h; exact absurd (Finset.mem_univ (b r)) h
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [W]; split_ifs with h
        · obtain ⟨r, hr, _⟩ := h; exact absurd ⟨r, hr⟩ hx
        · rfl
    simp_rw [hrow]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hEq : Finset.univ.filter (fun x : StdExample k => ∃ r : Fin k, x = a r) =
        Finset.univ.image a := by
      ext x; simp [eq_comm]
    rw [hEq, Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
  exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

/-- **Theorem 5c (The `S_2` Evaluation)**:
For `S_2 = C_2 ⊔ C_2`, `dim₂*(S_2) = κ_HS(𝒜(S_2))² = κ_{ℓ¹}(𝒜(S_2)) = 3` (contrasting with the
classical order dimension `dim(S_2) = 2` in Trotter 1992), certified by the 3-ideal primal
`{a_0, b_1}, {a_1, b_0}, {a_0, a_1}` and the 3-pair pairwise-incompatible dual
`{(a_0, b_0), (a_1, b_1), (b_1, a_0)}`. -/
theorem csl_standard_example_two_jump :
    dim2Star (StdExample 2) = 3 ∧
    hsHyperrefSq (StdExample 2) = 3 ∧
    l1Hyperref (StdExample 2) = 3 := by
  have hstrong := csl_hs_l1_strong_minimax_duality (StdExample 2)
  suffices hdim : dim2Star (StdExample 2) = 3 by
    exact ⟨hdim, hstrong.1.trans hdim, hstrong.2.1.trans hdim⟩
  let a0 : StdExample 2 := ⟨false, 0⟩
  let a1 : StdExample 2 := ⟨false, 1⟩
  let b0 : StdExample 2 := ⟨true, 0⟩
  let b1 : StdExample 2 := ⟨true, 1⟩
  let I0 : Finset (StdExample 2) := {a0, b1}
  let I1 : Finset (StdExample 2) := {a1, b0}
  let I2 : Finset (StdExample 2) := {a0, a1}
  have hI0 : I0 ∈ properIdeals (StdExample 2) := by
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨a0, by simp [I0]⟩, ?_⟩
    · intro x y hxy hx
      rcases hxy with rfl | ⟨hyf, hxt, hne⟩
      · exact hx
      · simp only [Finset.mem_coe, I0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · simp [a0] at hxt
        · left; cases y with | mk yt yi =>
          simp only at hyf hne; subst hyf
          have : yi = 0 := by fin_cases yi <;> simp_all [b1]
          subst this; rfl
    · intro hu; have : b0 ∈ I0 := hu ▸ Finset.mem_univ _; simp [I0, a0, b0, b1] at this
  have hI1 : I1 ∈ properIdeals (StdExample 2) := by
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨a1, by simp [I1]⟩, ?_⟩
    · intro x y hxy hx
      rcases hxy with rfl | ⟨hyf, hxt, hne⟩
      · exact hx
      · simp only [Finset.mem_coe, I1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · simp [a1] at hxt
        · left; cases y with | mk yt yi =>
          simp only at hyf hne; subst hyf
          have : yi = 1 := by fin_cases yi <;> simp_all [b0]
          subst this; rfl
    · intro hu; have : b1 ∈ I1 := hu ▸ Finset.mem_univ _; simp [I1, a1, b0, b1] at this
  have hI2 : I2 ∈ properIdeals (StdExample 2) := by
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨a0, by simp [I2]⟩, ?_⟩
    · intro x y hxy hx
      rcases hxy with rfl | ⟨hyf, hxt, _⟩
      · exact hx
      · simp only [Finset.mem_coe, I2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [a0, a1] at hxt
    · intro hu; have : b0 ∈ I2 := hu ▸ Finset.mem_univ _; simp [I2, a0, a1, b0] at this
  have h01 : I0 ≠ I1 := fun h => by
    have ha : a0 ∈ I0 := by simp [I0]
    rw [h] at ha; simp [I1, a0, a1, b0] at ha
  have h02 : I0 ≠ I2 := fun h => by
    have hb : b1 ∈ I0 := by simp [I0]
    rw [h] at hb; simp [I2, a0, a1, b1] at hb
  have h12 : I1 ≠ I2 := fun h => by
    have hb : b0 ∈ I1 := by simp [I1]
    rw [h] at hb; simp [I2, a0, a1, b0] at hb
  let S3 : Finset (Finset (StdExample 2)) := {I0, I1, I2}
  let lam : Finset (StdExample 2) → ℝ := fun I => if I ∈ S3 then 1 else 0
  have hlam : IsFrac2Realizer (StdExample 2) lam := by
    refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun x y hxy => ?_⟩
    have hsep : ∃ I ∈ S3, I ∈ properIdeals (StdExample 2) ∧ x ∉ I ∧ y ∈ I := by
      rcases x with ⟨xt, xi⟩; rcases y with ⟨yt, yi⟩
      cases xt <;> cases yt <;> fin_cases xi <;> fin_cases yi
      · exact absurd (Or.inl rfl) hxy
      · exact ⟨I1, by simp [S3], hI1, by simp [I1, a1, b0], by simp [I1, a1]⟩
      · exact ⟨I0, by simp [S3], hI0, by simp [I0, a0, b1], by simp [I0, a0]⟩
      · exact absurd (Or.inl rfl) hxy
      · exact ⟨I1, by simp [S3], hI1, by simp [I1, a1, b0], by simp [I1, b0]⟩
      · exact absurd (Or.inr ⟨rfl, rfl, by decide⟩) hxy
      · exact absurd (Or.inr ⟨rfl, rfl, by decide⟩) hxy
      · exact ⟨I0, by simp [S3], hI0, by simp [I0, a0, b1], by simp [I0, b1]⟩
      · exact ⟨I2, by simp [S3], hI2, by simp [I2, a0, a1], by simp [I2, a0]⟩
      · exact ⟨I2, by simp [S3], hI2, by simp [I2, a0, a1], by simp [I2, a1]⟩
      · exact ⟨I2, by simp [S3], hI2, by simp [I2, a0, a1], by simp [I2, a0]⟩
      · exact ⟨I2, by simp [S3], hI2, by simp [I2, a0, a1], by simp [I2, a1]⟩
      · exact absurd (Or.inl rfl) hxy
      · exact ⟨I0, by simp [S3], hI0, by simp [I0, a0, b1], by simp [I0, b1]⟩
      · exact ⟨I1, by simp [S3], hI1, by simp [I1, a1, b0], by simp [I1, b0]⟩
      · exact absurd (Or.inl rfl) hxy
    obtain ⟨I, hIS, hIp, hx_not, hy_in⟩ := hsep
    have h1 : (1 : ℝ) = if x ∉ I ∧ y ∈ I then lam I else 0 := by simp [hx_not, hy_in, lam, hIS]
    have hle_sum : (if x ∉ I ∧ y ∈ I then lam I else 0) ≤
        ∑ J ∈ properIdeals (StdExample 2), if x ∉ J ∧ y ∈ J then lam J else 0 := by
      refine Finset.single_le_sum (f := fun J => if x ∉ J ∧ y ∈ J then lam J else 0) (fun J _ => ?_) hIp
      split_ifs
      · simp only [lam]; split_ifs <;> norm_num
      · exact le_rfl
    convert h1.le.trans hle_sum
  have hlam_val : ∑ I ∈ properIdeals (StdExample 2), lam I = 3 := by
    have hsub : S3 ⊆ properIdeals (StdExample 2) := by
      intro I hI
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub (fun I _ hnot => by simp only [lam, hnot, ↓reduceIte])]
    have hconst : ∑ I ∈ S3, lam I = ∑ _I ∈ S3, (1 : ℝ) :=
      Finset.sum_congr rfl fun I hI => by simp [lam, hI]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : S3.card = 3 := by
      simp [S3, Finset.card_insert_of_notMem, h01, h02, h12]
    rw [hcard]; norm_num
  -- Dual: weight `1` on the 3 pairwise-incompatible forbidden pairs `(a0, b0), (a1, b1), (b1, a0)`!
  let W : StdExample 2 → StdExample 2 → ℝ := fun x y =>
    (if x = a0 ∧ y = b0 then 1 else 0) +
    (if x = a1 ∧ y = b1 then 1 else 0) +
    (if x = b1 ∧ y = a0 then 1 else 0)
  have hW : IsDualWeight (StdExample 2) W := by
    refine ⟨fun _ _ => by dsimp only [W]; positivity,
      fun x y hle => by
        have h1 : ¬ (x = a0 ∧ y = b0) := by
          rintro ⟨rfl, rfl⟩
          rcases hle with h | ⟨_, _, hne⟩
          · simp [a0, b0] at h
          · exact hne rfl
        have h2 : ¬ (x = a1 ∧ y = b1) := by
          rintro ⟨rfl, rfl⟩
          rcases hle with h | ⟨_, _, hne⟩
          · simp [a1, b1] at h
          · exact hne rfl
        have h3 : ¬ (x = b1 ∧ y = a0) := by
          rintro ⟨rfl, rfl⟩
          rcases hle with h | ⟨hf, _, _⟩
          · simp [b1, a0] at h
          · simp [b1] at hf
        simp [W, h1, h2, h3],
      fun I hI => ?_⟩
    have hlow : IsLowerSet (I : Set (StdExample 2)) := (mem_properIdeals_iff.mp hI).1
    have hsum_pair : ∀ (u v : StdExample 2),
        (∑ x : StdExample 2, ∑ y : StdExample 2,
          if x ∉ I ∧ y ∈ I then (if x = u ∧ y = v then (1 : ℝ) else 0) else 0) =
        if u ∉ I ∧ v ∈ I then 1 else 0 := by
      intro u v
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hsum_3 : (∑ x : StdExample 2, ∑ y : StdExample 2, if x ∉ I ∧ y ∈ I then W x y else 0) =
        (if a0 ∉ I ∧ b0 ∈ I then (1 : ℝ) else 0) +
        (if a1 ∉ I ∧ b1 ∈ I then (1 : ℝ) else 0) +
        (if b1 ∉ I ∧ a0 ∈ I then (1 : ℝ) else 0) := by
      have hsplit : ∀ x y : StdExample 2,
          (if x ∉ I ∧ y ∈ I then W x y else 0) =
          (if x ∉ I ∧ y ∈ I then (if x = a0 ∧ y = b0 then (1 : ℝ) else 0) else 0) +
          (if x ∉ I ∧ y ∈ I then (if x = a1 ∧ y = b1 then (1 : ℝ) else 0) else 0) +
          (if x ∉ I ∧ y ∈ I then (if x = b1 ∧ y = a0 then (1 : ℝ) else 0) else 0) := by
        intro x y; dsimp only [W]; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_pair]
    have hle1 : (if a0 ∉ I ∧ b0 ∈ I then (1 : ℝ) else 0) +
        (if a1 ∉ I ∧ b1 ∈ I then (1 : ℝ) else 0) +
        (if b1 ∉ I ∧ a0 ∈ I then (1 : ℝ) else 0) ≤ 1 := by
      by_cases ha0 : a0 ∈ I
      · simp only [ha0, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        by_cases hb1 : b1 ∈ I
        · simp only [hb1, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          split_ifs <;> norm_num
        · simp only [hb1, and_false, ↓reduceIte, zero_add]
          split_ifs <;> norm_num
      · simp only [ha0, and_false, ↓reduceIte, add_zero]
        have hb1_not : b1 ∉ I := fun hb1 =>
          ha0 (hlow (Or.inr ⟨rfl, rfl, by decide⟩ : a0 ≤ b1) hb1)
        simp only [hb1_not, and_false, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
    convert hsum_3.le.trans hle1
  have hW_val : ∑ x : StdExample 2, ∑ y : StdExample 2, W x y = 3 := by
    have hsum1 : ∀ (u v : StdExample 2),
        (∑ x : StdExample 2, ∑ y : StdExample 2, if x = u ∧ y = v then (1 : ℝ) else 0) = 1 := by
      intro u v
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp only [W]
    simp_rw [Finset.sum_add_distrib, hsum1]
    norm_num
  exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

end BooleanCubesAndStandardExamples

/-! ## Section 6: Theorem 6 — Exact Ordinal-Sum Law and Block Upper-Triangular CSL Algebras -/

section OrdinalSumAndBlockTriangular

/-- Ordinal sum `P ⊕ Q` of two posets (`inl p < inr q` for every `p : P, q : Q`). -/
inductive OrdinalSum (P Q : Type*) where
  | inl : P → OrdinalSum P Q
  | inr : Q → OrdinalSum P Q
deriving DecidableEq

instance {P Q : Type*} [Fintype P] [Fintype Q] : Fintype (OrdinalSum P Q) :=
  Fintype.ofEquiv (P ⊕ Q)
    { toFun := fun s => match s with | Sum.inl p => .inl p | Sum.inr q => .inr q
      invFun := fun s => match s with | .inl p => Sum.inl p | .inr q => Sum.inr q
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }

instance {P Q : Type*} [Nonempty P] : Nonempty (OrdinalSum P Q) :=
  ⟨.inl (Classical.arbitrary P)⟩

instance {P Q : Type*} [PartialOrder P] [PartialOrder Q] : PartialOrder (OrdinalSum P Q) where
  le x y := match x, y with
    | .inl p₁, .inl p₂ => p₁ ≤ p₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr q₁, .inr q₂ => q₁ ≤ q₂
  le_refl x := by cases x <;> exact le_rfl
  le_trans x y z hxy hyz := by
    cases x with
    | inl p₁ =>
      cases y with
      | inl p₂ =>
        cases z with
        | inl p₃ => exact le_trans hxy hyz
        | inr _ => trivial
      | inr _ =>
        cases z with
        | inl _ => exact False.elim hyz
        | inr _ => trivial
    | inr q₁ =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr q₂ =>
        cases z with
        | inl _ => exact False.elim hyz
        | inr q₃ => exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · exact congrArg OrdinalSum.inl (le_antisymm hxy hyx)
    · cases hyx
    · cases hxy
    · exact congrArg OrdinalSum.inr (le_antisymm hxy hyx)

private lemma sum_ordinalSum {P Q : Type*} [Fintype P] [Fintype Q] (f : OrdinalSum P Q → ℝ) :
    (∑ x : OrdinalSum P Q, f x) = (∑ p : P, f (.inl p)) + (∑ q : Q, f (.inr q)) := by
  let e : P ⊕ Q ≃ OrdinalSum P Q :=
    { toFun := fun s => match s with | Sum.inl p => .inl p | Sum.inr q => .inr q
      invFun := fun s => match s with | .inl p => Sum.inl p | .inr q => Sum.inr q
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  rfl

/-- Helper: every lower set `I` of `P` (even `∅` or `univ`) cuts at most `1` of any dual weight `W` on `P`. -/
private lemma dual_cut_le_one_of_isLowerSet {P : Type*} [Fintype P] [PartialOrder P]
    {W : P → P → ℝ} (hW : IsDualWeight P W) {I : Finset P} (hlow : IsLowerSet (I : Set P)) :
    ∑ i : P, ∑ j : P, (if i ∉ I ∧ j ∈ I then W i j else 0) ≤ 1 := by
  by_cases hne : I.Nonempty
  · by_cases hu : I ≠ Finset.univ
    · exact hW.2.2 I (mem_properIdeals_iff.mpr ⟨hlow, hne, hu⟩)
    · push Not at hu
      have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W i j else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hu]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W i j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hne]
    linarith

/-- **Theorem 6a (Exact Ordinal-Sum Law for Finite CSL Algebras)**:
For ALL finite nonempty posets `P, Q`,
`dim₂*(P ⊕ Q) = dim₂*(P) + dim₂*(Q) + 1` if `P` has a top element AND `Q` has a bottom element,
and `dim₂*(P ⊕ Q) = dim₂*(P) + dim₂*(Q)` otherwise! -/
theorem csl_ordinal_sum_exact (P Q : Type*) [Fintype P] [PartialOrder P] [Nonempty P]
    [Fintype Q] [PartialOrder Q] [Nonempty Q] :
    dim2Star (OrdinalSum P Q) =
      dim2Star P + dim2Star Q +
        if (∃ t : P, ∀ p : P, p ≤ t) ∧ (∃ b : Q, ∀ q : Q, b ≤ q) then 1 else 0 := by
  obtain ⟨lamP, hlamP, hlamP_val⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.1
  obtain ⟨lamQ, hlamQ, hlamQ_val⟩ := (csl_hs_l1_strong_minimax_duality Q).2.2.2.2.1
  obtain ⟨WP, hWP, hWP_val⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.2.1
  obtain ⟨WQ, hWQ, hWQ_val⟩ := (csl_hs_l1_strong_minimax_duality Q).2.2.2.2.2.1
  let allInl : Finset (OrdinalSum P Q) := Finset.univ.image OrdinalSum.inl
  let embP : Finset P → Finset (OrdinalSum P Q) := fun I => I.image OrdinalSum.inl
  let embQ : Finset Q → Finset (OrdinalSum P Q) := fun J => allInl ∪ J.image OrdinalSum.inr
  have hallInl_mem : allInl ∈ properIdeals (OrdinalSum P Q) := by
    obtain ⟨p₀⟩ := ‹Nonempty P›; obtain ⟨q₀⟩ := ‹Nonempty Q›
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨.inl p₀, by simp [allInl]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, allInl, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨p, rfl⟩ := hx
      cases y with
      | inl p' => exact ⟨p', rfl⟩
      | inr _ => exact False.elim hxy
    · intro hu
      have : OrdinalSum.inr q₀ ∈ allInl := hu ▸ Finset.mem_univ _
      simp [allInl] at this
  have hembP_mem : ∀ I ∈ properIdeals P, embP I ∈ properIdeals (OrdinalSum P Q) := by
    intro I hI
    rcases mem_properIdeals_iff.mp hI with ⟨hlow, ⟨p₀, hp₀⟩, _⟩
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨.inl p₀, by simp [embP, hp₀]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, embP, Finset.mem_image] at hx ⊢
      obtain ⟨p, hp, rfl⟩ := hx
      cases y with
      | inl p' => exact ⟨p', hlow hxy hp, rfl⟩
      | inr _ => exact False.elim hxy
    · intro hu
      have : OrdinalSum.inr q₀ ∈ embP I := hu ▸ Finset.mem_univ _
      simp [embP] at this
  have hembQ_mem : ∀ J ∈ properIdeals Q, embQ J ∈ properIdeals (OrdinalSum P Q) := by
    intro J hJ
    rcases mem_properIdeals_iff.mp hJ with ⟨hlow, _, hne_u⟩
    obtain ⟨p₀⟩ := ‹Nonempty P›
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨.inl p₀, by simp [embQ, allInl]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, embQ, Finset.mem_union, allInl, Finset.mem_image, Finset.mem_univ,
        true_and] at hx ⊢
      cases y with
      | inl p' => exact Or.inl ⟨p', rfl⟩
      | inr q' =>
        rcases hx with ⟨p, rfl⟩ | ⟨q, hq, rfl⟩
        · exact False.elim hxy
        · exact Or.inr ⟨q', hlow hxy hq, rfl⟩
    · intro hu
      apply hne_u
      ext q; simp only [Finset.mem_univ, iff_true]
      have : OrdinalSum.inr q ∈ embQ J := hu ▸ Finset.mem_univ _
      simpa [embQ, allInl] using this
  have hembP_inj : Function.Injective embP := fun I₁ I₂ h => by
    ext p
    have := Finset.ext_iff.mp h (.inl p)
    simpa [embP] using this
  have hembQ_inj : Function.Injective embQ := fun J₁ J₂ h => by
    ext q
    have := Finset.ext_iff.mp h (.inr q)
    simpa [embQ, allInl] using this
  -- The three families `embP '' properIdeals P`, `embQ '' properIdeals Q`, `{allInl}` are pairwise disjoint!
  have hdisj_PQ : ∀ I ∈ properIdeals P, ∀ J ∈ properIdeals Q, embP I ≠ embQ J := by
    intro I _ J hJ heq
    rcases (mem_properIdeals_iff.mp hJ).2.1 with ⟨q₀, hq₀⟩
    have : OrdinalSum.inr q₀ ∈ embP I := heq ▸ by simp [embQ, hq₀]
    simp [embP] at this
  have hdisj_PM : ∀ I ∈ properIdeals P, embP I ≠ allInl := by
    intro I hI heq
    apply (mem_properIdeals_iff.mp hI).2.2
    ext p; simp only [Finset.mem_univ, iff_true]
    have : OrdinalSum.inl p ∈ embP I := heq.symm ▸ by simp [allInl]
    simpa [embP] using this
  have hdisj_QM : ∀ J ∈ properIdeals Q, embQ J ≠ allInl := by
    intro J hJ heq
    rcases (mem_properIdeals_iff.mp hJ).2.1 with ⟨q₀, hq₀⟩
    have : OrdinalSum.inr q₀ ∈ allInl := heq ▸ by simp [embQ, hq₀]
    simp [allInl] at this
  -- Pre-compute the lower-set projection lemmas for dual weights
  have hdual_base : ∀ (I : Finset (OrdinalSum P Q)), IsLowerSet (I : Set (OrdinalSum P Q)) →
      (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) +
      (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) ≤ 1 := by
    intro I hlow
    let IP : Finset P := Finset.univ.filter (fun p : P => OrdinalSum.inl p ∈ I)
    let IQ : Finset Q := Finset.univ.filter (fun q : Q => OrdinalSum.inr q ∈ I)
    have hIP_low : IsLowerSet (IP : Set P) := by
      intro x y hxy hx
      simp only [Finset.mem_coe, IP, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hlow hxy hx
    have hIQ_low : IsLowerSet (IQ : Set Q) := by
      intro x y hxy hx
      simp only [Finset.mem_coe, IQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hlow hxy hx
    by_cases hQ_ne : ∃ q : Q, OrdinalSum.inr q ∈ I
    · -- Since `inl p ≤ inr q ∈ I` for ALL `p`, every `inl p ∈ I` so the `P`-sum is `0`!
      obtain ⟨q₀, hq₀⟩ := hQ_ne
      have hP0 : (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
        have hp₁ : OrdinalSum.inl p₁ ∈ I := hlow (show (OrdinalSum.inl p₁ : OrdinalSum P Q) ≤ .inr q₀ by trivial) hq₀
        simp [hp₁]
      rw [hP0, zero_add]
      have hQeq : (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) =
          ∑ q₁ : Q, ∑ q₂ : Q, if q₁ ∉ IQ ∧ q₂ ∈ IQ then WQ q₁ q₂ else 0 :=
        Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by simp [IQ]
      rw [hQeq]
      exact dual_cut_le_one_of_isLowerSet hWQ hIQ_low
    · -- No `inr q ∈ I`, so the `Q`-sum is `0`!
      push Not at hQ_ne
      have hQ0 : (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) = 0 :=
        Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => by simp [hQ_ne q₂]
      rw [hQ0, add_zero]
      have hPeq : (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) =
          ∑ p₁ : P, ∑ p₂ : P, if p₁ ∉ IP ∧ p₂ ∈ IP then WP p₁ p₂ else 0 :=
        Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by simp [IP]
      rw [hPeq]
      exact dual_cut_le_one_of_isLowerSet hWP hIP_low
  -- Split on whether `P` has a top AND `Q` has a bottom!
  by_cases htb : (∃ t : P, ∀ p : P, p ≤ t) ∧ (∃ b : Q, ∀ q : Q, b ≤ q)
  · simp only [htb]
    obtain ⟨⟨t, ht⟩, ⟨b, hb⟩⟩ := htb
    -- Primal: `lamP` on `embP`, `lamQ` on `embQ`, and `1` on `allInl`!
    let SP : Finset (Finset (OrdinalSum P Q)) := (properIdeals P).image embP
    let SQ : Finset (Finset (OrdinalSum P Q)) := (properIdeals Q).image embQ
    let lam : Finset (OrdinalSum P Q) → ℝ := fun K =>
      (if K ∈ SP then ∑ I ∈ properIdeals P with embP I = K, lamP I else 0) +
      (if K ∈ SQ then ∑ J ∈ properIdeals Q with embQ J = K, lamQ J else 0) +
      (if K = allInl then 1 else 0)
    have hlam_embP : ∀ I ∈ properIdeals P, lam (embP I) = lamP I := by
      intro I hI
      have h1 : embP I ∈ SP := Finset.mem_image.mpr ⟨I, hI, rfl⟩
      have h2 : embP I ∉ SQ := fun h => by
        rcases Finset.mem_image.mp h with ⟨J, hJ, hEq⟩; exact hdisj_PQ I hI J hJ hEq.symm
      have h3 : embP I ≠ allInl := hdisj_PM I hI
      simp only [lam, h1, h2, h3, ↓reduceIte, add_zero]
      rw [Finset.sum_filter, Finset.sum_eq_single I]
      · simp
      · intro I' _ hne; simp [show embP I' ≠ embP I from fun h => hne (hembP_inj h)]
      · intro h; exact absurd hI h
    have hlam_embQ : ∀ J ∈ properIdeals Q, lam (embQ J) = lamQ J := by
      intro J hJ
      have h1 : embQ J ∉ SP := fun h => by
        rcases Finset.mem_image.mp h with ⟨I, hI, hEq⟩; exact hdisj_PQ I hI J hJ hEq
      have h2 : embQ J ∈ SQ := Finset.mem_image.mpr ⟨J, hJ, rfl⟩
      have h3 : embQ J ≠ allInl := hdisj_QM J hJ
      simp only [lam, h1, h2, h3, ↓reduceIte, zero_add, add_zero]
      rw [Finset.sum_filter, Finset.sum_eq_single J]
      · simp
      · intro J' _ hne; simp [show embQ J' ≠ embQ J from fun h => hne (hembQ_inj h)]
      · intro h; exact absurd hJ h
    have hlam_mid : lam allInl = 1 := by
      have h1 : allInl ∉ SP := fun h => by
        rcases Finset.mem_image.mp h with ⟨I, hI, hEq⟩; exact hdisj_PM I hI hEq
      have h2 : allInl ∉ SQ := fun h => by
        rcases Finset.mem_image.mp h with ⟨J, hJ, hEq⟩; exact hdisj_QM J hJ hEq
      simp [lam, h1, h2]
    have hlam_nn : ∀ K ∈ properIdeals (OrdinalSum P Q), 0 ≤ lam K := by
      intro K _
      refine add_nonneg (add_nonneg ?_ ?_) (by split_ifs <;> norm_num)
      · split_ifs
        · exact Finset.sum_nonneg fun I hI => hlamP.1 I (Finset.mem_filter.mp hI).1
        · exact le_rfl
      · split_ifs
        · exact Finset.sum_nonneg fun J hJ => hlamQ.1 J (Finset.mem_filter.mp hJ).1
        · exact le_rfl
    have hSP_sub : SP ⊆ properIdeals (OrdinalSum P Q) := by
      intro K hK; rcases Finset.mem_image.mp hK with ⟨I, hI, rfl⟩; exact hembP_mem I hI
    have hSQ_sub : SQ ⊆ properIdeals (OrdinalSum P Q) := by
      intro K hK; rcases Finset.mem_image.mp hK with ⟨J, hJ, rfl⟩; exact hembQ_mem J hJ
    have hlam : IsFrac2Realizer (OrdinalSum P Q) lam := by
      refine ⟨hlam_nn, fun x y hxy => ?_⟩
      cases x with
      | inl p₁ =>
        cases y with
        | inl p₂ =>
          have hp : ¬ p₁ ≤ p₂ := hxy
          have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
              if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
            calc (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if p₁ ∉ I ∧ p₂ ∈ I then lamP I else 0 := hlamP.2 p₁ p₂ hp
              _ = ∑ K ∈ SP, if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
                rw [Finset.sum_image (fun _ _ _ _ h => hembP_inj h)]
                refine Finset.sum_congr rfl fun I hI => by simp [embP, hlam_embP I hI]
              _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                  if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hSP_sub fun K hK _ => by
                  split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
          convert hcalc
        | inr q₂ => exact absurd (show (OrdinalSum.inl p₁ : OrdinalSum P Q) ≤ .inr q₂ by trivial) hxy
      | inr q₁ =>
        cases y with
        | inl p₂ =>
          have h1 : (1 : ℝ) = if OrdinalSum.inr q₁ ∉ allInl ∧ OrdinalSum.inl p₂ ∈ allInl then lam allInl else 0 := by
            simp [allInl, hlam_mid]
          have hle_sum : (if OrdinalSum.inr q₁ ∉ allInl ∧ OrdinalSum.inl p₂ ∈ allInl then lam allInl else 0) ≤
              ∑ K ∈ properIdeals (OrdinalSum P Q),
                if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 :=
            Finset.single_le_sum
              (f := fun K => if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0)
              (fun K hK => by split_ifs <;> [exact hlam_nn K hK; exact le_rfl]) hallInl_mem
          convert h1.le.trans hle_sum
        | inr q₂ =>
          have hq : ¬ q₁ ≤ q₂ := hxy
          have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
              if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 := by
            calc (1 : ℝ) ≤ ∑ J ∈ properIdeals Q, if q₁ ∉ J ∧ q₂ ∈ J then lamQ J else 0 := hlamQ.2 q₁ q₂ hq
              _ = ∑ K ∈ SQ, if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 := by
                rw [Finset.sum_image (fun _ _ _ _ h => hembQ_inj h)]
                refine Finset.sum_congr rfl fun J hJ => by simp [embQ, allInl, hlam_embQ J hJ]
              _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                  if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hSQ_sub fun K hK _ => by
                  split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
          convert hcalc
    have hlam_val : ∑ K ∈ properIdeals (OrdinalSum P Q), lam K = dim2Star P + dim2Star Q + 1 := by
      have hdisj1 : Disjoint SP SQ := Finset.disjoint_left.mpr fun K h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨I, hI, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨J, hJ, hEq⟩
        exact hdisj_PQ I hI J hJ hEq.symm
      have hnot_mid : allInl ∉ SP ∪ SQ := by
        simp only [Finset.mem_union, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases Finset.mem_image.mp h with ⟨I, hI, hEq⟩; exact hdisj_PM I hI hEq
        · rcases Finset.mem_image.mp h with ⟨J, hJ, hEq⟩; exact hdisj_QM J hJ hEq
      have hsub : insert allInl (SP ∪ SQ) ⊆ properIdeals (OrdinalSum P Q) := by
        intro K hK
        rcases Finset.mem_insert.mp hK with rfl | hK'
        · exact hallInl_mem
        · rcases Finset.mem_union.mp hK' with h1 | h2
          · exact hSP_sub h1
          · exact hSQ_sub h2
      rw [← Finset.sum_subset hsub (fun K _ hnot => by
        have h1 : K ≠ allInl := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
        have h2 : K ∉ SP := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
        have h3 : K ∉ SQ := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
        simp [lam, h1, h2, h3])]
      rw [Finset.sum_insert hnot_mid, Finset.sum_union hdisj1, hlam_mid]
      have hsumP : ∑ K ∈ SP, lam K = dim2Star P := by
        rw [Finset.sum_image (fun _ _ _ _ h => hembP_inj h), ← hlamP_val]
        exact Finset.sum_congr rfl fun I hI => hlam_embP I hI
      have hsumQ : ∑ K ∈ SQ, lam K = dim2Star Q := by
        rw [Finset.sum_image (fun _ _ _ _ h => hembQ_inj h), ← hlamQ_val]
        exact Finset.sum_congr rfl fun J hJ => hlam_embQ J hJ
      rw [hsumP, hsumQ]; ring
    -- Dual: `WP` on `P`, `WQ` on `Q`, plus `1` on the bridge pair `(inr b, inl t)`!
    let W : OrdinalSum P Q → OrdinalSum P Q → ℝ := fun x y =>
      match x, y with
      | .inl p₁, .inl p₂ => WP p₁ p₂
      | .inr q₁, .inr q₂ => WQ q₁ q₂
      | .inr q₁, .inl p₂ => if q₁ = b ∧ p₂ = t then 1 else 0
      | .inl _, .inr _ => 0
    have hW : IsDualWeight (OrdinalSum P Q) W := by
      refine ⟨fun x y => by
        cases x <;> cases y
        · exact hWP.1 _ _
        · exact le_rfl
        · dsimp only [W]; split_ifs <;> norm_num
        · exact hWQ.1 _ _,
        fun x y hle => by
          cases x <;> cases y
          · exact hWP.2.1 _ _ hle
          · rfl
          · cases hle
          · exact hWQ.2.1 _ _ hle,
        fun I hI => ?_⟩
      have hlow : IsLowerSet (I : Set (OrdinalSum P Q)) := (mem_properIdeals_iff.mp hI).1
      have hdecomp : (∑ x : OrdinalSum P Q, ∑ y : OrdinalSum P Q, if x ∉ I ∧ y ∈ I then W x y else 0) =
          (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) +
          (if OrdinalSum.inr b ∉ I ∧ OrdinalSum.inl t ∈ I then 1 else 0) := by
        simp_rw [sum_ordinalSum, Finset.sum_add_distrib]
        have h1 : (∑ p₁ : P, ∑ q₂ : Q, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then W (.inl p₁) (.inr q₂) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [W]
        have h2 : (∑ q₁ : Q, ∑ p₂ : P, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then W (.inr q₁) (.inl p₂) else 0) =
            if OrdinalSum.inr b ∉ I ∧ OrdinalSum.inl t ∈ I then 1 else 0 := by
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single t]
            · simp [W]
            · intro p _ hp; simp [W, hp]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro q _ hq; exact Finset.sum_eq_zero fun p _ => by simp [W, hq]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [h1, h2]
        simp only [W]
        ring
      have hle1 : (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) +
          (if OrdinalSum.inr b ∉ I ∧ OrdinalSum.inl t ∈ I then 1 else 0) ≤ 1 := by
        by_cases hbridge : OrdinalSum.inr b ∉ I ∧ OrdinalSum.inl t ∈ I
        · -- Both `P`-sum and `Q`-sum vanish!
          have hP0 : (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
            have hp₁ : OrdinalSum.inl p₁ ∈ I := hlow (show (OrdinalSum.inl p₁ : OrdinalSum P Q) ≤ .inl t from ht p₁) hbridge.2
            simp [hp₁]
          have hQ0 : (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
            have hq₂ : OrdinalSum.inr q₂ ∉ I := fun h => hbridge.1 (hlow (show (OrdinalSum.inr b : OrdinalSum P Q) ≤ .inr q₂ from hb q₂) h)
            simp [hq₂]
          rw [hP0, hQ0, ite_eq_left hbridge]; norm_num
        · rw [ite_eq_right hbridge, add_zero]
          exact hdual_base I hlow
      convert hdecomp.le.trans hle1
    have hW_val : ∑ x : OrdinalSum P Q, ∑ y : OrdinalSum P Q, W x y = dim2Star P + dim2Star Q + 1 := by
      simp_rw [sum_ordinalSum, Finset.sum_add_distrib]
      have h1 : (∑ p₁ : P, ∑ q₂ : Q, W (.inl p₁) (.inr q₂)) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
      have h2 : (∑ q₁ : Q, ∑ p₂ : P, W (.inr q₁) (.inl p₂)) = 1 := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single t]
          · simp [W]
          · intro p _ hp; simp [W, hp]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro q _ hq; exact Finset.sum_eq_zero fun p _ => by simp [W, hq]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [h1, h2]
      change (∑ p₁ : P, ∑ p₂ : P, WP p₁ p₂) + 0 + (1 + ∑ q₁ : Q, ∑ q₂ : Q, WQ q₁ q₂) = _
      rw [hWP_val, hWQ_val]; ring
    exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val
  · -- Case 2: Either `P` has NO top OR `Q` has NO bottom → NO bridge term (`+ 0`)!
    simp only [htb, ↓reduceIte, add_zero]
    let SP : Finset (Finset (OrdinalSum P Q)) := (properIdeals P).image embP
    let SQ : Finset (Finset (OrdinalSum P Q)) := (properIdeals Q).image embQ
    let lam : Finset (OrdinalSum P Q) → ℝ := fun K =>
      (if K ∈ SP then ∑ I ∈ properIdeals P with embP I = K, lamP I else 0) +
      (if K ∈ SQ then ∑ J ∈ properIdeals Q with embQ J = K, lamQ J else 0)
    have hlam_embP : ∀ I ∈ properIdeals P, lam (embP I) = lamP I := by
      intro I hI
      have h1 : embP I ∈ SP := Finset.mem_image.mpr ⟨I, hI, rfl⟩
      have h2 : embP I ∉ SQ := fun h => by
        rcases Finset.mem_image.mp h with ⟨J, hJ, hEq⟩; exact hdisj_PQ I hI J hJ hEq.symm
      simp only [lam, h1, h2, ↓reduceIte, add_zero]
      rw [Finset.sum_filter, Finset.sum_eq_single I]
      · simp
      · intro I' _ hne; simp [show embP I' ≠ embP I from fun h => hne (hembP_inj h)]
      · intro h; exact absurd hI h
    have hlam_embQ : ∀ J ∈ properIdeals Q, lam (embQ J) = lamQ J := by
      intro J hJ
      have h1 : embQ J ∉ SP := fun h => by
        rcases Finset.mem_image.mp h with ⟨I, hI, hEq⟩; exact hdisj_PQ I hI J hJ hEq
      have h2 : embQ J ∈ SQ := Finset.mem_image.mpr ⟨J, hJ, rfl⟩
      simp only [lam, h1, h2, ↓reduceIte, zero_add]
      rw [Finset.sum_filter, Finset.sum_eq_single J]
      · simp
      · intro J' _ hne; simp [show embQ J' ≠ embQ J from fun h => hne (hembQ_inj h)]
      · intro h; exact absurd hJ h
    have hlam_nn : ∀ K ∈ properIdeals (OrdinalSum P Q), 0 ≤ lam K := by
      intro K _
      refine add_nonneg ?_ ?_
      · split_ifs
        · exact Finset.sum_nonneg fun I hI => hlamP.1 I (Finset.mem_filter.mp hI).1
        · exact le_rfl
      · split_ifs
        · exact Finset.sum_nonneg fun J hJ => hlamQ.1 J (Finset.mem_filter.mp hJ).1
        · exact le_rfl
    have hSP_sub : SP ⊆ properIdeals (OrdinalSum P Q) := by
      intro K hK; rcases Finset.mem_image.mp hK with ⟨I, hI, rfl⟩; exact hembP_mem I hI
    have hSQ_sub : SQ ⊆ properIdeals (OrdinalSum P Q) := by
      intro K hK; rcases Finset.mem_image.mp hK with ⟨J, hJ, rfl⟩; exact hembQ_mem J hJ
    have hlam : IsFrac2Realizer (OrdinalSum P Q) lam := by
      refine ⟨hlam_nn, fun x y hxy => ?_⟩
      cases x with
      | inl p₁ =>
        cases y with
        | inl p₂ =>
          have hp : ¬ p₁ ≤ p₂ := hxy
          have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
              if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
            calc (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if p₁ ∉ I ∧ p₂ ∈ I then lamP I else 0 := hlamP.2 p₁ p₂ hp
              _ = ∑ K ∈ SP, if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
                rw [Finset.sum_image (fun _ _ _ _ h => hembP_inj h)]
                refine Finset.sum_congr rfl fun I hI => by simp [embP, hlam_embP I hI]
              _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                  if OrdinalSum.inl p₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hSP_sub fun K hK _ => by
                  split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
          convert hcalc
        | inr q₂ => exact absurd (show (OrdinalSum.inl p₁ : OrdinalSum P Q) ≤ .inr q₂ by trivial) hxy
      | inr q₁ =>
        cases y with
        | inl p₂ =>
          -- Either `P` has no top (so `lamP` covers `(p', p₂)` automatically!) or `Q` has no bottom (so `lamQ` covers `(q₁, q')` automatically!)
          by_cases hPtop : ∃ t : P, ∀ p : P, p ≤ t
          · have hQnobot : ¬ ∃ b : Q, ∀ q : Q, b ≤ q := fun hb => htb ⟨hPtop, hb⟩
            push Not at hQnobot
            obtain ⟨q', hq'⟩ := hQnobot q₁
            have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
              calc (1 : ℝ) ≤ ∑ J ∈ properIdeals Q, if q₁ ∉ J ∧ q' ∈ J then lamQ J else 0 := hlamQ.2 q₁ q' hq'
                _ ≤ ∑ J ∈ properIdeals Q, if q₁ ∉ J then lamQ J else 0 := by
                  refine Finset.sum_le_sum fun J hJ => ?_
                  by_cases h1 : q₁ ∉ J
                  · by_cases h2 : q' ∈ J <;> simp [h1, h2, hlamQ.1 J hJ]
                  · simp [h1]
                _ = ∑ K ∈ SQ, if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
                  rw [Finset.sum_image (fun _ _ _ _ h => hembQ_inj h)]
                  refine Finset.sum_congr rfl fun J hJ => by simp [embQ, allInl, hlam_embQ J hJ]
                _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                    if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hSQ_sub fun K hK _ => by
                    split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
            convert hcalc
          · push Not at hPtop
            obtain ⟨p', hp'⟩ := hPtop p₂
            have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
              calc (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if p' ∉ I ∧ p₂ ∈ I then lamP I else 0 := hlamP.2 p' p₂ hp'
                _ ≤ ∑ I ∈ properIdeals P, if p₂ ∈ I then lamP I else 0 := by
                  refine Finset.sum_le_sum fun I hI => ?_
                  by_cases h2 : p₂ ∈ I
                  · by_cases h1 : p' ∉ I <;> simp [h1, h2, hlamP.1 I hI]
                  · simp [h2]
                _ = ∑ K ∈ SP, if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 := by
                  rw [Finset.sum_image (fun _ _ _ _ h => hembP_inj h)]
                  refine Finset.sum_congr rfl fun I hI => by simp [embP, hlam_embP I hI]
                _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                    if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inl p₂ ∈ K then lam K else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hSP_sub fun K hK _ => by
                    split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
            convert hcalc
        | inr q₂ =>
          have hq : ¬ q₁ ≤ q₂ := hxy
          have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
              if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 := by
            calc (1 : ℝ) ≤ ∑ J ∈ properIdeals Q, if q₁ ∉ J ∧ q₂ ∈ J then lamQ J else 0 := hlamQ.2 q₁ q₂ hq
              _ = ∑ K ∈ SQ, if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 := by
                rw [Finset.sum_image (fun _ _ _ _ h => hembQ_inj h)]
                refine Finset.sum_congr rfl fun J hJ => by simp [embQ, allInl, hlam_embQ J hJ]
              _ ≤ ∑ K ∈ properIdeals (OrdinalSum P Q),
                  if OrdinalSum.inr q₁ ∉ K ∧ OrdinalSum.inr q₂ ∈ K then lam K else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hSQ_sub fun K hK _ => by
                  split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
          convert hcalc
    have hlam_val : ∑ K ∈ properIdeals (OrdinalSum P Q), lam K = dim2Star P + dim2Star Q := by
      have hdisj1 : Disjoint SP SQ := Finset.disjoint_left.mpr fun K h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨I, hI, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨J, hJ, hEq⟩
        exact hdisj_PQ I hI J hJ hEq.symm
      have hsub : SP ∪ SQ ⊆ properIdeals (OrdinalSum P Q) := Finset.union_subset hSP_sub hSQ_sub
      rw [← Finset.sum_subset hsub (fun K _ hnot => by
        have h2 : K ∉ SP := fun h => hnot (Finset.mem_union_left _ h)
        have h3 : K ∉ SQ := fun h => hnot (Finset.mem_union_right _ h)
        simp [lam, h2, h3])]
      rw [Finset.sum_union hdisj1]
      have hsumP : ∑ K ∈ SP, lam K = dim2Star P := by
        rw [Finset.sum_image (fun _ _ _ _ h => hembP_inj h), ← hlamP_val]
        exact Finset.sum_congr rfl fun I hI => hlam_embP I hI
      have hsumQ : ∑ K ∈ SQ, lam K = dim2Star Q := by
        rw [Finset.sum_image (fun _ _ _ _ h => hembQ_inj h), ← hlamQ_val]
        exact Finset.sum_congr rfl fun J hJ => hlam_embQ J hJ
      rw [hsumP, hsumQ]
    let W : OrdinalSum P Q → OrdinalSum P Q → ℝ := fun x y =>
      match x, y with
      | .inl p₁, .inl p₂ => WP p₁ p₂
      | .inr q₁, .inr q₂ => WQ q₁ q₂
      | .inr _, .inl _ => 0
      | .inl _, .inr _ => 0
    have hW : IsDualWeight (OrdinalSum P Q) W := by
      refine ⟨fun x y => by cases x <;> cases y <;> [exact hWP.1 _ _; exact le_rfl; exact le_rfl; exact hWQ.1 _ _],
        fun x y hle => by cases x <;> cases y <;> [exact hWP.2.1 _ _ hle; rfl; cases hle; exact hWQ.2.1 _ _ hle],
        fun I hI => ?_⟩
      have hlow : IsLowerSet (I : Set (OrdinalSum P Q)) := (mem_properIdeals_iff.mp hI).1
      have hdecomp : (∑ x : OrdinalSum P Q, ∑ y : OrdinalSum P Q, if x ∉ I ∧ y ∈ I then W x y else 0) =
          (∑ p₁ : P, ∑ p₂ : P, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then WQ q₁ q₂ else 0) := by
        simp_rw [sum_ordinalSum, Finset.sum_add_distrib]
        have h1 : (∑ p₁ : P, ∑ q₂ : Q, if OrdinalSum.inl p₁ ∉ I ∧ OrdinalSum.inr q₂ ∈ I then W (.inl p₁) (.inr q₂) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [W]
        have h2 : (∑ q₁ : Q, ∑ p₂ : P, if OrdinalSum.inr q₁ ∉ I ∧ OrdinalSum.inl p₂ ∈ I then W (.inr q₁) (.inl p₂) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [W]
        rw [h1, h2]; simp only [W]; ring
      convert hdecomp.le.trans (hdual_base I hlow)
    have hW_val : ∑ x : OrdinalSum P Q, ∑ y : OrdinalSum P Q, W x y = dim2Star P + dim2Star Q := by
      simp_rw [sum_ordinalSum, Finset.sum_add_distrib]
      have h1 : (∑ p₁ : P, ∑ q₂ : Q, W (.inl p₁) (.inr q₂)) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
      have h2 : (∑ q₁ : Q, ∑ p₂ : P, W (.inr q₁) (.inl p₂)) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
      rw [h1, h2]
      change (∑ p₁ : P, ∑ p₂ : P, WP p₁ p₂) + 0 + (0 + ∑ q₁ : Q, ∑ q₂ : Q, WQ q₁ q₂) = _
      rw [hWP_val, hWQ_val]; ring
    exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

/-- Recursive block upper-triangular poset `A_{n_1} ⊕ A_{n_2} ⊕ ⋯ ⊕ A_{n_r}` corresponding to
the block upper-triangular CSL matrix algebra `𝒯(n_1, …, n_r)`. -/
def blockTriPoset : List ℕ → Type
  | [] => PEmpty
  | [n] => AntichainPoset n
  | n :: m :: rest => OrdinalSum (AntichainPoset n) (blockTriPoset (m :: rest))

instance blockTriPosetFintype : (ns : List ℕ) → Fintype (blockTriPoset ns)
  | [] => inferInstanceAs (Fintype PEmpty)
  | [n] => inferInstanceAs (Fintype (AntichainPoset n))
  | n :: m :: rest =>
    letI : Fintype (blockTriPoset (m :: rest)) := blockTriPosetFintype (m :: rest)
    inferInstanceAs (Fintype (OrdinalSum (AntichainPoset n) (blockTriPoset (m :: rest))))

instance blockTriPosetPartialOrder : (ns : List ℕ) → PartialOrder (blockTriPoset ns)
  | [] => inferInstanceAs (PartialOrder PEmpty)
  | [n] => inferInstanceAs (PartialOrder (AntichainPoset n))
  | n :: m :: rest =>
    letI : PartialOrder (blockTriPoset (m :: rest)) := blockTriPosetPartialOrder (m :: rest)
    inferInstanceAs (PartialOrder (OrdinalSum (AntichainPoset n) (blockTriPoset (m :: rest))))

/-- Exact closed-form formula for the HS² / ℓ¹ hyperreflexivity constant of any block
upper-triangular CSL algebra `𝒯(n_1, …, n_r)`: sum of `4 - 2/⌈n_k/2⌉` over all blocks `n_k ≥ 2`
plus the count of adjacent `(1, 1)` scalar blocks! -/
noncomputable def blockTriFormula : List ℕ → ℝ
  | [] => 0
  | [n] => if 2 ≤ n then 4 - 2 / ((n - n / 2 : ℕ) : ℝ) else 0
  | n :: m :: rest =>
      (if 2 ≤ n then 4 - 2 / ((n - n / 2 : ℕ) : ℝ) else 0) +
      blockTriFormula (m :: rest) +
      (if n = 1 ∧ m = 1 then 1 else 0)

private lemma antichain_dim2Star_one : dim2Star (AntichainPoset 1) = 0 := by
  have hF : ¬ (forbidPairs (AntichainPoset 1)).Nonempty := by
    rintro ⟨⟨x, y⟩, hmem⟩
    have hnot : ¬ x ≤ y := mem_forbidPairs_iff.mp hmem
    apply hnot
    cases x with | mk xv => cases y with | mk yv =>
      congr 1; exact Fin.ext (by omega)
  have hlam0 : IsFrac2Realizer (AntichainPoset 1) (0 : Finset (AntichainPoset 1) → ℝ) :=
    ⟨fun _ _ => le_rfl, fun i j hij => absurd ⟨(i, j), mem_forbidPairs_iff.mpr hij⟩ hF⟩
  have hW0 : IsDualWeight (AntichainPoset 1) (0 : AntichainPoset 1 → AntichainPoset 1 → ℝ) :=
    ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
  exact dim2Star_eq_of_primal_dual hlam0 (by simp) hW0 (by simp)

private lemma antichain_hasTop_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ t : AntichainPoset n, ∀ p : AntichainPoset n, p ≤ t) ↔ n = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra hne
    have h2 : 2 ≤ n := by omega
    let x0 : AntichainPoset n := ⟨⟨0, by omega⟩⟩
    let x1 : AntichainPoset n := ⟨⟨1, by omega⟩⟩
    have h0 : x0 = t := ht x0
    have h1 : x1 = t := ht x1
    have heq : x0 = x1 := h0.trans h1.symm
    have : (0 : ℕ) = 1 := congrArg (fun a => a.val.val) heq
    omega
  · rintro rfl
    refine ⟨⟨⟨0, by omega⟩⟩, fun p => ?_⟩
    cases p with | mk pv => congr 1; exact Fin.ext (by omega)

private lemma blockTriPoset_hasBot_iff :
    ∀ (ns : List ℕ), (∀ x ∈ ns, 1 ≤ x) →
      match ns with
      | [] => True
      | m :: _ => (∃ b : blockTriPoset ns, ∀ q : blockTriPoset ns, b ≤ q) ↔ m = 1
  | [], _ => trivial
  | [m], hpos => by
    have hm : 1 ≤ m := hpos m (by simp)
    constructor
    · rintro ⟨b, hb⟩
      by_contra hne
      have h2 : 2 ≤ m := by omega
      let x0 : AntichainPoset m := ⟨⟨0, by omega⟩⟩
      let x1 : AntichainPoset m := ⟨⟨1, by omega⟩⟩
      have heq : x0 = x1 := (hb x0).symm.trans (hb x1)
      have : (0 : ℕ) = 1 := congrArg (fun a => a.val.val) heq
      omega
    · rintro rfl
      refine ⟨⟨⟨0, by omega⟩⟩, fun q => ?_⟩
      cases q with | mk qv => congr 1; exact Fin.ext (by omega)
  | m :: k :: rest, hpos => by
    have hm : 1 ≤ m := hpos m (by simp)
    have hk : 1 ≤ k := hpos k (by simp)
    have hne_rest : Nonempty (blockTriPoset (k :: rest)) := by
      cases rest with
      | nil => exact ⟨⟨⟨0, by omega⟩⟩⟩
      | cons _ _ => exact ⟨OrdinalSum.inl ⟨⟨0, by omega⟩⟩⟩
    constructor
    · rintro ⟨b, hb⟩
      cases b with
      | inl p =>
        by_contra hne
        have h2 : 2 ≤ m := by omega
        let x0 : AntichainPoset m := ⟨⟨0, by omega⟩⟩
        let x1 : AntichainPoset m := ⟨⟨1, by omega⟩⟩
        have h0 : p = x0 := hb (.inl x0)
        have h1 : p = x1 := hb (.inl x1)
        have heq : x0 = x1 := h0.symm.trans h1
        have : (0 : ℕ) = 1 := congrArg (fun a => a.val.val) heq
        omega
      | inr q =>
        have hbad := hb (.inl ⟨⟨0, by omega⟩⟩)
        exact False.elim hbad
    · rintro rfl
      refine ⟨OrdinalSum.inl ⟨⟨0, by omega⟩⟩, fun q => ?_⟩
      cases q with
      | inl pv => cases pv with | mk p => congr 1; exact Fin.ext (by omega)
      | inr _ => trivial

/-- **Theorem 6b (Exact Closed Form for All Block Upper-Triangular Algebras `𝒯(n_1, …, n_r)`)**:
For EVERY list `ns` of positive block sizes (`∀ n ∈ ns, 1 ≤ n`),
`dim₂*(blockTriPoset ns) = blockTriFormula ns`. -/
theorem block_upper_triangular_hs_exact (ns : List ℕ) (hpos : ∀ n ∈ ns, 1 ≤ n) :
    dim2Star (blockTriPoset ns) = blockTriFormula ns := by
  induction ns with
  | nil =>
    have hlam0 : IsFrac2Realizer PEmpty.{1} (fun _ => (0 : ℝ)) :=
      ⟨fun _ _ => le_rfl, fun i _ _ => i.elim⟩
    have hW0 : IsDualWeight PEmpty.{1} (fun _ _ => (0 : ℝ)) :=
      ⟨fun _ _ => le_rfl, fun i _ _ => i.elim, fun _ _ => by simp⟩
    exact dim2Star_eq_of_primal_dual hlam0 (by simp [blockTriFormula]) hW0 (by simp [blockTriFormula])
  | cons n rest ih =>
    cases rest with
    | nil =>
      have hn : 1 ≤ n := hpos n (by simp)
      simp only [blockTriPoset, blockTriFormula]
      by_cases h2 : 2 ≤ n
      · simp only [h2, ↓reduceIte]
        exact (csl_antichain_hs_exact n h2).2.1
      · have h1 : n = 1 := by omega
        subst h1
        simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
        exact antichain_dim2Star_one
    | cons m rest' =>
      have hn : 1 ≤ n := hpos n (by simp)
      have hm : 1 ≤ m := hpos m (by simp)
      have hpos_tail : ∀ x ∈ m :: rest', 1 ≤ x := fun x hx => hpos x (by simp [hx])
      have : Nonempty (AntichainPoset n) := ⟨⟨⟨0, by omega⟩⟩⟩
      have : Nonempty (blockTriPoset (m :: rest')) := by
        cases rest' with
        | nil => exact ⟨⟨⟨0, by omega⟩⟩⟩
        | cons _ _ => exact ⟨OrdinalSum.inl ⟨⟨0, by omega⟩⟩⟩
      change dim2Star (OrdinalSum (AntichainPoset n) (blockTriPoset (m :: rest'))) = _
      rw [csl_ordinal_sum_exact (AntichainPoset n) (blockTriPoset (m :: rest')), ih hpos_tail]
      have htop : (∃ t : AntichainPoset n, ∀ p : AntichainPoset n, p ≤ t) ↔ n = 1 :=
        antichain_hasTop_iff n hn
      have hbot : (∃ b : blockTriPoset (m :: rest'), ∀ q : blockTriPoset (m :: rest'), b ≤ q) ↔ m = 1 :=
        blockTriPoset_hasBot_iff (m :: rest') hpos_tail
      have hhead : dim2Star (AntichainPoset n) = if 2 ≤ n then 4 - 2 / ((n - n / 2 : ℕ) : ℝ) else 0 := by
        by_cases h2 : 2 ≤ n
        · simp only [h2, ↓reduceIte]; exact (csl_antichain_hs_exact n h2).2.1
        · have h1 : n = 1 := by omega
          subst h1; simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]; exact antichain_dim2Star_one
      simp only [blockTriFormula, hhead, htop, hbot]

end OrdinalSumAndBlockTriangular

/-! ## Section 7: Theorem 7 — Tensor Products `𝒜(P) ⊗ 𝒜(Q) ⊆ 𝒜(P × Q)`, Subadditivity,
and Endpoint Additivity -/

section TensorProducts

/-- Kronecker (tensor) product of matrices `A ∈ M_P(K)` and `B ∈ M_Q(K)` in `M_{P × Q}(K)`. -/
def kroneckerProd {P Q K : Type*} [Mul K] (A : Matrix P P K) (B : Matrix Q Q K) :
    Matrix (P × Q) (P × Q) K :=
  Matrix.of fun x y => A x.1 y.1 * B x.2 y.2

/-- Elementary tensors preserve finite CSL operator algebras:
`A ∈ 𝒜(P)` and `B ∈ 𝒜(Q)` imply `A ⊗ B ∈ 𝒜(P × Q)`. -/
theorem kroneckerProd_mem_cslAlg {P Q K : Type*} [PartialOrder P] [PartialOrder Q]
    [CommRing K] {A : Matrix P P K} {B : Matrix Q Q K}
    (hA : A ∈ cslAlg P K) (hB : B ∈ cslAlg Q K) :
    kroneckerProd A B ∈ cslAlg (P × Q) K := by
  intro x y hnotle
  simp only [kroneckerProd, Matrix.of_apply]
  have hor : ¬ x.1 ≤ y.1 ∨ ¬ x.2 ≤ y.2 := by
    by_contra h
    push Not at h
    exact hnotle ⟨h.1, h.2⟩
  rcases hor with h1 | h2
  · rw [hA x.1 y.1 h1, zero_mul]
  · rw [hB x.2 y.2 h2, mul_zero]

private lemma dim2Star_nonneg (P : Type*) [Fintype P] [PartialOrder P] : 0 ≤ dim2Star P := by
  obtain ⟨lam, hlam, hval⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.1
  rw [← hval]
  exact Finset.sum_nonneg hlam.1

/-- **Theorem 7 (Tensor-Product Subadditivity & Endpoint Additivity for Finite CSL Algebras)**:
For ALL finite posets `P, Q`:
1. **Universal Subadditivity**: `dim₂*(P × Q) ≤ dim₂*(P) + dim₂*(Q)`
   (equivalently `κ_HS(𝒜(P × Q))² ≤ κ_HS(𝒜(P))² + κ_HS(𝒜(Q))²` and
   `κ_{ℓ¹}(𝒜(P × Q)) ≤ κ_{ℓ¹}(𝒜(P)) + κ_{ℓ¹}(𝒜(Q))`).
2. **Endpoint Additivity**: if `P` has a bottom and `Q` has a top, OR `P` has a top and `Q` has a
   bottom, then exact equality holds: `dim₂*(P × Q) = dim₂*(P) + dim₂*(Q)`! -/
theorem csl_tensor_product_subadditivity_and_endpoint_equality
    (P Q : Type*) [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q] :
    dim2Star (P × Q) ≤ dim2Star P + dim2Star Q ∧
    ((((∃ b : P, ∀ p : P, b ≤ p) ∧ (∃ t : Q, ∀ q : Q, q ≤ t)) ∨
      ((∃ t : P, ∀ p : P, p ≤ t) ∧ (∃ b : Q, ∀ q : Q, b ≤ q))) →
      dim2Star (P × Q) = dim2Star P + dim2Star Q) := by
  have hsub : dim2Star (P × Q) ≤ dim2Star P + dim2Star Q := by
    by_cases hPne : Nonempty P
    · by_cases hQne : Nonempty Q
      · obtain ⟨p₀⟩ := hPne
        obtain ⟨q₀⟩ := hQne
        obtain ⟨lamP, hlamP, hlamP_val⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.1
        obtain ⟨lamQ, hlamQ, hlamQ_val⟩ := (csl_hs_l1_strong_minimax_duality Q).2.2.2.2.1
        let liftP : Finset P → Finset (P × Q) := fun I => I ×ˢ Finset.univ
        let liftQ : Finset Q → Finset (P × Q) := fun J => Finset.univ ×ˢ J
        have hliftP_mem : ∀ I ∈ properIdeals P, liftP I ∈ properIdeals (P × Q) := by
          intro I hI
          rcases mem_properIdeals_iff.mp hI with ⟨hlow, ⟨p₁, hp₁⟩, hne_u⟩
          refine mem_properIdeals_iff.mpr ⟨?_, ⟨(p₁, q₀), by simp [liftP, hp₁]⟩, ?_⟩
          · intro x y hxy hx
            simp only [Finset.mem_coe, liftP, Finset.mem_product, Finset.mem_univ, and_true] at hx ⊢
            exact hlow hxy.1 hx
          · intro hu
            apply hne_u
            ext p; simp only [Finset.mem_univ, iff_true]
            have : (p, q₀) ∈ liftP I := hu ▸ Finset.mem_univ _
            simpa [liftP] using this
        have hliftQ_mem : ∀ J ∈ properIdeals Q, liftQ J ∈ properIdeals (P × Q) := by
          intro J hJ
          rcases mem_properIdeals_iff.mp hJ with ⟨hlow, ⟨q₁, hq₁⟩, hne_u⟩
          refine mem_properIdeals_iff.mpr ⟨?_, ⟨(p₀, q₁), by simp [liftQ, hq₁]⟩, ?_⟩
          · intro x y hxy hx
            simp only [Finset.mem_coe, liftQ, Finset.mem_product, Finset.mem_univ, true_and] at hx ⊢
            exact hlow hxy.2 hx
          · intro hu
            apply hne_u
            ext q; simp only [Finset.mem_univ, iff_true]
            have : (p₀, q) ∈ liftQ J := hu ▸ Finset.mem_univ _
            simpa [liftQ] using this
        have hliftP_inj : Function.Injective liftP := fun I₁ I₂ h => by
          ext p
          have := Finset.ext_iff.mp h (p, q₀)
          simpa [liftP] using this
        have hliftQ_inj : Function.Injective liftQ := fun J₁ J₂ h => by
          ext q
          have := Finset.ext_iff.mp h (p₀, q)
          simpa [liftQ] using this
        have hdisj_PQ : ∀ I ∈ properIdeals P, ∀ J ∈ properIdeals Q, liftP I ≠ liftQ J := by
          intro I hI J hJ heq
          rcases (mem_properIdeals_iff.mp hI).2.1 with ⟨p₁, hp₁⟩
          apply (mem_properIdeals_iff.mp hJ).2.2
          ext q; simp only [Finset.mem_univ, iff_true]
          have : (p₁, q) ∈ liftQ J := heq ▸ by simp [liftP, hp₁]
          simpa [liftQ] using this
        let SP : Finset (Finset (P × Q)) := (properIdeals P).image liftP
        let SQ : Finset (Finset (P × Q)) := (properIdeals Q).image liftQ
        let lam : Finset (P × Q) → ℝ := fun K =>
          (if K ∈ SP then ∑ I ∈ properIdeals P with liftP I = K, lamP I else 0) +
          (if K ∈ SQ then ∑ J ∈ properIdeals Q with liftQ J = K, lamQ J else 0)
        have hlam_liftP : ∀ I ∈ properIdeals P, lam (liftP I) = lamP I := by
          intro I hI
          have h1 : liftP I ∈ SP := Finset.mem_image.mpr ⟨I, hI, rfl⟩
          have h2 : liftP I ∉ SQ := fun h => by
            rcases Finset.mem_image.mp h with ⟨J, hJ, hEq⟩; exact hdisj_PQ I hI J hJ hEq.symm
          simp only [lam, h1, h2, ↓reduceIte, add_zero]
          rw [Finset.sum_filter, Finset.sum_eq_single I]
          · simp
          · intro I' _ hne; simp [show liftP I' ≠ liftP I from fun h => hne (hliftP_inj h)]
          · intro h; exact absurd hI h
        have hlam_liftQ : ∀ J ∈ properIdeals Q, lam (liftQ J) = lamQ J := by
          intro J hJ
          have h1 : liftQ J ∉ SP := fun h => by
            rcases Finset.mem_image.mp h with ⟨I, hI, hEq⟩; exact hdisj_PQ I hI J hJ hEq
          have h2 : liftQ J ∈ SQ := Finset.mem_image.mpr ⟨J, hJ, rfl⟩
          simp only [lam, h1, h2, ↓reduceIte, zero_add]
          rw [Finset.sum_filter, Finset.sum_eq_single J]
          · simp
          · intro J' _ hne; simp [show liftQ J' ≠ liftQ J from fun h => hne (hliftQ_inj h)]
          · intro h; exact absurd hJ h
        have hlam_nn : ∀ K ∈ properIdeals (P × Q), 0 ≤ lam K := by
          intro K _
          refine add_nonneg ?_ ?_
          · split_ifs
            · exact Finset.sum_nonneg fun I hI => hlamP.1 I (Finset.mem_filter.mp hI).1
            · exact le_rfl
          · split_ifs
            · exact Finset.sum_nonneg fun J hJ => hlamQ.1 J (Finset.mem_filter.mp hJ).1
            · exact le_rfl
        have hSP_sub : SP ⊆ properIdeals (P × Q) := by
          intro K hK; rcases Finset.mem_image.mp hK with ⟨I, hI, rfl⟩; exact hliftP_mem I hI
        have hSQ_sub : SQ ⊆ properIdeals (P × Q) := by
          intro K hK; rcases Finset.mem_image.mp hK with ⟨J, hJ, rfl⟩; exact hliftQ_mem J hJ
        have hlam : IsFrac2Realizer (P × Q) lam := by
          refine ⟨hlam_nn, fun x y hxy => ?_⟩
          have hor : ¬ x.1 ≤ y.1 ∨ ¬ x.2 ≤ y.2 := by
            by_contra h; push Not at h; exact hxy ⟨h.1, h.2⟩
          rcases hor with hp | hq
          · have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (P × Q), if x ∉ K ∧ y ∈ K then lam K else 0 := by
              calc (1 : ℝ) ≤ ∑ I ∈ properIdeals P, if x.1 ∉ I ∧ y.1 ∈ I then lamP I else 0 := hlamP.2 x.1 y.1 hp
                _ = ∑ K ∈ SP, if x ∉ K ∧ y ∈ K then lam K else 0 := by
                  rw [Finset.sum_image (fun _ _ _ _ h => hliftP_inj h)]
                  refine Finset.sum_congr rfl fun I hI => by simp [liftP, hlam_liftP I hI]
                _ ≤ ∑ K ∈ properIdeals (P × Q), if x ∉ K ∧ y ∈ K then lam K else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hSP_sub fun K hK _ => by
                    split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
            convert hcalc
          · have hcalc : (1 : ℝ) ≤ ∑ K ∈ properIdeals (P × Q), if x ∉ K ∧ y ∈ K then lam K else 0 := by
              calc (1 : ℝ) ≤ ∑ J ∈ properIdeals Q, if x.2 ∉ J ∧ y.2 ∈ J then lamQ J else 0 := hlamQ.2 x.2 y.2 hq
                _ = ∑ K ∈ SQ, if x ∉ K ∧ y ∈ K then lam K else 0 := by
                  rw [Finset.sum_image (fun _ _ _ _ h => hliftQ_inj h)]
                  refine Finset.sum_congr rfl fun J hJ => by simp [liftQ, hlam_liftQ J hJ]
                _ ≤ ∑ K ∈ properIdeals (P × Q), if x ∉ K ∧ y ∈ K then lam K else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hSQ_sub fun K hK _ => by
                    split_ifs <;> [exact hlam_nn K hK; exact le_rfl]
            convert hcalc
        have hlam_val : ∑ K ∈ properIdeals (P × Q), lam K = dim2Star P + dim2Star Q := by
          have hdisj1 : Disjoint SP SQ := Finset.disjoint_left.mpr fun K h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨I, hI, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨J, hJ, hEq⟩
            exact hdisj_PQ I hI J hJ hEq.symm
          have hsub' : SP ∪ SQ ⊆ properIdeals (P × Q) := Finset.union_subset hSP_sub hSQ_sub
          rw [← Finset.sum_subset hsub' (fun K _ hnot => by
            have h2 : K ∉ SP := fun h => hnot (Finset.mem_union_left _ h)
            have h3 : K ∉ SQ := fun h => hnot (Finset.mem_union_right _ h)
            simp [lam, h2, h3])]
          rw [Finset.sum_union hdisj1]
          have hsumP : ∑ K ∈ SP, lam K = dim2Star P := by
            rw [Finset.sum_image (fun _ _ _ _ h => hliftP_inj h), ← hlamP_val]
            exact Finset.sum_congr rfl fun I hI => hlam_liftP I hI
          have hsumQ : ∑ K ∈ SQ, lam K = dim2Star Q := by
            rw [Finset.sum_image (fun _ _ _ _ h => hliftQ_inj h), ← hlamQ_val]
            exact Finset.sum_congr rfl fun J hJ => hlam_liftQ J hJ
          rw [hsumP, hsumQ]
        exact hlam_val ▸ dim2Star_le_of_realizer hlam
      · -- `Q` is empty → `P × Q` is empty → `dim2Star (P × Q) = 0 ≤ dim2Star P + dim2Star Q`
        have h0 : dim2Star (P × Q) = 0 := by
          have hlam0 : IsFrac2Realizer (P × Q) (0 : Finset (P × Q) → ℝ) :=
            ⟨fun _ _ => le_rfl, fun x _ _ => absurd ⟨x.2⟩ hQne⟩
          have hW0 : IsDualWeight (P × Q) (0 : (P × Q) → (P × Q) → ℝ) :=
            ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
          exact dim2Star_eq_of_primal_dual hlam0 (by simp) hW0 (by simp)
        rw [h0]
        exact add_nonneg (dim2Star_nonneg P) (dim2Star_nonneg Q)
    · -- `P` is empty → `P × Q` is empty → `dim2Star (P × Q) = 0 ≤ dim2Star P + dim2Star Q`
      have h0 : dim2Star (P × Q) = 0 := by
        have hlam0 : IsFrac2Realizer (P × Q) (0 : Finset (P × Q) → ℝ) :=
          ⟨fun _ _ => le_rfl, fun x _ _ => absurd ⟨x.1⟩ hPne⟩
        have hW0 : IsDualWeight (P × Q) (0 : (P × Q) → (P × Q) → ℝ) :=
          ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
        exact dim2Star_eq_of_primal_dual hlam0 (by simp) hW0 (by simp)
      rw [h0]
      exact add_nonneg (dim2Star_nonneg P) (dim2Star_nonneg Q)
  refine ⟨hsub, fun hend => le_antisymm hsub ?_⟩
  obtain ⟨WP, hWP, hWP_val⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.2.1
  obtain ⟨WQ, hWQ, hWQ_val⟩ := (csl_hs_l1_strong_minimax_duality Q).2.2.2.2.2.1
  rcases hend with ⟨⟨b, hb⟩, ⟨t, ht⟩⟩ | ⟨⟨t, ht⟩, ⟨b, hb⟩⟩
  · -- Branch 1: `b : P` bottom, `t : Q` top. Put `WP` on slice `{t}` and `WQ` on slice `{b}`!
    let W : (P × Q) → (P × Q) → ℝ := fun x y =>
      (if x.2 = t ∧ y.2 = t then WP x.1 y.1 else 0) +
      (if x.1 = b ∧ y.1 = b then WQ x.2 y.2 else 0)
    have hW : IsDualWeight (P × Q) W := by
      refine ⟨fun x y => add_nonneg
          (by split_ifs <;> [exact hWP.1 _ _; exact le_rfl])
          (by split_ifs <;> [exact hWQ.1 _ _; exact le_rfl]),
        fun x y hle => by
          dsimp only [W]
          have h1 : (if x.2 = t ∧ y.2 = t then WP x.1 y.1 else 0) = 0 := by
            split_ifs
            · exact hWP.2.1 _ _ hle.1
            · rfl
          have h2 : (if x.1 = b ∧ y.1 = b then WQ x.2 y.2 else 0) = 0 := by
            split_ifs
            · exact hWQ.2.1 _ _ hle.2
            · rfl
          rw [h1, h2, add_zero],
        fun I hI => ?_⟩
      have hlow : IsLowerSet (I : Set (P × Q)) := (mem_properIdeals_iff.mp hI).1
      have hsplit : (∑ x : P × Q, ∑ y : P × Q, if x ∉ I ∧ y ∈ I then W x y else 0) =
          (∑ p₁ : P, ∑ p₂ : P, if (p₁, t) ∉ I ∧ (p₂, t) ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if (b, q₁) ∉ I ∧ (b, q₂) ∈ I then WQ q₁ q₂ else 0) := by
        have hadd : ∀ x y : P × Q,
            (if x ∉ I ∧ y ∈ I then W x y else 0) =
            (if x ∉ I ∧ y ∈ I then (if x.2 = t ∧ y.2 = t then WP x.1 y.1 else 0) else 0) +
            (if x ∉ I ∧ y ∈ I then (if x.1 = b ∧ y.1 = b then WQ x.2 y.2 else 0) else 0) := by
          intro x y; dsimp only [W]; split_ifs <;> ring
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single t]
          · refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.sum_eq_single t]
            · simp
            · intro q _ hq; simp [hq]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq]
          · intro h; exact absurd (Finset.mem_univ t) h
        · simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single b]
            · refine Finset.sum_congr rfl fun q₂ _ => by simp
            · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp]
            · intro h; exact absurd (Finset.mem_univ b) h
          · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hp]
          · intro h; exact absurd (Finset.mem_univ b) h
      have hle1 : (∑ p₁ : P, ∑ p₂ : P, if (p₁, t) ∉ I ∧ (p₂, t) ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if (b, q₁) ∉ I ∧ (b, q₂) ∈ I then WQ q₁ q₂ else 0) ≤ 1 := by
        by_cases hbt : (b, t) ∈ I
        · -- `(b, q) ≤ (b, t) ∈ I` for all `q`, so the `Q`-sum is `0`!
          have hQ0 : (∑ q₁ : Q, ∑ q₂ : Q, if (b, q₁) ∉ I ∧ (b, q₂) ∈ I then WQ q₁ q₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
            have hmem : (b, q₁) ∈ I := hlow (show (b, q₁) ≤ (b, t) from ⟨le_rfl, ht q₁⟩) hbt
            simp [hmem]
          rw [hQ0, add_zero]
          let IP : Finset P := Finset.univ.filter (fun p : P => (p, t) ∈ I)
          have hIP_low : IsLowerSet (IP : Set P) := by
            intro x y hxy hx
            simp only [Finset.mem_coe, IP, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hlow (show (y, t) ≤ (x, t) from ⟨hxy, le_rfl⟩) hx
          have hPeq : (∑ p₁ : P, ∑ p₂ : P, if (p₁, t) ∉ I ∧ (p₂, t) ∈ I then WP p₁ p₂ else 0) =
              ∑ p₁ : P, ∑ p₂ : P, if p₁ ∉ IP ∧ p₂ ∈ IP then WP p₁ p₂ else 0 :=
            Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by simp [IP]
          rw [hPeq]
          exact dual_cut_le_one_of_isLowerSet hWP hIP_low
        · -- `(b, t) ≤ (p, t)` so `(p, t) ∉ I` for all `p`, hence the `P`-sum is `0`!
          have hP0 : (∑ p₁ : P, ∑ p₂ : P, if (p₁, t) ∉ I ∧ (p₂, t) ∈ I then WP p₁ p₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
            have hnot : (p₂, t) ∉ I := fun h => hbt (hlow (show (b, t) ≤ (p₂, t) from ⟨hb p₂, le_rfl⟩) h)
            simp [hnot]
          rw [hP0, zero_add]
          let IQ : Finset Q := Finset.univ.filter (fun q : Q => (b, q) ∈ I)
          have hIQ_low : IsLowerSet (IQ : Set Q) := by
            intro x y hxy hx
            simp only [Finset.mem_coe, IQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hlow (show (b, y) ≤ (b, x) from ⟨le_rfl, hxy⟩) hx
          have hQeq : (∑ q₁ : Q, ∑ q₂ : Q, if (b, q₁) ∉ I ∧ (b, q₂) ∈ I then WQ q₁ q₂ else 0) =
              ∑ q₁ : Q, ∑ q₂ : Q, if q₁ ∉ IQ ∧ q₂ ∈ IQ then WQ q₁ q₂ else 0 :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by simp [IQ]
          rw [hQeq]
          exact dual_cut_le_one_of_isLowerSet hWQ hIQ_low
      convert hsplit.le.trans hle1
    have hW_val : ∑ x : P × Q, ∑ y : P × Q, W x y = dim2Star P + dim2Star Q := by
      simp only [W]
      simp_rw [Finset.sum_add_distrib]
      rw [← hWP_val, ← hWQ_val]
      congr 1
      · simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single t]
        · refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.sum_eq_single t]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq]
        · intro h; exact absurd (Finset.mem_univ t) h
      · simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun q₂ _ => by simp
          · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ b) h
    exact hW_val ▸ le_dim2Star_of_dual hW
  · -- Branch 2: `t : P` top, `b : Q` bottom. Put `WP` on slice `{b}` and `WQ` on slice `{t}`!
    let W : (P × Q) → (P × Q) → ℝ := fun x y =>
      (if x.2 = b ∧ y.2 = b then WP x.1 y.1 else 0) +
      (if x.1 = t ∧ y.1 = t then WQ x.2 y.2 else 0)
    have hW : IsDualWeight (P × Q) W := by
      refine ⟨fun x y => add_nonneg
          (by split_ifs <;> [exact hWP.1 _ _; exact le_rfl])
          (by split_ifs <;> [exact hWQ.1 _ _; exact le_rfl]),
        fun x y hle => by
          dsimp only [W]
          have h1 : (if x.2 = b ∧ y.2 = b then WP x.1 y.1 else 0) = 0 := by
            split_ifs
            · exact hWP.2.1 _ _ hle.1
            · rfl
          have h2 : (if x.1 = t ∧ y.1 = t then WQ x.2 y.2 else 0) = 0 := by
            split_ifs
            · exact hWQ.2.1 _ _ hle.2
            · rfl
          rw [h1, h2, add_zero],
        fun I hI => ?_⟩
      have hlow : IsLowerSet (I : Set (P × Q)) := (mem_properIdeals_iff.mp hI).1
      have hsplit : (∑ x : P × Q, ∑ y : P × Q, if x ∉ I ∧ y ∈ I then W x y else 0) =
          (∑ p₁ : P, ∑ p₂ : P, if (p₁, b) ∉ I ∧ (p₂, b) ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if (t, q₁) ∉ I ∧ (t, q₂) ∈ I then WQ q₁ q₂ else 0) := by
        have hadd : ∀ x y : P × Q,
            (if x ∉ I ∧ y ∈ I then W x y else 0) =
            (if x ∉ I ∧ y ∈ I then (if x.2 = b ∧ y.2 = b then WP x.1 y.1 else 0) else 0) +
            (if x ∉ I ∧ y ∈ I then (if x.1 = t ∧ y.1 = t then WQ x.2 y.2 else 0) else 0) := by
          intro x y; dsimp only [W]; split_ifs <;> ring
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro q _ hq; simp [hq]
            · intro h; exact absurd (Finset.mem_univ b) h
          · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq]
          · intro h; exact absurd (Finset.mem_univ b) h
        · simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single t]
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single t]
            · refine Finset.sum_congr rfl fun q₂ _ => by simp
            · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp]
            · intro h; exact absurd (Finset.mem_univ t) h
          · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hp]
          · intro h; exact absurd (Finset.mem_univ t) h
      have hle1 : (∑ p₁ : P, ∑ p₂ : P, if (p₁, b) ∉ I ∧ (p₂, b) ∈ I then WP p₁ p₂ else 0) +
          (∑ q₁ : Q, ∑ q₂ : Q, if (t, q₁) ∉ I ∧ (t, q₂) ∈ I then WQ q₁ q₂ else 0) ≤ 1 := by
        by_cases htb : (t, b) ∈ I
        · -- `(p, b) ≤ (t, b) ∈ I` for all `p`, so the `P`-sum is `0`!
          have hP0 : (∑ p₁ : P, ∑ p₂ : P, if (p₁, b) ∉ I ∧ (p₂, b) ∈ I then WP p₁ p₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
            have hmem : (p₁, b) ∈ I := hlow (show (p₁, b) ≤ (t, b) from ⟨ht p₁, le_rfl⟩) htb
            simp [hmem]
          rw [hP0, zero_add]
          let IQ : Finset Q := Finset.univ.filter (fun q : Q => (t, q) ∈ I)
          have hIQ_low : IsLowerSet (IQ : Set Q) := by
            intro x y hxy hx
            simp only [Finset.mem_coe, IQ, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hlow (show (t, y) ≤ (t, x) from ⟨le_rfl, hxy⟩) hx
          have hQeq : (∑ q₁ : Q, ∑ q₂ : Q, if (t, q₁) ∉ I ∧ (t, q₂) ∈ I then WQ q₁ q₂ else 0) =
              ∑ q₁ : Q, ∑ q₂ : Q, if q₁ ∉ IQ ∧ q₂ ∈ IQ then WQ q₁ q₂ else 0 :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by simp [IQ]
          rw [hQeq]
          exact dual_cut_le_one_of_isLowerSet hWQ hIQ_low
        · -- `(t, b) ≤ (t, q)` so `(t, q) ∉ I` for all `q`, hence the `Q`-sum is `0`!
          have hQ0 : (∑ q₁ : Q, ∑ q₂ : Q, if (t, q₁) ∉ I ∧ (t, q₂) ∈ I then WQ q₁ q₂ else 0) = 0 := by
            refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
            have hnot : (t, q₂) ∉ I := fun h => htb (hlow (show (t, b) ≤ (t, q₂) from ⟨le_rfl, hb q₂⟩) h)
            simp [hnot]
          rw [hQ0, add_zero]
          let IP : Finset P := Finset.univ.filter (fun p : P => (p, b) ∈ I)
          have hIP_low : IsLowerSet (IP : Set P) := by
            intro x y hxy hx
            simp only [Finset.mem_coe, IP, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hlow (show (y, b) ≤ (x, b) from ⟨hxy, le_rfl⟩) hx
          have hPeq : (∑ p₁ : P, ∑ p₂ : P, if (p₁, b) ∉ I ∧ (p₂, b) ∈ I then WP p₁ p₂ else 0) =
              ∑ p₁ : P, ∑ p₂ : P, if p₁ ∉ IP ∧ p₂ ∈ IP then WP p₁ p₂ else 0 :=
            Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by simp [IP]
          rw [hPeq]
          exact dual_cut_le_one_of_isLowerSet hWP hIP_low
      convert hsplit.le.trans hle1
    have hW_val : ∑ x : P × Q, ∑ y : P × Q, W x y = dim2Star P + dim2Star Q := by
      simp only [W]
      simp_rw [Finset.sum_add_distrib]
      rw [← hWP_val, ← hWQ_val]
      congr 1
      · simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro q _ hq; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq]
        · intro h; exact absurd (Finset.mem_univ b) h
      · simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single t]
        · refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_eq_single t]
          · refine Finset.sum_congr rfl fun q₂ _ => by simp
          · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp]
          · intro h; exact absurd (Finset.mem_univ t) h
        · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ t) h
    exact hW_val ▸ le_dim2Star_of_dual hW

end TensorProducts

/-! ## Section 8: Theorem 8 — Adjoint Self-Duality `𝒜(P)* = 𝒜(Pᵒᵈ)` and `C_2` Rigidity -/

section AdjointDualityAndRigidity

/-- **Theorem 8a (Adjoint Algebra Identification)**:
Matrix transposition is a bijection between `𝒜(P)` and `𝒜(Pᵒᵈ)`. -/
theorem transpose_mem_cslAlg_orderDual {P K : Type*} [PartialOrder P] [CommRing K]
    (A : Matrix P P K) :
    A ∈ cslAlg P K ↔
      Matrix.of (fun i j : Pᵒᵈ => A (OrderDual.ofDual j) (OrderDual.ofDual i)) ∈ cslAlg Pᵒᵈ K := by
  constructor
  · intro hA i j hnotle
    exact hA (OrderDual.ofDual j) (OrderDual.ofDual i) hnotle
  · intro hAd i j hnotle
    exact hAd (OrderDual.toDual j) (OrderDual.toDual i) hnotle

private lemma dim2Star_orderDual_le (P : Type*) [Fintype P] [PartialOrder P] :
    dim2Star Pᵒᵈ ≤ dim2Star P := by
  obtain ⟨lam, hlam, hlam_val⟩ := (csl_hs_l1_strong_minimax_duality P).2.2.2.2.1
  let dualMap : Finset P → Finset Pᵒᵈ := fun I => Iᶜ.image OrderDual.toDual
  have hdual_mem : ∀ I ∈ properIdeals P, dualMap I ∈ properIdeals Pᵒᵈ := by
    intro I hI
    rcases mem_properIdeals_iff.mp hI with ⟨hlow, ⟨p₀, hp₀⟩, hne_u⟩
    have hex_not : ∃ p₁ : P, p₁ ∉ I := by
      by_contra hall; push Not at hall
      exact hne_u (Finset.ext fun p => by simp [hall p])
    obtain ⟨p₁, hp₁⟩ := hex_not
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨OrderDual.toDual p₁, by simp [dualMap, hp₁]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, dualMap, Finset.mem_image, Finset.mem_compl] at hx ⊢
      obtain ⟨p, hp, rfl⟩ := hx
      refine ⟨OrderDual.ofDual y, ?_, rfl⟩
      intro hy_in
      exact hp (hlow hxy hy_in)
    · intro hu
      have : OrderDual.toDual p₀ ∈ dualMap I := hu ▸ Finset.mem_univ _
      simp [dualMap, hp₀] at this
  have hdual_inj : Function.Injective dualMap := fun I₁ I₂ h => by
    ext p
    have := Finset.ext_iff.mp h (OrderDual.toDual p)
    simp only [dualMap, Finset.mem_image, Finset.mem_compl] at this
    constructor
    · intro h1; by_contra h2
      have : ∃ a, a ∉ I₁ ∧ OrderDual.toDual a = OrderDual.toDual p := this.mpr ⟨p, h2, rfl⟩
      rcases this with ⟨a, ha, heq⟩
      exact ha ((OrderDual.toDual.injective heq) ▸ h1)
    · intro h2; by_contra h1
      have : ∃ a, a ∉ I₂ ∧ OrderDual.toDual a = OrderDual.toDual p := this.mp ⟨p, h1, rfl⟩
      rcases this with ⟨a, ha, heq⟩
      exact ha ((OrderDual.toDual.injective heq) ▸ h2)
  have hdual_bij : (properIdeals P).image dualMap = properIdeals Pᵒᵈ := by
    ext J
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact hdual_mem I hI
    · intro hJ
      let I : Finset P := (J.image OrderDual.ofDual)ᶜ
      have hI_mem : I ∈ properIdeals P := by
        rcases mem_properIdeals_iff.mp hJ with ⟨hlow, ⟨x₀, hx₀⟩, hne_u⟩
        have hex_not : ∃ x₁ : Pᵒᵈ, x₁ ∉ J := by
          by_contra hall; push Not at hall
          exact hne_u (Finset.ext fun x => by simp [hall x])
        obtain ⟨x₁, hx₁⟩ := hex_not
        refine mem_properIdeals_iff.mpr ⟨?_, ⟨OrderDual.ofDual x₁, by simp [I, hx₁]⟩, ?_⟩
        · intro a b hab ha
          simp only [Finset.mem_coe, I, Finset.mem_compl, Finset.mem_image] at ha ⊢
          rintro ⟨y, hy, hyeq⟩
          apply ha
          refine ⟨OrderDual.toDual a, hlow (show (OrderDual.toDual a : Pᵒᵈ) ≤ y from ?_) hy, rfl⟩
          change OrderDual.ofDual y ≤ a
          rw [hyeq]; exact hab
        · intro hu
          have : OrderDual.ofDual x₀ ∈ I := hu ▸ Finset.mem_univ _
          simp [I, hx₀] at this
      have hI_eq : dualMap I = J := by
        ext x
        simp only [dualMap, I, compl_compl, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
        · intro hx; exact ⟨OrderDual.ofDual x, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨I, hI_mem, hI_eq⟩
  let lamD : Finset Pᵒᵈ → ℝ := fun J => lam ((J.image OrderDual.ofDual)ᶜ)
  have hlamD_eval : ∀ I : Finset P, lamD (dualMap I) = lam I := by
    intro I
    have hEq : ((dualMap I).image OrderDual.ofDual)ᶜ = I := by
      ext p; simp [dualMap]
    simp [lamD, hEq]
  have hlamD : IsFrac2Realizer Pᵒᵈ lamD := by
    refine ⟨fun J hJ => ?_, fun i j hij => ?_⟩
    · rw [← hdual_bij] at hJ
      rcases Finset.mem_image.mp hJ with ⟨I, hI, rfl⟩
      rw [hlamD_eval I]; exact hlam.1 I hI
    · have hnot : ¬ OrderDual.ofDual j ≤ OrderDual.ofDual i := hij
      have hcalc : (1 : ℝ) ≤ ∑ J ∈ properIdeals Pᵒᵈ, if i ∉ J ∧ j ∈ J then lamD J else 0 := by
        calc (1 : ℝ) ≤ ∑ I ∈ properIdeals P,
              if OrderDual.ofDual j ∉ I ∧ OrderDual.ofDual i ∈ I then lam I else 0 :=
            hlam.2 (OrderDual.ofDual j) (OrderDual.ofDual i) hnot
          _ = ∑ J ∈ properIdeals Pᵒᵈ, if i ∉ J ∧ j ∈ J then lamD J else 0 := by
            rw [← hdual_bij, Finset.sum_image (fun _ _ _ _ h => hdual_inj h)]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [hlamD_eval I]
            have hiff : (OrderDual.ofDual j ∉ I ∧ OrderDual.ofDual i ∈ I) ↔
                (i ∉ dualMap I ∧ j ∈ dualMap I) := by
              simp only [dualMap, Finset.mem_image, Finset.mem_compl, not_exists, not_and]
              constructor
              · rintro ⟨hj, hi⟩
                exact ⟨fun x hx heq => hx (by rw [← OrderDual.ofDual_toDual x, heq]; exact hi),
                  ⟨OrderDual.ofDual j, hj, rfl⟩⟩
              · rintro ⟨h1, ⟨a, ha, rfl⟩⟩
                exact ⟨ha, by by_contra hi; exact h1 _ hi rfl⟩
            by_cases hc : OrderDual.ofDual j ∉ I ∧ OrderDual.ofDual i ∈ I
            · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
            · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
      convert hcalc
  have hsum_eq : ∑ J ∈ properIdeals Pᵒᵈ, lamD J = dim2Star P := by
    rw [← hdual_bij, Finset.sum_image (fun _ _ _ _ h => hdual_inj h), ← hlam_val]
    exact Finset.sum_congr rfl fun I _ => hlamD_eval I
  exact hsum_eq ▸ dim2Star_le_of_realizer hlamD

/-- **Theorem 8b (Adjoint / Order-Dual Self-Duality)**:
For EVERY finite poset `P`, `dim₂*(Pᵒᵈ) = dim₂*(P)`, `κ_HS(𝒜(P)*)² = κ_HS(𝒜(P))²`,
and `κ_{ℓ¹}(𝒜(P)*) = κ_{ℓ¹}(𝒜(P))`. -/
theorem csl_adjoint_duality (P : Type*) [Fintype P] [PartialOrder P] :
    dim2Star Pᵒᵈ = dim2Star P ∧
    hsHyperrefSq Pᵒᵈ = hsHyperrefSq P ∧
    l1Hyperref Pᵒᵈ = l1Hyperref P := by
  have h1 : dim2Star Pᵒᵈ = dim2Star P :=
    le_antisymm (dim2Star_orderDual_le P) (dim2Star_orderDual_le Pᵒᵈ)
  have hP := csl_hs_l1_strong_minimax_duality P
  have hPd := csl_hs_l1_strong_minimax_duality Pᵒᵈ
  exact ⟨h1, by rw [hPd.1, hP.1, h1], by rw [hPd.2.1, hP.2.1, h1]⟩

/-- Universal lower bound for `|P| ≥ 3`: EVERY finite poset with at least 3 elements has
`dim₂*(P) ≥ 2` (certified by a 2-pair dual packing: either an incomparable pair `{(a, b), (b, a)}`
or a 3-chain `{(b, a), (c, b)}`). -/
lemma two_le_dim2Star_of_three_le_card (P : Type*) [Fintype P] [PartialOrder P]
    (h3 : 3 ≤ Fintype.card P) : 2 ≤ dim2Star P := by
  -- Extract 3 distinct elements `x, y, z : P`
  have h1 : (0 : ℕ) < (Finset.univ : Finset P).card := by rw [Finset.card_univ]; omega
  obtain ⟨x, _⟩ := Finset.card_pos.mp h1
  have h2 : (0 : ℕ) < ((Finset.univ : Finset P).erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
  have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
  have h3' : (0 : ℕ) < (((Finset.univ : Finset P).erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h3'
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  -- Helper: any incomparable pair `(a, b)` gives `2 ≤ dim2Star P` via weight `1` on `(a, b)` and `(b, a)`!
  have hinc : ∀ a b : P, ¬ a ≤ b → ¬ b ≤ a → 2 ≤ dim2Star P := by
    intro a b hab hba
    let W : P → P → ℝ := fun i j => (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)
    have hW : IsDualWeight P W := by
      refine ⟨fun _ _ => by dsimp only [W]; positivity,
        fun i j hle => by
          have h1 : ¬ (i = a ∧ j = b) := fun ⟨hi, hj⟩ => hab (hi ▸ hj ▸ hle)
          have h2 : ¬ (i = b ∧ j = a) := fun ⟨hi, hj⟩ => hba (hi ▸ hj ▸ hle)
          simp [W, h1, h2],
        fun I _ => ?_⟩
      have hpair : ∀ u v : P,
          (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (if i = u ∧ j = v then (1 : ℝ) else 0) else 0) =
          if u ∉ I ∧ v ∈ I then 1 else 0 := by
        intro u v
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hsplit : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W i j else 0) =
          (if a ∉ I ∧ b ∈ I then (1 : ℝ) else 0) + (if b ∉ I ∧ a ∈ I then (1 : ℝ) else 0) := by
        have h' : ∀ i j : P, (if i ∉ I ∧ j ∈ I then W i j else 0) =
            (if i ∉ I ∧ j ∈ I then (if i = a ∧ j = b then (1 : ℝ) else 0) else 0) +
            (if i ∉ I ∧ j ∈ I then (if i = b ∧ j = a then (1 : ℝ) else 0) else 0) := by
          intro i j; dsimp only [W]; split_ifs <;> ring
        simp_rw [h', Finset.sum_add_distrib, hpair]
      have hle1 : (if a ∉ I ∧ b ∈ I then (1 : ℝ) else 0) + (if b ∉ I ∧ a ∈ I then (1 : ℝ) else 0) ≤ 1 := by
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb]
      convert hsplit.le.trans hle1
    have hW_val : ∑ i : P, ∑ j : P, W i j = 2 := by
      have h1 : ∀ u v : P, (∑ i : P, ∑ j : P, if i = u ∧ j = v then (1 : ℝ) else 0) = 1 := by
        intro u v
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp only [W]; simp_rw [Finset.sum_add_distrib, h1]; norm_num
    exact hW_val ▸ le_dim2Star_of_dual hW
  -- Helper: any 3-chain `a < b < c` gives `2 ≤ dim2Star P` via weight `1` on `(b, a)` and `(c, b)`!
  have hchain : ∀ a b c : P, a ≤ b → b ≤ c → a ≠ b → b ≠ c → 2 ≤ dim2Star P := by
    intro a b c hab hbc hne1 hne2
    have hba : ¬ b ≤ a := fun h => hne1 (le_antisymm hab h)
    have hcb : ¬ c ≤ b := fun h => hne2 (le_antisymm hbc h)
    let W : P → P → ℝ := fun i j => (if i = b ∧ j = a then 1 else 0) + (if i = c ∧ j = b then 1 else 0)
    have hW : IsDualWeight P W := by
      refine ⟨fun _ _ => by dsimp only [W]; positivity,
        fun i j hle => by
          have h1 : ¬ (i = b ∧ j = a) := fun ⟨hi, hj⟩ => hba (hi ▸ hj ▸ hle)
          have h2 : ¬ (i = c ∧ j = b) := fun ⟨hi, hj⟩ => hcb (hi ▸ hj ▸ hle)
          simp [W, h1, h2],
        fun I _ => ?_⟩
      have hpair : ∀ u v : P,
          (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then (if i = u ∧ j = v then (1 : ℝ) else 0) else 0) =
          if u ∉ I ∧ v ∈ I then 1 else 0 := by
        intro u v
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hsplit : (∑ i : P, ∑ j : P, if i ∉ I ∧ j ∈ I then W i j else 0) =
          (if b ∉ I ∧ a ∈ I then (1 : ℝ) else 0) + (if c ∉ I ∧ b ∈ I then (1 : ℝ) else 0) := by
        have h' : ∀ i j : P, (if i ∉ I ∧ j ∈ I then W i j else 0) =
            (if i ∉ I ∧ j ∈ I then (if i = b ∧ j = a then (1 : ℝ) else 0) else 0) +
            (if i ∉ I ∧ j ∈ I then (if i = c ∧ j = b then (1 : ℝ) else 0) else 0) := by
          intro i j; dsimp only [W]; split_ifs <;> ring
        simp_rw [h', Finset.sum_add_distrib, hpair]
      have hle1 : (if b ∉ I ∧ a ∈ I then (1 : ℝ) else 0) + (if c ∉ I ∧ b ∈ I then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hb : b ∈ I <;> simp [hb] <;> split_ifs <;> norm_num
      convert hsplit.le.trans hle1
    have hW_val : ∑ i : P, ∑ j : P, W i j = 2 := by
      have h1 : ∀ u v : P, (∑ i : P, ∑ j : P, if i = u ∧ j = v then (1 : ℝ) else 0) = 1 := by
        intro u v
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [hi]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp only [W]; simp_rw [Finset.sum_add_distrib, h1]; norm_num
    exact hW_val ▸ le_dim2Star_of_dual hW
  -- Either some pair among `{x, y, z}` is incomparable, or all three form a 3-chain!
  by_cases c1 : x ≤ y ∨ y ≤ x
  · by_cases c2 : y ≤ z ∨ z ≤ y
    · by_cases c3 : x ≤ z ∨ z ≤ x
      · rcases c1 with hxy_le | hyx_le <;> rcases c2 with hyz_le | hzy_le <;> rcases c3 with hxz_le | hzx_le
        · exact hchain x y z hxy_le hyz_le hxy.symm hzy.symm
        · exact absurd (le_antisymm (le_trans hxy_le hyz_le) hzx_le) hzx.symm
        · exact hchain x z y hxz_le hzy_le hzx.symm hzy
        · exact hchain z x y hzx_le hxy_le hzx hxy.symm
        · exact hchain y x z hyx_le hxz_le hxy hzx.symm
        · exact hchain y z x hyz_le hzx_le hzy.symm hzx
        · exact absurd (le_antisymm (le_trans hzy_le hyx_le) hxz_le) hzx
        · exact hchain z y x hzy_le hyx_le hzy hxy
      · push Not at c3; exact hinc x z c3.1 c3.2
    · push Not at c2; exact hinc y z c2.1 c2.2
  · push Not at c1; exact hinc x y c1.1 c1.2

/-- **Theorem 8c (Exact `C_2` Rigidity: `dim₂*(P) = 1 ↔ P ≃o Fin 2`)**:
A finite poset `P` satisfies `dim₂*(P) = 1` (equivalently `κ_HS(𝒜(P))² = κ_{ℓ¹}(𝒜(P)) = 1`)
if and only if `P` is order-isomorphic to the 2-element chain `C_2` (`Fin 2`). -/
theorem csl_hs_c2_rigidity (P : Type*) [Fintype P] [PartialOrder P] :
    dim2Star P = 1 ↔ Nonempty (P ≃o Fin 2) := by
  constructor
  · intro h1
    by_cases hcard3 : 3 ≤ Fintype.card P
    · have h2 := two_le_dim2Star_of_three_le_card P hcard3
      linarith
    · by_cases hcard1 : Fintype.card P ≤ 1
      · have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hcard1
        have hlam0 : IsFrac2Realizer P (0 : Finset P → ℝ) :=
          ⟨fun _ _ => le_rfl, fun i j hij => absurd (Subsingleton.elim i j ▸ le_rfl) hij⟩
        have hW0 : IsDualWeight P (0 : P → P → ℝ) :=
          ⟨fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ => by simp⟩
        have h0 : dim2Star P = 0 := dim2Star_eq_of_primal_dual hlam0 (by simp) hW0 (by simp)
        linarith
      · have hcard2 : Fintype.card P = 2 := by omega
        obtain ⟨x, _⟩ := Finset.card_pos.mp (show 0 < (Finset.univ : Finset P).card by rw [Finset.card_univ]; omega)
        have her : ((Finset.univ : Finset P).erase x).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her
        have hy_mem : y ∈ (Finset.univ : Finset P).erase x := hy_eq ▸ Finset.mem_singleton_self y
        have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem).1
        have hall : ∀ p : P, p = x ∨ p = y := by
          intro p
          by_cases hp : p = x
          · exact Or.inl hp
          · right
            have : p ∈ (Finset.univ : Finset P).erase x := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
            rw [hy_eq, Finset.mem_singleton] at this
            exact this
        -- Rule out the 2-element antichain (which has `dim2Star = 2 ≠ 1`)!
        have hcomp : x ≤ y ∨ y ≤ x := by
          by_contra hinc
          push Not at hinc
          let eA : P ≃o AntichainPoset 2 :=
            { toFun := fun p => if p = x then ⟨0⟩ else ⟨1⟩
              invFun := fun a => if a.val = 0 then x else y
              left_inv := fun p => by
                rcases hall p with rfl | rfl
                · simp
                · simp [hyx]
              right_inv := fun a => by
                rcases a with ⟨av⟩; fin_cases av
                · simp
                · simp [hyx]
              map_rel_iff' := by
                intro a b
                rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
                · simp
                · simp [hyx, hinc.1]; intro h; cases h
                · simp [hyx, hinc.2]; intro h; cases h
                · simp [hyx] }
          have hA2 : dim2Star P = 2 := by
            rw [dim2Star_congr eA]
            have h2 := (csl_antichain_hs_exact 2 le_rfl).2.1
            norm_num at h2
            exact h2
          linarith
        rcases hcomp with hxy_le | hyx_le
        · have hnot : ¬ y ≤ x := fun h => hyx (le_antisymm h hxy_le)
          refine ⟨{ toFun := fun p => if p = x then 0 else 1
                    invFun := fun i => if i = 0 then x else y
                    left_inv := fun p => by rcases hall p with rfl | rfl <;> simp [hyx]
                    right_inv := fun i => by fin_cases i <;> simp [hyx]
                    map_rel_iff' := by
                      intro a b
                      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
                        simp [hyx, hxy_le, hnot] }⟩
        · have hnot : ¬ x ≤ y := fun h => hyx (le_antisymm hyx_le h)
          refine ⟨{ toFun := fun p => if p = y then 0 else 1
                    invFun := fun i => if i = 0 then y else x
                    left_inv := fun p => by rcases hall p with rfl | rfl <;> simp [hyx.symm]
                    right_inv := fun i => by fin_cases i <;> simp [hyx.symm]
                    map_rel_iff' := by
                      intro a b
                      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
                        simp [hyx.symm, hyx_le, hnot] }⟩
  · rintro ⟨e⟩
    rw [dim2Star_congr e]
    have hc2 := (csl_chain_hs_exact 2 (by omega)).1
    norm_num at hc2
    exact hc2

end AdjointDualityAndRigidity

/-! ## Section 9: Theorems 9–10 (`M9`, `M10`) — Sharp Tensor-Product Failure Boundaries
(`A_2 × A_2`, `A_2 × A_3`, `V × A_3`), Sperner's Exact & Unbounded Integrality Gap,
Order-Embedding Monotonicity, and Same-Side Bottom Separation (`V × W_4` vs. `V × V`) -/

section FailureBoundariesAndSpernerGap

/-- Order isomorphism `A_m × A_n ≃o A_{m * n}` for discrete antichain posets. -/
def antichainProdOrderIso (m n : ℕ) :
    (AntichainPoset m × AntichainPoset n) ≃o AntichainPoset (m * n) where
  toFun p := ⟨finProdFinEquiv (p.1.val, p.2.val)⟩
  invFun a := (⟨(finProdFinEquiv.symm a.val).1⟩, ⟨(finProdFinEquiv.symm a.val).2⟩)
  left_inv p := by rcases p with ⟨⟨a⟩, ⟨b⟩⟩; simp
  right_inv a := by
    rcases a with ⟨v⟩
    exact congrArg AntichainPoset.mk (finProdFinEquiv.apply_symm_apply v)
  map_rel_iff' := by
    intro p q
    rcases p with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases q with ⟨⟨a₂⟩, ⟨b₂⟩⟩
    change (AntichainPoset.mk (finProdFinEquiv (a₁, b₁)) = AntichainPoset.mk (finProdFinEquiv (a₂, b₂))) ↔
      (AntichainPoset.mk a₁ = AntichainPoset.mk a₂ ∧ AntichainPoset.mk b₁ = AntichainPoset.mk b₂)
    constructor
    · intro h
      have h1 : finProdFinEquiv (a₁, b₁) = finProdFinEquiv (a₂, b₂) := congrArg AntichainPoset.val h
      have h2 := finProdFinEquiv.injective h1
      exact ⟨congrArg AntichainPoset.mk (congrArg Prod.fst h2),
        congrArg AntichainPoset.mk (congrArg Prod.snd h2)⟩
    · rintro ⟨h1, h2⟩
      have h1' : a₁ = a₂ := congrArg AntichainPoset.val h1
      have h2' : b₁ = b₂ := congrArg AntichainPoset.val h2
      rw [h1', h2']

/-- **Theorem 9a (Strict Tensor-Product Subadditivity — `A_2 × A_2` and `A_2 × A_3`)**:
1. `dim₂*(A_2 × A_2) = 3 < 2 + 2 = 4 = dim₂*(A_2) + dim₂*(A_2)`;
2. `dim₂*(A_2 × A_3) = 10 / 3 < 2 + 3 = 5 = dim₂*(A_2) + dim₂*(A_3)`. -/
theorem csl_tensor_strict_antichain_boundaries :
    dim2Star (AntichainPoset 2 × AntichainPoset 2) = 3 ∧
    dim2Star (AntichainPoset 2 × AntichainPoset 2) <
      dim2Star (AntichainPoset 2) + dim2Star (AntichainPoset 2) ∧
    dim2Star (AntichainPoset 2 × AntichainPoset 3) = 10 / 3 ∧
    dim2Star (AntichainPoset 2 × AntichainPoset 3) <
      dim2Star (AntichainPoset 2) + dim2Star (AntichainPoset 3) := by
  have h2 : dim2Star (AntichainPoset 2) = 2 := by
    have h := (csl_antichain_hs_exact 2 le_rfl).2.1; norm_num at h; exact h
  have h3 : dim2Star (AntichainPoset 3) = 3 := by
    have h := (csl_antichain_hs_exact 3 (by omega)).2.1; norm_num at h; exact h
  have h4 : dim2Star (AntichainPoset 4) = 3 := by
    have h := (csl_antichain_hs_exact 4 (by omega)).2.1; norm_num at h; exact h
  have h6 : dim2Star (AntichainPoset 6) = 10 / 3 := by
    have h := (csl_antichain_hs_exact 6 (by omega)).2.1; norm_num at h; exact h
  have h22 : dim2Star (AntichainPoset 2 × AntichainPoset 2) = 3 := by
    rw [dim2Star_congr (antichainProdOrderIso 2 2)]; exact h4
  have h23 : dim2Star (AntichainPoset 2 × AntichainPoset 3) = 10 / 3 := by
    rw [dim2Star_congr (antichainProdOrderIso 2 3)]; exact h6
  exact ⟨h22, by linarith, h23, by linarith⟩

/-- The 3-element Vee poset `V = C_1 ⊕ A_2` (one bottom element below two incomparable maximal
elements). It has a bottom but NO top; its tensor product with `A_3` (which has neither bottom
nor top) witnesses strict failure of additivity even when one factor has a bottom element! -/
abbrev VeePoset := OrdinalSum (Fin 1) (AntichainPoset 2)

/-- **Theorem 9b (Sharp One-Endpoint Boundary — `V × A_3`)**:
1. `dim₂*(V) = 2` and `dim₂*(A_3) = 3`;
2. `dim₂*(V × A_3) = 9 / 2 < 2 + 3 = 5 = dim₂*(V) + dim₂*(A_3)` (certified by a 9-ideal
   uniform weight-`1/2` primal realizer and an 18-pair uniform weight-`1/4` dual packing!).
Thus having a bottom in ONE factor alone does NOT force tensor-product additivity — the
dual-endpoint condition of Theorem 7 is sharp! -/
theorem csl_tensor_strict_vee_a3 :
    dim2Star VeePoset = 2 ∧
    dim2Star (VeePoset × AntichainPoset 3) = 9 / 2 ∧
    dim2Star (VeePoset × AntichainPoset 3) < dim2Star VeePoset + dim2Star (AntichainPoset 3) := by
  have hV : dim2Star VeePoset = 2 := by
    have : Nonempty (AntichainPoset 2) := ⟨⟨0⟩⟩
    have hord := csl_ordinal_sum_exact (Fin 1) (AntichainPoset 2)
    have h1 : dim2Star (Fin 1) = 0 := by
      have h := (csl_chain_hs_exact 1 le_rfl).1; norm_num at h; exact h
    have h2 : dim2Star (AntichainPoset 2) = 2 := by
      have h := (csl_antichain_hs_exact 2 le_rfl).2.1; norm_num at h; exact h
    have hnobot : ¬ (∃ b : AntichainPoset 2, ∀ q : AntichainPoset 2, b ≤ q) := by
      rintro ⟨b, hb⟩
      have h0 : b = ⟨0⟩ := hb ⟨0⟩
      have h1' : b = ⟨1⟩ := hb ⟨1⟩
      have : (⟨0⟩ : AntichainPoset 2) = ⟨1⟩ := h0.symm.trans h1'
      simp at this
    rw [hord, h1, h2]
    have hfalse : ¬ ((∃ t : Fin 1, ∀ p : Fin 1, p ≤ t) ∧ (∃ b : AntichainPoset 2, ∀ q : AntichainPoset 2, b ≤ q)) :=
      fun h => hnobot h.2
    rw [ite_eq_right hfalse]
    norm_num
  have hA3 : dim2Star (AntichainPoset 3) = 3 := by
    have h := (csl_antichain_hs_exact 3 (by omega)).2.1; norm_num at h; exact h
  suffices hVA3 : dim2Star (VeePoset × AntichainPoset 3) = 9 / 2 by
    exact ⟨hV, hVA3, by linarith⟩
  let bot : VeePoset := .inl 0
  let top0 : VeePoset := .inr ⟨0⟩
  let top1 : VeePoset := .inr ⟨1⟩
  have hV_cases : ∀ v : VeePoset, v = bot ∨ v = top0 ∨ v = top1 := by
    intro v
    cases v with
    | inl i => fin_cases i; exact Or.inl rfl
    | inr a => rcases a with ⟨av⟩; fin_cases av; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  -- Primal: 9 explicit proper ideals (3 full slices `P_a` + 6 two-slice ideals `Q_{a, t}`), each weight `1/2`!
  let Pslice : Fin 3 → Finset (VeePoset × AntichainPoset 3) := fun a =>
    Finset.univ.filter (fun p => p.2 = ⟨a⟩)
  let Qslice : Fin 3 × Fin 2 → Finset (VeePoset × AntichainPoset 3) := fun at_ =>
    Finset.univ.filter (fun p => p.2 ≠ ⟨at_.1⟩ ∧ (p.1 = bot ∨ p.1 = .inr ⟨at_.2⟩))
  have hP_mem : ∀ a : Fin 3, Pslice a ∈ properIdeals (VeePoset × AntichainPoset 3) := by
    intro a
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨(bot, ⟨a⟩), by simp [Pslice]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, Pslice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hxy.2.trans hx
    · intro hu
      let a' : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : a' ≠ a := fun h => by
        have := congrArg Fin.val h; dsimp only [a'] at this; omega
      have : (bot, ⟨a'⟩) ∈ Pslice a := hu ▸ Finset.mem_univ _
      simp only [Pslice, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hne (congrArg AntichainPoset.val this)
  have hQ_mem : ∀ p : Fin 3 × Fin 2, Qslice p ∈ properIdeals (VeePoset × AntichainPoset 3) := by
    rintro ⟨a, t⟩
    let a' : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hne : a' ≠ a := fun h => by
      have := congrArg Fin.val h; dsimp only [a'] at this; omega
    refine mem_properIdeals_iff.mpr ⟨?_, ⟨(bot, ⟨a'⟩), by simp [Qslice, hne]⟩, ?_⟩
    · intro x y hxy hx
      simp only [Finset.mem_coe, Qslice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hxy.2.symm ▸ hx.1, ?_⟩
      have hxy1 : y.1 ≤ x.1 := hxy.1
      rcases hx.2 with hxbot | hxt
      · left
        rw [hxbot] at hxy1
        cases y1 : y.1 with
        | inl i => fin_cases i; rfl
        | inr b => rw [y1] at hxy1; exact False.elim hxy1
      · rcases hV_cases y.1 with hy | hy | hy
        · exact Or.inl hy
        · right; rw [hxt, hy] at hxy1; exact hy.trans (congrArg OrdinalSum.inr hxy1)
        · right; rw [hxt, hy] at hxy1; exact hy.trans (congrArg OrdinalSum.inr hxy1)
    · intro hu
      have : (bot, ⟨a⟩) ∈ Qslice (a, t) := hu ▸ Finset.mem_univ _
      simp [Qslice] at this
  have hP_inj : Function.Injective Pslice := by
    intro a₁ a₂ h
    have hm : (bot, ⟨a₁⟩) ∈ Pslice a₁ := by simp [Pslice]
    rw [h] at hm
    simp only [Pslice, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact congrArg AntichainPoset.val hm
  have hQ_inj : Function.Injective Qslice := by
    rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
    have ha : a₁ = a₂ := by
      by_contra hne
      have hm : (bot, ⟨a₂⟩) ∈ Qslice (a₁, t₁) := by simp [Qslice, Ne.symm hne]
      rw [h] at hm; simp [Qslice] at hm
    subst ha
    have ht : t₁ = t₂ := by
      let a' : Fin 3 := ⟨(a₁.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : a' ≠ a₁ := fun h' => by have := congrArg Fin.val h'; dsimp only [a'] at this; omega
      have hm : (OrdinalSum.inr ⟨t₁⟩, ⟨a'⟩) ∈ Qslice (a₁, t₁) := by simp [Qslice, hne]
      rw [h] at hm
      simp only [Qslice, Finset.mem_filter, Finset.mem_univ, true_and, bot] at hm
      rcases hm.2 with h1 | h2
      · cases h1
      · injection h2 with h2'; exact congrArg AntichainPoset.val h2'
    rw [ht]
  have hPQ_disj : ∀ a : Fin 3, ∀ p : Fin 3 × Fin 2, Pslice a ≠ Qslice p := by
    rintro a ⟨a', t⟩ h
    -- `Pslice a` has ONLY elements with second coord `a`, whereas `Qslice (a', t)` has elements from TWO coords `≠ a'`!
    by_cases ha : a = a'
    · subst ha
      have hm : (bot, ⟨a⟩) ∈ Pslice a := by simp [Pslice]
      rw [h] at hm; simp [Qslice] at hm
    · have hex : ∃ c : Fin 3, c ≠ a ∧ c ≠ a' := by
        fin_cases a <;> fin_cases a'
        · exact absurd rfl ha
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact absurd rfl ha
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact absurd rfl ha
      obtain ⟨c, hca, hca'⟩ := hex
      have hm : (bot, ⟨c⟩) ∈ Qslice (a', t) := by simp [Qslice, hca']
      rw [← h] at hm
      simp only [Pslice, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hca (congrArg AntichainPoset.val hm)
  let SP : Finset (Finset (VeePoset × AntichainPoset 3)) := Finset.univ.image Pslice
  let SQ : Finset (Finset (VeePoset × AntichainPoset 3)) := Finset.univ.image Qslice
  let lam : Finset (VeePoset × AntichainPoset 3) → ℝ := fun I => if I ∈ SP ∪ SQ then (1 : ℝ) / 2 else 0
  have hsub9 : SP ∪ SQ ⊆ properIdeals (VeePoset × AntichainPoset 3) := by
    intro I hI
    rcases Finset.mem_union.mp hI with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact hP_mem a
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩; exact hQ_mem p
  have hlam : IsFrac2Realizer (VeePoset × AntichainPoset 3) lam := by
    refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun x y hxy => ?_⟩
    -- Every forbidden pair `(x, y)` is separated by AT LEAST TWO distinct ideals `I₁ ≠ I₂` in `SP ∪ SQ`!
    have htwo : ∃ I₁ ∈ SP ∪ SQ, ∃ I₂ ∈ SP ∪ SQ, I₁ ≠ I₂ ∧
        (x ∉ I₁ ∧ y ∈ I₁) ∧ (x ∉ I₂ ∧ y ∈ I₂) := by
      rcases x with ⟨vx, ⟨ax⟩⟩; rcases y with ⟨vy, ⟨ay⟩⟩
      by_cases hax : ax = ay
      · subst hax
        -- Same slice `ax`, so `¬ vx ≤ vy`: only `(top0, bot), (top1, bot), (top0, top1), (top1, top0)`!
        have hex : ∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ ∧ a₁ ≠ ax ∧ a₂ ≠ ax := by
          fin_cases ax
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨a₁, a₂, h12, h1x, h2x⟩ := hex
        rcases hV_cases vx with rfl | rfl | rfl <;> rcases hV_cases vy with rfl | rfl | rfl
        · exact absurd ⟨le_rfl, rfl⟩ hxy
        · exact absurd ⟨trivial, rfl⟩ hxy
        · exact absurd ⟨trivial, rfl⟩ hxy
        · exact ⟨Qslice (a₁, 1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            Qslice (a₂, 1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            fun h => h12 (congrArg Prod.fst (hQ_inj h)),
            ⟨by simp [Qslice, top0, bot], by simp [Qslice, Ne.symm h1x]⟩,
            ⟨by simp [Qslice, top0, bot], by simp [Qslice, Ne.symm h2x]⟩⟩
        · exact absurd ⟨le_rfl, rfl⟩ hxy
        · exact ⟨Qslice (a₁, 1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            Qslice (a₂, 1), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            fun h => h12 (congrArg Prod.fst (hQ_inj h)),
            ⟨by simp [Qslice, top0, bot], by simp [Qslice, top1, Ne.symm h1x]⟩,
            ⟨by simp [Qslice, top0, bot], by simp [Qslice, top1, Ne.symm h2x]⟩⟩
        · exact ⟨Qslice (a₁, 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            Qslice (a₂, 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            fun h => h12 (congrArg Prod.fst (hQ_inj h)),
            ⟨by simp [Qslice, top1, bot], by simp [Qslice, Ne.symm h1x]⟩,
            ⟨by simp [Qslice, top1, bot], by simp [Qslice, Ne.symm h2x]⟩⟩
        · exact ⟨Qslice (a₁, 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            Qslice (a₂, 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
            fun h => h12 (congrArg Prod.fst (hQ_inj h)),
            ⟨by simp [Qslice, top1, bot], by simp [Qslice, top0, Ne.symm h1x]⟩,
            ⟨by simp [Qslice, top1, bot], by simp [Qslice, top0, Ne.symm h2x]⟩⟩
        · exact absurd ⟨le_rfl, rfl⟩ hxy
      · -- Different slices `ax ≠ ay`: `Pslice ay` ALWAYS separates `(vx, ax)` from `(vy, ay)`,
        -- AND `Qslice (ax, t)` separates them for a choice of `t` matching `vy`!
        let t : Fin 2 := match vy with
          | .inl _ => 0
          | .inr b => b.val
        have hvy_in : (vy, ⟨ay⟩) ∈ Qslice (ax, t) := by
          rcases hV_cases vy with rfl | rfl | rfl <;>
            simp [Qslice, t, bot, top0, top1, Ne.symm hax]
        exact ⟨Pslice ay, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
          Qslice (ax, t), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
          hPQ_disj ay (ax, t),
          ⟨by simp [Pslice, hax], by simp [Pslice]⟩,
          ⟨by simp [Qslice], hvy_in⟩⟩
    obtain ⟨I₁, hI₁, I₂, hI₂, hne12, hsep1, hsep2⟩ := htwo
    have hsub2 : ({I₁, I₂} : Finset (Finset (VeePoset × AntichainPoset 3))) ⊆
        properIdeals (VeePoset × AntichainPoset 3) := by
      intro I hI
      rcases Finset.mem_insert.mp hI with rfl | hI'
      · exact hsub9 hI₁
      · rw [Finset.mem_singleton.mp hI']; exact hsub9 hI₂
    have hcalc : (1 : ℝ) ≤ ∑ I ∈ properIdeals (VeePoset × AntichainPoset 3),
        if x ∉ I ∧ y ∈ I then lam I else 0 := by
      calc (1 : ℝ) = (if x ∉ I₁ ∧ y ∈ I₁ then lam I₁ else 0) +
              (if x ∉ I₂ ∧ y ∈ I₂ then lam I₂ else 0) := by
            simp only [hsep1.1, hsep1.2, hsep2.1, hsep2.2, not_false_eq_true, and_self,
              ↓reduceIte, lam, hI₁, hI₂]; norm_num
        _ = ∑ I ∈ ({I₁, I₂} : Finset _), if x ∉ I ∧ y ∈ I then lam I else 0 := by
            rw [Finset.sum_pair hne12]
        _ ≤ ∑ I ∈ properIdeals (VeePoset × AntichainPoset 3), if x ∉ I ∧ y ∈ I then lam I else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun I _ _ => by
              split_ifs
              · simp only [lam]; split_ifs <;> norm_num
              · exact le_rfl
    convert hcalc
  have hlam_val : ∑ I ∈ properIdeals (VeePoset × AntichainPoset 3), lam I = 9 / 2 := by
    rw [← Finset.sum_subset hsub9 (fun I _ hnot => by simp only [lam, hnot, ↓reduceIte])]
    have hconst : ∑ I ∈ SP ∪ SQ, lam I = ∑ _I ∈ SP ∪ SQ, ((1 : ℝ) / 2) :=
      Finset.sum_congr rfl fun I hI => by simp only [lam, hI, ↓reduceIte]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hdisj : Disjoint SP SQ := Finset.disjoint_left.mpr fun I h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p, _, hEq⟩
      exact hPQ_disj a p hEq.symm
    have hcard : (SP ∪ SQ).card = 9 := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hP_inj,
        Finset.card_image_of_injective _ hQ_inj,
        Finset.card_fin, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard]; norm_num
  -- Dual: 18 forbidden pairs, EACH weight `1/4` (12 cross pairs `((bot, a₁), (top_t, a₂))` + 6 intra pairs `((top_{t₁}, a), (top_{t₂}, a))`)!
  let W : (VeePoset × AntichainPoset 3) → (VeePoset × AntichainPoset 3) → ℝ := fun x y =>
    (if x.1 = bot ∧ (y.1 = top0 ∨ y.1 = top1) ∧ x.2 ≠ y.2 then (1 : ℝ) / 4 else 0) +
    (if ((x.1 = top0 ∧ y.1 = top1) ∨ (x.1 = top1 ∧ y.1 = top0)) ∧ x.2 = y.2 then (1 : ℝ) / 4 else 0)
  have hW : IsDualWeight (VeePoset × AntichainPoset 3) W := by
    refine ⟨fun _ _ => by dsimp only [W]; positivity,
      fun x y hle => by
        dsimp only [W]
        have h1 : ¬ (x.1 = bot ∧ (y.1 = top0 ∨ y.1 = top1) ∧ x.2 ≠ y.2) :=
          fun h => h.2.2 hle.2
        have h2 : ¬ (((x.1 = top0 ∧ y.1 = top1) ∨ (x.1 = top1 ∧ y.1 = top0)) ∧ x.2 = y.2) := by
          rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, _⟩
          · have hle1 : x.1 ≤ y.1 := hle.1; rw [hx, hy] at hle1; cases hle1
          · have hle1 : x.1 ≤ y.1 := hle.1; rw [hx, hy] at hle1; cases hle1
        simp [h1, h2],
      fun I hI => ?_⟩
    have hlow : IsLowerSet (I : Set (VeePoset × AntichainPoset 3)) := (mem_properIdeals_iff.mp hI).1
    -- Define integer indicators `z a ∈ {0, 1}` for `(bot, a) ∈ I` and `n a ∈ {0, 1, 2}` for `|{t : (top_t, a) ∈ I}|`!
    let z : Fin 3 → ℕ := fun a => if (bot, ⟨a⟩) ∈ I then 1 else 0
    let n : Fin 3 → ℕ := fun a =>
      (if (top0, ⟨a⟩) ∈ I then 1 else 0) + (if (top1, ⟨a⟩) ∈ I then 1 else 0)
    have hz_le : ∀ a : Fin 3, z a ≤ 1 := fun a => by dsimp only [z]; split_ifs <;> omega
    have hn_le : ∀ a : Fin 3, n a ≤ 2 := fun a => by dsimp only [n]; split_ifs <;> omega
    have hzn : ∀ a : Fin 3, z a = 0 → n a = 0 := by
      intro a hz0
      have hbot_not : (bot, (⟨a⟩ : AntichainPoset 3)) ∉ I := by
        intro hm; simp [z, hm] at hz0
      have h0 : (top0, (⟨a⟩ : AntichainPoset 3)) ∉ I :=
        fun h => hbot_not (hlow (show (bot, (⟨a⟩ : AntichainPoset 3)) ≤ (top0, ⟨a⟩) from ⟨trivial, rfl⟩) h)
      have h1 : (top1, (⟨a⟩ : AntichainPoset 3)) ∉ I :=
        fun h => hbot_not (hlow (show (bot, (⟨a⟩ : AntichainPoset 3)) ≤ (top1, ⟨a⟩) from ⟨trivial, rfl⟩) h)
      simp [n, h0, h1]
    -- Exact cut count identity: `4 * ∑_{x ∉ I, y ∈ I} W x y = (∑ (1 - z a)) * (∑ n a) + ∑ n a * (2 - n a)`!
    have hsum_V : ∀ f : VeePoset → ℝ, (∑ v : VeePoset, f v) = f bot + f top0 + f top1 := by
      intro f
      rw [sum_ordinalSum]
      have h1 : (∑ i : Fin 1, f (.inl i)) = f bot := by rw [Fin.sum_univ_one]
      have h2 : (∑ a : AntichainPoset 2, f (.inr a)) = f top0 + f top1 := by
        let e : Fin 2 ≃ AntichainPoset 2 := ⟨AntichainPoset.mk, AntichainPoset.val, fun _ => rfl, fun _ => rfl⟩
        rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl
      rw [h1, h2, add_assoc]
    have hsum_A3 : ∀ f : AntichainPoset 3 → ℝ, (∑ a : AntichainPoset 3, f a) = ∑ i : Fin 3, f ⟨i⟩ := by
      intro f
      let e : Fin 3 ≃ AntichainPoset 3 := ⟨AntichainPoset.mk, AntichainPoset.val, fun _ => rfl, fun _ => rfl⟩
      exact (Equiv.sum_comp e f).symm
    have hcross_eq : (∑ x : VeePoset × AntichainPoset 3, ∑ y : VeePoset × AntichainPoset 3,
        if x ∉ I ∧ y ∈ I then
          (if x.1 = bot ∧ (y.1 = top0 ∨ y.1 = top1) ∧ x.2 ≠ y.2 then (1 : ℝ) / 4 else 0) else 0) =
        (((∑ a : Fin 3, (1 - z a)) * (∑ a : Fin 3, n a) : ℕ) : ℝ) / 4 := by
      simp_rw [Fintype.sum_prod_type, hsum_V, hsum_A3]
      have htb0 : top0 ≠ bot := by decide
      have htb1 : top1 ≠ bot := by decide
      have hb0 : bot ≠ top0 := by decide
      have hb1 : bot ≠ top1 := by decide
      simp only [htb0, htb1, hb0, hb1, false_and, true_and, or_false, true_or, or_true,
        ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero, zero_add]
      have hper : ∀ a₁ a₂ : Fin 3,
          (if (bot, ⟨a₁⟩) ∉ I ∧ (top0, ⟨a₂⟩) ∈ I then if (⟨a₁⟩ : AntichainPoset 3) ≠ ⟨a₂⟩ then (1 : ℝ) / 4 else 0 else 0) +
          (if (bot, ⟨a₁⟩) ∉ I ∧ (top1, ⟨a₂⟩) ∈ I then if (⟨a₁⟩ : AntichainPoset 3) ≠ ⟨a₂⟩ then (1 : ℝ) / 4 else 0 else 0) =
          (((1 - z a₁) * n a₂ : ℕ) : ℝ) / 4 := by
        intro a₁ a₂
        by_cases heq : a₁ = a₂
        · subst heq
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, ite_self, add_zero]
          by_cases hb : (bot, ⟨a₁⟩) ∈ I
          · have hz1 : z a₁ = 1 := by simp [z, hb]
            simp [hz1]
          · have hz0 : z a₁ = 0 := by simp [z, hb]
            have hn0 : n a₁ = 0 := hzn a₁ hz0
            simp [hn0]
        · have hne' : (⟨a₁⟩ : AntichainPoset 3) ≠ ⟨a₂⟩ := fun h => heq (congrArg AntichainPoset.val h)
          rw [ite_eq_left hne']
          by_cases hb : (bot, ⟨a₁⟩) ∈ I
          · have hz1 : z a₁ = 1 := by simp [z, hb]
            simp [hb, hz1]
          · have hz0 : z a₁ = 0 := by simp [z, hb]
            simp only [hb, not_false_eq_true, true_and, hz0, Nat.sub_zero, one_mul, n]
            by_cases h0 : (top0, ⟨a₂⟩) ∈ I <;> by_cases h1 : (top1, ⟨a₂⟩) ∈ I
            · simp [h0, h1]; ring
            · simp [h0, h1]
            · simp [h0, h1]
            · simp [h0, h1]
      have hlhs : (∑ a₁ : Fin 3, ∑ a₂ : Fin 3,
          ((if (bot, ⟨a₁⟩) ∉ I ∧ (top0, ⟨a₂⟩) ∈ I then if (⟨a₁⟩ : AntichainPoset 3) ≠ ⟨a₂⟩ then (1 : ℝ) / 4 else 0 else 0) +
           (if (bot, ⟨a₁⟩) ∉ I ∧ (top1, ⟨a₂⟩) ∈ I then if (⟨a₁⟩ : AntichainPoset 3) ≠ ⟨a₂⟩ then (1 : ℝ) / 4 else 0 else 0))) =
          (((∑ a : Fin 3, (1 - z a)) * (∑ a : Fin 3, n a) : ℕ) : ℝ) / 4 := by
        simp_rw [hper, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_mul, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
      simpa only [Finset.sum_add_distrib] using hlhs
    have hintra_eq : (∑ x : VeePoset × AntichainPoset 3, ∑ y : VeePoset × AntichainPoset 3,
        if x ∉ I ∧ y ∈ I then
          (if ((x.1 = top0 ∧ y.1 = top1) ∨ (x.1 = top1 ∧ y.1 = top0)) ∧ x.2 = y.2 then (1 : ℝ) / 4 else 0) else 0) =
        (((∑ a : Fin 3, n a * (2 - n a)) : ℕ) : ℝ) / 4 := by
      simp_rw [Fintype.sum_prod_type, hsum_V, hsum_A3]
      have hb0 : bot ≠ top0 := by decide
      have hb1 : bot ≠ top1 := by decide
      have h01 : top0 ≠ top1 := by decide
      have h10 : top1 ≠ top0 := by decide
      simp only [hb0, hb1, h01, h10, false_and, true_and, and_false, and_true,
        or_false, false_or, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero, zero_add]
      have hdiag : ∀ a : Fin 3,
          (∑ b : Fin 3, if (top0, ⟨a⟩) ∉ I ∧ (top1, ⟨b⟩) ∈ I then if (⟨a⟩ : AntichainPoset 3) = ⟨b⟩ then (1 : ℝ) / 4 else 0 else 0) +
          (∑ b : Fin 3, if (top1, ⟨a⟩) ∉ I ∧ (top0, ⟨b⟩) ∈ I then if (⟨a⟩ : AntichainPoset 3) = ⟨b⟩ then (1 : ℝ) / 4 else 0 else 0) =
          ((n a * (2 - n a) : ℕ) : ℝ) / 4 := by
        intro a
        have hs1 : (∑ b : Fin 3, if (top0, ⟨a⟩) ∉ I ∧ (top1, ⟨b⟩) ∈ I then if (⟨a⟩ : AntichainPoset 3) = ⟨b⟩ then (1 : ℝ) / 4 else 0 else 0) =
            if (top0, ⟨a⟩) ∉ I ∧ (top1, ⟨a⟩) ∈ I then (1 : ℝ) / 4 else 0 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; have hne : (⟨a⟩ : AntichainPoset 3) ≠ ⟨b⟩ := fun h => hb (congrArg AntichainPoset.val h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hs2 : (∑ b : Fin 3, if (top1, ⟨a⟩) ∉ I ∧ (top0, ⟨b⟩) ∈ I then if (⟨a⟩ : AntichainPoset 3) = ⟨b⟩ then (1 : ℝ) / 4 else 0 else 0) =
            if (top1, ⟨a⟩) ∉ I ∧ (top0, ⟨a⟩) ∈ I then (1 : ℝ) / 4 else 0 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hb; have hne : (⟨a⟩ : AntichainPoset 3) ≠ ⟨b⟩ := fun h => hb (congrArg AntichainPoset.val h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hs1, hs2]
        by_cases h0 : (top0, ⟨a⟩) ∈ I <;> by_cases h1 : (top1, ⟨a⟩) ∈ I <;> simp [n, h0, h1]
      rw [← Finset.sum_add_distrib]
      simp_rw [hdiag, div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
    -- Elementary integer bound: `(∑ (1 - z a)) * (∑ n a) + ∑ n a * (2 - n a) ≤ 4`!
    have hbound_nat : (∑ a : Fin 3, (1 - z a)) * (∑ a : Fin 3, n a) + ∑ a : Fin 3, n a * (2 - n a) ≤ 4 := by
      simp only [Fin.sum_univ_three]
      have hz0 := hz_le 0; have hz1 := hz_le 1; have hz2 := hz_le 2
      have hn0 := hn_le 0; have hn1 := hn_le 1; have hn2 := hn_le 2
      have h0 := hzn 0; have h1 := hzn 1; have h2 := hzn 2
      rcases (show z 0 = 0 ∨ z 0 = 1 by omega) with h00 | h01 <;>
      rcases (show z 1 = 0 ∨ z 1 = 1 by omega) with h10 | h11 <;>
      rcases (show z 2 = 0 ∨ z 2 = 1 by omega) with h20 | h21
      · simp [h00, h10, h20, h0 h00, h1 h10, h2 h20]
      · simp only [h00, h10, h21, h0 h00, h1 h10]; interval_cases (n 2) <;> decide
      · simp only [h00, h11, h20, h0 h00, h2 h20]; interval_cases (n 1) <;> decide
      · simp only [h00, h11, h21, h0 h00]; interval_cases (n 1) <;> interval_cases (n 2) <;> decide
      · simp only [h01, h10, h20, h1 h10, h2 h20]; interval_cases (n 0) <;> decide
      · simp only [h01, h10, h21, h1 h10]; interval_cases (n 0) <;> interval_cases (n 2) <;> decide
      · simp only [h01, h11, h20, h2 h20]; interval_cases (n 0) <;> interval_cases (n 1) <;> decide
      · simp only [h01, h11, h21]; interval_cases (n 0) <;> interval_cases (n 1) <;> interval_cases (n 2) <;> decide
    have htotal : (∑ x : VeePoset × AntichainPoset 3, ∑ y : VeePoset × AntichainPoset 3,
        if x ∉ I ∧ y ∈ I then W x y else 0) ≤ 1 := by
      have hadd : ∀ x y : VeePoset × AntichainPoset 3,
          (if x ∉ I ∧ y ∈ I then W x y else 0) =
          (if x ∉ I ∧ y ∈ I then (if x.1 = bot ∧ (y.1 = top0 ∨ y.1 = top1) ∧ x.2 ≠ y.2 then (1 : ℝ) / 4 else 0) else 0) +
          (if x ∉ I ∧ y ∈ I then (if ((x.1 = top0 ∧ y.1 = top1) ∨ (x.1 = top1 ∧ y.1 = top0)) ∧ x.2 = y.2 then (1 : ℝ) / 4 else 0) else 0) := by
        intro x y; dsimp only [W]; split_ifs <;> ring
      simp_rw [hadd, Finset.sum_add_distrib]
      rw [hcross_eq, hintra_eq]
      have hcast : (((∑ a : Fin 3, (1 - z a)) * (∑ a : Fin 3, n a) : ℕ) : ℝ) +
          (((∑ a : Fin 3, n a * (2 - n a)) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hbound_nat
      linarith
    convert htotal
  have hW_val : ∑ x : VeePoset × AntichainPoset 3, ∑ y : VeePoset × AntichainPoset 3, W x y = 9 / 2 := by
    have hsum_V : ∀ f : VeePoset → ℝ, (∑ v : VeePoset, f v) = f bot + f top0 + f top1 := by
      intro f
      rw [sum_ordinalSum]
      have h1 : (∑ i : Fin 1, f (.inl i)) = f bot := by rw [Fin.sum_univ_one]
      have h2 : (∑ a : AntichainPoset 2, f (.inr a)) = f top0 + f top1 := by
        let e : Fin 2 ≃ AntichainPoset 2 := ⟨AntichainPoset.mk, AntichainPoset.val, fun _ => rfl, fun _ => rfl⟩
        rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl
      rw [h1, h2, add_assoc]
    have hsum_A3 : ∀ f : AntichainPoset 3 → ℝ, (∑ a : AntichainPoset 3, f a) = ∑ i : Fin 3, f ⟨i⟩ := by
      intro f
      let e : Fin 3 ≃ AntichainPoset 3 := ⟨AntichainPoset.mk, AntichainPoset.val, fun _ => rfl, fun _ => rfl⟩
      exact (Equiv.sum_comp e f).symm
    simp only [W]
    simp_rw [Finset.sum_add_distrib, Fintype.sum_prod_type, hsum_V, hsum_A3, Fin.sum_univ_three]
    have htb0 : top0 ≠ bot := by decide
    have htb1 : top1 ≠ bot := by decide
    have hb0 : bot ≠ top0 := by decide
    have hb1 : bot ≠ top1 := by decide
    have h01 : top0 ≠ top1 := by decide
    have h10 : top1 ≠ top0 := by decide
    have ha01 : (⟨0⟩ : AntichainPoset 3) ≠ ⟨1⟩ := by decide
    have ha02 : (⟨0⟩ : AntichainPoset 3) ≠ ⟨2⟩ := by decide
    have ha12 : (⟨1⟩ : AntichainPoset 3) ≠ ⟨2⟩ := by decide
    simp only [htb0, htb1, hb0, hb1, h01, h10, ha01, ha02, ha12, ha01.symm, ha02.symm, ha12.symm,
      ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false, or_false,
      or_true, ↓reduceIte]
    norm_num
  exact dim2Star_eq_of_primal_dual hlam hlam_val hW hW_val

/-- Integral 2-dimension realizability predicate `dim₂(P) ≤ d`:
existence of `d` proper order ideals `f 0, …, f (d - 1) ∈ 𝒪*(P)` separating every forbidden
pair `(i, j) ∈ F(P)` (i.e. an integer 0–1 primal solution to the HS² / ℓ¹ hyperreflexivity LP). -/
def HasInt2Dim (P : Type*) [Fintype P] [PartialOrder P] (d : ℕ) : Prop :=
  ∃ f : Fin d → Finset P, (∀ k : Fin d, f k ∈ properIdeals P) ∧
    (∀ i j : P, ¬ i ≤ j → ∃ k : Fin d, i ∉ f k ∧ j ∈ f k)

/-- **Theorem 9c (Sperner Bound on Integral 2-Dimension of Antichains)**:
For EVERY `n, d : ℕ`, if `A_n` has an integral 2-realizer of size `d`, then
`n ≤ Nat.choose d (d / 2)` (proved directly via Mathlib's `IsAntichain.sperner`). -/
theorem sperner_int2Dim_antichain (n d : ℕ) (h : HasInt2Dim (AntichainPoset n) d) :
    n ≤ Nat.choose d (d / 2) := by
  obtain ⟨f, _, hsep⟩ := h
  let S : AntichainPoset n → Finset (Fin d) := fun x => Finset.univ.filter (fun k : Fin d => x ∈ f k)
  have hS_inj : Function.Injective S := by
    intro x y hxy
    by_contra hne
    have hnotle : ¬ x ≤ y := hne
    obtain ⟨k, hx_not, hy_in⟩ := hsep x y hnotle
    have hk : k ∈ S y := by simp [S, hy_in]
    rw [← hxy] at hk
    simp [S, hx_not] at hk
  let 𝒜 : Finset (Finset (Fin d)) := Finset.univ.image S
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin d))) := by
    intro A hA B hB hne hsub
    simp only [Finset.mem_coe, 𝒜, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    obtain ⟨x, rfl⟩ := hA
    obtain ⟨y, rfl⟩ := hB
    have hxy : x ≠ y := fun heq => hne (congrArg S heq)
    obtain ⟨k, hy_not, hx_in⟩ := hsep y x hxy.symm
    have hkx : k ∈ S x := by simp [S, hx_in]
    have hky : k ∈ S y := hsub hkx
    simp [S, hy_not] at hky
  have hsperner := hanti.sperner
  rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ,
    Fintype.card_congr ⟨AntichainPoset.val, AntichainPoset.mk, fun _ => rfl, fun _ => rfl⟩,
    Fintype.card_fin, Fintype.card_fin] at hsperner
  exact hsperner

/-- **Theorem 9d (Exact Finite & Unbounded Integrality Gaps Between `dim₂*` and `dim₂`)**:
1. For `A_4`: `dim₂*(A_4) = 3`, whereas EVERY integral 2-realizer requires `d ≥ 4` (`3 < 4`).
2. For `A_7`: `dim₂*(A_7) = 7 / 2`, whereas EVERY integral 2-realizer requires `d ≥ 5` (`7/2 < 5`).
3. **Unbounded Multiplicative Separation**: for EVERY `M : ℕ`, there exists `n ≥ 2` such that
   for EVERY integral 2-realizer of `A_n` of size `d`, `M · dim₂*(A_n) < d` (since `dim₂*(A_n) < 4`
   uniformly while `dim₂(A_n) ≥ log₂(n) → ∞`)! -/
theorem csl_sperner_integrality_gap_exact_and_unbounded :
    (dim2Star (AntichainPoset 4) = 3 ∧ ∀ d : ℕ, HasInt2Dim (AntichainPoset 4) d → 4 ≤ d) ∧
    (dim2Star (AntichainPoset 7) = 7 / 2 ∧ ∀ d : ℕ, HasInt2Dim (AntichainPoset 7) d → 5 ≤ d) ∧
    (∀ M : ℕ, ∃ n : ℕ, 2 ≤ n ∧ ∀ d : ℕ, HasInt2Dim (AntichainPoset n) d →
      (M : ℝ) * dim2Star (AntichainPoset n) < (d : ℝ)) := by
  have hA4_dim : dim2Star (AntichainPoset 4) = 3 := by
    have h := (csl_antichain_hs_exact 4 (by omega)).2.1; norm_num at h; exact h
  have hA4_int : ∀ d : ℕ, HasInt2Dim (AntichainPoset 4) d → 4 ≤ d := by
    intro d hd
    have hsp := sperner_int2Dim_antichain 4 d hd
    by_contra hlt; push Not at hlt
    interval_cases d <;> exact absurd hsp (by decide)
  have hA7_dim : dim2Star (AntichainPoset 7) = 7 / 2 := by
    have h := (csl_antichain_hs_exact 7 (by omega)).2.1; norm_num at h; exact h
  have hA7_int : ∀ d : ℕ, HasInt2Dim (AntichainPoset 7) d → 5 ≤ d := by
    intro d hd
    have hsp := sperner_int2Dim_antichain 7 d hd
    by_contra hlt; push Not at hlt
    interval_cases d <;> exact absurd hsp (by decide)
  refine ⟨⟨hA4_dim, hA4_int⟩, ⟨hA7_dim, hA7_int⟩, fun M => ?_⟩
  refine ⟨2 ^ (4 * M) + 1, by
    have : 1 ≤ 2 ^ (4 * M) := Nat.one_le_two_pow
    omega, fun d hd => ?_⟩
  have hn2 : 2 ≤ 2 ^ (4 * M) + 1 := by
    have : 1 ≤ 2 ^ (4 * M) := Nat.one_le_two_pow
    omega
  have hlt4 : dim2Star (AntichainPoset (2 ^ (4 * M) + 1)) < 4 :=
    (csl_antichain_hs_exact (2 ^ (4 * M) + 1) hn2).2.2.1
  have hsp := sperner_int2Dim_antichain (2 ^ (4 * M) + 1) d hd
  have hch_le : Nat.choose d (d / 2) ≤ 2 ^ d := by
    rw [← Nat.sum_range_choose d]
    exact Finset.single_le_sum (f := fun k => Nat.choose d k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self d 2)))
  have hpow : 2 ^ (4 * M) < 2 ^ d := by omega
  have h4M_lt_d : 4 * M < d := by
    by_contra hle; push Not at hle
    have : 2 ^ d ≤ 2 ^ (4 * M) := Nat.pow_le_pow_right (by omega) hle
    omega
  have h4M_lt_d_r : (4 * (M : ℝ)) < (d : ℝ) := by exact_mod_cast h4M_lt_d
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

/-- **Induced-Subposet Monotonicity of Fractional 2-Dimension**:
If `f : P ↪o Q` is an order embedding of finite posets, then `dim2Star P ≤ dim2Star Q`. -/
theorem dim2Star_le_of_orderEmbedding {P Q : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    [Fintype Q] [PartialOrder Q] [DecidableEq Q] (f : P ↪o Q) :
    dim2Star P ≤ dim2Star Q := by
  let restrict : Finset Q → Finset P := fun I => Finset.univ.filter (fun x : P => f x ∈ I)
  have hrestrict_lower : ∀ I ∈ properIdeals Q, IsLowerSet (restrict I : Set P) := by
    intro I hI x y hyx hx
    simp only [Finset.mem_coe, restrict, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (mem_properIdeals_iff.mp hI).1 (f.monotone hyx) hx
  refine le_csInf (dim2Star_set_nonempty_bddBelow Q).1 ?_
  rintro _ ⟨lam, hlam, rfl⟩
  let lamP : Finset P → ℝ := fun J =>
    ∑ I ∈ (properIdeals Q).filter (fun I => restrict I = J), lam I
  have hlamP : IsFrac2Realizer P lamP := by
    refine ⟨fun J _ => Finset.sum_nonneg (fun I hI => hlam.1 I (Finset.mem_filter.mp hI).1), ?_⟩
    intro x y hxy
    have hfxy : ¬ f x ≤ f y := fun h => hxy (f.le_iff_le.mp h)
    have hcovQ := hlam.2 (f x) (f y) hfxy
    have hsum_eq :
        ∑ J ∈ (properIdeals P).filter (fun J => x ∉ J ∧ y ∈ J), lamP J =
        ∑ I ∈ (properIdeals Q).filter (fun I => f x ∉ I ∧ f y ∈ I), lam I := by
      simp only [lamP]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext I
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨J, ⟨_, hxn, hyin⟩, hIQ, rfl⟩
          refine ⟨hIQ, ?_, ?_⟩
          · intro hfx; exact hxn (by simp [restrict, hfx])
          · simpa [restrict] using hyin
        · rintro ⟨hIQ, hfxn, hfyin⟩
          refine ⟨restrict I, ⟨mem_properIdeals_iff.mpr ⟨hrestrict_lower I hIQ,
            ⟨y, by simp [restrict, hfyin]⟩, fun hu => by
              have : x ∈ restrict I := hu ▸ Finset.mem_univ x
              simp [restrict, hfxn] at this⟩,
            by simp [restrict, hfxn], by simp [restrict, hfyin]⟩, hIQ, rfl⟩
      · intro J₁ _ J₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro I h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have h1 : (∑ I ∈ properIdeals P, if x ∉ I ∧ y ∈ I then lamP I else 0) =
        ∑ J ∈ (properIdeals P).filter (fun J => x ∉ J ∧ y ∈ J), lamP J := by
      rw [Finset.sum_filter]
    have h2 : (∑ I ∈ properIdeals Q, if f x ∉ I ∧ f y ∈ I then lam I else 0) =
        ∑ I ∈ (properIdeals Q).filter (fun I => f x ∉ I ∧ f y ∈ I), lam I := by
      rw [Finset.sum_filter]
    have hgoal : (1 : ℝ) ≤ ∑ J ∈ (properIdeals P).filter (fun J => x ∉ J ∧ y ∈ J), lamP J := by
      rw [hsum_eq, ← h2]; convert hcovQ using 1; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp_all
    convert hgoal using 1
    rw [← h1]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp_all
  have hle_sum : ∑ J ∈ properIdeals P, lamP J ≤ ∑ I ∈ properIdeals Q, lam I := by
    simp only [lamP]
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun I hI => by
          rcases Finset.mem_biUnion.mp hI with ⟨_, _, hIf⟩
          exact (Finset.mem_filter.mp hIf).1)
        (fun I hI _ => hlam.1 I hI)
    · intro J₁ _ J₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  exact le_trans (dim2Star_le_of_realizer hlamP) hle_sum

/-- The 4-element tripod poset `W₄ = C₁ ⊕ A₃` (a bottom element below three incomparable maximal
elements). Both `VeePoset = C₁ ⊕ A₂` and `W4Poset = C₁ ⊕ A₃` possess a bottom element. -/
abbrev W4Poset := OrdinalSum (Fin 1) (AntichainPoset 3)

/-- **Theorem 10b (Two-Sided Separation for Same-Side Bottom-Endpoint Tensor Products)**:
Having a bottom element in BOTH factors neither forces nor forbids exact tensor-product additivity:
1. **Strict Failure with Two Bottom Elements (`V × (C₁ ⊕ A₃)`)**: Both `VeePoset = C₁ ⊕ A₂` and
   `W4Poset = C₁ ⊕ A₃` possess bottom elements, with `dim₂*(V) = 2` and `dim₂*(W₄) = 3`, yet
   `dim₂*(V × W₄) = 9 / 2 < 5 = dim₂*(V) + dim₂*(W₄)` (certified by lifting the 9-ideal primal
   realizer of `V × A₃` and applying `dim2Star_le_of_orderEmbedding` for the lower bound);
2. **Exact Additivity with Two Bottom Elements (`V × V`)**: `dim₂*(V × V) = 4 = 2 + 2 =
   dim₂*(V) + dim₂*(V)` (certified by universal subadditivity and a 4-pair unit-weight dual packing
   whose four pairs are pairwise mutually exclusive on every order ideal). -/
theorem csl_tensor_same_side_bottom_dichotomy :
    (∃ bV : VeePoset, ∀ x : VeePoset, bV ≤ x) ∧
    (∃ bW : W4Poset, ∀ x : W4Poset, bW ≤ x) ∧
    dim2Star W4Poset = 3 ∧
    dim2Star (VeePoset × W4Poset) = 9 / 2 ∧
    dim2Star (VeePoset × W4Poset) < dim2Star VeePoset + dim2Star W4Poset ∧
    dim2Star (VeePoset × VeePoset) = 4 ∧
    dim2Star (VeePoset × VeePoset) = dim2Star VeePoset + dim2Star VeePoset := by
  have hbV : ∃ bV : VeePoset, ∀ x : VeePoset, bV ≤ x :=
    ⟨.inl 0, fun x => by cases x with | inl i => fin_cases i; exact le_rfl | inr _ => trivial⟩
  have hbW : ∃ bW : W4Poset, ∀ x : W4Poset, bW ≤ x :=
    ⟨.inl 0, fun x => by cases x with | inl i => fin_cases i; exact le_rfl | inr _ => trivial⟩
  have hV : dim2Star VeePoset = 2 := csl_tensor_strict_vee_a3.1
  have hW4 : dim2Star W4Poset = 3 := by
    have : Nonempty (AntichainPoset 3) := ⟨⟨0⟩⟩
    have hord := csl_ordinal_sum_exact (Fin 1) (AntichainPoset 3)
    have h1 : dim2Star (Fin 1) = 0 := by
      have h := (csl_chain_hs_exact 1 le_rfl).1; norm_num at h; exact h
    have h3 : dim2Star (AntichainPoset 3) = 3 := by
      have h := (csl_antichain_hs_exact 3 (by omega)).2.1; norm_num at h; exact h
    have hnobot : ¬ (∃ b : AntichainPoset 3, ∀ q : AntichainPoset 3, b ≤ q) := by
      rintro ⟨b, hb⟩
      have h0 : b = ⟨0⟩ := hb ⟨0⟩
      have h1' : b = ⟨1⟩ := hb ⟨1⟩
      have : (⟨0⟩ : AntichainPoset 3) = ⟨1⟩ := h0.symm.trans h1'
      simp at this
    rw [hord, h1, h3]
    have hfalse : ¬ ((∃ t : Fin 1, ∀ p : Fin 1, p ≤ t) ∧ (∃ b : AntichainPoset 3, ∀ q : AntichainPoset 3, b ≤ q)) :=
      fun h => hnobot h.2
    rw [ite_eq_right hfalse]
    norm_num
  -- Part 1: `dim2Star (VeePoset × W4Poset) = 9 / 2`
  have hVW4_ge : (9 : ℝ) / 2 ≤ dim2Star (VeePoset × W4Poset) := by
    let emb : VeePoset × AntichainPoset 3 ↪o VeePoset × W4Poset :=
      { toFun := fun p => (p.1, .inr p.2)
        inj' := fun p q h => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          simp only [Prod.mk.injEq, OrdinalSum.inr.injEq] at h
          exact Prod.ext h.1 h.2
        map_rel_iff' := by
          rintro ⟨p1, p2⟩ ⟨q1, q2⟩
          change (p1 ≤ q1 ∧ p2 ≤ q2) ↔ (p1 ≤ q1 ∧ p2 ≤ q2)
          rfl }
    have hle := dim2Star_le_of_orderEmbedding emb
    rw [csl_tensor_strict_vee_a3.2.1] at hle
    exact hle
  have hVW4_le : dim2Star (VeePoset × W4Poset) ≤ 9 / 2 := by
    let botV : VeePoset := .inl 0
    let top0 : VeePoset := .inr ⟨0⟩
    let top1 : VeePoset := .inr ⟨1⟩
    let botW : W4Poset := .inl 0
    have hV_cases : ∀ v : VeePoset, v = botV ∨ v = top0 ∨ v = top1 := by
      intro v; cases v with
      | inl i => fin_cases i; exact Or.inl rfl
      | inr a => rcases a with ⟨av⟩; fin_cases av; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
    have hW_cases : ∀ q : W4Poset, q = botW ∨ ∃ a : Fin 3, q = .inr ⟨a⟩ := by
      intro q; cases q with
      | inl i => fin_cases i; exact Or.inl rfl
      | inr a => exact Or.inr ⟨a.val, rfl⟩
    let Pslice : Fin 3 → Finset (VeePoset × W4Poset) := fun a =>
      Finset.univ.filter (fun p => p.2 = botW ∨ p.2 = .inr ⟨a⟩)
    let Qslice : Fin 3 × Fin 2 → Finset (VeePoset × W4Poset) := fun at_ =>
      Finset.univ.filter (fun p => p.2 ≠ .inr ⟨at_.1⟩ ∧ (p.1 = botV ∨ p.1 = .inr ⟨at_.2⟩))
    have hP_mem : ∀ a : Fin 3, Pslice a ∈ properIdeals (VeePoset × W4Poset) := by
      intro a
      refine mem_properIdeals_iff.mpr ⟨?_, ⟨(botV, botW), by simp [Pslice]⟩, ?_⟩
      · intro x y hxy hx
        simp only [Finset.mem_coe, Pslice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hyx2 : y.2 ≤ x.2 := hxy.2
        rcases hx with hxb | hxa
        · left; rw [hxb] at hyx2
          cases y2 : y.2 with
          | inl i => fin_cases i; rfl
          | inr b => rw [y2] at hyx2; exact False.elim hyx2
        · rcases hW_cases y.2 with hyb | ⟨b, hyb⟩
          · exact Or.inl hyb
          · right; rw [hxa, hyb] at hyx2; exact hyb.trans (congrArg OrdinalSum.inr hyx2)
      · intro hu
        let a' : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        have hne : a' ≠ a := fun h => by have := congrArg Fin.val h; dsimp only [a'] at this; omega
        have hm : (botV, (.inr ⟨a'⟩ : W4Poset)) ∈ Pslice a := hu ▸ Finset.mem_univ _
        simp only [Pslice, Finset.mem_filter, Finset.mem_univ, true_and, botW] at hm
        rcases hm with h1 | h2
        · cases h1
        · injection h2 with h2'; exact hne (congrArg AntichainPoset.val h2')
    have hQ_mem : ∀ p : Fin 3 × Fin 2, Qslice p ∈ properIdeals (VeePoset × W4Poset) := by
      rintro ⟨a, t⟩
      refine mem_properIdeals_iff.mpr ⟨?_, ⟨(botV, botW), by simp [Qslice, botW]⟩, ?_⟩
      · intro x y hxy hx
        simp only [Finset.mem_coe, Qslice, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨?_, ?_⟩
        · intro hy
          have hxy2 : y.2 ≤ x.2 := hxy.2
          rw [hy] at hxy2
          cases x2 : x.2 with
          | inl _ => rw [x2] at hxy2; exact False.elim hxy2
          | inr b =>
            rw [x2] at hxy2
            exact hx.1 (x2.trans (congrArg OrdinalSum.inr hxy2.symm))
        · have hxy1 : y.1 ≤ x.1 := hxy.1
          rcases hx.2 with hxbot | hxt
          · left; rw [hxbot] at hxy1
            cases y1 : y.1 with
            | inl i => fin_cases i; rfl
            | inr b => rw [y1] at hxy1; exact False.elim hxy1
          · rcases hV_cases y.1 with hy | hy | hy
            · exact Or.inl hy
            · right; rw [hxt, hy] at hxy1; exact hy.trans (congrArg OrdinalSum.inr hxy1)
            · right; rw [hxt, hy] at hxy1; exact hy.trans (congrArg OrdinalSum.inr hxy1)
      · intro hu
        have hm : (botV, (.inr ⟨a⟩ : W4Poset)) ∈ Qslice (a, t) := hu ▸ Finset.mem_univ _
        simp [Qslice] at hm
    have hP_inj : Function.Injective Pslice := by
      intro a₁ a₂ h
      have hm : (botV, (.inr ⟨a₁⟩ : W4Poset)) ∈ Pslice a₁ := by simp [Pslice]
      rw [h] at hm
      simp only [Pslice, Finset.mem_filter, Finset.mem_univ, true_and, botW] at hm
      rcases hm with h1 | h2
      · cases h1
      · injection h2 with h2'; exact congrArg AntichainPoset.val h2'
    have hQ_inj : Function.Injective Qslice := by
      rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
      have ha : a₁ = a₂ := by
        by_contra hne
        have hm : (botV, (.inr ⟨a₂⟩ : W4Poset)) ∈ Qslice (a₁, t₁) := by
          simp [Qslice, Ne.symm hne]
        rw [h] at hm; simp [Qslice] at hm
      subst ha
      have ht : t₁ = t₂ := by
        have hm : (OrdinalSum.inr ⟨t₁⟩, botW) ∈ Qslice (a₁, t₁) := by simp [Qslice, botW]
        rw [h] at hm
        simp only [Qslice, Finset.mem_filter, Finset.mem_univ, true_and, botV] at hm
        rcases hm.2 with h1 | h2
        · cases h1
        · injection h2 with h2'; exact congrArg AntichainPoset.val h2'
      rw [ht]
    have hPQ_disj : ∀ a : Fin 3, ∀ p : Fin 3 × Fin 2, Pslice a ≠ Qslice p := by
      rintro a ⟨a', t⟩ h
      have hm : (OrdinalSum.inr ⟨(⟨(t.val + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)⟩, botW) ∈ Pslice a := by
        simp [Pslice]
      rw [h] at hm
      simp only [Qslice, Finset.mem_filter, Finset.mem_univ, true_and, botV] at hm
      rcases hm.2 with h1 | h2
      · cases h1
      · injection h2 with h2'
        have := congrArg (fun z : AntichainPoset 2 => z.val.val) h2'
        dsimp only at this; omega
    let SP : Finset (Finset (VeePoset × W4Poset)) := Finset.univ.image Pslice
    let SQ : Finset (Finset (VeePoset × W4Poset)) := Finset.univ.image Qslice
    let lam : Finset (VeePoset × W4Poset) → ℝ := fun I => if I ∈ SP ∪ SQ then (1 : ℝ) / 2 else 0
    have hsub9 : SP ∪ SQ ⊆ properIdeals (VeePoset × W4Poset) := by
      intro I hI
      rcases Finset.mem_union.mp hI with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact hP_mem a
      · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩; exact hQ_mem p
    have hlam : IsFrac2Realizer (VeePoset × W4Poset) lam := by
      refine ⟨fun _ _ => by simp only [lam]; split_ifs <;> norm_num, fun x y hxy => ?_⟩
      have htwo : ∃ I₁ ∈ SP ∪ SQ, ∃ I₂ ∈ SP ∪ SQ, I₁ ≠ I₂ ∧
          (x ∉ I₁ ∧ y ∈ I₁) ∧ (x ∉ I₂ ∧ y ∈ I₂) := by
        rcases x with ⟨vx, qx⟩; rcases y with ⟨vy, qy⟩
        rcases hW_cases qx with rfl | ⟨ax, rfl⟩
        · -- `qx = botW ≤ qy`, so `¬ vx ≤ vy`, hence `vx = top_s` and `vy ∈ {botV, top_{1-s}}`
          have hnv : ¬ vx ≤ vy := fun hv => hxy ⟨hv, by cases qy with | inl i => fin_cases i; exact le_rfl | inr _ => trivial⟩
          rcases hV_cases vx with rfl | rfl | rfl
          · exfalso; exact hnv (by cases vy with | inl i => fin_cases i; exact le_rfl | inr _ => trivial)
          · have hvy : vy = botV ∨ vy = top1 := by
              rcases hV_cases vy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd le_rfl hnv
              · exact Or.inr rfl
            rcases hW_cases qy with rfl | ⟨ay, rfl⟩
            · refine ⟨Qslice (0, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                Qslice (1, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                fun h => by have := hQ_inj h; simp at this, ?_, ?_⟩
              · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, botW, botV, top1]⟩
              · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, botW, botV, top1]⟩
            · let a₁ : Fin 3 := ⟨(ay.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
              let a₂ : Fin 3 := ⟨(ay.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
              have ha1 : a₁ ≠ ay := fun h => by have := congrArg Fin.val h; dsimp only [a₁] at this; omega
              have ha2 : a₂ ≠ ay := fun h => by have := congrArg Fin.val h; dsimp only [a₂] at this; omega
              have ha12 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₁, a₂] at this; omega
              refine ⟨Qslice (a₁, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                Qslice (a₂, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                fun h => ha12 (congrArg Prod.fst (hQ_inj h)), ?_, ?_⟩
              · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, Ne.symm ha1, botV, top1]⟩
              · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, Ne.symm ha2, botV, top1]⟩
          · have hvy : vy = botV ∨ vy = top0 := by
              rcases hV_cases vy with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd le_rfl hnv
            rcases hW_cases qy with rfl | ⟨ay, rfl⟩
            · refine ⟨Qslice (0, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                Qslice (1, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                fun h => by have := hQ_inj h; simp at this, ?_, ?_⟩
              · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, botW, botV, top0]⟩
              · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, botW, botV, top0]⟩
            · let a₁ : Fin 3 := ⟨(ay.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
              let a₂ : Fin 3 := ⟨(ay.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
              have ha1 : a₁ ≠ ay := fun h => by have := congrArg Fin.val h; dsimp only [a₁] at this; omega
              have ha2 : a₂ ≠ ay := fun h => by have := congrArg Fin.val h; dsimp only [a₂] at this; omega
              have ha12 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₁, a₂] at this; omega
              refine ⟨Qslice (a₁, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                Qslice (a₂, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                fun h => ha12 (congrArg Prod.fst (hQ_inj h)), ?_, ?_⟩
              · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, Ne.symm ha1, botV, top0]⟩
              · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, Ne.symm ha2, botV, top0]⟩
        · -- `qx = .inr ⟨ax⟩`
          rcases hW_cases qy with rfl | ⟨ay, rfl⟩
          · -- `qy = botW`: separated by `Pslice a₁` and `Pslice a₂` for `a₁, a₂ ≠ ax`
            let a₁ : Fin 3 := ⟨(ax.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
            let a₂ : Fin 3 := ⟨(ax.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
            have ha1 : ax ≠ a₁ := fun h => by have := congrArg Fin.val h; dsimp only [a₁] at this; omega
            have ha2 : ax ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₂] at this; omega
            have ha12 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₁, a₂] at this; omega
            refine ⟨Pslice a₁, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
              Pslice a₂, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
              fun h => ha12 (hP_inj h), ?_, ?_⟩
            · exact ⟨by simp [Pslice, botW, ha1], by simp [Pslice]⟩
            · exact ⟨by simp [Pslice, botW, ha2], by simp [Pslice]⟩
          · -- `qy = .inr ⟨ay⟩`
            by_cases hax : ax = ay
            · subst hax
              have hnv : ¬ vx ≤ vy := fun hv => hxy ⟨hv, le_rfl⟩
              let a₁ : Fin 3 := ⟨(ax.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
              let a₂ : Fin 3 := ⟨(ax.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
              have ha1 : ax ≠ a₁ := fun h => by have := congrArg Fin.val h; dsimp only [a₁] at this; omega
              have ha2 : ax ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₂] at this; omega
              have ha12 : a₁ ≠ a₂ := fun h => by have := congrArg Fin.val h; dsimp only [a₁, a₂] at this; omega
              rcases hV_cases vx with rfl | rfl | rfl
              · exfalso; exact hnv (by cases vy with | inl i => fin_cases i; exact le_rfl | inr _ => trivial)
              · have hvy : vy = botV ∨ vy = top1 := by
                  rcases hV_cases vy with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd le_rfl hnv
                  · exact Or.inr rfl
                refine ⟨Qslice (a₁, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  Qslice (a₂, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  fun h => ha12 (congrArg Prod.fst (hQ_inj h)), ?_, ?_⟩
                · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, ha1, botV, top1]⟩
                · exact ⟨by simp [Qslice, botV, top0], by rcases hvy with rfl | rfl <;> simp [Qslice, ha2, botV, top1]⟩
              · have hvy : vy = botV ∨ vy = top0 := by
                  rcases hV_cases vy with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd le_rfl hnv
                refine ⟨Qslice (a₁, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  Qslice (a₂, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  fun h => ha12 (congrArg Prod.fst (hQ_inj h)), ?_, ?_⟩
                · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, ha1, botV, top0]⟩
                · exact ⟨by simp [Qslice, botV, top1], by rcases hvy with rfl | rfl <;> simp [Qslice, ha2, botV, top0]⟩
            · -- `ax ≠ ay`: separated by `Pslice ay` and `Qslice (ax, t)` where `vy ∈ {botV, top_t}`
              rcases hV_cases vy with rfl | rfl | rfl
              · refine ⟨Pslice ay, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  Qslice (ax, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  hPQ_disj ay (ax, 0), ?_, ?_⟩
                · exact ⟨by simp [Pslice, botW, hax], by simp [Pslice]⟩
                · exact ⟨by simp [Qslice], by simp [Qslice, Ne.symm hax]⟩
              · refine ⟨Pslice ay, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  Qslice (ax, 0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  hPQ_disj ay (ax, 0), ?_, ?_⟩
                · exact ⟨by simp [Pslice, botW, hax], by simp [Pslice]⟩
                · exact ⟨by simp [Qslice], by simp [Qslice, Ne.symm hax, top0]⟩
              · refine ⟨Pslice ay, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  Qslice (ax, 1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
                  hPQ_disj ay (ax, 1), ?_, ?_⟩
                · exact ⟨by simp [Pslice, botW, hax], by simp [Pslice]⟩
                · exact ⟨by simp [Qslice], by simp [Qslice, Ne.symm hax, top1]⟩
      obtain ⟨I₁, hI₁, I₂, hI₂, hne, hsep1, hsep2⟩ := htwo
      have hpair_sub : ({I₁, I₂} : Finset (Finset (VeePoset × W4Poset))) ⊆
          (properIdeals (VeePoset × W4Poset)).filter (fun I => x ∉ I ∧ y ∈ I) := by
        intro I hI
        simp only [Finset.mem_insert, Finset.mem_singleton] at hI
        rcases hI with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hsub9 hI₁, hsep1⟩
        · exact Finset.mem_filter.mpr ⟨hsub9 hI₂, hsep2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := lam) hpair_sub
        (fun I _ _ => by dsimp only [lam]; split_ifs <;> norm_num)
      rw [Finset.sum_pair hne] at hle
      dsimp only [lam] at hle
      rw [ite_eq_left hI₁, ite_eq_left hI₂] at hle
      have hconv : (∑ I ∈ properIdeals (VeePoset × W4Poset), if x ∉ I ∧ y ∈ I then lam I else 0) =
          ∑ I ∈ (properIdeals (VeePoset × W4Poset)).filter (fun I => x ∉ I ∧ y ∈ I), lam I := by
        rw [Finset.sum_filter]
      have hgoal : (1 : ℝ) ≤ ∑ I ∈ (properIdeals (VeePoset × W4Poset)).filter (fun I => x ∉ I ∧ y ∈ I), lam I := by
        linarith
      convert hgoal using 1
      rw [← hconv]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp_all
    have hlam_val : ∑ I ∈ properIdeals (VeePoset × W4Poset), lam I = 9 / 2 := by
      have hsum : ∑ I ∈ properIdeals (VeePoset × W4Poset), lam I =
          ∑ I ∈ SP ∪ SQ, ((1 : ℝ) / 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext I; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub9 h, h⟩⟩
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hdisj : Disjoint SP SQ := by
        rw [Finset.disjoint_left]
        intro I h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        exact hPQ_disj a p hp.symm
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hP_inj,
        Finset.card_image_of_injective _ hQ_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      norm_num
    have hle := dim2Star_le_of_realizer hlam
    linarith
  have hVW4 : dim2Star (VeePoset × W4Poset) = 9 / 2 := le_antisymm hVW4_le hVW4_ge
  -- Part 2: `dim2Star (VeePoset × VeePoset) = 4 = 2 + 2`
  have hVV_le : dim2Star (VeePoset × VeePoset) ≤ 4 := by
    have hsub := (csl_tensor_product_subadditivity_and_endpoint_equality VeePoset VeePoset).1
    linarith
  have hVV_ge : (4 : ℝ) ≤ dim2Star (VeePoset × VeePoset) := by
    let b : VeePoset := .inl 0
    let t0 : VeePoset := .inr ⟨0⟩
    let t1 : VeePoset := .inr ⟨1⟩
    let p1 : (VeePoset × VeePoset) × (VeePoset × VeePoset) := ((b, t0), (t0, t1))
    let p2 : (VeePoset × VeePoset) × (VeePoset × VeePoset) := ((b, t1), (t1, t0))
    let p3 : (VeePoset × VeePoset) × (VeePoset × VeePoset) := ((t0, b), (t1, t1))
    let p4 : (VeePoset × VeePoset) × (VeePoset × VeePoset) := ((t1, b), (t0, t0))
    let W : VeePoset × VeePoset → VeePoset × VeePoset → ℝ := fun x y =>
      if (x, y) = p1 ∨ (x, y) = p2 ∨ (x, y) = p3 ∨ (x, y) = p4 then 1 else 0
    have hW : IsDualWeight (VeePoset × VeePoset) W := by
      refine ⟨fun x y => by simp only [W]; split_ifs <;> norm_num, fun x y hle => ?_, fun I hI => ?_⟩
      · simp only [W]; split_ifs with h
        · exfalso
          have h01 : ¬ (t0 ≤ t1) := fun h => by have := congrArg AntichainPoset.val h; simp at this
          have h10 : ¬ (t1 ≤ t0) := fun h => by have := congrArg AntichainPoset.val h; simp at this
          rcases h with h | h | h | h
          · simp only [p1, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h01 hle.2
          · simp only [p2, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h10 hle.2
          · simp only [p3, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h01 hle.1
          · simp only [p4, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h10 hle.1
        · rfl
      · have hlow := (mem_properIdeals_iff.mp hI).1
        have hbt0_t0t0 : (b, t0) ≤ (t0, t0) := ⟨trivial, le_rfl⟩
        have hbt1_t0t1 : (b, t1) ≤ (t0, t1) := ⟨trivial, le_rfl⟩
        have ht0b_t0t1 : (t0, b) ≤ (t0, t1) := ⟨le_rfl, trivial⟩
        have hbt0_t1t0 : (b, t0) ≤ (t1, t0) := ⟨trivial, le_rfl⟩
        have ht1b_t1t0 : (t1, b) ≤ (t1, t0) := ⟨le_rfl, trivial⟩
        have hbt1_t1t1 : (b, t1) ≤ (t1, t1) := ⟨trivial, le_rfl⟩
        have ht1b_t1t1 : (t1, b) ≤ (t1, t1) := ⟨le_rfl, trivial⟩
        have ht0b_t0t0 : (t0, b) ≤ (t0, t0) := ⟨le_rfl, trivial⟩
        -- The 4 pairs are pairwise mutually exclusive on any lower set `I`!
        let S : Finset ((VeePoset × VeePoset) × (VeePoset × VeePoset)) := {p1, p2, p3, p4}
        have hcut : ∀ q₁ ∈ S, ∀ q₂ ∈ S, (q₁.1 ∉ I ∧ q₁.2 ∈ I) → (q₂.1 ∉ I ∧ q₂.2 ∈ I) → q₁ = q₂ := by
          intro q₁ hq1 q₂ hq2 hc1 hc2
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
          rcases hq1 with rfl | rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd (hlow hbt1_t0t1 hc1.2) hc2.1
          · exact absurd (hlow ht0b_t0t1 hc1.2) hc2.1
          · exact absurd (hlow hbt0_t0t0 hc2.2) hc1.1
          · exact absurd (hlow hbt0_t1t0 hc1.2) hc2.1
          · rfl
          · exact absurd (hlow hbt1_t1t1 hc2.2) hc1.1
          · exact absurd (hlow ht1b_t1t0 hc1.2) hc2.1
          · exact absurd (hlow ht0b_t0t1 hc2.2) hc1.1
          · exact absurd (hlow hbt1_t1t1 hc1.2) hc2.1
          · rfl
          · exact absurd (hlow ht1b_t1t1 hc1.2) hc2.1
          · exact absurd (hlow hbt0_t0t0 hc1.2) hc2.1
          · exact absurd (hlow ht1b_t1t0 hc2.2) hc1.1
          · exact absurd (hlow ht0b_t0t0 hc1.2) hc2.1
          · rfl
        have hcard1 : (S.filter (fun q => q.1 ∉ I ∧ q.2 ∈ I)).card ≤ 1 :=
          Finset.card_le_one.mpr fun q₁ h1 q₂ h2 =>
            hcut q₁ (Finset.mem_filter.mp h1).1 q₂ (Finset.mem_filter.mp h2).1
              (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hdirect : (∑ i : VeePoset × VeePoset, ∑ j : VeePoset × VeePoset,
            if i ∉ I ∧ j ∈ I then W i j else 0) =
            ((S.filter (fun q => q.1 ∉ I ∧ q.2 ∈ I)).card : ℝ) := by
          rw [← Fintype.sum_prod_type']
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          · refine Finset.sum_congr rfl fun q hq => ?_
            have hq' := Finset.mem_filter.mp hq
            have hqS : (q.1, q.2) = p1 ∨ (q.1, q.2) = p2 ∨ (q.1, q.2) = p3 ∨ (q.1, q.2) = p4 := by
              simpa [S] using hq'.1
            simp [W, hq'.2, hqS]
          · intro q _ hnot
            simp only [Finset.mem_filter, S, Finset.mem_insert, Finset.mem_singleton] at hnot
            simp only [W]
            split_ifs with h1 h2
            · exact absurd ⟨h2, h1⟩ hnot
            · rfl
            · rfl
        have hle1 : ((S.filter (fun q => q.1 ∉ I ∧ q.2 ∈ I)).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
        convert hle1 using 1
        convert hdirect
    have hW_val : ∑ x : VeePoset × VeePoset, ∑ y : VeePoset × VeePoset, W x y = 4 := by
      let S : Finset ((VeePoset × VeePoset) × (VeePoset × VeePoset)) := {p1, p2, p3, p4}
      have hcard4 : S.card = 4 := by
        have h12 : p1 ≠ p2 := by decide
        have h13 : p1 ≠ p3 := by decide
        have h14 : p1 ≠ p4 := by decide
        have h23 : p2 ≠ p3 := by decide
        have h24 : p2 ≠ p4 := by decide
        have h34 : p3 ≠ p4 := by decide
        simp [S, h12, h13, h14, h23, h24, h34]
      rw [← Fintype.sum_prod_type']
      have hsumS : ∑ q : (VeePoset × VeePoset) × (VeePoset × VeePoset), W q.1 q.2 = (S.card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        symm
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun q hq => ?_
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
          simp [W, hq]
        · intro q _ hnot
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hnot
          simp [W, hnot]
      rw [hsumS, hcard4]; norm_num
    have hge := le_dim2Star_of_dual hW
    linarith
  have hVV : dim2Star (VeePoset × VeePoset) = 4 := le_antisymm hVV_le hVV_ge
  exact ⟨hbV, hbW, hW4, hVW4, by linarith, hVV, by linarith⟩

end FailureBoundariesAndSpernerGap

end CSLHyperreflexivity

end
