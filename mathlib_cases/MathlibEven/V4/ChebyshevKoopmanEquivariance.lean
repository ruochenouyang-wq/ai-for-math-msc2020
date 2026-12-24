module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic

/-!
# Chebyshev Koopman Equivariance and Iterated Best-Approximation Corollaries (P4-08 / 41-2)

This module formalizes polynomial best-approximation identities (`41A10 / 41A50 → 37E05 / 47B33`)
connecting best polynomial approximation errors `E_n(f)` on `[-1, 1]` with the
Koopman composition operator `C_Q(f) = f ∘ Q` and iterates `Q^[k]` of real
polynomial interval self-maps `Q : [-1, 1] → [-1, 1]`.

## Proof Architecture
- `M2`–`M4`: cyclic-shift averaging generalization (`θ ↦ θ + 2πk/m`) of the textbook
  `m = 2` even-function theorem (Cheney 1966; Rivlin 1990) over Mathlib4 `eLpNorm`/`muCheb`.
- `M5`–`M8`: algebraic corollaries of `E_{d-1}(P) = |lc(P)| / 2^{d-1}` and
  `lc(P ∘ Q) = lc(P) · lc(Q)^d`.

## Main Definitions & Results
- **`M1` (`supNormIcc`, `bestApprox`, `bestApprox_comp_le`, `bestApprox_comp_iter_le`)**:
  Best uniform polynomial approximation error `E_n(f)` on `[-1, 1]` and pullback contraction.
- **`M2` (`dihedralAvg_cos`, `dihedralAvg_T_real_cos`, `chebyshev_span_poly_le`,
  `dihedralAvg_poly_eq_comp_T`)**: Cyclic-shift cosine averaging and
  Chebyshev-basis expansion projecting `𝒫_{mn+r}` onto `𝒫_n ∘ T_m`.
- **`M3` (`chebyshev_koopman_plateau_Linf`, `chebyshev_koopman_plateau_Linf_iter`,
  `chebyshev_bestApprox_transfer_iff`)**: Exact `L^∞` `m`-wide plateau `E_{mn+r}(f ∘ T_m) = E_n(f)`,
  iterated plateau, and best-approximant transfer.
- **`M4` (`muCheb`, `lpNormCheb`, `bestApproxLp`, `chebyshev_koopman_plateau_Lp`,
  `chebyshev_koopman_plateau_Lp_iter`)**: Native Mathlib4 `MeasureTheory.eLpNorm` weighted
  `L^p(μ_Cheb)` plateau (`1 ≤ p < ∞`), with `μ_Cheb` pushed forward from `[0, π]` under `Real.cos`.
- **`M5` (`bestApprox_top_eq_leadingCoeff`, `bestApprox_top_unique`)**: Classical
  top-error formula `E_{d-1}(P) = |lc(P)| · 2^{1-d}` and uniqueness via `Chebyshev.Extremal`.
- **`M6` (`bestApprox_top_comp`, `bestApprox_nonautonomous_comp`,
  `bestApprox_iterated_poly_exact`)**: Leading-coefficient composition corollaries
  for non-autonomous and iterated polynomial compositions.
- **`M7` (`chebyshev_dynamical_zero_one_dichotomy`)**: Four-way `List.TFAE`
  characterizing `Q = ±T_m` among degree-`m` interval polynomial self-maps,
  plus `E_{m^k-1}(Q^[k]) → 0` for `Q ≠ ±T_m`.
- **`M8` (`logistic_zero_one_transition`, `cubic_surjective_collapse`,
  `nonautonomous_logistic_cubic_witness`)**: Leading-coefficient witnesses on `Q_μ(x) = 1 - μ x^2`
  at `μ = 2`, surjective `x^3` vs `T_3`, and `E_5(x^3 ∘ (1 - 3/2 x^2)) = 27 / 256`.
-/

@[expose] public section

open Polynomial Polynomial.Chebyshev Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal NNReal BigOperators

namespace MathlibEven.V4.ChebyshevKoopmanEquivariance

/-! ### Section 1 (`M1`): Uniform Norm, Best Approximation Error, and Pullback Contraction -/

/-- Uniform supremum norm `‖f‖_{∞, [-1, 1]}` of a real function on `[-1, 1]`. -/
noncomputable def supNormIcc (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' Set.Icc (-1 : ℝ) 1)

lemma bddAbove_abs_image_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    BddAbove ((fun x => |f x|) '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

lemma abs_image_Icc_nonempty (f : ℝ → ℝ) :
    ((fun x => |f x|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
  ⟨|f 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

lemma abs_le_supNormIcc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |f x| ≤ supNormIcc f :=
  le_csSup (bddAbove_abs_image_Icc hf) ⟨x, hx, rfl⟩

lemma supNormIcc_nonneg {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    0 ≤ supNormIcc f :=
  le_trans (abs_nonneg (f 0)) (abs_le_supNormIcc hf ⟨by norm_num, by norm_num⟩)

lemma supNormIcc_le_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {M : ℝ} :
    supNormIcc f ≤ M ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  rw [supNormIcc, csSup_le_iff (bddAbove_abs_image_Icc hf) (abs_image_Icc_nonempty f)]
  constructor
  · intro h x hx
    exact h |f x| ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

lemma supNormIcc_eq_zero_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    supNormIcc f = 0 ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = 0 := by
  constructor
  · intro h x hx
    have hle : |f x| ≤ 0 := h ▸ abs_le_supNormIcc hf hx
    exact abs_nonpos_iff.mp hle
  · intro h
    refine le_antisymm ?_ (supNormIcc_nonneg hf)
    rw [supNormIcc_le_iff hf]
    intro x hx
    simp [h x hx]

lemma supNormIcc_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    supNormIcc (fun x => c * f x) = |c| * supNormIcc f := by
  have hcf : ContinuousOn (fun x => c * f x) (Set.Icc (-1 : ℝ) 1) := continuousOn_const.mul hf
  refine le_antisymm ?_ ?_
  · rw [supNormIcc_le_iff hcf]
    intro x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hf hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp only [hc, zero_mul, abs_zero]
      exact supNormIcc_nonneg continuousOn_const
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos, supNormIcc_le_iff hf]
      intro x hx
      rw [le_div_iff₀' hcpos, ← abs_mul]
      exact abs_le_supNormIcc hcf hx

lemma supNormIcc_neg {f : ℝ → ℝ} :
    supNormIcc (fun x => -f x) = supNormIcc f := by
  simp only [supNormIcc, abs_neg]

lemma supNormIcc_comp_le {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_map : Set.MapsTo g (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) :
    supNormIcc (fun x => f (g x)) ≤ supNormIcc f := by
  have hfg : ContinuousOn (fun x => f (g x)) (Set.Icc (-1 : ℝ) 1) := hf.comp hg_cont hg_map
  rw [supNormIcc_le_iff hfg]
  intro x hx
  exact abs_le_supNormIcc hf (hg_map hx)

lemma supNormIcc_comp_eq_of_surj {f g : ℝ → ℝ}
    (hg_map : Set.MapsTo g (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1))
    (hg_surj : Set.SurjOn g (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) :
    supNormIcc (fun x => f (g x)) = supNormIcc f := by
  unfold supNormIcc
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g x, hg_map hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hg_surj hz
    exact ⟨x, hx, rfl⟩

lemma supNormIcc_T_eval (n : ℕ) : supNormIcc (fun x => (T ℝ n).eval x) = 1 := by
  have hcont : ContinuousOn (fun x => (T ℝ n).eval x) (Set.Icc (-1 : ℝ) 1) :=
    (T ℝ n).continuous.continuousOn
  refine le_antisymm ?_ ?_
  · rw [supNormIcc_le_iff hcont]
    intro x hx
    exact abs_eval_T_real_le_one n (abs_le.mpr hx)
  · have h1 := abs_le_supNormIcc hcont (x := 1) ⟨by norm_num, by norm_num⟩
    simpa [T_eval_one] using h1

lemma T_real_mapsTo_Icc (n : ℕ) :
    Set.MapsTo (fun x => (T ℝ n).eval x) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) :=
  fun _ hx => eval_T_real_mem_Icc n hx

lemma T_real_surjOn_Icc {m : ℕ} (hm : 1 ≤ m) :
    Set.SurjOn (fun x => (T ℝ m).eval x) (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  intro y hy
  refine ⟨Real.cos (Real.arccos y / (m : ℝ)), ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only
  rw [T_real_cos]
  have harg : ((m : ℤ) : ℝ) * (Real.arccos y / (m : ℝ)) = Real.arccos y := by
    push_cast; field_simp
  rw [harg, Real.cos_arccos hy.1 hy.2]

/-- Best uniform polynomial approximation error `E_n(f)` on `[-1, 1]`. -/
noncomputable def bestApprox (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ e = supNormIcc (fun x => f x - p.eval x) }

lemma bestApprox_set_nonempty (n : ℕ) (f : ℝ → ℝ) :
    { e : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ e = supNormIcc (fun x => f x - p.eval x) }.Nonempty :=
  ⟨supNormIcc (fun x => f x - (0 : ℝ[X]).eval x), 0, by simp, rfl⟩

lemma bestApprox_set_bddBelow (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    BddBelow { e : ℝ | ∃ p : ℝ[X], p.natDegree ≤ n ∧ e = supNormIcc (fun x => f x - p.eval x) } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact supNormIcc_nonneg (hf.sub p.continuous.continuousOn)

lemma bestApprox_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    0 ≤ bestApprox n f :=
  le_csInf (bestApprox_set_nonempty n f) (by
    rintro _ ⟨p, _, rfl⟩
    exact supNormIcc_nonneg (hf.sub p.continuous.continuousOn))

lemma bestApprox_le {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    bestApprox n f ≤ supNormIcc (fun x => f x - p.eval x) :=
  csInf_le (bestApprox_set_bddBelow n hf) ⟨p, hp, rfl⟩

lemma le_bestApprox_iff {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {c : ℝ} :
    c ≤ bestApprox n f ↔
      ∀ p : ℝ[X], p.natDegree ≤ n → c ≤ supNormIcc (fun x => f x - p.eval x) := by
  rw [bestApprox, le_csInf_iff (bestApprox_set_bddBelow n hf) (bestApprox_set_nonempty n f)]
  constructor
  · intro h p hp
    exact h _ ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩
    exact h p hp

lemma bestApprox_antitone {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox n₂ f ≤ bestApprox n₁ f := by
  rw [le_bestApprox_iff hf]
  intro p hp
  exact bestApprox_le hf (le_trans hp h)

lemma bestApprox_comp_neg (n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox n (fun x => f (-x)) = bestApprox n f := by
  have hneg_map : Set.MapsTo Neg.neg (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg_surj : Set.SurjOn Neg.neg (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := fun y hy =>
    ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg y⟩
  have hf_neg : ContinuousOn (fun x => f (-x)) (Set.Icc (-1 : ℝ) 1) :=
    hf.comp continuous_neg.continuousOn hneg_map
  refine le_antisymm ?_ ?_
  · rw [le_bestApprox_iff hf]
    intro p hp
    let q : ℝ[X] := p.comp (-Polynomial.X)
    have hq : q.natDegree ≤ n := by
      calc q.natDegree ≤ p.natDegree * (-Polynomial.X : ℝ[X]).natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * 1 := Nat.mul_le_mul hp (by simp)
        _ = n := mul_one n
    have heq : supNormIcc (fun x => f (-x) - q.eval x) = supNormIcc (fun x => f x - p.eval x) := by
      have hfn : (fun x => f (-x) - q.eval x) = (fun x => (fun y => f y - p.eval y) (-x)) := by
        ext x; simp [q, Polynomial.eval_comp]
      rw [hfn]
      exact supNormIcc_comp_eq_of_surj (f := fun y => f y - p.eval y) hneg_map hneg_surj
    exact heq ▸ bestApprox_le hf_neg hq
  · rw [le_bestApprox_iff hf_neg]
    intro q hq
    let p : ℝ[X] := q.comp (-Polynomial.X)
    have hp : p.natDegree ≤ n := by
      calc p.natDegree ≤ q.natDegree * (-Polynomial.X : ℝ[X]).natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * 1 := Nat.mul_le_mul hq (by simp)
        _ = n := mul_one n
    have heq : supNormIcc (fun x => f x - p.eval x) = supNormIcc (fun x => f (-x) - q.eval x) := by
      have hfn : (fun x => f (-x) - q.eval x) = (fun x => (fun y => f y - p.eval y) (-x)) := by
        ext x; simp [p, Polynomial.eval_comp]
      rw [hfn]
      exact (supNormIcc_comp_eq_of_surj (f := fun y => f y - p.eval y) hneg_map hneg_surj).symm
    exact heq ▸ bestApprox_le hf hp

/-- Polynomial iteration `Q^[k]` as a polynomial in `ℝ[X]`. -/
noncomputable def polyIter (Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => Polynomial.X
  | k + 1 => Q.comp (polyIter Q k)

@[simp] lemma polyIter_zero (Q : ℝ[X]) : polyIter Q 0 = Polynomial.X := rfl

@[simp] lemma polyIter_succ (Q : ℝ[X]) (k : ℕ) :
    polyIter Q (k + 1) = Q.comp (polyIter Q k) := rfl

lemma eval_polyIter (Q : ℝ[X]) (k : ℕ) (x : ℝ) :
    (polyIter Q k).eval x = Q.eval^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyIter_succ, Polynomial.eval_comp, ih, Function.iterate_succ_apply']

lemma polyIter_mapsTo_Icc {Q : ℝ[X]}
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) (k : ℕ) :
    Set.MapsTo (polyIter Q k).eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    change (Q.comp (polyIter Q k)).eval x ∈ Set.Icc (-1 : ℝ) 1
    rw [Polynomial.eval_comp]
    exact hQ (ih hx)

lemma natDegree_polyIter_le (Q : ℝ[X]) (k : ℕ) :
    (polyIter Q k).natDegree ≤ Q.natDegree ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (polyIter Q (k + 1)).natDegree
        ≤ Q.natDegree * (polyIter Q k).natDegree := Polynomial.natDegree_comp_le
      _ ≤ Q.natDegree * Q.natDegree ^ k := Nat.mul_le_mul_left _ ih
      _ = Q.natDegree ^ (k + 1) := by rw [pow_succ']

lemma natDegree_polyIter (Q : ℝ[X]) (k : ℕ) :
    (polyIter Q k).natDegree = Q.natDegree ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyIter_succ, Polynomial.natDegree_comp, ih, pow_succ']

lemma polyIter_T (m k : ℕ) : polyIter (T ℝ m) k = T ℝ (m ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyIter_succ, ih, pow_succ']
    have hmul := Polynomial.Chebyshev.T_mul ℝ (m : ℤ) (m ^ k : ℤ)
    norm_cast at hmul ⊢
    exact hmul.symm

/-- **`M1a` (`bestApprox_comp_le`)**: Universal polynomial pullback contraction
`E_{m n}(f ∘ Q) ≤ E_n(f)` for every `Q` of degree `≤ m` mapping `[-1, 1]` into `[-1, 1]`. -/
theorem bestApprox_comp_le {Q : ℝ[X]} {m n : ℕ} (hm : Q.natDegree ≤ m)
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox (m * n) (fun x => f (Q.eval x)) ≤ bestApprox n f := by
  have hfQ : ContinuousOn (fun x => f (Q.eval x)) (Set.Icc (-1 : ℝ) 1) :=
    hf.comp Q.continuous.continuousOn hQ
  rw [le_bestApprox_iff hf]
  intro p hp
  have hdeg : (p.comp Q).natDegree ≤ m * n := by
    calc (p.comp Q).natDegree ≤ p.natDegree * Q.natDegree := Polynomial.natDegree_comp_le
      _ ≤ n * m := Nat.mul_le_mul hp hm
      _ = m * n := mul_comm n m
  calc bestApprox (m * n) (fun x => f (Q.eval x))
      ≤ supNormIcc (fun x => f (Q.eval x) - (p.comp Q).eval x) := bestApprox_le hfQ hdeg
    _ = supNormIcc (fun x => (fun y => f y - p.eval y) (Q.eval x)) := by
        congr 1; ext x; simp [Polynomial.eval_comp]
    _ ≤ supNormIcc (fun y => f y - p.eval y) :=
        supNormIcc_comp_le (hf.sub p.continuous.continuousOn) Q.continuous.continuousOn hQ

/-- **`M1b` (`bestApprox_comp_iter_le`)**: Iterated universal polynomial pullback
contraction `E_{m^k n}(f ∘ Q^[k]) ≤ E_n(f)`. -/
theorem bestApprox_comp_iter_le {Q : ℝ[X]} {m n : ℕ} (k : ℕ) (hm : Q.natDegree ≤ m)
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox (m ^ k * n) (fun x => f ((polyIter Q k).eval x)) ≤ bestApprox n f := by
  have hdeg : (polyIter Q k).natDegree ≤ m ^ k :=
    le_trans (natDegree_polyIter_le Q k) (Nat.pow_le_pow_left hm k)
  exact bestApprox_comp_le hdeg (polyIter_mapsTo_Icc hQ k) hf

/-! ### Section 2 (`M2`): Dihedral Reynolds Cosine Averaging & Chebyshev Span Decomposition -/

/-- **`M2a` (`dihedralAvg_cos`)**: Exact root-of-unity dihedral cosine averaging identity. -/
theorem dihedralAvg_cos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (θ : ℝ) :
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      Real.cos ((j : ℝ) * (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
      if m ∣ j then Real.cos ((j : ℝ) * θ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ω : ℂ := Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hsum_re :
      ∑ k ∈ Finset.range m, Real.cos ((j : ℝ) * (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
        (Complex.exp (((j : ℝ) * θ : ℝ) * Complex.I) * ∑ k ∈ Finset.range m, ω ^ k).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    have harg : (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I +
        (k : ℂ) * (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((j : ℝ) * (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hsum_re]
  split_ifs with hdiv
  · obtain ⟨l, rfl⟩ := hdiv
    have hω1 : ω = 1 := by
      have harg : ((2 * Real.pi * ((m * l : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I =
          (l : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [show ω = Complex.exp _ from rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [show (Complex.exp (((((m * l : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) * (m : ℂ)).re =
        (Complex.exp (((((m * l : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re * (m : ℝ) by
      simp [Complex.mul_re]]
    rw [Complex.exp_ofReal_mul_I_re]
    field_simp
  · have hω_ne : ω ≠ 1 := by
      intro h1
      rw [show ω = Complex.exp _ from rfl, Complex.exp_eq_one_iff] at h1
      obtain ⟨z, hz⟩ := h1
      have hreal : 2 * Real.pi * (j : ℝ) / (m : ℝ) = (z : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hz
        have hl : ((((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)).im =
            2 * Real.pi * (j : ℝ) / (m : ℝ) := by simp
        have hr : ((z : ℂ) * (2 * Real.pi * Complex.I)).im = (z : ℝ) * (2 * Real.pi) := by
          have : (z : ℂ) * (2 * Real.pi * Complex.I) = (((z : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]; simp
        rw [hl, hr] at him
        exact him
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have hjz : (j : ℝ) = (z : ℝ) * (m : ℝ) := by
        have h' : (j : ℝ) / (m : ℝ) = (z : ℝ) := by
          refine mul_right_cancel₀ h2pi ?_
          calc (j : ℝ) / (m : ℝ) * (2 * Real.pi)
              = 2 * Real.pi * (j : ℝ) / (m : ℝ) := by ring
            _ = (z : ℝ) * (2 * Real.pi) := hreal
        rwa [div_eq_iff hm0] at h'
      have hjz_int : (j : ℤ) = z * (m : ℤ) := by
        exact_mod_cast hjz
      have hz_nonneg : 0 ≤ z := by
        by_contra hneg
        push Not at hneg
        have hlt : z * (m : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast (by omega : 0 < m))
        omega
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hz_nonneg
      have hjl : j = m * l := by
        have hjl' : (j : ℤ) = (m * l : ℕ) := by rw [hjz_int]; push_cast; ring
        exact Int.ofNat.inj hjl'
      exact hdiv ⟨l, hjl⟩
    have hωm : ω ^ m = 1 := by
      rw [show ω = Complex.exp _ from rfl, ← Complex.exp_natCast_mul]
      have harg : (m : ℂ) * (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          (j : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne, hωm, sub_self, zero_div, mul_zero, Complex.zero_re, mul_zero]

/-- **`M2b` (`dihedralAvg_T_real_cos`)**: Dihedral averaging of `T_j(cos θ)` annihilates
non-multiples of `m` and projects `T_{m l}` onto `T_l ∘ T_m`. -/
theorem dihedralAvg_T_real_cos {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (θ : ℝ) :
    (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      (T ℝ j).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
      if m ∣ j then (T ℝ ((j / m : ℕ) : ℤ)).eval ((T ℝ m).eval (Real.cos θ)) else 0 := by
  have h1 : ∀ k ∈ Finset.range m,
      (T ℝ j).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
        Real.cos ((j : ℝ) * (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) := fun k _ => by
    rw [T_real_cos]; push_cast; rfl
  rw [Finset.sum_congr rfl h1, dihedralAvg_cos hm j θ]
  split_ifs with hdiv
  · obtain ⟨l, rfl⟩ := hdiv
    have hdiv_eq : m * l / m = l := Nat.mul_div_right l (by omega)
    rw [hdiv_eq, T_real_cos, T_real_cos]
    congr 1; push_cast; ring
  · rfl

/-- **`M2c` (`chebyshev_span_poly_le`)**: Every polynomial `q : ℝ[X]` of degree `≤ N`
expands as a real linear combination of `{T_0, ..., T_N}`. -/
theorem chebyshev_span_poly_le (N : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ N) :
    ∃ c : ℕ → ℝ, q = ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * T ℝ j := by
  induction N generalizing q with
  | zero =>
    refine ⟨fun _ => q.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, T_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hq
  | succ N ih =>
    let a : ℝ := q.coeff (N + 1) / (T ℝ (N + 1)).leadingCoeff
    let r : ℝ[X] := q - Polynomial.C a * T ℝ (N + 1)
    have hT_lc : (T ℝ (N + 1)).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_T]
      positivity
    have hT_deg : (T ℝ (N + 1)).natDegree = N + 1 := natDegree_T ℝ (N + 1)
    have hr_deg : r.natDegree ≤ N := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hk1 : N + 1 ≤ k := hk
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hcT : (T ℝ (N + 1)).coeff (N + 1) = (T ℝ (N + 1)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hT_deg]
        rw [hcT]
        dsimp only [a]
        rw [div_mul_cancel₀ _ hT_lc, sub_self]
      · simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt)
        have hT0 : (T ℝ (N + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hT_deg]; exact hlt)
        simp [hq0, hT0]
    obtain ⟨c, hc⟩ := ih r hr_deg
    refine ⟨fun j => if j = N + 1 then a else c j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum_eq : ∑ j ∈ Finset.range (N + 1),
        Polynomial.C (if j = N + 1 then a else c j) * T ℝ j = r := by
      rw [hc]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_ne : j ≠ N + 1 := ne_of_lt (Finset.mem_range.mp hj)
      simp [hj_ne]
    rw [hsum_eq]
    simp [r]

/-- **`M2d` (`dihedralAvg_poly_eq_comp_T`)**: For every `m ≥ 1`, `n : ℕ`, `r < m`, and
`q ∈ 𝒫_{m n + r}`, the dihedral Reynolds average of `q(cos θ)` equals `p(T_m(cos θ))`
for some polynomial `p` of degree `≤ n`. -/
theorem dihedralAvg_poly_eq_comp_T {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) (hr : r < m)
    (q : ℝ[X]) (hq : q.natDegree ≤ m * n + r) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ θ : ℝ,
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
          p.eval ((T ℝ m).eval (Real.cos θ)) := by
  obtain ⟨c, hq_eq⟩ := chebyshev_span_poly_le (m * n + r) q hq
  let p : ℝ[X] := ∑ l ∈ Finset.range (n + 1), Polynomial.C (c (m * l)) * T ℝ l
  have hp_deg : p.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hT_deg : (T ℝ (l : ℤ)).natDegree = l := natDegree_T ℝ l
    calc (Polynomial.C (c (m * l)) * T ℝ (l : ℤ)).natDegree
        ≤ (Polynomial.C (c (m * l))).natDegree + (T ℝ (l : ℤ)).natDegree := Polynomial.natDegree_mul_le
      _ = 0 + l := by rw [Polynomial.natDegree_C, hT_deg]
      _ ≤ n := by omega
  refine ⟨p, hp_deg, fun θ => ?_⟩
  have h_eval_q : ∀ k ∈ Finset.range m,
      q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
        ∑ j ∈ Finset.range (m * n + r + 1),
          c j * (T ℝ j).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) := fun k _ => by
    conv_lhs => rw [hq_eq]
    rw [show ∀ (x : ℝ) (P : ℝ[X]), P.eval x = Polynomial.evalRingHom x P from fun _ _ => rfl,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [Finset.sum_congr rfl h_eval_q, Finset.sum_comm, Finset.mul_sum]
  have h_term : ∀ j ∈ Finset.range (m * n + r + 1),
      (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
        c j * (T ℝ j).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
        if m ∣ j then c j * (T ℝ ((j / m : ℕ) : ℤ)).eval ((T ℝ m).eval (Real.cos θ)) else 0 := fun j _ => by
    rw [← Finset.mul_sum, mul_left_comm, dihedralAvg_T_real_cos hm j θ]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter]
  have h_eval_p : p.eval ((T ℝ m).eval (Real.cos θ)) =
      ∑ l ∈ Finset.range (n + 1), c (m * l) * (T ℝ l).eval ((T ℝ m).eval (Real.cos θ)) := by
    dsimp only [p]
    rw [show ∀ (x : ℝ) (P : ℝ[X]), P.eval x = Polynomial.evalRingHom x P from fun _ _ => rfl,
      map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  rw [h_eval_p]
  refine Finset.sum_nbij' (fun j => j / m) (fun l => m * l) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj_lt, ⟨l, rfl⟩⟩ := hj
    rw [Finset.mem_range, Nat.mul_div_right l (by omega)]
    have : m * l < m * (n + 1) := by linarith
    exact lt_of_mul_lt_mul_left this (Nat.zero_le m)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
    refine ⟨?_, ⟨l, rfl⟩⟩
    have : m * l ≤ m * n := Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hl)
    omega
  · intro j hj
    simp only [Finset.mem_filter] at hj
    exact Nat.mul_div_cancel' hj.2
  · intro l _
    exact Nat.mul_div_right l (by omega)
  · intro j hj
    simp only [Finset.mem_filter] at hj
    have hmul : m * (j / m) = j := Nat.mul_div_cancel' hj.2
    rw [hmul]

/-! ### Section 3 (`M3`): Exact `L^∞` Chebyshev Koopman `m`-Wide Plateau Theorem -/

/-- **`M3a` (`chebyshev_koopman_plateau_Linf`)**: Exact `L^∞` `m`-wide plateau
theorem `E_{m n + r}(f ∘ T_m) = E_n(f)` for all `m ≥ 1`, `n : ℕ`, `r < m`, and
all `f` continuous on `[-1, 1]`. -/
theorem chebyshev_koopman_plateau_Linf {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) (hr : r < m)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox (m * n + r) (fun x => f ((T ℝ m).eval x)) = bestApprox n f := by
  have hfT : ContinuousOn (fun x => f ((T ℝ m).eval x)) (Set.Icc (-1 : ℝ) 1) :=
    hf.comp (T ℝ m).continuous.continuousOn (T_real_mapsTo_Icc m)
  refine le_antisymm ?_ ?_
  · exact le_trans (bestApprox_antitone (Nat.le_add_right _ _) hfT)
      (bestApprox_comp_le (le_of_eq (natDegree_T ℝ m)) (T_real_mapsTo_Icc m) hf)
  · rw [le_bestApprox_iff hfT]
    intro q hq
    obtain ⟨p, hp_deg, hp_avg⟩ := dihedralAvg_poly_eq_comp_T hm n r hr q hq
    refine le_trans (bestApprox_le hf hp_deg) ?_
    have hfp : ContinuousOn (fun x => f x - p.eval x) (Set.Icc (-1 : ℝ) 1) :=
      hf.sub p.continuous.continuousOn
    rw [supNormIcc_le_iff hfp]
    intro x hx
    set φ : ℝ := Real.arccos x / (m : ℝ)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT_shift : ∀ k : ℕ,
        (T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) = x := fun k => by
      rw [T_real_cos]
      have harg : ((m : ℤ) : ℝ) * (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) =
          Real.arccos x + (k : ℕ) * (2 * Real.pi) := by
        dsimp only [φ]; push_cast; field_simp
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_arccos hx.1 hx.2]
    have hT0 : (T ℝ m).eval (Real.cos φ) = x := by
      simpa using hT_shift 0
    have h_avg_diff : f x - p.eval x =
        (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          (f ((T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
            q.eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) := by
      rw [Finset.sum_sub_distrib, mul_sub]
      have h_f_const : (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          f ((T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) = f x := by
        have hcongr : ∑ k ∈ Finset.range m,
            f ((T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) =
            ∑ _k ∈ Finset.range m, f x :=
          Finset.sum_congr rfl fun k _ => by rw [hT_shift k]
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [h_f_const, hp_avg φ, hT0]
    rw [h_avg_diff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
    have hsum_le : |∑ k ∈ Finset.range m,
        (f ((T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
          q.eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ))))| ≤
        ∑ _k ∈ Finset.range m, supNormIcc (fun y => f ((T ℝ m).eval y) - q.eval y) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      exact abs_le_supNormIcc (hfT.sub q.continuous.continuousOn)
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    calc (1 / (m : ℝ)) * |∑ k ∈ Finset.range m,
          (f ((T ℝ m).eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
            q.eval (Real.cos (φ + 2 * Real.pi * (k : ℝ) / (m : ℝ))))|
        ≤ (1 / (m : ℝ)) * ∑ _k ∈ Finset.range m,
            supNormIcc (fun y => f ((T ℝ m).eval y) - q.eval y) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = supNormIcc (fun y => f ((T ℝ m).eval y) - q.eval y) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- **`M3b` (`chebyshev_koopman_plateau_Linf_iter`)**: Iterated `L^∞` plateau theorem
`E_{m^k n + r'}(f ∘ T_m^[k]) = E_n(f)` for all `m ≥ 1`, `k, n : ℕ`, and `r' < m^k`. -/
theorem chebyshev_koopman_plateau_Linf_iter {m : ℕ} (hm : 1 ≤ m) (k n r' : ℕ)
    (hr' : r' < m ^ k) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApprox (m ^ k * n + r') (fun x => f ((polyIter (T ℝ m) k).eval x)) = bestApprox n f := by
  rw [polyIter_T]
  exact chebyshev_koopman_plateau_Linf (Nat.one_le_pow k m hm) n r' hr' hf

/-- **`M3c` (`chebyshev_bestApprox_transfer_iff`)**: Exact best-approximant transfer:
for every polynomial `p : ℝ[X]`, `‖f - p‖_∞ = E_n(f)` iff
`‖f ∘ T_m - p ∘ T_m‖_∞ = E_{m n + r}(f ∘ T_m)` (in particular, when `p ∈ 𝒫_n`, `p ∘ T_m ∈ 𝒫_{m n + r}`). -/
theorem chebyshev_bestApprox_transfer_iff {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) (hr : r < m)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) (p : ℝ[X]) :
    supNormIcc (fun x => f x - p.eval x) = bestApprox n f ↔
      supNormIcc (fun x => f ((T ℝ m).eval x) - (p.comp (T ℝ m)).eval x) =
        bestApprox (m * n + r) (fun x => f ((T ℝ m).eval x)) := by
  rw [chebyshev_koopman_plateau_Linf hm n r hr hf]
  have hnorm : supNormIcc (fun x => f ((T ℝ m).eval x) - (p.comp (T ℝ m)).eval x) =
      supNormIcc (fun x => f x - p.eval x) := by
    have hfn : (fun x => f ((T ℝ m).eval x) - (p.comp (T ℝ m)).eval x) =
        (fun x => (fun y => f y - p.eval y) ((T ℝ m).eval x)) := by
      ext x; simp [Polynomial.eval_comp]
    rw [hfn]
    exact supNormIcc_comp_eq_of_surj (f := fun y => f y - p.eval y)
      (T_real_mapsTo_Icc m) (T_real_surjOn_Icc hm)
  rw [hnorm]

/-! ### Section 4 (`M4`): Genuine Measure-Theoretic `L^p(μ_Cheb)` Plateau Theorem -/

/-- Normalized Chebyshev equilibrium probability measure `μ_Cheb` on `[-1, 1]`,
defined natively as the pushforward of normalized Lebesgue measure on `[0, π]`
along `Real.cos`. -/
noncomputable def muCheb : Measure ℝ :=
  ((ENNReal.ofReal Real.pi⁻¹) • (volume.restrict (Set.Icc (0 : ℝ) Real.pi))).map Real.cos

instance isProbabilityMeasure_muCheb : IsProbabilityMeasure muCheb := by
  constructor
  rw [muCheb, Measure.map_apply Real.continuous_cos.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]

lemma muCheb_univ : muCheb Set.univ = 1 :=
  @measure_univ _ _ muCheb isProbabilityMeasure_muCheb

private lemma muCheb_restrict_Icc : muCheb.restrict (Set.Icc (-1 : ℝ) 1) = muCheb := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  change muCheb (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [muCheb, Measure.map_apply Real.continuous_cos.measurable measurableSet_Icc.compl]
  have hemp : Real.cos ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
    ext θ; simp [Real.neg_one_le_cos, Real.cos_le_one]
  rw [hemp, measure_empty]

private lemma aestronglyMeasurable_muCheb_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    AEStronglyMeasurable g muCheb := by
  rw [← muCheb_restrict_Icc]
  exact hg.aestronglyMeasurable measurableSet_Icc

/-- Exact Bochner-integral identity `∫ x, g x ∂μ_Cheb = π⁻¹ ∫_0^π g(cos θ) dθ`
for any `g` continuous on `[-1, 1]`. -/
theorem integral_muCheb_eq_integral_cos {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g x ∂muCheb = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
  have haes : AEStronglyMeasurable g muCheb := aestronglyMeasurable_muCheb_of_continuousOn hg
  rw [muCheb, integral_map Real.continuous_cos.measurable.aemeasurable haes,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    smul_eq_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Equivalence of `μ_Cheb` Bochner integration with Mathlib4's `Polynomial.Chebyshev.measureT`. -/
theorem integral_muCheb_eq_inv_pi_mul_measureT {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g x ∂muCheb = Real.pi⁻¹ * ∫ x, g x ∂Polynomial.Chebyshev.measureT := by
  rw [integral_muCheb_eq_integral_cos hg, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]

/-- Folding identity `∫ x, g x ∂μ_Cheb = (2π)⁻¹ ∫_0^{2π} g(cos θ) dθ`. -/
theorem integral_muCheb_eq_integral_two_pi {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g x ∂muCheb = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos θ) := by
  have hcont : Continuous (fun θ => g (Real.cos θ)) :=
    continuousOn_univ.mp (hg.comp Real.continuous_cos.continuousOn
      (fun _ _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos θ) =
      (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ)) + (∫ θ in Real.pi..(2 * Real.pi), g (Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 Real.pi) (hcont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hsecond : ∫ θ in Real.pi..(2 * Real.pi), g (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ => g (Real.cos θ)) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hpi : 2 * Real.pi - Real.pi = Real.pi := by ring
    have h0 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [hpi, h0] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_two_pi_sub]
  rw [hsplit, hsecond, integral_muCheb_eq_integral_cos hg]
  ring

/-- Shift invariance of the `[0, 2π]` cosine integral under any phase shift `a : ℝ`. -/
lemma integral_two_pi_cos_shift (g : ℝ → ℝ) (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos (θ + a)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos θ) := by
  have hper : Function.Periodic (fun θ => g (Real.cos θ)) (2 * Real.pi) := fun θ => by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_add_right (fun θ => g (Real.cos θ)) a, zero_add]
  have h := hper.intervalIntegral_add_eq a 0
  simpa [zero_add, add_comm] using h

/-- Measure-preserving invariance of `μ_Cheb` under every Chebyshev map `T_m` (`m ≥ 1`):
`∫ x, g(T_m(x)) ∂μ_Cheb = ∫ x, g(x) ∂μ_Cheb`. -/
theorem integral_muCheb_comp_T {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    ∫ x, g ((T ℝ m).eval x) ∂muCheb = ∫ x, g x ∂muCheb := by
  have hgT : ContinuousOn (fun x => g ((T ℝ m).eval x)) (Set.Icc (-1 : ℝ) 1) :=
    hg.comp (T ℝ m).continuous.continuousOn (T_real_mapsTo_Icc m)
  rw [integral_muCheb_eq_integral_two_pi hgT, integral_muCheb_eq_integral_two_pi hg]
  have hcont : Continuous (fun θ => g (Real.cos θ)) :=
    continuousOn_univ.mp (hg.comp Real.continuous_cos.continuousOn
      (fun _ _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  have hper : Function.Periodic (fun θ => g (Real.cos θ)) (2 * Real.pi) := fun θ => by
    simp [Real.cos_add_two_pi]
  have hT_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((T ℝ m).eval (Real.cos θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Real.cos ((m : ℝ) * θ)) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [T_real_cos]; push_cast; rfl
  rw [hT_eq]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale := intervalIntegral.integral_comp_mul_left (fun u => g (Real.cos u)) hm0
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [mul_zero] at hscale
  rw [hscale, smul_eq_mul]
  have h_mult : ∫ u in (0 : ℝ)..((m : ℝ) * (2 * Real.pi)), g (Real.cos u) =
      (m : ℝ) * ∫ u in (0 : ℝ)..(2 * Real.pi), g (Real.cos u) := by
    clear hm hm0 hscale hT_eq hgT
    induction m with
    | zero => simp
    | succ k ih =>
      have hsucc : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
      rw [hsucc]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 ((k : ℝ) * (2 * Real.pi)))
        (hcont.intervalIntegrable (μ := volume) ((k : ℝ) * (2 * Real.pi))
          ((k : ℝ) * (2 * Real.pi) + 2 * Real.pi))).symm
      rw [hsplit, ih]
      have hlast : ∫ u in ((k : ℝ) * (2 * Real.pi))..((k : ℝ) * (2 * Real.pi) + 2 * Real.pi),
          g (Real.cos u) = ∫ u in (0 : ℝ)..(2 * Real.pi), g (Real.cos u) := by
        simpa [zero_add] using hper.intervalIntegral_add_eq ((k : ℝ) * (2 * Real.pi)) 0
      rw [hlast]
      push_cast; ring
  rw [h_mult]
  field_simp

/-- Genuine Mathlib4 Chebyshev-weighted `L^p(μ_Cheb)` norm via `MeasureTheory.eLpNorm`. -/
noncomputable def lpNormCheb (p : ℝ) (g : ℝ → ℝ) : ℝ :=
  (eLpNorm g (ENNReal.ofReal p) muCheb).toReal

/-- Exact identification of `lpNormCheb p g` with `(∫ x, |g x|^p ∂μ_Cheb)^(1/p)`
for all `1 ≤ p` and `g` continuous on `[-1, 1]`. -/
theorem lpNormCheb_eq_integral_rpow {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    lpNormCheb p g = (∫ x, |g x| ^ p ∂muCheb) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have haes_g : AEStronglyMeasurable g muCheb := aestronglyMeasurable_muCheb_of_continuousOn hg
  rw [lpNormCheb, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top haes_g,
    ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow]
  congr 1
  have hgp_cont : ContinuousOn (fun x => |g x| ^ p) (Set.Icc (-1 : ℝ) 1) :=
    hg.abs.rpow_const fun _ _ => Or.inr hp_pos.le
  have h_nonneg : ∀ x, 0 ≤ |g x| ^ p := fun _ => Real.rpow_nonneg (abs_nonneg _) p
  have haes : AEStronglyMeasurable (fun x => |g x| ^ p) muCheb :=
    aestronglyMeasurable_muCheb_of_continuousOn hgp_cont
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h_nonneg) haes]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]

lemma lpNormCheb_nonneg (p : ℝ) (g : ℝ → ℝ) : 0 ≤ lpNormCheb p g :=
  ENNReal.toReal_nonneg

/-- Exact `L^p(μ_Cheb)` isometry of the Chebyshev Koopman operator `C_{T_m}` (`m ≥ 1`). -/
theorem lpNormCheb_comp_T {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    lpNormCheb p (fun x => g ((T ℝ m).eval x)) = lpNormCheb p g := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hgT : ContinuousOn (fun x => g ((T ℝ m).eval x)) (Set.Icc (-1 : ℝ) 1) :=
    hg.comp (T ℝ m).continuous.continuousOn (T_real_mapsTo_Icc m)
  rw [lpNormCheb_eq_integral_rpow hp hgT, lpNormCheb_eq_integral_rpow hp hg]
  congr 1
  exact integral_muCheb_comp_T hm (hg.abs.rpow_const fun _ _ => Or.inr hp_pos.le)

/-- Best polynomial approximation error `E_n^{(p)}(f)` in `L^p(μ_Cheb)`. -/
noncomputable def bestApproxLp (p : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf { e : ℝ | ∃ q : ℝ[X], q.natDegree ≤ n ∧ e = lpNormCheb p (fun x => f x - q.eval x) }

lemma bestApproxLp_set_nonempty (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    { e : ℝ | ∃ q : ℝ[X], q.natDegree ≤ n ∧ e = lpNormCheb p (fun x => f x - q.eval x) }.Nonempty :=
  ⟨lpNormCheb p (fun x => f x - (0 : ℝ[X]).eval x), 0, by simp, rfl⟩

lemma bestApproxLp_set_bddBelow (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    BddBelow { e : ℝ | ∃ q : ℝ[X], q.natDegree ≤ n ∧ e = lpNormCheb p (fun x => f x - q.eval x) } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact lpNormCheb_nonneg p _

lemma bestApproxLp_le {p : ℝ} {n : ℕ} {f : ℝ → ℝ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    bestApproxLp p n f ≤ lpNormCheb p (fun x => f x - q.eval x) :=
  csInf_le (bestApproxLp_set_bddBelow p n f) ⟨q, hq, rfl⟩

lemma le_bestApproxLp_iff {p : ℝ} {n : ℕ} {f : ℝ → ℝ} {c : ℝ} :
    c ≤ bestApproxLp p n f ↔
      ∀ q : ℝ[X], q.natDegree ≤ n → c ≤ lpNormCheb p (fun x => f x - q.eval x) := by
  rw [bestApproxLp, le_csInf_iff (bestApproxLp_set_bddBelow p n f) (bestApproxLp_set_nonempty p n f)]
  constructor
  · intro h q hq; exact h _ ⟨q, hq, rfl⟩
  · rintro h _ ⟨q, hq, rfl⟩; exact h q hq

/-- **`M4a` (`chebyshev_koopman_plateau_Lp`)**: Genuine Mathlib4 measure-theoretic
Chebyshev-weighted `L^p(μ_Cheb)` `m`-wide plateau theorem `E_{mn+r}^{(p)}(f ∘ T_m) = E_n^{(p)}(f)`
for all `1 ≤ p < ∞`, `m ≥ 1`, `n : ℕ`, `r < m`, and `f` continuous on `[-1, 1]`. -/
theorem chebyshev_koopman_plateau_Lp {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (n r : ℕ) (hr : r < m) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApproxLp p (m * n + r) (fun x => f ((T ℝ m).eval x)) = bestApproxLp p n f := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfT : ContinuousOn (fun x => f ((T ℝ m).eval x)) (Set.Icc (-1 : ℝ) 1) :=
    hf.comp (T ℝ m).continuous.continuousOn (T_real_mapsTo_Icc m)
  refine le_antisymm ?_ ?_
  · rw [le_bestApproxLp_iff]
    intro q hq
    have hdeg : (q.comp (T ℝ m)).natDegree ≤ m * n + r := by
      calc (q.comp (T ℝ m)).natDegree
          ≤ q.natDegree * (T ℝ m).natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * m := Nat.mul_le_mul hq (le_of_eq (natDegree_T ℝ m))
        _ = m * n := mul_comm n m
        _ ≤ m * n + r := Nat.le_add_right _ _
    have hiso : lpNormCheb p (fun x => f ((T ℝ m).eval x) - (q.comp (T ℝ m)).eval x) =
        lpNormCheb p (fun x => f x - q.eval x) := by
      have hfn : (fun x => f ((T ℝ m).eval x) - (q.comp (T ℝ m)).eval x) =
          (fun x => (fun y => f y - q.eval y) ((T ℝ m).eval x)) := by
        ext x; simp [Polynomial.eval_comp]
      rw [hfn]
      exact lpNormCheb_comp_T hp hm (hf.sub q.continuous.continuousOn)
    exact hiso ▸ bestApproxLp_le hdeg
  · rw [le_bestApproxLp_iff]
    intro q hq
    obtain ⟨u, hu_deg, hu_avg⟩ := dihedralAvg_poly_eq_comp_T hm n r hr q hq
    refine le_trans (bestApproxLp_le hu_deg) ?_
    have hfu : ContinuousOn (fun x => f x - u.eval x) (Set.Icc (-1 : ℝ) 1) :=
      hf.sub u.continuous.continuousOn
    rw [← lpNormCheb_comp_T hp hm hfu]
    have h_uT_cont : ContinuousOn (fun x => f ((T ℝ m).eval x) - u.eval ((T ℝ m).eval x))
        (Set.Icc (-1 : ℝ) 1) :=
      hfT.sub (u.continuous.continuousOn.comp (T ℝ m).continuous.continuousOn (T_real_mapsTo_Icc m))
    have h_q_cont : ContinuousOn (fun x => f ((T ℝ m).eval x) - q.eval x) (Set.Icc (-1 : ℝ) 1) :=
      hfT.sub q.continuous.continuousOn
    rw [lpNormCheb_eq_integral_rpow hp h_uT_cont, lpNormCheb_eq_integral_rpow hp h_q_cont]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) ?_
      (by positivity)
    rw [integral_muCheb_eq_integral_two_pi (h_uT_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le),
      integral_muCheb_eq_integral_two_pi (h_q_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Pointwise discrete Jensen inequality via `convexOn_rpow hp`
    have h_pt : ∀ θ : ℝ,
        |f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ))| ^ p ≤
          (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
            |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
              q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p := fun θ => by
      have hT_inv : ∀ k : ℕ,
          (T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) =
            (T ℝ m).eval (Real.cos θ) := fun k => by
        rw [T_real_cos, T_real_cos]
        have harg : ((m : ℤ) : ℝ) * (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) =
            ((m : ℤ) : ℝ) * θ + (k : ℕ) * (2 * Real.pi) := by
          push_cast; field_simp
        rw [harg, Real.cos_add_nat_mul_two_pi]
      have h_avg : f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ)) =
          ∑ k ∈ Finset.range m, (1 / (m : ℝ)) *
            (f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
              q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, hu_avg θ]
        congr 1
        have hcongr : ∑ k ∈ Finset.range m,
            f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) =
            ∑ _k ∈ Finset.range m, f ((T ℝ m).eval (Real.cos θ)) :=
          Finset.sum_congr rfl fun k _ => by rw [hT_inv k]
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      have h_abs_le : |f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ))| ≤
          ∑ k ∈ Finset.range m, (1 / (m : ℝ)) •
            |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
              q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| := by
        rw [h_avg]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)), smul_eq_mul]
      have h_jensen := (convexOn_rpow hp).map_sum_le
        (t := Finset.range m)
        (w := fun _ => (1 / (m : ℝ)))
        (p := fun k => |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
          q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))|)
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
        (fun _ _ => abs_nonneg _)
      calc |f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ))| ^ p
          ≤ (∑ k ∈ Finset.range m, (1 / (m : ℝ)) •
              |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))|) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) h_abs_le hp_pos.le
        _ ≤ ∑ k ∈ Finset.range m, (1 / (m : ℝ)) •
              |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p := h_jensen
        _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
              |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p := by
            simp [smul_eq_mul, Finset.mul_sum]
    have h_lhs_int : IntervalIntegrable
        (fun θ => |f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ))| ^ p)
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable
        (continuousOn_univ.mp ((h_uT_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le).comp
          Real.continuous_cos.continuousOn (fun _ _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)))
        0 (2 * Real.pi)
    have h_shift_int : ∀ k ∈ Finset.range m, IntervalIntegrable
        (fun θ => |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
          q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p)
        volume 0 (2 * Real.pi) := fun k _ =>
      Continuous.intervalIntegrable
        (continuousOn_univ.mp ((h_q_cont.abs.rpow_const fun _ _ => Or.inr hp_pos.le).comp
          (Real.continuous_cos.comp (continuous_id.add continuous_const)).continuousOn
          (fun _ _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)))
        0 (2 * Real.pi)
    have h_rhs_int : IntervalIntegrable
        (fun θ => (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
          |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
            q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p)
        volume 0 (2 * Real.pi) := by
      simpa only [Finset.sum_apply] using
        (IntervalIntegrable.sum (Finset.range m) h_shift_int).const_mul (1 / (m : ℝ))
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |f ((T ℝ m).eval (Real.cos θ)) - u.eval ((T ℝ m).eval (Real.cos θ))| ^ p
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
              |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p :=
          intervalIntegral.integral_mono_on (by positivity) h_lhs_int h_rhs_int (fun θ _ => h_pt θ)
      _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have h_int_sum : ∀ s : Finset ℕ,
              (∀ k ∈ s, IntervalIntegrable
                (fun θ => |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                  q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p)
                volume 0 (2 * Real.pi)) →
              (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ s,
                |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                  q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p) =
              ∑ k ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi),
                |f ((T ℝ m).eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))) -
                  q.eval (Real.cos (θ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))| ^ p := by
            intro s hs
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s' ha ih =>
              simp only [Finset.sum_cons]
              rw [intervalIntegral.integral_add (hs a (by simp))
                (by
                  convert IntervalIntegrable.sum s' (fun k hk => hs k (by simp [hk])) using 1
                  ext θ; simp),
                ih (fun k hk => hs k (by simp [hk]))]
          exact h_int_sum (Finset.range m) h_shift_int
      _ = (1 / (m : ℝ)) * ∑ _k ∈ Finset.range m,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |f ((T ℝ m).eval (Real.cos θ)) - q.eval (Real.cos θ)| ^ p := by
          congr 1
          refine Finset.sum_congr rfl fun k _ =>
            integral_two_pi_cos_shift (fun x => |f ((T ℝ m).eval x) - q.eval x| ^ p) _
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            |f ((T ℝ m).eval (Real.cos θ)) - q.eval (Real.cos θ)| ^ p := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

/-- **`M4b` (`chebyshev_koopman_plateau_Lp_iter`)**: Iterated `L^p(μ_Cheb)` plateau
theorem `E_{m^k n + r'}^{(p)}(f ∘ T_m^[k]) = E_n^{(p)}(f)`. -/
theorem chebyshev_koopman_plateau_Lp_iter {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    (k n r' : ℕ) (hr' : r' < m ^ k) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    bestApproxLp p (m ^ k * n + r') (fun x => f ((polyIter (T ℝ m) k).eval x)) =
      bestApproxLp p n f := by
  rw [polyIter_T]
  exact chebyshev_koopman_plateau_Lp hp (Nat.one_le_pow k m hm) n r' hr' hf

/-! ### Section 5 (`M5`): Exact Top-Error Leading-Coefficient Formula & Uniqueness -/

/-- Helper: a nonzero polynomial cannot vanish identically on `[-1, 1]`. -/
private lemma supNormIcc_poly_pos {R : ℝ[X]} (hR : R ≠ 0) :
    0 < supNormIcc R.eval := by
  refine lt_of_le_of_ne (supNormIcc_nonneg R.continuous.continuousOn) ?_
  intro h0
  have hvan : ∀ x ∈ Set.Icc (-1 : ℝ) 1, R.eval x = 0 :=
    (supNormIcc_eq_zero_iff R.continuous.continuousOn).mp h0.symm
  have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (R.roots.toFinset : Set ℝ) := fun x hx => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR]
    exact hvan x hx
  exact hinf ((R.roots.toFinset.finite_toSet).subset hsub)

/-- **`M5a` (`bestApprox_top_eq_leadingCoeff`)**: For every real polynomial `P` of
degree `d ≥ 1`, `E_{d-1}(P) = |lc(P)| / 2^(d-1) = |lc(P)| * 2^(1 - d)`. -/
theorem bestApprox_top_eq_leadingCoeff {P : ℝ[X]} (hP : 1 ≤ P.natDegree) :
    bestApprox (P.natDegree - 1) P.eval = |P.leadingCoeff| / (2 : ℝ) ^ (P.natDegree - 1) := by
  have hP_ne : P ≠ 0 := by intro h; subst h; simp at hP
  set d := P.natDegree
  have hT_deg : (T ℝ d).natDegree = d := natDegree_T ℝ d
  have hT_lc : (T ℝ d).leadingCoeff = (2 : ℝ) ^ (d - 1) := by
    rw [leadingCoeff_T]
    simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  refine le_antisymm ?_ ?_
  · let q : ℝ[X] := P - Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * T ℝ d
    have hq_deg : q.natDegree ≤ d - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      have hdk : d ≤ k := by omega
      rcases eq_or_lt_of_le hdk with rfl | hlt
      · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hcT : (T ℝ d).coeff d = (2 : ℝ) ^ (d - 1) := by
          rw [← hT_lc, Polynomial.leadingCoeff, hT_deg]
        rw [hcT, div_mul_cancel₀ _ hpow_pos.ne', Polynomial.leadingCoeff, sub_self]
      · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        have hT0 : (T ℝ d).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hT_deg]; exact hlt)
        simp [hP0, hT0]
    calc bestApprox (d - 1) P.eval
        ≤ supNormIcc (fun x => P.eval x - q.eval x) :=
          bestApprox_le P.continuous.continuousOn hq_deg
      _ = supNormIcc (fun x => (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * (T ℝ d).eval x) := by
          congr 1; ext x; simp [q]
      _ = |P.leadingCoeff / (2 : ℝ) ^ (d - 1)| * supNormIcc (fun x => (T ℝ d).eval x) :=
          supNormIcc_smul _ (T ℝ d).continuous.continuousOn
      _ = |P.leadingCoeff| / (2 : ℝ) ^ (d - 1) := by
          rw [supNormIcc_T_eval, mul_one, abs_div, abs_of_pos hpow_pos]
  · rw [le_bestApprox_iff P.continuous.continuousOn]
    intro q hq
    let R : ℝ[X] := P - q
    have hq_coeff_d : q.coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hR_coeff_d : R.coeff d = P.leadingCoeff := by
      rw [show R = P - q from rfl, Polynomial.coeff_sub, hq_coeff_d, sub_zero]; rfl
    have hR_ne : R ≠ 0 := by
      intro h0
      have hlc : P.leadingCoeff = 0 := by rw [← hR_coeff_d, h0, Polynomial.coeff_zero]
      exact hP_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have hR_deg : R.degree ≤ d := by
      refine le_trans (Polynomial.degree_sub_le P q) (max_le Polynomial.degree_le_natDegree ?_)
      exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr (le_trans hq (Nat.sub_le d 1)))
    have hdeg_C_mul : ∀ c : ℝ, (Polynomial.C c * R).degree ≤ d := fun c => by
      calc (Polynomial.C c * R).degree
          ≤ (Polynomial.C c).degree + R.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (d : WithBot ℕ) := add_le_add Polynomial.degree_C_le hR_deg
        _ = (d : WithBot ℕ) := zero_add _
    set M := supNormIcc R.eval
    have hM_pos : 0 < M := supNormIcc_poly_pos hR_ne
    have h_pos_bound : (Polynomial.C M⁻¹ * R).coeff d ≤ (2 : ℝ) ^ (d - 1) := by
      refine coeff_le_of_forall_abs_le_one (hdeg_C_mul _) fun x hx => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hM_pos]
      exact inv_mul_le_one_of_le₀ (abs_le_supNormIcc R.continuous.continuousOn hx) hM_pos.le
    have h_neg_bound : (Polynomial.C (-M⁻¹) * R).coeff d ≤ (2 : ℝ) ^ (d - 1) := by
      refine coeff_le_of_forall_abs_le_one (hdeg_C_mul _) fun x hx => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_neg, abs_inv, abs_of_pos hM_pos]
      exact inv_mul_le_one_of_le₀ (abs_le_supNormIcc R.continuous.continuousOn hx) hM_pos.le
    rw [Polynomial.coeff_C_mul, hR_coeff_d] at h_pos_bound h_neg_bound
    have habs_le : M⁻¹ * |P.leadingCoeff| ≤ (2 : ℝ) ^ (d - 1) := by
      rcases le_total 0 P.leadingCoeff with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, mul_neg]
        simpa [neg_mul] using h_neg_bound
    have hgoal : |P.leadingCoeff| / (2 : ℝ) ^ (d - 1) ≤ M := by
      rw [div_le_iff₀ hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left habs_le hM_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
      exact hmul
    simpa [R, M] using hgoal

/-- Equivalent zpow formulation `E_{d-1}(P) = |lc(P)| * 2^(1 - (d : ℤ))`. -/
theorem bestApprox_top_eq_leadingCoeff_zpow {P : ℝ[X]} (hP : 1 ≤ P.natDegree) :
    bestApprox (P.natDegree - 1) P.eval =
      |P.leadingCoeff| * (2 : ℝ) ^ (1 - (P.natDegree : ℤ)) := by
  rw [bestApprox_top_eq_leadingCoeff hP, div_eq_mul_inv]
  congr 1
  have hsub : (1 : ℤ) - (P.natDegree : ℤ) = -((P.natDegree - 1 : ℕ) : ℤ) := by omega
  rw [hsub, zpow_neg, zpow_natCast]

/-- **`M5b` (`bestApprox_top_unique`)**: Uniqueness of the best degree-`(d-1)` uniform
approximant to a degree-`d` polynomial `P`: `q = P - lc(P) / 2^(d-1) * T_d`. -/
theorem bestApprox_top_unique {P q : ℝ[X]} (hP : 1 ≤ P.natDegree)
    (hq : q.natDegree ≤ P.natDegree - 1) :
    supNormIcc (fun x => P.eval x - q.eval x) = bestApprox (P.natDegree - 1) P.eval ↔
      q = P - Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (P.natDegree - 1)) * T ℝ P.natDegree := by
  have hP_ne : P ≠ 0 := by intro h; subst h; simp at hP
  set d := P.natDegree
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  rw [bestApprox_top_eq_leadingCoeff hP]
  constructor
  · intro h_att
    let R : ℝ[X] := P - q
    have hq_coeff_d : q.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hR_coeff_d : R.coeff d = P.leadingCoeff := by
      rw [show R = P - q from rfl, Polynomial.coeff_sub, hq_coeff_d, sub_zero]; rfl
    have hR_deg : R.degree ≤ d := by
      refine le_trans (Polynomial.degree_sub_le P q) (max_le Polynomial.degree_le_natDegree ?_)
      exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr (le_trans hq (Nat.sub_le d 1)))
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hM_eq : supNormIcc R.eval = |P.leadingCoeff| / (2 : ℝ) ^ (d - 1) := by
      simpa [R] using h_att
    have hM_pos : 0 < supNormIcc R.eval := by rw [hM_eq]; positivity
    let sgn : ℝ := if 0 < P.leadingCoeff then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul : sgn * P.leadingCoeff = |P.leadingCoeff| := by
      dsimp only [sgn]
      split_ifs with hpos
      · rw [one_mul, abs_of_pos hpos]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hlc_ne)]
    have h_eq_T : Polynomial.C (sgn * (supNormIcc R.eval)⁻¹) * R = T ℝ d := by
      have hdegC : (Polynomial.C (sgn * (supNormIcc R.eval)⁻¹) * R).degree ≤ d := by
        calc (Polynomial.C (sgn * (supNormIcc R.eval)⁻¹) * R).degree
            ≤ (Polynomial.C (sgn * (supNormIcc R.eval)⁻¹)).degree + R.degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + (d : WithBot ℕ) := add_le_add Polynomial.degree_C_le hR_deg
          _ = (d : WithBot ℕ) := zero_add _
      rw [← coeff_eq_iff_of_forall_abs_le_one hdegC
        (fun x hx => by
          rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_mul, hsgn_abs, one_mul,
            abs_inv, abs_of_pos hM_pos]
          exact inv_mul_le_one_of_le₀ (abs_le_supNormIcc R.continuous.continuousOn hx) hM_pos.le)]
      rw [Polynomial.coeff_C_mul, hR_coeff_d]
      calc sgn * (supNormIcc R.eval)⁻¹ * P.leadingCoeff
          = (sgn * P.leadingCoeff) * (supNormIcc R.eval)⁻¹ := by ring
        _ = |P.leadingCoeff| * (|P.leadingCoeff| / (2 : ℝ) ^ (d - 1))⁻¹ := by rw [hsgn_mul, hM_eq]
        _ = (2 : ℝ) ^ (d - 1) := by field_simp
    have hR_eq : R = Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * T ℝ d := by
      have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have h1 := congrArg (Polynomial.C (sgn * supNormIcc R.eval) * ·) h_eq_T
      simp only [← mul_assoc, ← Polynomial.C_mul] at h1
      have hc1 : sgn * supNormIcc R.eval * sgn * (supNormIcc R.eval)⁻¹ = 1 := by
        calc sgn * supNormIcc R.eval * sgn * (supNormIcc R.eval)⁻¹
            = (sgn * sgn) * (supNormIcc R.eval * (supNormIcc R.eval)⁻¹) := by ring
          _ = 1 := by rw [hsgn_sq, mul_inv_cancel₀ hM_pos.ne', mul_one]
      rw [hc1, map_one, one_mul] at h1
      have hc2 : sgn * supNormIcc R.eval = P.leadingCoeff / (2 : ℝ) ^ (d - 1) := by
        rw [hM_eq, ← mul_div_assoc, ← hsgn_mul, ← mul_assoc, hsgn_sq, one_mul]
      rw [hc2] at h1
      exact h1
    have hsub : P - q = Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * T ℝ d := hR_eq
    have hadd : P = Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * T ℝ d + q :=
      eq_add_of_sub_eq hsub
    exact eq_sub_of_add_eq' hadd.symm
  · rintro rfl
    have hfn : (fun x => P.eval x - (P - Polynomial.C (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * T ℝ d).eval x) =
        (fun x => (P.leadingCoeff / (2 : ℝ) ^ (d - 1)) * (T ℝ d).eval x) := by
      ext x; simp
    rw [hfn, supNormIcc_smul _ (T ℝ d).continuous.continuousOn, supNormIcc_T_eval, mul_one,
      abs_div, abs_of_pos hpow_pos]

/-! ### Section 6 (`M6`): Exact Non-Autonomous & Iterated Dynamical Factorization -/

/-- **`M6a` (`bestApprox_top_comp`)**: Exact two-step polynomial composition factorization
`E_{m₁ m₂ - 1}(Q₂ ∘ Q₁) = E_{m₂ - 1}(Q₂) * (E_{m₁ - 1}(Q₁))^{m₂}`. -/
theorem bestApprox_top_comp {Q₁ Q₂ : ℝ[X]} (h₁ : 1 ≤ Q₁.natDegree) (h₂ : 1 ≤ Q₂.natDegree) :
    bestApprox (Q₁.natDegree * Q₂.natDegree - 1) (Q₂.comp Q₁).eval =
      bestApprox (Q₂.natDegree - 1) Q₂.eval *
        (bestApprox (Q₁.natDegree - 1) Q₁.eval) ^ Q₂.natDegree := by
  have hdeg : (Q₂.comp Q₁).natDegree = Q₁.natDegree * Q₂.natDegree := by
    rw [Polynomial.natDegree_comp, mul_comm]
  have hdeg1 : 1 ≤ (Q₂.comp Q₁).natDegree := by
    rw [hdeg]; exact Nat.mul_pos h₁ h₂
  have hlc : (Q₂.comp Q₁).leadingCoeff = Q₂.leadingCoeff * Q₁.leadingCoeff ^ Q₂.natDegree := by
    have hQ₁_ne : Q₁.natDegree ≠ 0 := by omega
    exact Polynomial.leadingCoeff_comp hQ₁_ne
  rw [← hdeg, bestApprox_top_eq_leadingCoeff hdeg1,
    bestApprox_top_eq_leadingCoeff h₂, bestApprox_top_eq_leadingCoeff h₁,
    hdeg, hlc, abs_mul, abs_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add]
  congr 2
  have hexp : (Q₂.natDegree - 1) + (Q₁.natDegree - 1) * Q₂.natDegree =
      Q₁.natDegree * Q₂.natDegree - 1 := by
    zify [h₁, h₂, Nat.mul_pos h₁ h₂]
    ring
  rw [hexp]

/-- Non-autonomous composition `Q_{k-1} ∘ ... ∘ Q_0` of a list of polynomials
(ordered from inner-most `Q_0` to outer-most `Q_{k-1}`). -/
noncomputable def nonautonomousComp : List ℝ[X] → ℝ[X]
  | [] => Polynomial.X
  | Q :: Qs => (nonautonomousComp Qs).comp Q

/-- **`M6b` (`bestApprox_nonautonomous_comp`)**: Exact non-autonomous dynamical
factorization along any nonempty list `Qs = [Q₁, ..., Q_k]` of polynomials of
degrees `m₁, ..., m_k ≥ 1`. -/
theorem bestApprox_nonautonomous_comp :
    ∀ (Qs : List ℝ[X]), Qs ≠ [] → (∀ Q ∈ Qs, 1 ≤ Q.natDegree) →
      (nonautonomousComp Qs).natDegree = (Qs.map Polynomial.natDegree).prod ∧
      bestApprox ((Qs.map Polynomial.natDegree).prod - 1) (nonautonomousComp Qs).eval =
        match Qs with
        | [] => 1
        | Q :: [] => bestApprox (Q.natDegree - 1) Q.eval
        | Q :: Qs' =>
            bestApprox ((Qs'.map Polynomial.natDegree).prod - 1) (nonautonomousComp Qs').eval *
              (bestApprox (Q.natDegree - 1) Q.eval) ^ (Qs'.map Polynomial.natDegree).prod := by
  intro Qs hne hall
  induction Qs with
  | nil => exact absurd rfl hne
  | cons Q Qs' ih =>
    cases Qs' with
    | nil =>
      simp only [nonautonomousComp, Polynomial.X_comp, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, true_and]
    | cons Q₂ Qs'' =>
      have hQ : 1 ≤ Q.natDegree := hall Q (by simp)
      have hall' : ∀ P ∈ Q₂ :: Qs'', 1 ≤ P.natDegree := fun P hP => hall P (by simp [hP])
      obtain ⟨hdeg', _⟩ := ih (by simp) hall'
      have hprod_ge1 : 1 ≤ ((Q₂ :: Qs'').map Polynomial.natDegree).prod := by
        have h1 : ∀ l : List ℝ[X], (∀ P ∈ l, 1 ≤ P.natDegree) → 1 ≤ (l.map Polynomial.natDegree).prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.map_cons, List.prod_cons]
            exact Nat.mul_pos (hl a (by simp)) (iha fun b hb => hl b (by simp [hb]))
        exact h1 (Q₂ :: Qs'') hall'
      have hdeg_all : (nonautonomousComp (Q :: Q₂ :: Qs'')).natDegree =
          ((Q :: Q₂ :: Qs'').map Polynomial.natDegree).prod := by
        change ((nonautonomousComp (Q₂ :: Qs'')).comp Q).natDegree =
            Q.natDegree * ((Q₂ :: Qs'').map Polynomial.natDegree).prod
        rw [Polynomial.natDegree_comp, hdeg', mul_comm]
      refine ⟨hdeg_all, ?_⟩
      change bestApprox (Q.natDegree * ((Q₂ :: Qs'').map Polynomial.natDegree).prod - 1)
          ((nonautonomousComp (Q₂ :: Qs'')).comp Q).eval = _
      have hcomp := bestApprox_top_comp hQ (hdeg' ▸ hprod_ge1)
      rwa [hdeg'] at hcomp

/-- Closed-form product version of `M6b` indexed by `Fin (k + 1)`. -/
theorem bestApprox_nonautonomous_comp_fin {k : ℕ} (Q : Fin (k + 1) → ℝ[X])
    (hdeg : ∀ i, 1 ≤ (Q i).natDegree) :
    bestApprox ((∏ i : Fin (k + 1), (Q i).natDegree) - 1)
      (nonautonomousComp (List.ofFn Q)).eval =
      ∏ i : Fin (k + 1),
        (bestApprox ((Q i).natDegree - 1) (Q i).eval) ^
          (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i < j), (Q j).natDegree) := by
  induction k with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, nonautonomousComp, Polynomial.X_comp]
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hemp : Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by
      ext j; fin_cases j; simp
    rw [hemp, Finset.prod_empty, pow_one]
  | succ k ih =>
    let Q' : Fin (k + 1) → ℝ[X] := fun i => Q i.succ
    have hdeg' : ∀ i, 1 ≤ (Q' i).natDegree := fun i => hdeg i.succ
    have h_ofFn : List.ofFn Q = Q 0 :: List.ofFn Q' := List.ofFn_succ
    have h_tail_ne : List.ofFn Q' ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this
    have hall' : ∀ P ∈ List.ofFn Q', 1 ≤ P.natDegree := by
      intro P hP
      rw [List.mem_ofFn] at hP
      obtain ⟨i, rfl⟩ := hP
      exact hdeg' i
    have hdeg_tail : (nonautonomousComp (List.ofFn Q')).natDegree =
        ∏ i : Fin (k + 1), (Q' i).natDegree := by
      rw [(bestApprox_nonautonomous_comp (List.ofFn Q') h_tail_ne hall').1,
        List.map_ofFn, List.prod_ofFn]
      rfl
    have hdeg_tail_ge1 : 1 ≤ (nonautonomousComp (List.ofFn Q')).natDegree := by
      rw [hdeg_tail]
      exact Finset.one_le_prod fun i _ => hdeg' i
    have hcomp := bestApprox_top_comp (hdeg 0) hdeg_tail_ge1
    rw [hdeg_tail] at hcomp
    have hprod_split : (∏ i : Fin (k + 2), (Q i).natDegree) =
        (Q 0).natDegree * ∏ i : Fin (k + 1), (Q' i).natDegree := Fin.prod_univ_succ _
    have h_exp0 : (∏ i : Fin (k + 1), (Q' i).natDegree) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => (0 : Fin (k + 2)) < j),
          (Q j).natDegree := by
      refine Finset.prod_bij (fun (i : Fin (k + 1)) _ => i.succ)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos i⟩)
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun j hj => ?_)
        (fun _ _ => rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Finset.mem_univ _, Fin.succ_pred _ _⟩
    have h_expi : ∀ i : Fin (k + 1),
        (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i < j), (Q' j).natDegree) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.succ < j), (Q j).natDegree := by
      intro i
      refine Finset.prod_bij (fun (j : Fin (k + 1)) _ => j.succ)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Fin.succ_lt_succ_iff.mpr hj)
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun j hj => ?_)
        (fun _ _ => rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjne : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj)
      refine ⟨j.pred hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.succ_pred _ _⟩
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
      exact hj
    rw [hprod_split, h_ofFn, nonautonomousComp, hcomp, ih Q' hdeg', mul_comm]
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    · rw [h_exp0]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [h_expi i]

/-- Helper geometric-series nat identity: `(m - 1) ∣ (m ^ k - 1)`. -/
lemma sub_one_dvd_pow_sub_one (m k : ℕ) : (m - 1) ∣ (m ^ k - 1) := by
  simpa using Nat.sub_dvd_pow_sub_pow m 1 k

/-- Helper identity for the geometric sum exponent `(m^k - 1) / (m - 1)`. -/
lemma geom_exp_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (m ^ (k + 1) - 1) / (m - 1) = m * ((m ^ k - 1) / (m - 1)) + 1 := by
  have hm1 : 0 < m - 1 := by omega
  have hdiv1 := Nat.mul_div_cancel' (sub_one_dvd_pow_sub_one m (k + 1))
  have hdiv0 := Nat.mul_div_cancel' (sub_one_dvd_pow_sub_one m k)
  have hstep : m ^ (k + 1) - 1 = m * (m ^ k - 1) + (m - 1) := by
    have h1 : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
    have h2 : 1 ≤ m ^ (k + 1) := Nat.one_le_pow (k + 1) m (by omega)
    zify [h1, h2, (by omega : 1 ≤ m)]
    ring
  have heq : (m - 1) * ((m ^ (k + 1) - 1) / (m - 1)) =
      (m - 1) * (m * ((m ^ k - 1) / (m - 1)) + 1) := by
    rw [hdiv1, mul_add, mul_one, ← mul_assoc, mul_comm (m - 1) m, mul_assoc, hdiv0, hstep]
  exact Nat.eq_of_mul_eq_mul_left hm1 heq

/-- Exact iterated self-map top error:
`E_{m^k - 1}(Q^[k]) = (E_{m - 1}(Q))^((m^k - 1) / (m - 1))` for all `k ≥ 1`. -/
theorem bestApprox_iterated_self_exact {Q : ℝ[X]} (hm : 2 ≤ Q.natDegree) :
    ∀ k : ℕ, 1 ≤ k →
      bestApprox (Q.natDegree ^ k - 1) (polyIter Q k).eval =
        (bestApprox (Q.natDegree - 1) Q.eval) ^ ((Q.natDegree ^ k - 1) / (Q.natDegree - 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one, polyIter_succ, polyIter_zero, Polynomial.comp_X]
      rw [Nat.div_self (by omega : 0 < Q.natDegree - 1), pow_one]
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hdeg_it : (polyIter Q (k' + 1)).natDegree = Q.natDegree ^ (k' + 1) :=
        natDegree_polyIter Q (k' + 1)
      have hdeg_it1 : 1 ≤ (polyIter Q (k' + 1)).natDegree := by
        rw [hdeg_it]; exact Nat.one_le_pow _ _ (by omega)
      have hcomp := bestApprox_top_comp hdeg_it1 (by omega : 1 ≤ Q.natDegree)
      rw [hdeg_it, ← pow_succ] at hcomp
      rw [polyIter_succ, hcomp, ih hk', ← pow_mul, ← pow_succ', mul_comm _ Q.natDegree,
        geom_exp_succ hm (k' + 1)]

/-- **`M6c` (`bestApprox_iterated_poly_exact`)**: Exact iterated observable law
`E_{d m^k - 1}(f ∘ Q^[k]) = E_{d - 1}(f) * (E_{m - 1}(Q))^(d * (m^k - 1) / (m - 1))`. -/
theorem bestApprox_iterated_poly_exact {f Q : ℝ[X]} (hd : 1 ≤ f.natDegree)
    (hm : 2 ≤ Q.natDegree) (k : ℕ) :
    bestApprox (f.natDegree * Q.natDegree ^ k - 1) (f.comp (polyIter Q k)).eval =
      bestApprox (f.natDegree - 1) f.eval *
        (bestApprox (Q.natDegree - 1) Q.eval) ^
          (f.natDegree * ((Q.natDegree ^ k - 1) / (Q.natDegree - 1))) := by
  cases k with
  | zero =>
    simp
  | succ k =>
    have hdeg_it : (polyIter Q (k + 1)).natDegree = Q.natDegree ^ (k + 1) :=
      natDegree_polyIter Q (k + 1)
    have hdeg_it1 : 1 ≤ (polyIter Q (k + 1)).natDegree := by
      rw [hdeg_it]; exact Nat.one_le_pow _ _ (by omega)
    have hcomp := bestApprox_top_comp hdeg_it1 hd
    rw [hdeg_it, mul_comm (Q.natDegree ^ (k + 1)) f.natDegree] at hcomp
    rw [hcomp, bestApprox_iterated_self_exact hm (k + 1) (Nat.succ_pos k), ← pow_mul,
      mul_comm ((Q.natDegree ^ (k + 1) - 1) / (Q.natDegree - 1)) f.natDegree]

/-! ### Section 7 (`M7`): Four-Way Chebyshev Rigidity & Dynamical `0`-`1` Dichotomy -/

/-- Every polynomial interval self-map `Q : [-1, 1] → [-1, 1]` of degree `m ≥ 1`
satisfies `E_{m-1}(Q) ≤ 1`, with equality iff `Q = T_m` or `Q = -T_m`. -/
theorem bestApprox_selfMap_le_one_and_eq_iff {Q : ℝ[X]} (hm : 1 ≤ Q.natDegree)
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) :
    bestApprox (Q.natDegree - 1) Q.eval ≤ 1 ∧
    (bestApprox (Q.natDegree - 1) Q.eval = 1 ↔ Q = T ℝ Q.natDegree ∨ Q = -T ℝ Q.natDegree) := by
  set m := Q.natDegree
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := fun x hx => abs_le.mpr (hQ hx)
  have hpos_le : Q.coeff m ≤ (2 : ℝ) ^ (m - 1) :=
    coeff_le_of_forall_abs_le_one Polynomial.degree_le_natDegree hQbnd
  have hneg_le : (-Q).coeff m ≤ (2 : ℝ) ^ (m - 1) :=
    coeff_le_of_forall_abs_le_one (by rw [Polynomial.degree_neg]; exact Polynomial.degree_le_natDegree)
      (fun x hx => by simpa using hQbnd x hx)
  have habs_le : |Q.leadingCoeff| ≤ (2 : ℝ) ^ (m - 1) := by
    rw [Polynomial.leadingCoeff, abs_le]
    refine ⟨?_, hpos_le⟩
    rw [Polynomial.coeff_neg] at hneg_le
    linarith
  have hle1 : bestApprox (m - 1) Q.eval ≤ 1 := by
    rw [bestApprox_top_eq_leadingCoeff hm, div_le_one hpow_pos]
    exact habs_le
  refine ⟨hle1, ?_⟩
  rw [bestApprox_top_eq_leadingCoeff hm, div_eq_one_iff_eq hpow_pos.ne',
    Polynomial.leadingCoeff, abs_eq hpow_pos.le]
  have hiff1 : Q.coeff m = (2 : ℝ) ^ (m - 1) ↔ Q = T ℝ m :=
    coeff_eq_iff_of_forall_abs_le_one Polynomial.degree_le_natDegree hQbnd
  have hiff2 : Q.coeff m = -((2 : ℝ) ^ (m - 1)) ↔ Q = -T ℝ m := by
    have h := coeff_eq_iff_of_forall_abs_le_one
      (n := m) (P := -Q)
      (by rw [Polynomial.degree_neg]; exact Polynomial.degree_le_natDegree)
      (fun x hx => by simpa using hQbnd x hx)
    rw [Polynomial.coeff_neg, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg] at h
    exact h
  exact or_congr hiff1 hiff2

/-- Helper growth lower bound: for `m ≥ 2` and all `k`, `k ≤ (m^k - 1) / (m - 1)`. -/
private lemma le_geom_exp {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    k ≤ (m ^ k - 1) / (m - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geom_exp_succ hm k]
    have : 1 * k ≤ m * ((m ^ k - 1) / (m - 1)) := Nat.mul_le_mul (by omega) ih
    omega

/-- **`M7` (`chebyshev_dynamical_zero_one_dichotomy`)**: Four-way `List.TFAE`
Chebyshev rigidity theorem and dynamical `0`-`1` dichotomy for any degree-`m`
(`m ≥ 2`) polynomial self-map `Q : [-1, 1] → [-1, 1]`. -/
theorem chebyshev_dynamical_zero_one_dichotomy {Q : ℝ[X]} (hm : 2 ≤ Q.natDegree)
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)) :
    List.TFAE [
      Q = T ℝ Q.natDegree ∨ Q = -T ℝ Q.natDegree,
      ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (-1 : ℝ) 1) →
        ∀ n r, r < Q.natDegree → bestApprox (Q.natDegree * n + r) (fun x => f (Q.eval x)) = bestApprox n f,
      bestApprox (Q.natDegree - 1) Q.eval = 1,
      ¬ Tendsto (fun k => bestApprox (Q.natDegree ^ k - 1) (polyIter Q k).eval) atTop (𝓝 0)
    ] := by
  set m := Q.natDegree
  have hm1 : 1 ≤ m := by omega
  tfae_have 1 → 2 := by
    intro h f hf n r hr
    rcases h with hpos | hneg
    · rw [hpos]
      exact chebyshev_koopman_plateau_Linf hm1 n r hr hf
    · have hfn : (fun x => f (Q.eval x)) = (fun x => (fun y => f (-y)) ((T ℝ m).eval x)) := by
        ext x; rw [hneg, Polynomial.eval_neg]
      have hf_neg : ContinuousOn (fun y => f (-y)) (Set.Icc (-1 : ℝ) 1) :=
        hf.comp continuous_neg.continuousOn (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      rw [hfn, chebyshev_koopman_plateau_Linf hm1 n r hr hf_neg, bestApprox_comp_neg n hf]
  tfae_have 2 → 3 := by
    intro h
    have hX : bestApprox 0 (Polynomial.X : ℝ[X]).eval = 1 := by
      have h1 := bestApprox_top_eq_leadingCoeff (P := (Polynomial.X : ℝ[X])) (by simp)
      simpa using h1
    have hspec := h (fun x => x) continuousOn_id 0 (m - 1) (by omega)
    simp only [mul_zero, zero_add] at hspec
    rw [hspec]
    simpa using hX
  tfae_have 3 → 4 := by
    intro h1 htend
    have hev : ∀ᶠ k in atTop, bestApprox (m ^ k - 1) (polyIter Q k).eval = 1 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [bestApprox_iterated_self_exact hm k hk, h1, one_pow]
    have htend1 : Tendsto (fun k => bestApprox (m ^ k - 1) (polyIter Q k).eval) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)
    exact zero_ne_one (tendsto_nhds_unique htend htend1)
  tfae_have 4 → 1 := by
    intro hnot
    by_contra hne
    apply hnot
    have hle1 := (bestApprox_selfMap_le_one_and_eq_iff hm1 hQ).1
    have hne1 : bestApprox (m - 1) Q.eval ≠ 1 :=
      mt (bestApprox_selfMap_le_one_and_eq_iff hm1 hQ).2.mp hne
    have hlt1 : bestApprox (m - 1) Q.eval < 1 := lt_of_le_of_ne hle1 hne1
    have hnonneg : 0 ≤ bestApprox (m - 1) Q.eval :=
      bestApprox_nonneg (m - 1) Q.continuous.continuousOn
    refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt1)
    · exact Eventually.of_forall fun k =>
        bestApprox_nonneg (m ^ k - 1) (polyIter Q k).continuous.continuousOn
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [bestApprox_iterated_self_exact hm k hk]
      exact pow_le_pow_of_le_one hnonneg hlt1.le (le_geom_exp hm k)
  tfae_finish

/-- Explicit doubly exponential collapse theorem for every non-Chebyshev
degree-`m` polynomial self-map `Q : [-1, 1] → [-1, 1]`. -/
theorem nonChebyshev_doubly_exponential_collapse {Q : ℝ[X]} (hm : 2 ≤ Q.natDegree)
    (hQ : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1))
    (hne : Q ≠ T ℝ Q.natDegree ∧ Q ≠ -T ℝ Q.natDegree) :
    bestApprox (Q.natDegree - 1) Q.eval < 1 ∧
    (∀ k : ℕ, 1 ≤ k →
      bestApprox (Q.natDegree ^ k - 1) (polyIter Q k).eval =
        (bestApprox (Q.natDegree - 1) Q.eval) ^ ((Q.natDegree ^ k - 1) / (Q.natDegree - 1))) ∧
    Tendsto (fun k => bestApprox (Q.natDegree ^ k - 1) (polyIter Q k).eval) atTop (𝓝 0) := by
  have hm1 : 1 ≤ Q.natDegree := by omega
  have hle := (bestApprox_selfMap_le_one_and_eq_iff hm1 hQ).1
  have hne1 : bestApprox (Q.natDegree - 1) Q.eval ≠ 1 :=
    mt (bestApprox_selfMap_le_one_and_eq_iff hm1 hQ).2.mp (not_or.mpr hne)
  have htend : Tendsto (fun k => bestApprox (Q.natDegree ^ k - 1) (polyIter Q k).eval) atTop (𝓝 0) := by
    by_contra h
    exact (not_or.mpr hne) ((chebyshev_dynamical_zero_one_dichotomy hm hQ).out 4 1 |>.mp h)
  exact ⟨lt_of_le_of_ne hle hne1, bestApprox_iterated_self_exact hm, htend⟩

/-! ### Section 8 (`M8a`): Logistic-Family `0`-`1` Transition at `μ = 2` -/

/-- The logistic interval map family `Q_μ(x) = 1 - μ x^2`. -/
noncomputable def logisticPoly (μ : ℝ) : ℝ[X] :=
  1 - Polynomial.C μ * Polynomial.X ^ 2

lemma natDegree_logisticPoly {μ : ℝ} (hμ : μ ≠ 0) : (logisticPoly μ).natDegree = 2 := by
  rw [logisticPoly]
  have h2 : (Polynomial.C (-μ) * Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 (-μ) (neg_ne_zero.mpr hμ)
  have hsub : (1 - Polynomial.C μ * Polynomial.X ^ 2 : ℝ[X]) =
      (Polynomial.C (-μ) * Polynomial.X ^ 2) + 1 := by simp [map_neg]; ring
  rw [hsub, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h2
  · rw [Polynomial.natDegree_one, h2]; norm_num

lemma leadingCoeff_logisticPoly {μ : ℝ} (hμ : μ ≠ 0) :
    (logisticPoly μ).leadingCoeff = -μ := by
  rw [Polynomial.leadingCoeff, natDegree_logisticPoly hμ, logisticPoly]
  simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]

lemma logisticPoly_mapsTo_Icc {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) :
    Set.MapsTo (logisticPoly μ).eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
  intro x hx
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  simp only [logisticPoly, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Set.mem_Icc]
  constructor <;> nlinarith

lemma logisticPoly_two_eq_neg_T2 : logisticPoly 2 = -T ℝ 2 := by
  rw [logisticPoly, T_two]
  simp only [map_ofNat]
  ring

/-- **`M8a` (`logistic_zero_one_transition`)**: Exact logistic-family formula
`E_{2^k - 1}(Q_μ^[k]) = (μ / 2)^(2^k - 1)` for `μ ∈ (0, 2]`, converging to `0`
as `k → ∞` for all `μ ∈ (0, 2)` and equal to `1` for all `k ≥ 1` at `μ = 2`. -/
theorem logistic_zero_one_transition :
    (∀ μ : ℝ, μ ∈ Set.Ioc (0 : ℝ) 2 → ∀ k : ℕ, 1 ≤ k →
      bestApprox (2 ^ k - 1) (polyIter (logisticPoly μ) k).eval = (μ / 2) ^ (2 ^ k - 1)) ∧
    (∀ μ : ℝ, μ ∈ Set.Ioo (0 : ℝ) 2 →
      Tendsto (fun k => bestApprox (2 ^ k - 1) (polyIter (logisticPoly μ) k).eval) atTop (𝓝 0)) ∧
    (∀ k : ℕ, 1 ≤ k →
      bestApprox (2 ^ k - 1) (polyIter (logisticPoly 2) k).eval = 1) := by
  have h_exact : ∀ μ : ℝ, μ ∈ Set.Ioc (0 : ℝ) 2 → ∀ k : ℕ, 1 ≤ k →
      bestApprox (2 ^ k - 1) (polyIter (logisticPoly μ) k).eval = (μ / 2) ^ (2 ^ k - 1) := by
    intro μ hμ k hk
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ.1
    have hdeg := natDegree_logisticPoly hμ_ne
    have hstep := bestApprox_iterated_self_exact (Q := logisticPoly μ) (by omega) k hk
    rw [hdeg] at hstep
    have hbase : bestApprox 1 (logisticPoly μ).eval = μ / 2 := by
      have h1 := bestApprox_top_eq_leadingCoeff (P := logisticPoly μ) (by omega)
      rw [hdeg, leadingCoeff_logisticPoly hμ_ne, abs_neg, abs_of_pos hμ.1] at h1
      simpa using h1
    rw [hstep, hbase]
    simp
  refine ⟨h_exact, ?_, ?_⟩
  · intro μ hμ
    have h_ev : ∀ᶠ k in atTop,
        bestApprox (2 ^ k - 1) (polyIter (logisticPoly μ) k).eval = (μ / 2) ^ (2 ^ k - 1) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact h_exact μ ⟨hμ.1, hμ.2.le⟩ k hk
    have h_ratio_nonneg : 0 ≤ μ / 2 := by linarith [hμ.1]
    have h_ratio_lt1 : μ / 2 < 1 := by linarith [hμ.2]
    refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one h_ratio_nonneg h_ratio_lt1)
    · exact Eventually.of_forall fun k =>
        bestApprox_nonneg (2 ^ k - 1) (polyIter (logisticPoly μ) k).continuous.continuousOn
    · filter_upwards [h_ev, eventually_ge_atTop 1] with k hkeq hk
      rw [hkeq]
      have hle : k ≤ 2 ^ k - 1 := by
        simpa using le_geom_exp (m := 2) (by norm_num) k
      exact pow_le_pow_of_le_one h_ratio_nonneg h_ratio_lt1.le hle
  · intro k hk
    rw [h_exact 2 ⟨by norm_num, le_rfl⟩ k hk]
    norm_num

/-! ### Section 9 (`M8b`–`M8c`): Surjective Non-Chebyshev Cubic Separation & Non-Autonomous Witness -/

/-- **`M8b` (`cubic_surjective_collapse`)**: Even though `Q(x) = x^3` maps `[-1, 1]`
surjectively onto `[-1, 1]`, it has `E_2(x^3) = 1/4 < 1` and collapses doubly
exponentially (`E_{3^k-1}(Q^[k]) = (1/4)^((3^k-1)/2) → 0`), in stark contrast with
`E_{3^k-1}(T_3^[k]) = 1`. -/
theorem cubic_surjective_collapse :
    let Q : ℝ[X] := Polynomial.X ^ 3
    Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) ∧
    Set.SurjOn Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) ∧
    bestApprox 2 Q.eval = 1 / 4 ∧
    (∀ k : ℕ, 1 ≤ k →
      bestApprox (3 ^ k - 1) (polyIter Q k).eval = (1 / 4 : ℝ) ^ ((3 ^ k - 1) / 2)) ∧
    Tendsto (fun k => bestApprox (3 ^ k - 1) (polyIter Q k).eval) atTop (𝓝 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      bestApprox (3 ^ k - 1) (polyIter (T ℝ 3) k).eval = 1) := by
  intro Q
  have hQ_deg : Q.natDegree = 3 := by simp [Q]
  have hQ_lc : Q.leadingCoeff = 1 := by simp [Q]
  have hmap : Set.MapsTo Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
    intro x hx
    simp only [Q, Polynomial.eval_pow, Polynomial.eval_X, Set.mem_Icc]
    have h1 : |x ^ 3| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    exact abs_le.mp h1
  have hsurj : Set.SurjOn Q.eval (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := by
    intro y hy
    have hcont : ContinuousOn Q.eval (Set.Icc (-1 : ℝ) 1) := Q.continuous.continuousOn
    have hconn : IsPreconnected (Set.Icc (-1 : ℝ) 1) := isPreconnected_Icc
    have himg : Set.Icc (Q.eval (-1)) (Q.eval 1) ⊆ Q.eval '' Set.Icc (-1 : ℝ) 1 :=
      intermediate_value_Icc (by norm_num) hcont
    have hev1 : Q.eval (-1) = -1 := by simp only [Q, Polynomial.eval_pow, Polynomial.eval_X]; norm_num
    have hev2 : Q.eval 1 = 1 := by simp [Q]
    rw [hev1, hev2] at himg
    exact himg hy
  have hE2 : bestApprox 2 Q.eval = 1 / 4 := by
    have h1 := bestApprox_top_eq_leadingCoeff (P := Q) (by omega)
    rw [hQ_deg, hQ_lc] at h1
    norm_num at h1
    exact h1
  have h_iter : ∀ k : ℕ, 1 ≤ k →
      bestApprox (3 ^ k - 1) (polyIter Q k).eval = (1 / 4 : ℝ) ^ ((3 ^ k - 1) / 2) := by
    intro k hk
    have hstep := bestApprox_iterated_self_exact (Q := Q) (by omega) k hk
    rw [hQ_deg, hE2] at hstep
    exact hstep
  have htend : Tendsto (fun k => bestApprox (3 ^ k - 1) (polyIter Q k).eval) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    · exact Eventually.of_forall fun k =>
        bestApprox_nonneg (3 ^ k - 1) (polyIter Q k).continuous.continuousOn
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [h_iter k hk]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_geom_exp (m := 3) (by norm_num) k)
  have hT3 : ∀ k : ℕ, 1 ≤ k → bestApprox (3 ^ k - 1) (polyIter (T ℝ 3) k).eval = 1 := by
    intro k hk
    have hT3_deg : (T ℝ 3).natDegree = 3 := natDegree_T ℝ 3
    have hstep := bestApprox_iterated_self_exact (Q := T ℝ 3) (by omega) k hk
    rw [hT3_deg] at hstep
    have hbase : bestApprox 2 (T ℝ 3).eval = 1 := by
      have h1 := (bestApprox_selfMap_le_one_and_eq_iff (Q := T ℝ 3) (by omega) (T_real_mapsTo_Icc 3)).2
      rw [hT3_deg] at h1
      exact h1.mpr (Or.inl rfl)
    rw [hstep, hbase, one_pow]
  exact ⟨hmap, hsurj, hE2, h_iter, htend, hT3⟩

/-- **`M8c` (`nonautonomous_logistic_cubic_witness`)**: Exact non-autonomous witness
`Q₁ = 1 - (3/2) x^2`, `Q₂ = x^3` giving `E_5(Q₂ ∘ Q₁) = 27 / 256`. -/
theorem nonautonomous_logistic_cubic_witness :
    let Q₁ : ℝ[X] := logisticPoly (3 / 2)
    let Q₂ : ℝ[X] := Polynomial.X ^ 3
    bestApprox 1 Q₁.eval = 3 / 4 ∧
    bestApprox 2 Q₂.eval = 1 / 4 ∧
    bestApprox 5 (Q₂.comp Q₁).eval = 27 / 256 := by
  intro Q₁ Q₂
  have hQ₁_deg : Q₁.natDegree = 2 := natDegree_logisticPoly (by norm_num)
  have hQ₂_deg : Q₂.natDegree = 3 := by simp [Q₂]
  have hE1 : bestApprox 1 Q₁.eval = 3 / 4 := by
    have h1 := bestApprox_top_eq_leadingCoeff (P := Q₁) (by omega)
    rw [hQ₁_deg, leadingCoeff_logisticPoly (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hE2 : bestApprox 2 Q₂.eval = 1 / 4 := cubic_surjective_collapse.2.2.1
  have hcomp := bestApprox_top_comp (Q₁ := Q₁) (Q₂ := Q₂) (by omega) (by omega)
  rw [hQ₁_deg, hQ₂_deg, hE1, hE2] at hcomp
  rw [show (2 * 3 - 1 : ℕ) = 5 by norm_num,
    show (1 / 4 : ℝ) * (3 / 4) ^ 3 = 27 / 256 by norm_num] at hcomp
  exact ⟨hE1, hE2, hcomp⟩

end MathlibEven.V4.ChebyshevKoopmanEquivariance
