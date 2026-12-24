module

public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
public import Mathlib.MeasureTheory.OuterMeasure.Operations
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Quantitative Carathéodory Split-Defect Quasi-Pseudometrics on Outer Measure Spaces (`28A12 → 54E35`)

Mathlib-native v4.0 module (`P4-04`, Case `28-2`; Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
formalizing the quantitative Carathéodory split-defect metric theory on finite
`MeasureTheory.OuterMeasure X`:

1. (`M1`) Pointwise split defect `splitDefect m A E` and global Carathéodory split defect
   `caratheodoryDefect m E := ⨆ A : Set X, splitDefect m A E`: bounds `0 ≤ Δ(E) ≤ (m univ).toReal`,
   zero-set characterization `Δ(E) = 0 ↔ m.IsCaratheodory E`, complement symmetry `Δ(Eᶜ) = Δ(E)`,
   exact pointwise-in-`A` invariance under `E △ M` for `m.IsCaratheodory M`, and `Δ(E △ M) = Δ(E)`;
2. (`M2`) Quantitative Carathéodory `σ`-algebra theorem: finite and countable `1`-subadditivity
   `Δ(⋃ n, E n) ≤ ∑' n, Δ(E n)` and `Δ(⋂ n, E n) ≤ ∑' n, Δ(E n)` assuming
   `Summable (fun n => Δ(E n))` (plus binary union/intersection);
3. (`M3`) Sharp asymmetric quasi-triangle inequality
   `Δ(E △ F) ≤ Δ(E) + Δ(F) + min (Δ E) (Δ F) ≤ (3 / 2) * (Δ(E) + Δ(F))`;
4. (`M4`) Exact three-Venn-region collapse theorem: if any of `E ∩ F`, `E \ F`, `F \ E`, or
   `(E ∪ F)ᶜ` is empty (in particular on any finite type with `Fintype.card X ≤ 3`, or when
   `E ⊆ F`, `Disjoint E F`, or `E ∪ F = univ`), then `Δ(E △ F) ≤ Δ(E) + Δ(F)` holds for EVERY
   finite outer measure `m`;
5. (`M5`) Submodular global-cut collapse & `K = 1` sufficiency: every measure-induced outer
   measure `μ.toOuterMeasure` is submodular (`IsSubmodular`), and for any finite submodular outer
   measure `m`, `A ↦ splitDefect m A E` is monotone in `A`, `Δ(E) = m(E) + m(Eᶜ) - m(univ)`
   (collapsing to `μ*(E) - μ_*(E)` for measures), `Δ(E △ F) ≤ Δ(E) + Δ(F)` holds at `K = 1`,
   inducing native Mathlib4 `PseudoMetricSpace (Set X)` and `MetricSpace (Quotient (caratheodoryRel m))`;
6. (`M6`) Real-analytic concave-barrier lemma via `HasDerivAt` and mean-value monotonicity:
   for all `0 < p ≤ Real.log 2 / Real.log 3` and `0 ≤ b ≤ a`, `(a + 2 * b) ^ p ≤ a ^ p + b ^ p`;
7. (`M7`) Universal snowflake `PseudoMetricSpace (Set X)` and quotient
   `MetricSpace (Quotient (caratheodoryRel m))` with distance `d(E, F) = Δ(E △ F) ^ p` for every
   finite outer measure `m` and every `0 < p ≤ Real.log 2 / Real.log 3`;
8. (`M8`) Asymmetric cone attainability on `Fin 4` for ALL `0 ≤ d_F ≤ d_E`
   (`Δ(E) = d_E`, `Δ(F) = d_F`, `Δ(E △ F) = d_E + 2 * d_F`), nonatomic 4-measure supremum
   realization `⨆ i : Fin 4, (ν i).toOuterMeasure` on `[0, 4)` (`m {x} = 0`, `Δ([0,2)) = 1`,
   `Δ([0,1) ∪ [2,3)) = 1`, `Δ([1,3)) = 3`), and sharp triangle-inequality failure on both
   witnesses for EVERY `p > Real.log 2 / Real.log 3`;
9. (`M9`) Structural functoriality: positive homogeneity `Δ_{c • m}(E) = c * Δ_m(E)`, sum
   subadditivity `Δ_{m₁ + m₂}(E) ≤ Δ_{m₁}(E) + Δ_{m₂}(E)`, direct-sum additivity on `X ⊕ Y`,
   and pullback inequality `Δ_{m.comap f}(f ⁻¹' E) ≤ Δ_m(E)` with equality when `f` is surjective;
10. (`M10`) Contrast with generic symmetric `K`-quasimetrics (`symmetric_quasimetric_no_direct_power_metric`)
    and regularity separation for Cauchy completeness of `Quotient (caratheodoryRel m)`:
    every finite measure-induced outer measure `μ.toOuterMeasure` has a `CompleteSpace` quotient
    metric space (both at `p = 1` and for all `0 < p ≤ log 2 / log 3`), whereas there exists an
    explicit finite submodular non-measure-induced (`cantorSubmodularOM_not_measure_induced`) outer
    measure `cantorSubmodularOM` on `ℕ → Bool` whose quotient metric space is NOT `CompleteSpace`
    at `p = 1` or at any `0 < p ≤ log 2 / log 3` (attribution: the incomplete quotient
    counterexample was originally proposed by an external contributor via the irrational-rotation
    outer measure `m(A) = λ*(A) + λ*(A ∪ T⁻¹A)` on `S¹`; formalized here via the Cantor-space
    bit-flip analogue `cantorSubmodularOM`).
-/

namespace CaratheodorySplitDefectMetric

open Set MeasureTheory Filter
open scoped ENNReal NNReal symmDiff Classical Topology

/-! ============================================================================
    SECTION 1 (`M1`): SPLIT DEFECT, ZERO-SET CHARACTERIZATION &
    POINTWISE `C(m)`-TRANSLATION INVARIANCE
    ============================================================================ -/

section M1_SplitDefect

variable {X : Type*}

/-- Helper: for any finite outer measure (`m univ ≠ ⊤`), every subset `S` has finite measure. -/
theorem outerMeasure_ne_top (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (S : Set X) :
    m S ≠ ⊤ :=
  ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ S))

/-- Pointwise Carathéodory split defect of `E` tested on `A`:
`splitDefect m A E := (m (A ∩ E)).toReal + (m (A \ E)).toReal - (m A).toReal`. -/
noncomputable def splitDefect (m : OuterMeasure X) (A E : Set X) : ℝ :=
  (m (A ∩ E)).toReal + (m (A \ E)).toReal - (m A).toReal

/-- Global Carathéodory split defect `Δ_m(E) := ⨆ A : Set X, splitDefect m A E`. -/
noncomputable def caratheodoryDefect (m : OuterMeasure X) (E : Set X) : ℝ :=
  ⨆ A : Set X, splitDefect m A E

theorem splitDefect_nonneg (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (A E : Set X) :
    0 ≤ splitDefect m A E := by
  have hle : m A ≤ m (A ∩ E) + m (A \ E) := measure_le_inter_add_sdiff m A E
  have h1 : m (A ∩ E) ≠ ⊤ := outerMeasure_ne_top m hm _
  have h2 : m (A \ E) ≠ ⊤ := outerMeasure_ne_top m hm _
  have hreal : (m A).toReal ≤ (m (A ∩ E)).toReal + (m (A \ E)).toReal := by
    rw [← ENNReal.toReal_add h1 h2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle
  unfold splitDefect
  linarith

theorem splitDefect_le_univ (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (A E : Set X) :
    splitDefect m A E ≤ (m Set.univ).toReal := by
  have h1 : (m (A ∩ E)).toReal ≤ (m A).toReal :=
    ENNReal.toReal_mono (outerMeasure_ne_top m hm A) (measure_mono Set.inter_subset_left)
  have h2 : (m (A \ E)).toReal ≤ (m Set.univ).toReal :=
    ENNReal.toReal_mono hm (measure_mono (Set.subset_univ _))
  unfold splitDefect
  linarith

theorem splitDefect_bddAbove (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E : Set X) :
    BddAbove (Set.range fun A : Set X => splitDefect m A E) :=
  ⟨(m Set.univ).toReal, by rintro _ ⟨A, rfl⟩; exact splitDefect_le_univ m hm A E⟩

theorem splitDefect_le_caratheodoryDefect (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (A E : Set X) :
    splitDefect m A E ≤ caratheodoryDefect m E :=
  le_ciSup (splitDefect_bddAbove m hm E) A

theorem caratheodoryDefect_nonneg (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E : Set X) :
    0 ≤ caratheodoryDefect m E :=
  le_trans (splitDefect_nonneg m hm ∅ E) (splitDefect_le_caratheodoryDefect m hm ∅ E)

theorem caratheodoryDefect_le_univ (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E : Set X) :
    caratheodoryDefect m E ≤ (m Set.univ).toReal :=
  ciSup_le fun A => splitDefect_le_univ m hm A E

@[simp]
theorem splitDefect_empty_right (m : OuterMeasure X) (A : Set X) :
    splitDefect m A ∅ = 0 := by
  simp [splitDefect]

@[simp]
theorem caratheodoryDefect_empty (m : OuterMeasure X) :
    caratheodoryDefect m ∅ = 0 := by
  simp [caratheodoryDefect]

/-- Complement symmetry holds pointwise in `A`. -/
theorem splitDefect_compl (m : OuterMeasure X) (A E : Set X) :
    splitDefect m A Eᶜ = splitDefect m A E := by
  unfold splitDefect
  have h1 : A ∩ Eᶜ = A \ E := rfl
  have h2 : A \ Eᶜ = A ∩ E := by ext x; simp
  rw [h1, h2, add_comm ((m (A \ E)).toReal)]

/-- Complement symmetry `Δ_m(Eᶜ) = Δ_m(E)`. -/
theorem caratheodoryDefect_compl (m : OuterMeasure X) (E : Set X) :
    caratheodoryDefect m Eᶜ = caratheodoryDefect m E := by
  simp only [caratheodoryDefect, splitDefect_compl]

/-- Zero-set characterization: `Δ_m(E) = 0 ↔ m.IsCaratheodory E`. -/
theorem caratheodoryDefect_eq_zero_iff (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E : Set X) :
    caratheodoryDefect m E = 0 ↔ m.IsCaratheodory E := by
  rw [m.isCaratheodory_iff_le']
  constructor
  · intro hzero A
    have hle : splitDefect m A E ≤ 0 := by
      rw [← hzero]
      exact splitDefect_le_caratheodoryDefect m hm A E
    have h1 : m (A ∩ E) ≠ ⊤ := outerMeasure_ne_top m hm _
    have h2 : m (A \ E) ≠ ⊤ := outerMeasure_ne_top m hm _
    have hA : m A ≠ ⊤ := outerMeasure_ne_top m hm A
    have hreal : (m (A ∩ E) + m (A \ E)).toReal ≤ (m A).toReal := by
      rw [ENNReal.toReal_add h1 h2]
      unfold splitDefect at hle
      linarith
    exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hA).mp hreal
  · intro hcar
    refine le_antisymm ?_ (caratheodoryDefect_nonneg m hm E)
    refine ciSup_le fun A => ?_
    have h1 : m (A ∩ E) ≠ ⊤ := outerMeasure_ne_top m hm _
    have h2 : m (A \ E) ≠ ⊤ := outerMeasure_ne_top m hm _
    have hA : m A ≠ ⊤ := outerMeasure_ne_top m hm A
    have hreal : (m (A ∩ E)).toReal + (m (A \ E)).toReal ≤ (m A).toReal := by
      rw [← ENNReal.toReal_add h1 h2]
      exact ENNReal.toReal_mono hA (hcar A)
    unfold splitDefect
    linarith

/-- Exact pointwise-in-`A` invariance under symmetric difference with any Carathéodory-measurable
set `M`: `splitDefect m A (E ∆ M) = splitDefect m A E`. -/
theorem splitDefect_symmDiff_caratheodory (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (A E M : Set X) (hM : m.IsCaratheodory M) :
    splitDefect m A (E ∆ M) = splitDefect m A E := by
  have hs1 : (A ∩ (E ∆ M)) ∩ M = (A ∩ M) \ E := by
    ext x; simp [Set.symmDiff_def]; tauto
  have hs2 : (A ∩ (E ∆ M)) \ M = (A \ M) ∩ E := by
    ext x; simp [Set.symmDiff_def]; tauto
  have hs3 : (A \ (E ∆ M)) ∩ M = (A ∩ M) ∩ E := by
    ext x; simp [Set.symmDiff_def]; tauto
  have hs4 : (A \ (E ∆ M)) \ M = (A \ M) \ E := by
    ext x; simp [Set.symmDiff_def]; tauto
  have ht1 : (A ∩ E) ∩ M = (A ∩ M) ∩ E := by ext x; simp; tauto
  have ht2 : (A ∩ E) \ M = (A \ M) ∩ E := by ext x; simp; tauto
  have ht3 : (A \ E) ∩ M = (A ∩ M) \ E := by ext x; simp; tauto
  have ht4 : (A \ E) \ M = (A \ M) \ E := by ext x; simp; tauto
  have hsum : m (A ∩ (E ∆ M)) + m (A \ (E ∆ M)) = m (A ∩ E) + m (A \ E) := by
    rw [hM (A ∩ (E ∆ M)), hM (A \ (E ∆ M)), hM (A ∩ E), hM (A \ E),
      hs1, hs2, hs3, hs4, ht1, ht2, ht3, ht4]
    ac_rfl
  have hreal : (m (A ∩ (E ∆ M))).toReal + (m (A \ (E ∆ M))).toReal =
      (m (A ∩ E)).toReal + (m (A \ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _),
      ← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _), hsum]
  unfold splitDefect
  linarith

/-- Global `C(m)`-translation invariance: `Δ_m(E ∆ M) = Δ_m(E)` for every `m.IsCaratheodory M`. -/
theorem caratheodoryDefect_symmDiff_caratheodory (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (E M : Set X) (hM : m.IsCaratheodory M) :
    caratheodoryDefect m (E ∆ M) = caratheodoryDefect m E := by
  simp only [caratheodoryDefect, splitDefect_symmDiff_caratheodory m hm _ E M hM]

/-- **`M1` Bundle**: Bounds, zero-set characterization, complement symmetry, and pointwise/global
`C(m)`-translation invariance. -/
theorem caratheodoryDefect_basic_properties (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) :
    (∀ E, 0 ≤ caratheodoryDefect m E ∧ caratheodoryDefect m E ≤ (m Set.univ).toReal) ∧
    (∀ E, caratheodoryDefect m E = 0 ↔ m.IsCaratheodory E) ∧
    (∀ E, caratheodoryDefect m Eᶜ = caratheodoryDefect m E) ∧
    (∀ E M, m.IsCaratheodory M →
      (∀ A, splitDefect m A (E ∆ M) = splitDefect m A E) ∧
      caratheodoryDefect m (E ∆ M) = caratheodoryDefect m E) :=
  ⟨fun E => ⟨caratheodoryDefect_nonneg m hm E, caratheodoryDefect_le_univ m hm E⟩,
   caratheodoryDefect_eq_zero_iff m hm,
   caratheodoryDefect_compl m,
   fun E M hM => ⟨fun A => splitDefect_symmDiff_caratheodory m hm A E M hM,
     caratheodoryDefect_symmDiff_caratheodory m hm E M hM⟩⟩

end M1_SplitDefect

/-! ============================================================================
    SECTION 2 (`M2`): QUANTITATIVE CARATHÉODORY `σ`-ALGEBRA THEOREM
    ============================================================================ -/

section M2_QuantitativeSigmaAlgebra

variable {X : Type*}

/-- Binary union `1`-subadditivity: `Δ_m(E ∪ F) ≤ Δ_m(E) + Δ_m(F)`. -/
theorem caratheodoryDefect_union_le (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E F : Set X) :
    caratheodoryDefect m (E ∪ F) ≤ caratheodoryDefect m E + caratheodoryDefect m F := by
  refine ciSup_le fun A => ?_
  have hsub : A ∩ (E ∪ F) ⊆ (A ∩ E) ∪ ((A \ E) ∩ F) := by
    intro x hx; rcases hx with ⟨hxA, hxE | hxF⟩
    · exact Or.inl ⟨hxA, hxE⟩
    · by_cases hE : x ∈ E
      · exact Or.inl ⟨hxA, hE⟩
      · exact Or.inr ⟨⟨hxA, hE⟩, hxF⟩
  have hdiff : A \ (E ∪ F) = (A \ E) \ F := by ext x; simp; tauto
  have hle_enn : m (A ∩ (E ∪ F)) ≤ m (A ∩ E) + m ((A \ E) ∩ F) :=
    le_trans (measure_mono hsub) (measure_union_le _ _)
  have hle_real : (m (A ∩ (E ∪ F))).toReal ≤ (m (A ∩ E)).toReal + (m ((A \ E) ∩ F)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩) hle_enn
  have hE := splitDefect_le_caratheodoryDefect m hm A E
  have hF := splitDefect_le_caratheodoryDefect m hm (A \ E) F
  unfold splitDefect at hE hF ⊢
  rw [hdiff]
  linarith

/-- Binary intersection `1`-subadditivity: `Δ_m(E ∩ F) ≤ Δ_m(E) + Δ_m(F)`. -/
theorem caratheodoryDefect_inter_le (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E F : Set X) :
    caratheodoryDefect m (E ∩ F) ≤ caratheodoryDefect m E + caratheodoryDefect m F := by
  rw [← caratheodoryDefect_compl m (E ∩ F), Set.compl_inter]
  calc caratheodoryDefect m (Eᶜ ∪ Fᶜ)
      ≤ caratheodoryDefect m Eᶜ + caratheodoryDefect m Fᶜ :=
        caratheodoryDefect_union_le m hm Eᶜ Fᶜ
    _ = caratheodoryDefect m E + caratheodoryDefect m F := by
        rw [caratheodoryDefect_compl, caratheodoryDefect_compl]

/-- Telescoping identity for disjoint partial-union pieces:
`∑_{n < N} (m ((A \ S_n) ∩ E n)).toReal + (m (A \ S_N)).toReal ≤ (m A).toReal + ∑_{n < N} Δ_m(E n)`
where `S_n := ⋃ k < n, E k`. -/
theorem telescoping_partial_union_bound (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (A : Set X) (E : ℕ → Set X) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (m ((A \ (⋃ k < n, E k)) ∩ E n)).toReal) +
        (m (A \ (⋃ k < N, E k))).toReal ≤
      (m A).toReal + ∑ n ∈ Finset.range N, caratheodoryDefect m (E n) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hdiff : A \ (⋃ k < N + 1, E k) = (A \ (⋃ k < N, E k)) \ E N := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxA, hlt⟩
        exact ⟨⟨hxA, fun k hk => hlt k (Nat.lt_succ_of_lt hk)⟩, hlt N (Nat.lt_succ_self N)⟩
      · rintro ⟨⟨hxA, hlt⟩, hN⟩
        refine ⟨hxA, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact hlt k h
        · exact hN
    have hstep := splitDefect_le_caratheodoryDefect m hm (A \ (⋃ k < N, E k)) (E N)
    unfold splitDefect at hstep
    rw [hdiff]
    linarith

/-- **`M2a` (Countable Union `1`-Subadditivity)**:
If `Summable (fun n => caratheodoryDefect m (E n))`, then
`Δ_m(⋃ n, E n) ≤ ∑' n, Δ_m(E n)`. -/
theorem caratheodoryDefect_iUnion_le (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (E : ℕ → Set X) (hs : Summable fun n => caratheodoryDefect m (E n)) :
    caratheodoryDefect m (⋃ n, E n) ≤ ∑' n, caratheodoryDefect m (E n) := by
  refine ciSup_le fun A => ?_
  let f : ℕ → ℝ := fun n => (m ((A \ (⋃ k < n, E k)) ∩ E n)).toReal
  have hf_nonneg : ∀ n, 0 ≤ f n := fun _ => ENNReal.toReal_nonneg
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤
      (m A).toReal - (m (A \ (⋃ n, E n))).toReal + ∑' n, caratheodoryDefect m (E n) := by
    intro N
    have htel := telescoping_partial_union_bound m hm A E N
    have hmono : (m (A \ (⋃ n, E n))).toReal ≤ (m (A \ (⋃ k < N, E k))).toReal := by
      apply ENNReal.toReal_mono (outerMeasure_ne_top m hm _)
      apply measure_mono
      intro x ⟨hxA, hxnot⟩
      refine ⟨hxA, ?_⟩
      simp only [Set.mem_iUnion, not_exists] at hxnot ⊢
      intro k _
      exact hxnot k
    have hsum_le : ∑ n ∈ Finset.range N, caratheodoryDefect m (E n) ≤
        ∑' n, caratheodoryDefect m (E n) :=
      hs.sum_le_tsum (Finset.range N) (fun n _ => caratheodoryDefect_nonneg m hm (E n))
    linarith
  have htsum_f : Summable f :=
    summable_of_sum_range_le hf_nonneg hpart
  have htsum_bound : ∑' n, f n ≤
      (m A).toReal - (m (A \ (⋃ n, E n))).toReal + ∑' n, caratheodoryDefect m (E n) :=
    htsum_f.tsum_le_of_sum_range_le hpart
  have hcover : A ∩ (⋃ n, E n) ⊆ ⋃ n, (A \ (⋃ k < n, E k)) ∩ E n := by
    intro x ⟨hxA, hxU⟩
    rw [Set.mem_iUnion] at hxU
    let n := Nat.find hxU
    have hn : x ∈ E n := Nat.find_spec hxU
    have hmin : ∀ k < n, x ∉ E k := fun k hk => Nat.find_min hxU hk
    refine Set.mem_iUnion.mpr ⟨n, ⟨hxA, ?_⟩, hn⟩
    simp only [Set.mem_iUnion, not_exists]
    exact hmin
  have henn_le : m (A ∩ (⋃ n, E n)) ≤ ∑' n, m ((A \ (⋃ k < n, E k)) ∩ E n) :=
    le_trans (measure_mono hcover) (measure_iUnion_le _)
  have henn_tsum_eq : (∑' n, m ((A \ (⋃ k < n, E k)) ∩ E n)) =
      ENNReal.ofReal (∑' n, f n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf_nonneg htsum_f]
    congr 1
    ext n
    exact (ENNReal.ofReal_toReal (outerMeasure_ne_top m hm _)).symm
  have hreal_inter : (m (A ∩ (⋃ n, E n))).toReal ≤ ∑' n, f n := by
    rw [henn_tsum_eq] at henn_le
    have hnonneg_tsum : 0 ≤ ∑' n, f n := tsum_nonneg hf_nonneg
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn_le
    rwa [ENNReal.toReal_ofReal hnonneg_tsum] at h
  unfold splitDefect
  linarith

/-- **`M2b` (Countable Intersection `1`-Subadditivity)**:
If `Summable (fun n => caratheodoryDefect m (E n))`, then
`Δ_m(⋂ n, E n) ≤ ∑' n, Δ_m(E n)`. -/
theorem caratheodoryDefect_iInter_le (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (E : ℕ → Set X) (hs : Summable fun n => caratheodoryDefect m (E n)) :
    caratheodoryDefect m (⋂ n, E n) ≤ ∑' n, caratheodoryDefect m (E n) := by
  rw [← caratheodoryDefect_compl m (⋂ n, E n), Set.compl_iInter]
  have hs' : Summable fun n => caratheodoryDefect m (E n)ᶜ := by
    simpa only [caratheodoryDefect_compl] using hs
  calc caratheodoryDefect m (⋃ n, (E n)ᶜ)
      ≤ ∑' n, caratheodoryDefect m (E n)ᶜ := caratheodoryDefect_iUnion_le m hm (fun n => (E n)ᶜ) hs'
    _ = ∑' n, caratheodoryDefect m (E n) := by simp only [caratheodoryDefect_compl]

end M2_QuantitativeSigmaAlgebra

/-! ============================================================================
    SECTION 3 (`M3`): SHARP ASYMMETRIC QUASI-TRIANGLE INEQUALITY & `3/2` BOUND
    ============================================================================ -/

section M3_AsymmetricQuasiTriangle

variable {X : Type*}

/-- Core asymmetric bound: `Δ_m(E ∆ F) ≤ 2 * Δ_m(E) + Δ_m(F)`. -/
theorem caratheodoryDefect_symmDiff_le_two_add (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (E F : Set X) :
    caratheodoryDefect m (E ∆ F) ≤ 2 * caratheodoryDefect m E + caratheodoryDefect m F := by
  refine ciSup_le fun A => ?_
  have h1 : A ∩ (E ∆ F) ⊆ ((A \ F) ∩ E) ∪ ((A ∩ F) \ E) := by
    intro x ⟨hxA, hx⟩
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨hxE, hxF⟩ | ⟨hxF, hxE⟩
    · exact Or.inl ⟨⟨hxA, hxF⟩, hxE⟩
    · exact Or.inr ⟨⟨hxA, hxF⟩, hxE⟩
  have h2 : A \ (E ∆ F) ⊆ ((A \ F) \ E) ∪ ((A ∩ F) ∩ E) := by
    intro x ⟨hxA, hx⟩
    rw [Set.mem_symmDiff] at hx
    by_cases hxF : x ∈ F
    · have hxE : x ∈ E := by by_contra hE; exact hx (Or.inr ⟨hxF, hE⟩)
      exact Or.inr ⟨⟨hxA, hxF⟩, hxE⟩
    · have hxE : x ∉ E := fun hE => hx (Or.inl ⟨hE, hxF⟩)
      exact Or.inl ⟨⟨hxA, hxF⟩, hxE⟩
  have hm1 : (m (A ∩ (E ∆ F))).toReal ≤
      (m ((A \ F) ∩ E)).toReal + (m ((A ∩ F) \ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩)
      (le_trans (measure_mono h1) (measure_union_le _ _))
  have hm2 : (m (A \ (E ∆ F))).toReal ≤
      (m ((A \ F) \ E)).toReal + (m ((A ∩ F) ∩ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩)
      (le_trans (measure_mono h2) (measure_union_le _ _))
  have hE1 := splitDefect_le_caratheodoryDefect m hm (A \ F) E
  have hE2 := splitDefect_le_caratheodoryDefect m hm (A ∩ F) E
  have hF := splitDefect_le_caratheodoryDefect m hm A F
  unfold splitDefect at hE1 hE2 hF ⊢
  linarith

/-- **`M3` (Sharp Asymmetric Quasi-Triangle Inequality & `3/2` Bound)**:
For all `E, F : Set X` and every finite outer measure `m`,
`Δ_m(E ∆ F) ≤ Δ_m(E) + Δ_m(F) + min (Δ_m E) (Δ_m F) ≤ (3 / 2) * (Δ_m(E) + Δ_m(F))`. -/
theorem caratheodoryDefect_asymmetric_quasi_triangle (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (E F : Set X) :
    caratheodoryDefect m (E ∆ F) ≤
      caratheodoryDefect m E + caratheodoryDefect m F +
        min (caratheodoryDefect m E) (caratheodoryDefect m F) ∧
    caratheodoryDefect m E + caratheodoryDefect m F +
        min (caratheodoryDefect m E) (caratheodoryDefect m F) ≤
      (3 / 2 : ℝ) * (caratheodoryDefect m E + caratheodoryDefect m F) := by
  have h1 := caratheodoryDefect_symmDiff_le_two_add m hm E F
  have h2 : caratheodoryDefect m (E ∆ F) ≤
      2 * caratheodoryDefect m F + caratheodoryDefect m E := by
    rw [symmDiff_comm]
    exact caratheodoryDefect_symmDiff_le_two_add m hm F E
  constructor
  · rcases le_total (caratheodoryDefect m E) (caratheodoryDefect m F) with hEF | hFE
    · rw [min_eq_left hEF]; linarith
    · rw [min_eq_right hFE]; linarith
  · have hmin1 : min (caratheodoryDefect m E) (caratheodoryDefect m F) ≤ caratheodoryDefect m E :=
      min_le_left _ _
    have hmin2 : min (caratheodoryDefect m E) (caratheodoryDefect m F) ≤ caratheodoryDefect m F :=
      min_le_right _ _
    linarith

end M3_AsymmetricQuasiTriangle

/-! ============================================================================
    SECTION 4 (`M4`): EXACT THREE-VENN-REGION COLLAPSE THEOREM
    ============================================================================ -/

section M4_ThreeVennRegionCollapse

variable {X : Type*}

/-- **`M4a` (Three-Venn-Region Collapse)**:
If any of the four Venn regions `E ∩ F`, `E \ F`, `F \ E`, or `(E ∪ F)ᶜ` is empty, then
the exact `K = 1` triangle inequality `Δ_m(E ∆ F) ≤ Δ_m(E) + Δ_m(F)` holds for every finite
outer measure `m`. -/
theorem caratheodoryDefect_symmDiff_le_of_empty_venn_region
    (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E F : Set X)
    (hvenn : E ∩ F = ∅ ∨ E \ F = ∅ ∨ F \ E = ∅ ∨ (E ∪ F)ᶜ = ∅) :
    caratheodoryDefect m (E ∆ F) ≤ caratheodoryDefect m E + caratheodoryDefect m F := by
  rcases hvenn with h1 | h2 | h3 | h4
  · have heq : E ∆ F = E ∪ F := by
      ext x
      have hx := Set.ext_iff.mp h1 x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and] at hx
      simp only [Set.mem_symmDiff, Set.mem_union]
      tauto
    rw [heq]
    exact caratheodoryDefect_union_le m hm E F
  · have heq : E ∆ F = (Fᶜ ∪ E)ᶜ := by
      ext x
      have hx := Set.ext_iff.mp h2 x
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not] at hx
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_union]
      tauto
    rw [heq, caratheodoryDefect_compl]
    calc caratheodoryDefect m (Fᶜ ∪ E)
        ≤ caratheodoryDefect m Fᶜ + caratheodoryDefect m E :=
          caratheodoryDefect_union_le m hm Fᶜ E
      _ = caratheodoryDefect m E + caratheodoryDefect m F := by
          rw [caratheodoryDefect_compl, add_comm]
  · have heq : E ∆ F = (Eᶜ ∪ F)ᶜ := by
      ext x
      have hx := Set.ext_iff.mp h3 x
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not] at hx
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_union]
      tauto
    rw [heq, caratheodoryDefect_compl]
    calc caratheodoryDefect m (Eᶜ ∪ F)
        ≤ caratheodoryDefect m Eᶜ + caratheodoryDefect m F :=
          caratheodoryDefect_union_le m hm Eᶜ F
      _ = caratheodoryDefect m E + caratheodoryDefect m F := by
          rw [caratheodoryDefect_compl]
  · have heq : E ∆ F = (E ∩ F)ᶜ := by
      ext x
      have hx := Set.ext_iff.mp h4 x
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false,
        not_not] at hx
      simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_inter_iff]
      tauto
    rw [heq, caratheodoryDefect_compl]
    exact caratheodoryDefect_inter_le m hm E F

/-- **`M4b` (Finite-Cardinality `|X| ≤ 3` Collapse)**:
On any finite space with `Fintype.card X ≤ 3`, at least one of the 4 Venn regions of `(E, F)` is
empty, so `Δ_m(E ∆ F) ≤ Δ_m(E) + Δ_m(F)` holds unconditionally for every finite outer measure `m`. -/
theorem caratheodoryDefect_symmDiff_le_of_card_le_three [Fintype X]
    (hcard : Fintype.card X ≤ 3) (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E F : Set X) :
    caratheodoryDefect m (E ∆ F) ≤ caratheodoryDefect m E + caratheodoryDefect m F := by
  apply caratheodoryDefect_symmDiff_le_of_empty_venn_region m hm E F
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  rcases h3 with ⟨x3, hx3⟩
  rcases h4 with ⟨x4, hx4⟩
  let g : Fin 4 → X := ![x1, x2, x3, x4]
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    · have : x1 = x2 := hij; rw [← this] at hx2; exact hx2.2 hx1.2
    · have : x1 = x3 := hij; rw [← this] at hx3; exact hx3.2 hx1.1
    · have : x1 = x4 := hij; rw [← this] at hx4; exact hx4 (Or.inl hx1.1)
    · have : x2 = x1 := hij; rw [this] at hx2; exact hx2.2 hx1.2
    · have : x2 = x3 := hij; rw [← this] at hx3; exact hx3.2 hx2.1
    · have : x2 = x4 := hij; rw [← this] at hx4; exact hx4 (Or.inl hx2.1)
    · have : x3 = x1 := hij; rw [this] at hx3; exact hx3.2 hx1.1
    · have : x3 = x2 := hij; rw [this] at hx3; exact hx3.2 hx2.1
    · have : x3 = x4 := hij; rw [← this] at hx4; exact hx4 (Or.inr hx3.1)
    · have : x4 = x1 := hij; rw [this] at hx4; exact hx4 (Or.inl hx1.1)
    · have : x4 = x2 := hij; rw [this] at hx4; exact hx4 (Or.inl hx2.1)
    · have : x4 = x3 := hij; rw [this] at hx4; exact hx4 (Or.inr hx3.1)
  have h4le : 4 ≤ Fintype.card X := by
    simpa using Fintype.card_le_of_injective g hinj
  omega

end M4_ThreeVennRegionCollapse

/-! ============================================================================
    SECTION 5 (`M5`): SUBMODULAR GLOBAL-CUT COLLAPSE & `K = 1` SUFFICIENCY
    ============================================================================ -/

section M5_SubmodularDichotomy

variable {X : Type*}

/-- Strong subadditivity (submodularity) of an outer measure:
`∀ A B, m (A ∪ B) + m (A ∩ B) ≤ m A + m B`. -/
def IsSubmodular (m : OuterMeasure X) : Prop :=
  ∀ A B : Set X, m (A ∪ B) + m (A ∩ B) ≤ m A + m B

/-- Every measure-induced outer measure `μ.toOuterMeasure` is submodular on ALL (not necessarily
measurable!) subsets `A, B : Set X`. -/
theorem measure_toOuterMeasure_isSubmodular [MeasurableSpace X] (μ : Measure X) :
    IsSubmodular μ.toOuterMeasure := by
  intro A B
  let A' := toMeasurable μ A
  let B' := toMeasurable μ B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable μ B
  have h1 : μ (A ∪ B) ≤ μ (A' ∪ B') :=
    measure_mono (Set.union_subset_union (subset_toMeasurable μ A) (subset_toMeasurable μ B))
  have h2 : μ (A ∩ B) ≤ μ (A' ∩ B') :=
    measure_mono (Set.inter_subset_inter (subset_toMeasurable μ A) (subset_toMeasurable μ B))
  calc μ.toOuterMeasure (A ∪ B) + μ.toOuterMeasure (A ∩ B)
      = μ (A ∪ B) + μ (A ∩ B) := rfl
    _ ≤ μ (A' ∪ B') + μ (A' ∩ B') := add_le_add h1 h2
    _ = μ A' + μ B' := measure_union_add_inter A' hB'
    _ = μ A + μ B := by rw [measure_toMeasurable A, measure_toMeasurable B]
    _ = μ.toOuterMeasure A + μ.toOuterMeasure B := rfl

/-- For a submodular finite outer measure `m`, `A ↦ splitDefect m A E` is monotone in `A`. -/
theorem splitDefect_mono_of_isSubmodular (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) (E : Set X) {A B : Set X} (hAB : A ⊆ B) :
    splitDefect m A E ≤ splitDefect m B E := by
  have h1_set : A ∩ (B ∩ E) = A ∩ E := by
    ext x; simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hxA, _, hxE⟩ => ⟨hxA, hxE⟩, fun ⟨hxA, hxE⟩ => ⟨hxA, hAB hxA, hxE⟩⟩
  have h2_union : (A ∪ (B ∩ E)) ∪ (B \ E) = B := by
    ext x
    constructor
    · rintro ((hx | ⟨hx, _⟩) | ⟨hx, _⟩)
      · exact hAB hx
      · exact hx
      · exact hx
    · intro hxB
      by_cases hxE : x ∈ E
      · exact Or.inl (Or.inr ⟨hxB, hxE⟩)
      · exact Or.inr ⟨hxB, hxE⟩
  have h2_inter : (A ∪ (B ∩ E)) ∩ (B \ E) = A \ E := by
    ext x
    constructor
    · rintro ⟨hxA | ⟨_, hxE⟩, _, hxnE⟩
      · exact ⟨hxA, hxnE⟩
      · exact (hxnE hxE).elim
    · rintro ⟨hxA, hxnE⟩
      exact ⟨Or.inl hxA, hAB hxA, hxnE⟩
  have hsm1 : m (A ∪ (B ∩ E)) + m (A ∩ E) ≤ m A + m (B ∩ E) := by
    simpa only [h1_set] using hsub A (B ∩ E)
  have hsm2 : m B + m (A \ E) ≤ m (A ∪ (B ∩ E)) + m (B \ E) := by
    simpa only [h2_union, h2_inter] using hsub (A ∪ (B ∩ E)) (B \ E)
  have hr1 : (m (A ∪ (B ∩ E))).toReal + (m (A ∩ E)).toReal ≤ (m A).toReal + (m (B ∩ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _),
      ← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩) hsm1
  have hr2 : (m B).toReal + (m (A \ E)).toReal ≤ (m (A ∪ (B ∩ E))).toReal + (m (B \ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _),
      ← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩) hsm2
  unfold splitDefect
  linarith

/-- Global-cut collapse for submodular finite outer measures:
`Δ_m(E) = (m E).toReal + (m Eᶜ).toReal - (m Set.univ).toReal`. -/
theorem caratheodoryDefect_eq_global_cut_of_isSubmodular (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) (E : Set X) :
    caratheodoryDefect m E = (m E).toReal + (m Eᶜ).toReal - (m Set.univ).toReal := by
  have heq : splitDefect m Set.univ E = (m E).toReal + (m Eᶜ).toReal - (m Set.univ).toReal := by
    unfold splitDefect
    simp [Set.compl_eq_univ_sdiff]
  rw [← heq]
  exact le_antisymm
    (ciSup_le fun A => splitDefect_mono_of_isSubmodular m hm hsub E (Set.subset_univ A))
    (splitDefect_le_caratheodoryDefect m hm Set.univ E)

/-- Classical inner measure `μ_*(E) := (μ Set.univ).toReal - (μ Eᶜ).toReal` of a finite measure `μ`. -/
noncomputable def innerMeasure [MeasurableSpace X] (μ : Measure X) (E : Set X) : ℝ :=
  (μ Set.univ).toReal - (μ Eᶜ).toReal

/-- For any finite measure `μ`, the Carathéodory split defect equals the outer-minus-inner gap
`μ*(E) - μ_*(E)`. -/
theorem caratheodoryDefect_measure_eq_outer_sub_inner [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) :
    caratheodoryDefect μ.toOuterMeasure E = (μ E).toReal - innerMeasure μ E := by
  have hm : μ.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  rw [caratheodoryDefect_eq_global_cut_of_isSubmodular μ.toOuterMeasure hm
    (measure_toOuterMeasure_isSubmodular μ) E]
  unfold innerMeasure
  change (μ E).toReal + (μ Eᶜ).toReal - (μ Set.univ).toReal =
    (μ E).toReal - ((μ Set.univ).toReal - (μ Eᶜ).toReal)
  ring

/-- Exact `K = 1` triangle inequality for every submodular finite outer measure `m`:
`Δ_m(E ∆ F) ≤ Δ_m(E) + Δ_m(F)`. -/
theorem caratheodoryDefect_symmDiff_le_of_isSubmodular (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) (E F : Set X) :
    caratheodoryDefect m (E ∆ F) ≤ caratheodoryDefect m E + caratheodoryDefect m F := by
  rw [caratheodoryDefect_eq_global_cut_of_isSubmodular m hm hsub (E ∆ F),
    caratheodoryDefect_eq_global_cut_of_isSubmodular m hm hsub E,
    caratheodoryDefect_eq_global_cut_of_isSubmodular m hm hsub F]
  have hu : (E ∪ Fᶜ) ∪ (Eᶜ ∪ F) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  have hi : (E ∪ Fᶜ) ∩ (Eᶜ ∪ F) = (E ∆ F)ᶜ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_symmDiff]; tauto
  have h1 : m Set.univ + m (E ∆ F)ᶜ ≤ m (E ∪ Fᶜ) + m (Eᶜ ∪ F) := by
    rw [← hu, ← hi]; exact hsub (E ∪ Fᶜ) (Eᶜ ∪ F)
  have h2 : m (E ∪ Fᶜ) + m (E \ F) ≤ m E + m Fᶜ := by
    simpa [Set.sdiff_eq] using hsub E Fᶜ
  have h3 : m (Eᶜ ∪ F) + m (F \ E) ≤ m Eᶜ + m F := by
    have hEF : Eᶜ ∩ F = F \ E := by ext x; simp; tauto
    rw [← hEF]; exact hsub Eᶜ F
  have h4 : m (E ∆ F) ≤ m (E \ F) + m (F \ E) := measure_union_le (E \ F) (F \ E)
  have toReal_add_le : ∀ {a b c d : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → c ≠ ⊤ → d ≠ ⊤ →
      a + b ≤ c + d → a.toReal + b.toReal ≤ c.toReal + d.toReal := fun ha hb hc hd hle => by
    rw [← ENNReal.toReal_add ha hb, ← ENNReal.toReal_add hc hd]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc, hd⟩) hle
  have hr1 := toReal_add_le (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)
    (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _) h1
  have hr2 := toReal_add_le (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)
    (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _) h2
  have hr3 := toReal_add_le (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)
    (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _) h3
  have hr4 : (m (E ∆ F)).toReal ≤ (m (E \ F)).toReal + (m (F \ E)).toReal := by
    rw [← ENNReal.toReal_add (outerMeasure_ne_top m hm _) (outerMeasure_ne_top m hm _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨outerMeasure_ne_top m hm _, outerMeasure_ne_top m hm _⟩) h4
  linarith

/-- Helper: symmetric-difference cancellation identity `E ∆ G = (E ∆ F) ∆ (F ∆ G)`. -/
theorem symmDiff_cancel_mid (E F G : Set X) : E ∆ G = (E ∆ F) ∆ (F ∆ G) := by
  ext x; simp only [Set.mem_symmDiff]; tauto

/-- Equivalence relation `E ≈ F ↔ m.IsCaratheodory (E ∆ F)` on `Set X` (quotienting by the
Carathéodory `σ`-algebra `C(m)`). -/
def caratheodoryRel (m : OuterMeasure X) : Setoid (Set X) where
  r E F := m.IsCaratheodory (E ∆ F)
  iseqv :=
    { refl := fun E => by simp
      symm := fun {E F} h => by rwa [symmDiff_comm]
      trans := fun {E F G} h1 h2 => by
        rw [symmDiff_cancel_mid E F G, Set.symmDiff_def]
        exact m.isCaratheodory_union (m.isCaratheodory_sdiff h1 h2) (m.isCaratheodory_sdiff h2 h1) }

/-- Invariance of `Δ_m(E ∆ F)` on `caratheodoryRel m` equivalence classes. -/
theorem caratheodoryDefect_symmDiff_congr (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {E₁ E₂ F₁ F₂ : Set X}
    (hE : (caratheodoryRel m).r E₁ E₂) (hF : (caratheodoryRel m).r F₁ F₂) :
    caratheodoryDefect m (E₁ ∆ F₁) = caratheodoryDefect m (E₂ ∆ F₂) := by
  have heq : E₁ ∆ F₁ = (E₂ ∆ F₂) ∆ ((E₁ ∆ E₂) ∆ (F₁ ∆ F₂)) := by
    ext x
    simp only [Set.mem_symmDiff]
    tauto
  have hM : m.IsCaratheodory ((E₁ ∆ E₂) ∆ (F₁ ∆ F₂)) := by
    rw [Set.symmDiff_def]
    exact m.isCaratheodory_union (m.isCaratheodory_sdiff hE hF) (m.isCaratheodory_sdiff hF hE)
  rw [heq]
  exact caratheodoryDefect_symmDiff_caratheodory m hm (E₂ ∆ F₂) _ hM

/-- Native Mathlib4 `PseudoMetricSpace (Set X)` at `p = 1` for any submodular finite outer measure. -/
@[reducible]
noncomputable def submodularPseudoMetricSpace (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) : PseudoMetricSpace (Set X) where
  dist E F := caratheodoryDefect m (E ∆ F)
  dist_self E := by simp
  dist_comm E F := by rw [symmDiff_comm]
  dist_triangle E F G := by
    rw [symmDiff_cancel_mid E F G]
    exact caratheodoryDefect_symmDiff_le_of_isSubmodular m hm hsub (E ∆ F) (F ∆ G)

/-- Native Mathlib4 `MetricSpace (Quotient (caratheodoryRel m))` at `p = 1` for any submodular
finite outer measure `m`. -/
@[reducible]
noncomputable def submodularQuotientMetricSpace (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) : MetricSpace (Quotient (caratheodoryRel m)) where
  dist := Quotient.lift₂ (fun E F => caratheodoryDefect m (E ∆ F))
    fun _ _ _ _ hE hF => caratheodoryDefect_symmDiff_congr m hm hE hF
  dist_self q := Quotient.inductionOn q fun E => by simp
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun E F => by
    change caratheodoryDefect m (E ∆ F) = caratheodoryDefect m (F ∆ E)
    rw [symmDiff_comm]
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun E F G => by
    change caratheodoryDefect m (E ∆ G) ≤
      caratheodoryDefect m (E ∆ F) + caratheodoryDefect m (F ∆ G)
    rw [symmDiff_cancel_mid E F G]
    exact caratheodoryDefect_symmDiff_le_of_isSubmodular m hm hsub (E ∆ F) (F ∆ G)
  eq_of_dist_eq_zero {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun E F hdist => by
    apply Quotient.sound
    exact (caratheodoryDefect_eq_zero_iff m hm (E ∆ F)).mp hdist

theorem submodularPseudoMetricSpace_dist (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) (E F : Set X) :
    @dist (Set X) (submodularPseudoMetricSpace m hm hsub).toDist E F =
      caratheodoryDefect m (E ∆ F) := rfl

theorem submodularQuotientMetricSpace_dist (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    (hsub : IsSubmodular m) (E F : Set X) :
    @dist (Quotient (caratheodoryRel m)) (submodularQuotientMetricSpace m hm hsub).toDist
      (Quotient.mk (caratheodoryRel m) E) (Quotient.mk (caratheodoryRel m) F) =
      caratheodoryDefect m (E ∆ F) := rfl

end M5_SubmodularDichotomy

/-! ============================================================================
    SECTION 6 (`M6`): REAL-ANALYTIC CONCAVE-BARRIER LEMMA FOR `p* = log 2 / log 3`
    ============================================================================ -/

section M6_ConcaveBarrier

/-- Helper: `Real.log 2 / Real.log 3 < 1`. -/
theorem log_two_div_log_three_lt_one : Real.log 2 / Real.log 3 < 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_one hlog3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Helper: `0 < Real.log 2 / Real.log 3`. -/
theorem log_two_div_log_three_pos : 0 < Real.log 2 / Real.log 3 :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Core 1-variable barrier on `[0, 1]`: for `0 < p ≤ log 2 / log 3` and `t ∈ [0, 1]`,
`(1 + 2 * t) ^ p ≤ 1 + t ^ p`, proved via `HasDerivAt` and mean-value monotonicity on
`[0, t₀]` and `[t₀, 1]` around the split point `t₀ := min (1 / (2^(1/(1-p)) - 2)) 1`. -/
theorem one_add_two_mul_rpow_le {p t : ℝ}
    (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + 2 * t) ^ p ≤ 1 + t ^ p := by
  have hp1 : p < 1 := lt_of_le_of_lt hp log_two_div_log_three_lt_one
  have h1mp : 0 < 1 - p := by linarith
  let f : ℝ → ℝ := fun x => 1 + x ^ p - (1 + 2 * x) ^ p
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) := continuousOn_const
    have h2 : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc 0 1) :=
      (Real.continuous_rpow_const hp0.le).continuousOn
    have h3 : ContinuousOn (fun x : ℝ => (1 + 2 * x) ^ p) (Set.Icc 0 1) :=
      ((Real.continuous_rpow_const hp0.le).comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    exact (h1.add h2).sub h3
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (p * x ^ (p - 1) - 2 * p * (1 + 2 * x) ^ (p - 1)) x := by
    intro x ⟨hx0, _⟩
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    have h2 : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))
    have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x := by
      have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
      simpa [mul_one] using h
    have hpos : 1 + 2 * x ≠ 0 := by linarith
    have h3 : HasDerivAt (fun y : ℝ => (1 + 2 * y) ^ p) (2 * p * (1 + 2 * x) ^ (p - 1)) x :=
      hlin.rpow_const (Or.inl hpos)
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    ring
  have hf0 : f 0 = 0 := by
    simp [f, Real.zero_rpow (ne_of_gt hp0)]
  have hf1 : 0 ≤ f 1 := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hmul : p * Real.log 3 ≤ Real.log 2 := (le_div_iff₀ hlog3).mp hp
    have h3p : (3 : ℝ) ^ p ≤ 2 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
      calc Real.exp (p * Real.log 3) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hmul
        _ = 2 := Real.exp_log (by norm_num)
    have : f 1 = 2 - (3 : ℝ) ^ p := by
      simp only [f, Real.one_rpow]
      norm_num
    linarith
  have h1div : 1 < 1 / (1 - p) := by
    rw [one_lt_div h1mp]; linarith
  have h2pow : (2 : ℝ) < 2 ^ (1 / (1 - p)) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < 2 ^ (1 / (1 - p)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1div
  let c : ℝ := 2 ^ (1 / (1 - p)) - 2
  have hc_pos : 0 < c := by linarith
  let t₀ : ℝ := min (1 / c) 1
  have ht₀_pos : 0 < t₀ := lt_min (one_div_pos.mpr hc_pos) zero_lt_one
  have ht₀_le1 : t₀ ≤ 1 := min_le_right _ _
  have hderiv_sign : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (x ≤ 1 / c → 0 ≤ p * x ^ (p - 1) - 2 * p * (1 + 2 * x) ^ (p - 1)) ∧
      (1 / c ≤ x → p * x ^ (p - 1) - 2 * p * (1 + 2 * x) ^ (p - 1) ≤ 0) := by
    intro x ⟨hx0, _⟩
    have hx12 : 0 < 1 + 2 * x := by linarith
    have hrew : p * x ^ (p - 1) - 2 * p * (1 + 2 * x) ^ (p - 1) =
        p * (1 + 2 * x) ^ (p - 1) * (((1 + 2 * x) / x) ^ (1 - p) - 2) := by
      have hdiv : ((1 + 2 * x) / x) ^ (1 - p) = (1 + 2 * x) ^ (1 - p) / x ^ (1 - p) :=
        Real.div_rpow hx12.le hx0.le (1 - p)
      have hneg1 : (1 + 2 * x) ^ (p - 1) * (1 + 2 * x) ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hx12]; simp
      have hneg2 : x ^ (p - 1) = (x ^ (1 - p))⁻¹ := by
        rw [← Real.rpow_neg hx0.le]; congr 1; ring
      rw [hdiv, mul_sub, div_eq_mul_inv, ← mul_assoc, mul_assoc p, hneg1, mul_one, ← hneg2]
      ring
    have hfac_pos : 0 < p * (1 + 2 * x) ^ (p - 1) :=
      mul_pos hp0 (Real.rpow_pos_of_pos hx12 _)
    have hbase : (1 + 2 * x) / x = 1 / x + 2 := by
      field_simp [ne_of_gt hx0]
    have h2pow_eq : (2 ^ (1 / (1 - p))) ^ (1 - p) = (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt h1mp),
        Real.rpow_one]
    constructor
    · intro hxle
      rw [hrew]
      apply mul_nonneg hfac_pos.le
      have h1x : c ≤ 1 / x := by
        rw [le_div_iff₀ hx0]
        have := (le_div_iff₀ hc_pos).mp hxle
        linarith
      have hge : 2 ^ (1 / (1 - p)) ≤ (1 + 2 * x) / x := by
        rw [hbase]; dsimp only [c] at h1x; linarith
      have hrp : (2 : ℝ) ≤ ((1 + 2 * x) / x) ^ (1 - p) :=
        calc (2 : ℝ) = (2 ^ (1 / (1 - p))) ^ (1 - p) := h2pow_eq.symm
          _ ≤ ((1 + 2 * x) / x) ^ (1 - p) := Real.rpow_le_rpow (by positivity) hge h1mp.le
      linarith
    · intro hxge
      rw [hrew]
      have hle0 : ((1 + 2 * x) / x) ^ (1 - p) - 2 ≤ 0 := by
        have h1x : 1 / x ≤ c := by
          rw [div_le_iff₀ hx0]
          have := (div_le_iff₀ hc_pos).mp hxge
          linarith
        have hle : (1 + 2 * x) / x ≤ 2 ^ (1 / (1 - p)) := by
          rw [hbase]; dsimp only [c] at h1x; linarith
        have hrp : ((1 + 2 * x) / x) ^ (1 - p) ≤ (2 : ℝ) :=
          calc ((1 + 2 * x) / x) ^ (1 - p) ≤ (2 ^ (1 / (1 - p))) ^ (1 - p) :=
                Real.rpow_le_rpow (div_nonneg hx12.le hx0.le) hle h1mp.le
            _ = 2 := h2pow_eq
        linarith
      nlinarith
  have hmono : MonotoneOn f (Set.Icc 0 t₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
    · exact hf_cont.mono (Set.Icc_subset_Icc_right ht₀_le1)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hf_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht₀_le1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hx.2 ht₀_le1⟩
      rw [(hf_deriv x hmem).deriv]
      exact (hderiv_sign x hmem).1 (le_trans hx.2.le (min_le_left _ _))
  have hanti : AntitoneOn f (Set.Icc t₀ 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1)
    · exact hf_cont.mono (Set.Icc_subset_Icc_left ht₀_pos.le)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hf_deriv x ⟨lt_trans ht₀_pos hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_pos hx.1, hx.2⟩
      rw [(hf_deriv x hmem).deriv]
      have ht0_eq : t₀ = 1 / c := by
        have hlt1 : t₀ < 1 := lt_trans hx.1 hx.2
        exact min_eq_left (by
          by_contra h
          push Not at h
          have : t₀ = 1 := min_eq_right h.le
          linarith)
      exact (hderiv_sign x hmem).2 (by rw [← ht0_eq]; exact hx.1.le)
  have hf_nonneg : 0 ≤ f t := by
    rcases le_total t t₀ with hle | hge
    · rw [← hf0]
      exact hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht0, hle⟩ ht0
    · exact le_trans hf1 (hanti ⟨hge, ht1⟩ ⟨ht₀_le1, le_rfl⟩ ht1)
  dsimp only [f] at hf_nonneg
  linarith

/-- **`M6` (Real-Analytic Concave-Barrier Lemma for `p* = log 2 / log 3`)**:
For all `0 < p ≤ Real.log 2 / Real.log 3` and all `0 ≤ b ≤ a`,
`(a + 2 * b) ^ p ≤ a ^ p + b ^ p`. -/
theorem concave_barrier_log3_2 {p a b : ℝ}
    (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    (a + 2 * b) ^ p ≤ a ^ p + b ^ p := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
    simp [ha0, hb0, Real.zero_rpow (ne_of_gt hp0)]
  · have ha_pos : 0 < a := lt_of_le_of_ne (le_trans hb hba) (Ne.symm ha0)
    have h1 := one_add_two_mul_rpow_le hp0 hp (div_nonneg hb ha_pos.le)
      ((div_le_one ha_pos).mpr hba)
    have hap_pos : 0 ≤ a ^ p := Real.rpow_nonneg ha_pos.le p
    have hmul := mul_le_mul_of_nonneg_left h1 hap_pos
    have hlhs : a ^ p * (1 + 2 * (b / a)) ^ p = (a + 2 * b) ^ p := by
      rw [← Real.mul_rpow ha_pos.le (by positivity)]
      congr 1
      field_simp [ne_of_gt ha_pos]
    have hrhs : a ^ p * (1 + (b / a) ^ p) = a ^ p + b ^ p := by
      rw [mul_add, mul_one, ← Real.mul_rpow ha_pos.le (div_nonneg hb ha_pos.le),
        mul_div_cancel₀ _ (ne_of_gt ha_pos)]
    linarith

end M6_ConcaveBarrier

/-! ============================================================================
    SECTION 7 (`M7`): UNIVERSAL SNOWFLAKE `PseudoMetricSpace` & QUOTIENT
    `MetricSpace` FOR `0 < p ≤ log 2 / log 3`
    ============================================================================ -/

section M7_SnowflakeMetrization

variable {X : Type*}

/-- Snowflake Carathéodory split-defect distance `d_Δ^p(E, F) := (Δ_m(E ∆ F)) ^ p`. -/
noncomputable def snowflakeDist (m : OuterMeasure X) (p : ℝ) (E F : Set X) : ℝ :=
  (caratheodoryDefect m (E ∆ F)) ^ p

theorem snowflakeDist_triangle (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) (E F G : Set X) :
    snowflakeDist m p E G ≤ snowflakeDist m p E F + snowflakeDist m p F G := by
  unfold snowflakeDist
  rw [symmDiff_cancel_mid E F G]
  set x := caratheodoryDefect m (E ∆ F)
  set y := caratheodoryDefect m (F ∆ G)
  have hx : 0 ≤ x := caratheodoryDefect_nonneg m hm _
  have hy : 0 ≤ y := caratheodoryDefect_nonneg m hm _
  have hasym := (caratheodoryDefect_asymmetric_quasi_triangle m hm (E ∆ F) (F ∆ G)).1
  have hnonneg : 0 ≤ caratheodoryDefect m ((E ∆ F) ∆ (F ∆ G)) :=
    caratheodoryDefect_nonneg m hm _
  rcases le_total y x with hyx | hxy
  · have hbound : caratheodoryDefect m ((E ∆ F) ∆ (F ∆ G)) ≤ x + 2 * y := by
      rw [min_eq_right hyx] at hasym; linarith
    calc (caratheodoryDefect m ((E ∆ F) ∆ (F ∆ G))) ^ p
        ≤ (x + 2 * y) ^ p := Real.rpow_le_rpow hnonneg hbound hp0.le
      _ ≤ x ^ p + y ^ p := concave_barrier_log3_2 hp0 hp hy hyx
  · have hbound : caratheodoryDefect m ((E ∆ F) ∆ (F ∆ G)) ≤ y + 2 * x := by
      rw [min_eq_left hxy] at hasym; linarith
    calc (caratheodoryDefect m ((E ∆ F) ∆ (F ∆ G))) ^ p
        ≤ (y + 2 * x) ^ p := Real.rpow_le_rpow hnonneg hbound hp0.le
      _ ≤ y ^ p + x ^ p := concave_barrier_log3_2 hp0 hp hx hxy
      _ = x ^ p + y ^ p := add_comm _ _

/-- **`M7a` (Universal Snowflake `PseudoMetricSpace (Set X)`)**:
For EVERY finite outer measure `m` and EVERY `0 < p ≤ Real.log 2 / Real.log 3`,
`d(E, F) = (Δ_m(E ∆ F)) ^ p` defines a genuine Mathlib4 `PseudoMetricSpace (Set X)` without
infimal chains. -/
@[reducible]
noncomputable def snowflakePseudoMetricSpace (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) :
    PseudoMetricSpace (Set X) where
  dist := snowflakeDist m p
  dist_self E := by
    simp [snowflakeDist, Real.zero_rpow (ne_of_gt hp0)]
  dist_comm E F := by
    simp [snowflakeDist, symmDiff_comm]
  dist_triangle := snowflakeDist_triangle m hm hp0 hp

/-- **`M7b` (Universal Snowflake Quotient `MetricSpace (Quotient (caratheodoryRel m))`)**:
Quotienting `Set X` by the Carathéodory `σ`-algebra `C(m)` yields a genuine Mathlib4
`MetricSpace` for EVERY finite outer measure `m` and EVERY `0 < p ≤ Real.log 2 / Real.log 3`. -/
@[reducible]
noncomputable def snowflakeQuotientMetricSpace (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) :
    MetricSpace (Quotient (caratheodoryRel m)) where
  dist := Quotient.lift₂ (snowflakeDist m p) fun _ _ _ _ hE hF => by
    simp only [snowflakeDist, caratheodoryDefect_symmDiff_congr m hm hE hF]
  dist_self q := Quotient.inductionOn q fun E => by
    simp [snowflakeDist, Real.zero_rpow (ne_of_gt hp0)]
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun E F => by
    change snowflakeDist m p E F = snowflakeDist m p F E
    simp [snowflakeDist, symmDiff_comm]
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun E F G =>
    snowflakeDist_triangle m hm hp0 hp E F G
  eq_of_dist_eq_zero {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun E F hdist => by
    apply Quotient.sound
    have hnonneg : 0 ≤ caratheodoryDefect m (E ∆ F) := caratheodoryDefect_nonneg m hm _
    have hzero : caratheodoryDefect m (E ∆ F) = 0 := by
      by_contra hne
      have hpos : 0 < caratheodoryDefect m (E ∆ F) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      have hrpos : 0 < (caratheodoryDefect m (E ∆ F)) ^ p := Real.rpow_pos_of_pos hpos p
      exact ne_of_gt hrpos hdist
    exact (caratheodoryDefect_eq_zero_iff m hm (E ∆ F)).mp hzero

theorem snowflakePseudoMetricSpace_dist (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) (E F : Set X) :
    @dist (Set X) (snowflakePseudoMetricSpace m hm hp0 hp).toDist E F =
      (caratheodoryDefect m (E ∆ F)) ^ p := rfl

theorem snowflakeQuotientMetricSpace_dist (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) (E F : Set X) :
    @dist (Quotient (caratheodoryRel m)) (snowflakeQuotientMetricSpace m hm hp0 hp).toDist
      (Quotient.mk (caratheodoryRel m) E) (Quotient.mk (caratheodoryRel m) F) =
      (caratheodoryDefect m (E ∆ F)) ^ p := rfl

end M7_SnowflakeMetrization

/-! ============================================================================
    SECTION 9 (`M9`): STRUCTURAL FUNCTORIALITY (PROVED BEFORE `M8` SO `M8` CAN
    COMPOSE HOMOGENEITY + SUM DIRECTLY FOR THE COMPLETE ASYMMETRIC CONE!)
    ============================================================================ -/

section M9_Functoriality

variable {X Y : Type*}

/-- **`M9a` (Positive Homogeneity)**: For every `c : ℝ≥0` and finite outer measure `m`,
`Δ_{c • m}(E) = (c : ℝ) * Δ_m(E)`. -/
theorem caratheodoryDefect_smul (c : ℝ≥0) (m : OuterMeasure X) (hm : m Set.univ ≠ ⊤) (E : Set X) :
    caratheodoryDefect ((c : ℝ≥0∞) • m) E = (c : ℝ) * caratheodoryDefect m E := by
  have hcm : ((c : ℝ≥0∞) • m) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hm
  have hpt : ∀ A : Set X,
      splitDefect ((c : ℝ≥0∞) • m) A E = (c : ℝ) * splitDefect m A E := by
    intro A
    unfold splitDefect
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    ring
  by_cases hc : c = 0
  · subst hc
    simp only [caratheodoryDefect, hpt, NNReal.coe_zero, zero_mul, ciSup_const]
  · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun A => ?_
      rw [hpt A]
      exact mul_le_mul_of_nonneg_left (splitDefect_le_caratheodoryDefect m hm A E) hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine ciSup_le fun A => ?_
      rw [le_div_iff₀' hc_pos, ← hpt A]
      exact splitDefect_le_caratheodoryDefect ((c : ℝ≥0∞) • m) hcm A E

/-- **`M9b` (Outer-Measure Sum Subadditivity)**:
`Δ_{m₁ + m₂}(E) ≤ Δ_{m₁}(E) + Δ_{m₂}(E)`. -/
theorem caratheodoryDefect_add_le (m₁ m₂ : OuterMeasure X)
    (hm₁ : m₁ Set.univ ≠ ⊤) (hm₂ : m₂ Set.univ ≠ ⊤) (E : Set X) :
    caratheodoryDefect (m₁ + m₂) E ≤ caratheodoryDefect m₁ E + caratheodoryDefect m₂ E := by
  refine ciSup_le fun A => ?_
  have hsplit : splitDefect (m₁ + m₂) A E = splitDefect m₁ A E + splitDefect m₂ A E := by
    unfold splitDefect
    simp only [add_apply,
      ENNReal.toReal_add (outerMeasure_ne_top m₁ hm₁ _) (outerMeasure_ne_top m₂ hm₂ _)]
    ring
  rw [hsplit]
  exact add_le_add (splitDefect_le_caratheodoryDefect m₁ hm₁ A E)
    (splitDefect_le_caratheodoryDefect m₂ hm₂ A E)

/-- Direct sum of two outer measures on `X ⊕ Y`:
`(m₁ ⊕ m₂)(S) := m₁ (Sum.inl ⁻¹' S) + m₂ (Sum.inr ⁻¹' S)`. -/
noncomputable def directSumOuterMeasure (m₁ : OuterMeasure X) (m₂ : OuterMeasure Y) :
    OuterMeasure (X ⊕ Y) :=
  m₁.map Sum.inl + m₂.map Sum.inr

/-- **`M9c` (Direct-Sum Additivity on `X ⊕ Y`)**:
`Δ_{m₁ ⊕ m₂}(E) = Δ_{m₁}(Sum.inl ⁻¹' E) + Δ_{m₂}(Sum.inr ⁻¹' E)`. -/
theorem caratheodoryDefect_directSum (m₁ : OuterMeasure X) (m₂ : OuterMeasure Y)
    (hm₁ : m₁ Set.univ ≠ ⊤) (hm₂ : m₂ Set.univ ≠ ⊤) (E : Set (X ⊕ Y)) :
    caratheodoryDefect (directSumOuterMeasure m₁ m₂) E =
      caratheodoryDefect m₁ (Sum.inl ⁻¹' E) + caratheodoryDefect m₂ (Sum.inr ⁻¹' E) := by
  have hm : directSumOuterMeasure m₁ m₂ Set.univ ≠ ⊤ := by
    change m₁ (Sum.inl ⁻¹' Set.univ) + m₂ (Sum.inr ⁻¹' Set.univ) ≠ ⊤
    simp [hm₁, hm₂]
  have hpt : ∀ A : Set (X ⊕ Y),
      splitDefect (directSumOuterMeasure m₁ m₂) A E =
        splitDefect m₁ (Sum.inl ⁻¹' A) (Sum.inl ⁻¹' E) +
        splitDefect m₂ (Sum.inr ⁻¹' A) (Sum.inr ⁻¹' E) := by
    intro A
    unfold splitDefect directSumOuterMeasure
    simp only [add_apply, OuterMeasure.map_apply,
      Set.preimage_inter, Set.preimage_sdiff,
      ENNReal.toReal_add (outerMeasure_ne_top m₁ hm₁ _) (outerMeasure_ne_top m₂ hm₂ _)]
    ring
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A => ?_
    rw [hpt A]
    exact add_le_add (splitDefect_le_caratheodoryDefect m₁ hm₁ _ _)
      (splitDefect_le_caratheodoryDefect m₂ hm₂ _ _)
  · have hbound : ∀ A₁ : Set X, ∀ A₂ : Set Y,
        splitDefect m₁ A₁ (Sum.inl ⁻¹' E) + splitDefect m₂ A₂ (Sum.inr ⁻¹' E) ≤
          caratheodoryDefect (directSumOuterMeasure m₁ m₂) E := by
      intro A₁ A₂
      let A : Set (X ⊕ Y) := (Sum.inl '' A₁) ∪ (Sum.inr '' A₂)
      have hL : Sum.inl ⁻¹' A = A₁ := by
        ext x; simp [A]
      have hR : Sum.inr ⁻¹' A = A₂ := by
        ext y; simp [A]
      rw [← hL, ← hR, ← hpt A]
      exact splitDefect_le_caratheodoryDefect (directSumOuterMeasure m₁ m₂) hm A E
    have h1 : caratheodoryDefect m₁ (Sum.inl ⁻¹' E) ≤
        caratheodoryDefect (directSumOuterMeasure m₁ m₂) E -
          caratheodoryDefect m₂ (Sum.inr ⁻¹' E) := by
      refine ciSup_le fun A₁ => ?_
      rw [le_sub_iff_add_le]
      have h2 : caratheodoryDefect m₂ (Sum.inr ⁻¹' E) ≤
          caratheodoryDefect (directSumOuterMeasure m₁ m₂) E -
            splitDefect m₁ A₁ (Sum.inl ⁻¹' E) := by
        refine ciSup_le fun A₂ => ?_
        rw [le_sub_iff_add_le, add_comm]
        exact hbound A₁ A₂
      linarith
    linarith

/-- Pointwise pullback identity: `splitDefect (m.comap f) A (f ⁻¹' E) = splitDefect m (f '' A) E`. -/
theorem splitDefect_comap (m : OuterMeasure Y) (f : X → Y) (A : Set X) (E : Set Y) :
    splitDefect (m.comap f) A (f ⁻¹' E) = splitDefect m (f '' A) E := by
  have h1 : f '' (A ∩ f ⁻¹' E) = (f '' A) ∩ E := Set.image_inter_preimage f A E
  have h2 : f '' (A \ f ⁻¹' E) = (f '' A) \ E := by
    change f '' (A ∩ f ⁻¹' Eᶜ) = (f '' A) ∩ Eᶜ
    exact Set.image_inter_preimage f A Eᶜ
  unfold splitDefect
  simp only [OuterMeasure.comap_apply, h1, h2]

/-- **`M9d` (Pullback Inequality & Surjective Equality)**:
For any `f : X → Y` and finite outer measure `m` on `Y`,
`Δ_{m.comap f}(f ⁻¹' E) ≤ Δ_m(E)`, with equality whenever `Function.Surjective f`. -/
theorem caratheodoryDefect_comap_le (m : OuterMeasure Y) (hm : m Set.univ ≠ ⊤)
    (f : X → Y) (E : Set Y) :
    caratheodoryDefect (m.comap f) (f ⁻¹' E) ≤ caratheodoryDefect m E := by
  refine ciSup_le fun A => ?_
  rw [splitDefect_comap]
  exact splitDefect_le_caratheodoryDefect m hm (f '' A) E

theorem caratheodoryDefect_comap_eq_of_surjective (m : OuterMeasure Y) (hm : m Set.univ ≠ ⊤)
    {f : X → Y} (hf : Function.Surjective f) (E : Set Y) :
    caratheodoryDefect (m.comap f) (f ⁻¹' E) = caratheodoryDefect m E := by
  have hmf : (m.comap f) Set.univ ≠ ⊤ := by
    rw [OuterMeasure.comap_apply]
    exact outerMeasure_ne_top m hm _
  refine le_antisymm (caratheodoryDefect_comap_le m hm f E) ?_
  refine ciSup_le fun B => ?_
  have hB : f '' (f ⁻¹' B) = B := Set.image_preimage_eq B hf
  rw [← hB, ← splitDefect_comap m f (f ⁻¹' B) E]
  exact splitDefect_le_caratheodoryDefect (m.comap f) hmf (f ⁻¹' B) (f ⁻¹' E)

end M9_Functoriality

/-! ============================================================================
    SECTION 8 (`M8`): COMPLETE ASYMMETRIC CONE ON `Fin 4`, NONATOMIC `[0, 4)`
    4-MEASURE SUPREMUM REALIZATION & SHARP FAILURE FOR ALL `p > log 2 / log 3`
    ============================================================================ -/

section M8_SharpWitnesses

/-- Helper: evaluation of a finite sum of outer measures on a set. -/
theorem outerMeasure_finset_sum_apply {X ι : Type*} (s : Finset ι)
    (f : ι → OuterMeasure X) (A : Set X) :
    (∑ j ∈ s, f j) A = ∑ j ∈ s, f j A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Helper: `max a b ≠ ⊤` in `ℝ≥0∞` whenever `a ≠ ⊤` and `b ≠ ⊤`. -/
theorem ennreal_max_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a ⊔ b ≠ ⊤ := by
  rcases le_total a b with h | h
  · simpa [sup_eq_right.mpr h] using hb
  · simpa [sup_eq_left.mpr h] using ha

/-- Shared 4-weight linear inequality on `[0, 1]⁴`:
for the four weight vectors `(1,2,2,0)`, `(0,2,2,1)`, `(2,1,0,2)`, `(2,0,1,2)`,
the `{0,1}`-vs.-`{2,3}` split excess is at most `1` for EVERY `(x₀, x₁, x₂, x₃) ∈ [0, 1]⁴`. -/
theorem four_weight_split_le_one {x0 x1 x2 x3 : ℝ}
    (h0l : 0 ≤ x0) (h0u : x0 ≤ 1)
    (h1l : 0 ≤ x1) (h1u : x1 ≤ 1)
    (h2l : 0 ≤ x2) (h2u : x2 ≤ 1)
    (h3l : 0 ≤ x3) (h3u : x3 ≤ 1) :
    max (max (x0 + 2 * x1) (2 * x1)) (max (2 * x0 + x1) (2 * x0)) +
      max (max (2 * x2) (2 * x2 + x3)) (max (2 * x3) (x2 + 2 * x3)) -
      max (max (x0 + 2 * x1 + 2 * x2) (2 * x1 + 2 * x2 + x3))
          (max (2 * x0 + x1 + 2 * x3) (2 * x0 + x2 + 2 * x3)) ≤ 1 := by
  set L1 := x0 + 2 * x1 + 2 * x2
  set L2 := 2 * x1 + 2 * x2 + x3
  set L3 := 2 * x0 + x1 + 2 * x3
  set L4 := 2 * x0 + x2 + 2 * x3
  set M := max (max L1 L2) (max L3 L4)
  have hL1 : L1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL2 : L2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL3 : L3 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL4 : L4 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA : max (max (x0 + 2 * x1) (2 * x1)) (max (2 * x0 + x1) (2 * x0)) ≤
      max (x0 + 2 * x1) (2 * x0 + x1) := by
    apply max_le
    · apply max_le
      · exact le_max_left _ _
      · exact le_trans (by linarith) (le_max_left _ _)
    · apply max_le
      · exact le_max_right _ _
      · exact le_trans (by linarith) (le_max_right _ _)
  have hB : max (max (2 * x2) (2 * x2 + x3)) (max (2 * x3) (x2 + 2 * x3)) ≤
      max (2 * x2 + x3) (x2 + 2 * x3) := by
    apply max_le
    · apply max_le
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_max_left _ _
    · apply max_le
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact le_max_right _ _
  have hAB : max (x0 + 2 * x1) (2 * x0 + x1) + max (2 * x2 + x3) (x2 + 2 * x3) ≤ M + 1 := by
    rcases le_total (x0 + 2 * x1) (2 * x0 + x1) with h1 | h1 <;>
    rcases le_total (2 * x2 + x3) (x2 + 2 * x3) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith
  linarith

/-- Helper: evaluation of a finite sum of measures on a set. -/
theorem measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (f : ι → Measure X) (A : Set X) :
    (∑ j ∈ s, f j) A = ∑ j ∈ s, f j A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- The 4-measure weight matrix on `Fin 4`:
`w 0 = (1,2,2,0)`, `w 1 = (0,2,2,1)`, `w 2 = (2,1,0,2)`, `w 3 = (2,0,1,2)`. -/
def fourWeights : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2

/-- The 4-measure supremum outer measure on `Fin 4` attaining `(Δ(E), Δ(F), Δ(E ∆ F)) = (1, 1, 3)`
for `E = {0, 1}`, `F = {0, 2}`. -/
noncomputable def witnessFin4Base : OuterMeasure (Fin 4) :=
  ⨆ i : Fin 4, ∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • OuterMeasure.dirac j

/-- Helper outer measure on `Fin 4` with `Δ(E) = 1`, `Δ(F) = 0`, `Δ(E ∆ F) = 1` for
`E = {0, 1}`, `F = {0, 2}`: `m_E := dirac 1 ⊔ dirac 3`. -/
noncomputable def witnessFin4Edge : OuterMeasure (Fin 4) :=
  OuterMeasure.dirac (1 : Fin 4) ⊔ OuterMeasure.dirac (3 : Fin 4)

/-- Real indicator function on `Fin 4`. -/
noncomputable def indFin4 (S : Set (Fin 4)) (j : Fin 4) : ℝ :=
  if j ∈ S then 1 else 0

/-- Real-valued formula for `witnessFin4Base S` in terms of `indFin4 S`. -/
theorem witnessFin4Base_toReal (S : Set (Fin 4)) :
    (witnessFin4Base S).toReal =
      max (max (indFin4 S 0 + 2 * indFin4 S 1 + 2 * indFin4 S 2)
               (2 * indFin4 S 1 + 2 * indFin4 S 2 + indFin4 S 3))
          (max (2 * indFin4 S 0 + indFin4 S 1 + 2 * indFin4 S 3)
               (2 * indFin4 S 0 + indFin4 S 2 + 2 * indFin4 S 3)) := by
  have hind : ∀ (j : Fin 4), (OuterMeasure.dirac j S).toReal = indFin4 S j := by
    intro j
    by_cases hj : j ∈ S <;> simp [OuterMeasure.dirac_apply, Set.indicator, hj, indFin4]
  have hfin_i : ∀ i : Fin 4,
      (∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • OuterMeasure.dirac j) S ≠ ⊤ := by
    intro i
    rw [outerMeasure_finset_sum_apply]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (lt_of_le_of_lt (by by_cases hj : j ∈ S <;> simp [OuterMeasure.dirac_apply, hj])
        ENNReal.one_lt_top)
  have hterm : ∀ i : Fin 4,
      ((∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • OuterMeasure.dirac j) S).toReal =
        ∑ j : Fin 4, (fourWeights i j : ℝ) * indFin4 S j := by
    intro i
    rw [outerMeasure_finset_sum_apply]
    rw [ENNReal.toReal_sum (fun j _ => by
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (by by_cases hj : j ∈ S <;> simp [OuterMeasure.dirac_apply, hj]))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hind j]
  let g : Fin 4 → ℝ≥0∞ := fun i =>
    (∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • OuterMeasure.dirac j) S
  have hsup : witnessFin4Base S = (g 0 ⊔ g 1) ⊔ (g 2 ⊔ g 3) := by
    rw [witnessFin4Base, OuterMeasure.iSup_apply]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_right le_sup_left
      · exact le_trans le_sup_left le_sup_right
      · exact le_trans le_sup_right le_sup_right
    · exact sup_le (sup_le (le_iSup g 0) (le_iSup g 1)) (sup_le (le_iSup g 2) (le_iSup g 3))
  rw [hsup,
    ENNReal.toReal_max (ennreal_max_ne_top (hfin_i 0) (hfin_i 1))
      (ennreal_max_ne_top (hfin_i 2) (hfin_i 3)),
    ENNReal.toReal_max (hfin_i 0) (hfin_i 1),
    ENNReal.toReal_max (hfin_i 2) (hfin_i 3),
    hterm 0, hterm 1, hterm 2, hterm 3]
  simp only [Fin.sum_univ_four, fourWeights, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul, add_zero, zero_add]

theorem witnessFin4Base_ne_top : witnessFin4Base Set.univ ≠ ⊤ := by
  rw [witnessFin4Base, OuterMeasure.iSup_apply]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun i => ?_) (show (8 : ℝ≥0∞) < ⊤ by norm_num))
  rw [outerMeasure_finset_sum_apply]
  have h1 : ∀ j : Fin 4, ((fourWeights i j : ℝ≥0∞) • OuterMeasure.dirac j) Set.univ =
      (fourWeights i j : ℝ≥0∞) := fun j => by
    simp [smul_apply, OuterMeasure.dirac_apply]
  simp only [h1]
  fin_cases i <;> simp [Fin.sum_univ_four, fourWeights] <;> norm_num

theorem witnessFin4Base_defects :
    let E : Set (Fin 4) := {0, 1}
    let F : Set (Fin 4) := {0, 2}
    caratheodoryDefect witnessFin4Base E = 1 ∧
    caratheodoryDefect witnessFin4Base F = 1 ∧
    caratheodoryDefect witnessFin4Base (E ∆ F) = 3 := by
  intro E F
  have hE_le : caratheodoryDefect witnessFin4Base E ≤ 1 := by
    refine ciSup_le fun A => ?_
    have hmemE : ∀ j : Fin 4, indFin4 (A ∩ E) j =
        if j = 0 ∨ j = 1 then indFin4 A j else 0 := by
      intro j; fin_cases j <;> simp [indFin4, E]
    have hmemEc : ∀ j : Fin 4, indFin4 (A \ E) j =
        if j = 2 ∨ j = 3 then indFin4 A j else 0 := by
      intro j; fin_cases j <;> simp [indFin4, E]
    unfold splitDefect
    rw [witnessFin4Base_toReal (A ∩ E), witnessFin4Base_toReal (A \ E), witnessFin4Base_toReal A]
    simp only [hmemE, hmemEc]
    have hx : ∀ j : Fin 4, 0 ≤ indFin4 A j ∧ indFin4 A j ≤ 1 := fun j => by
      by_cases h : j ∈ A <;> simp [indFin4, h]
    simpa using four_weight_split_le_one (hx 0).1 (hx 0).2 (hx 1).1 (hx 1).2
      (hx 2).1 (hx 2).2 (hx 3).1 (hx 3).2
  have hF_le : caratheodoryDefect witnessFin4Base F ≤ 1 := by
    refine ciSup_le fun A => ?_
    have hmemF : ∀ j : Fin 4, indFin4 (A ∩ F) j =
        if j = 0 ∨ j = 2 then indFin4 A j else 0 := by
      intro j; fin_cases j <;> simp [indFin4, F]
    have hmemFc : ∀ j : Fin 4, indFin4 (A \ F) j =
        if j = 1 ∨ j = 3 then indFin4 A j else 0 := by
      intro j; fin_cases j <;> simp [indFin4, F]
    unfold splitDefect
    rw [witnessFin4Base_toReal (A ∩ F), witnessFin4Base_toReal (A \ F), witnessFin4Base_toReal A]
    simp only [hmemF, hmemFc]
    have hx : ∀ j : Fin 4, 0 ≤ indFin4 A j ∧ indFin4 A j ≤ 1 := fun j => by
      by_cases h : j ∈ A <;> simp [indFin4, h]
    set x0 := indFin4 A 0
    set x1 := indFin4 A 1
    set x2 := indFin4 A 2
    set x3 := indFin4 A 3
    have hswap := four_weight_split_le_one (hx 0).1 (hx 0).2 (hx 2).1 (hx 2).2
      (hx 1).1 (hx 1).2 (hx 3).1 (hx 3).2
    have hm1 : max (max (x0 + 2 * x2) (2 * x2)) (max (2 * x0) (2 * x0 + x2)) =
        max (max (x0 + 2 * x2) (2 * x2)) (max (2 * x0 + x2) (2 * x0)) := by
      rw [max_comm (2 * x0) (2 * x0 + x2)]
    have hm2 : max (max (2 * x1) (2 * x1 + x3)) (max (x1 + 2 * x3) (2 * x3)) =
        max (max (2 * x1) (2 * x1 + x3)) (max (2 * x3) (x1 + 2 * x3)) := by
      rw [max_comm (x1 + 2 * x3) (2 * x3)]
    have hm3 : max (max (x0 + 2 * x1 + 2 * x2) (2 * x1 + 2 * x2 + x3))
        (max (2 * x0 + x1 + 2 * x3) (2 * x0 + x2 + 2 * x3)) =
        max (max (x0 + 2 * x2 + 2 * x1) (2 * x2 + 2 * x1 + x3))
        (max (2 * x0 + x2 + 2 * x3) (2 * x0 + x1 + 2 * x3)) := by
      have ha1 : x0 + 2 * x1 + 2 * x2 = x0 + 2 * x2 + 2 * x1 := by ring
      have ha2 : 2 * x1 + 2 * x2 + x3 = 2 * x2 + 2 * x1 + x3 := by ring
      rw [ha1, ha2, max_comm (2 * x0 + x1 + 2 * x3) (2 * x0 + x2 + 2 * x3)]
    simp only [Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    rw [hm1, hm2, hm3]
    exact hswap
  have hE_ge : 1 ≤ caratheodoryDefect witnessFin4Base E := by
    have h := splitDefect_le_caratheodoryDefect witnessFin4Base witnessFin4Base_ne_top Set.univ E
    have hval : splitDefect witnessFin4Base Set.univ E = 1 := by
      unfold splitDefect
      rw [witnessFin4Base_toReal (Set.univ ∩ E), witnessFin4Base_toReal (Set.univ \ E),
        witnessFin4Base_toReal Set.univ]
      simp [indFin4, E]
      norm_num
    linarith
  have hF_ge : 1 ≤ caratheodoryDefect witnessFin4Base F := by
    have h := splitDefect_le_caratheodoryDefect witnessFin4Base witnessFin4Base_ne_top Set.univ F
    have hval : splitDefect witnessFin4Base Set.univ F = 1 := by
      unfold splitDefect
      rw [witnessFin4Base_toReal (Set.univ ∩ F), witnessFin4Base_toReal (Set.univ \ F),
        witnessFin4Base_toReal Set.univ]
      simp [indFin4, F]
      norm_num
    linarith
  have hE_eq : caratheodoryDefect witnessFin4Base E = 1 := le_antisymm hE_le hE_ge
  have hF_eq : caratheodoryDefect witnessFin4Base F = 1 := le_antisymm hF_le hF_ge
  have hEF_le : caratheodoryDefect witnessFin4Base (E ∆ F) ≤ 3 := by
    have hasym := (caratheodoryDefect_asymmetric_quasi_triangle witnessFin4Base
      witnessFin4Base_ne_top E F).1
    rw [hE_eq, hF_eq] at hasym
    norm_num at hasym
    exact hasym
  have hEF_ge : 3 ≤ caratheodoryDefect witnessFin4Base (E ∆ F) := by
    have h := splitDefect_le_caratheodoryDefect witnessFin4Base witnessFin4Base_ne_top Set.univ (E ∆ F)
    have hEF_set : E ∆ F = ({1, 2} : Set (Fin 4)) := by
      ext j; fin_cases j <;> simp [E, F, Set.mem_symmDiff]
    have hval : splitDefect witnessFin4Base Set.univ (E ∆ F) = 3 := by
      unfold splitDefect
      rw [hEF_set, witnessFin4Base_toReal (Set.univ ∩ {1, 2}),
        witnessFin4Base_toReal (Set.univ \ {1, 2}), witnessFin4Base_toReal Set.univ]
      simp [indFin4]
      norm_num
    linarith
  exact ⟨hE_eq, hF_eq, le_antisymm hEF_le hEF_ge⟩

theorem witnessFin4Edge_ne_top : witnessFin4Edge Set.univ ≠ ⊤ := by
  simp [witnessFin4Edge, OuterMeasure.dirac_apply]

theorem witnessFin4Edge_defects :
    let E : Set (Fin 4) := {0, 1}
    let F : Set (Fin 4) := {0, 2}
    caratheodoryDefect witnessFin4Edge E = 1 ∧
    caratheodoryDefect witnessFin4Edge F = 0 ∧
    caratheodoryDefect witnessFin4Edge (E ∆ F) = 1 := by
  intro E F
  have huniv : (witnessFin4Edge Set.univ).toReal = 1 := by
    simp [witnessFin4Edge, OuterMeasure.dirac_apply]
  have hF_car : witnessFin4Edge.IsCaratheodory F := by
    apply OuterMeasure.isCaratheodory_of_measure_eq_zero
    simp [witnessFin4Edge, OuterMeasure.dirac_apply, F]
  have hF_eq : caratheodoryDefect witnessFin4Edge F = 0 :=
    (caratheodoryDefect_eq_zero_iff witnessFin4Edge witnessFin4Edge_ne_top F).mpr hF_car
  have hE_le : caratheodoryDefect witnessFin4Edge E ≤ 1 := by
    rw [← huniv]
    exact caratheodoryDefect_le_univ witnessFin4Edge witnessFin4Edge_ne_top E
  have hE_ge : 1 ≤ caratheodoryDefect witnessFin4Edge E := by
    have h := splitDefect_le_caratheodoryDefect witnessFin4Edge witnessFin4Edge_ne_top Set.univ E
    have hval : splitDefect witnessFin4Edge Set.univ E = 1 := by
      unfold splitDefect
      simp [witnessFin4Edge, OuterMeasure.dirac_apply, E]
    linarith
  have hE_eq : caratheodoryDefect witnessFin4Edge E = 1 := le_antisymm hE_le hE_ge
  have hEF_eq : caratheodoryDefect witnessFin4Edge (E ∆ F) = 1 := by
    rw [caratheodoryDefect_symmDiff_caratheodory witnessFin4Edge witnessFin4Edge_ne_top E F hF_car,
      hE_eq]
  exact ⟨hE_eq, hF_eq, hEF_eq⟩

/-- **`M8a` (Asymmetric Cone Attainability on `Fin 4`)**:
For EVERY `0 ≤ dF ≤ dE`, the finite outer measure
`m := (dE - dF) • witnessFin4Edge + dF • witnessFin4Base` on `Fin 4` satisfies
`Δ_m(E) = dE`, `Δ_m(F) = dF`, and `Δ_m(E ∆ F) = dE + 2 * dF` for `E = {0, 1}`, `F = {0, 2}`. -/
theorem asymmetric_cone_attainability_fin4 {dE dF : ℝ} (hdF : 0 ≤ dF) (hle : dF ≤ dE) :
    ∃ (m : OuterMeasure (Fin 4)), m Set.univ ≠ ⊤ ∧
      let E : Set (Fin 4) := {0, 1}
      let F : Set (Fin 4) := {0, 2}
      caratheodoryDefect m E = dE ∧
      caratheodoryDefect m F = dF ∧
      caratheodoryDefect m (E ∆ F) = dE + 2 * dF := by
  let c1 : ℝ≥0 := ⟨dE - dF, by linarith⟩
  let c2 : ℝ≥0 := ⟨dF, hdF⟩
  have hc1 : (c1 : ℝ) = dE - dF := rfl
  have hc2 : (c2 : ℝ) = dF := rfl
  let m : OuterMeasure (Fin 4) := (c1 : ℝ≥0∞) • witnessFin4Edge + (c2 : ℝ≥0∞) • witnessFin4Base
  have hm1 : ((c1 : ℝ≥0∞) • witnessFin4Edge) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top witnessFin4Edge_ne_top
  have hm2 : ((c2 : ℝ≥0∞) • witnessFin4Base) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top witnessFin4Base_ne_top
  have hm : m Set.univ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hm1, hm2⟩
  have htoReal : ∀ S : Set (Fin 4),
      (m S).toReal = (c1 : ℝ) * (witnessFin4Edge S).toReal + (c2 : ℝ) * (witnessFin4Base S).toReal := by
    intro S
    have h1 : ((c1 : ℝ≥0∞) • witnessFin4Edge) S ≠ ⊤ := outerMeasure_ne_top _ hm1 S
    have h2 : ((c2 : ℝ≥0∞) • witnessFin4Base) S ≠ ⊤ := outerMeasure_ne_top _ hm2 S
    change (((c1 : ℝ≥0∞) • witnessFin4Edge) S + ((c2 : ℝ≥0∞) • witnessFin4Base) S).toReal = _
    rw [ENNReal.toReal_add h1 h2]
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hsplit_lin : ∀ A S : Set (Fin 4),
      splitDefect m A S =
        (c1 : ℝ) * splitDefect witnessFin4Edge A S + (c2 : ℝ) * splitDefect witnessFin4Base A S := by
    intro A S
    unfold splitDefect
    rw [htoReal, htoReal, htoReal]
    ring
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · have hE_le : caratheodoryDefect m {0, 1} ≤ dE := by
      calc caratheodoryDefect m {0, 1}
          ≤ caratheodoryDefect ((c1 : ℝ≥0∞) • witnessFin4Edge) {0, 1} +
              caratheodoryDefect ((c2 : ℝ≥0∞) • witnessFin4Base) {0, 1} :=
            caratheodoryDefect_add_le _ _ hm1 hm2 _
        _ = (c1 : ℝ) * 1 + (c2 : ℝ) * 1 := by
            rw [caratheodoryDefect_smul c1 _ witnessFin4Edge_ne_top,
              caratheodoryDefect_smul c2 _ witnessFin4Base_ne_top,
              witnessFin4Edge_defects.1, witnessFin4Base_defects.1]
        _ = dE := by rw [hc1, hc2]; ring
    have hE_ge : dE ≤ caratheodoryDefect m {0, 1} := by
      have h := splitDefect_le_caratheodoryDefect m hm Set.univ {0, 1}
      have hs1 : splitDefect witnessFin4Edge Set.univ {0, 1} = 1 := by
        unfold splitDefect; simp [witnessFin4Edge, OuterMeasure.dirac_apply]
      have hs2 : splitDefect witnessFin4Base Set.univ {0, 1} = 1 := by
        unfold splitDefect
        rw [witnessFin4Base_toReal (Set.univ ∩ {0, 1}),
          witnessFin4Base_toReal (Set.univ \ {0, 1}), witnessFin4Base_toReal Set.univ]
        simp [indFin4]; norm_num
      rw [hsplit_lin, hs1, hs2, hc1, hc2] at h
      linarith
    exact le_antisymm hE_le hE_ge
  · have hF_le : caratheodoryDefect m {0, 2} ≤ dF := by
      calc caratheodoryDefect m {0, 2}
          ≤ caratheodoryDefect ((c1 : ℝ≥0∞) • witnessFin4Edge) {0, 2} +
              caratheodoryDefect ((c2 : ℝ≥0∞) • witnessFin4Base) {0, 2} :=
            caratheodoryDefect_add_le _ _ hm1 hm2 _
        _ = (c1 : ℝ) * 0 + (c2 : ℝ) * 1 := by
            rw [caratheodoryDefect_smul c1 _ witnessFin4Edge_ne_top,
              caratheodoryDefect_smul c2 _ witnessFin4Base_ne_top,
              witnessFin4Edge_defects.2.1, witnessFin4Base_defects.2.1]
        _ = dF := by rw [hc2]; ring
    have hF_ge : dF ≤ caratheodoryDefect m {0, 2} := by
      have h := splitDefect_le_caratheodoryDefect m hm Set.univ {0, 2}
      have hs1 : splitDefect witnessFin4Edge Set.univ {0, 2} = 0 := by
        unfold splitDefect; simp [witnessFin4Edge, OuterMeasure.dirac_apply]
      have hs2 : splitDefect witnessFin4Base Set.univ {0, 2} = 1 := by
        unfold splitDefect
        rw [witnessFin4Base_toReal (Set.univ ∩ {0, 2}),
          witnessFin4Base_toReal (Set.univ \ {0, 2}), witnessFin4Base_toReal Set.univ]
        simp [indFin4]; norm_num
      rw [hsplit_lin, hs1, hs2, hc2] at h
      linarith
    exact le_antisymm hF_le hF_ge
  · have hEF_set : ({0, 1} : Set (Fin 4)) ∆ ({0, 2} : Set (Fin 4)) = {1, 2} := by
      ext j; fin_cases j <;> simp [Set.mem_symmDiff]
    have hEF_le : caratheodoryDefect m ({0, 1} ∆ {0, 2}) ≤ dE + 2 * dF := by
      calc caratheodoryDefect m ({0, 1} ∆ {0, 2})
          ≤ caratheodoryDefect ((c1 : ℝ≥0∞) • witnessFin4Edge) ({0, 1} ∆ {0, 2}) +
              caratheodoryDefect ((c2 : ℝ≥0∞) • witnessFin4Base) ({0, 1} ∆ {0, 2}) :=
            caratheodoryDefect_add_le _ _ hm1 hm2 _
        _ = (c1 : ℝ) * 1 + (c2 : ℝ) * 3 := by
            rw [caratheodoryDefect_smul c1 _ witnessFin4Edge_ne_top,
              caratheodoryDefect_smul c2 _ witnessFin4Base_ne_top,
              witnessFin4Edge_defects.2.2, witnessFin4Base_defects.2.2]
        _ = dE + 2 * dF := by rw [hc1, hc2]; ring
    have hEF_ge : dE + 2 * dF ≤ caratheodoryDefect m ({0, 1} ∆ {0, 2}) := by
      have h := splitDefect_le_caratheodoryDefect m hm Set.univ ({0, 1} ∆ {0, 2})
      have hs1 : splitDefect witnessFin4Edge Set.univ ({0, 1} ∆ {0, 2}) = 1 := by
        rw [hEF_set]; unfold splitDefect; simp [witnessFin4Edge, OuterMeasure.dirac_apply]
      have hs2 : splitDefect witnessFin4Base Set.univ ({0, 1} ∆ {0, 2}) = 3 := by
        rw [hEF_set]; unfold splitDefect
        rw [witnessFin4Base_toReal (Set.univ ∩ {1, 2}),
          witnessFin4Base_toReal (Set.univ \ {1, 2}), witnessFin4Base_toReal Set.univ]
        simp [indFin4]; norm_num
      rw [hsplit_lin, hs1, hs2, hc1, hc2] at h
      linarith
    exact le_antisymm hEF_le hEF_ge

/-! ### Nonatomic 4-Measure Supremum Realization on `[0, 4)` (`ℝ`) -/

/-- The four unit subintervals `I_j = [j, j + 1) ⊆ [0, 4)` for `j : Fin 4`. -/
def unitBlock (j : Fin 4) : Set ℝ :=
  Set.Ico (j.val : ℝ) ((j.val : ℝ) + 1)

/-- The four Lebesgue-density Borel measures `ν_i` (`i : Fin 4`) on `ℝ` supported on `[0, 4)`
with weights `w^(0)=(1,2,2,0)`, `w^(1)=(0,2,2,1)`, `w^(2)=(2,1,0,2)`, `w^(3)=(2,0,1,2)`. -/
noncomputable def fourBorelMeasure (i : Fin 4) : Measure ℝ :=
  ∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))

/-- Nonatomic outer measure on `ℝ` supported on `[0, 4)`:
`m_nonat := ⨆ i : Fin 4, (fourBorelMeasure i).toOuterMeasure`. -/
noncomputable def nonatomicFourSup : OuterMeasure ℝ :=
  ⨆ i : Fin 4, (fourBorelMeasure i).toOuterMeasure

theorem measurableSet_unitBlock (j : Fin 4) : MeasurableSet (unitBlock j) :=
  measurableSet_Ico

theorem volume_unitBlock (j : Fin 4) : volume (unitBlock j) = 1 := by
  unfold unitBlock
  rw [Real.volume_Ico]
  norm_num

theorem nonatomicFourSup_singleton (x : ℝ) : nonatomicFourSup {x} = 0 := by
  rw [nonatomicFourSup, OuterMeasure.iSup_apply]
  refine le_antisymm (iSup_le fun i => ?_) zero_le
  change (fourBorelMeasure i) {x} ≤ 0
  unfold fourBorelMeasure
  rw [measure_finset_sum_apply]
  have hzero : ∀ j : Fin 4,
      ((fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))) {x} = 0 := fun j => by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_unitBlock j)]
    have hsub : volume ({x} ∩ unitBlock j) ≤ volume ({x} : Set ℝ) :=
      measure_mono Set.inter_subset_left
    rw [Real.volume_singleton] at hsub
    rw [le_antisymm hsub zero_le, mul_zero]
  simp [hzero]

theorem nonatomicFourSup_toReal (S : Set ℝ) :
    (nonatomicFourSup S).toReal =
      max (max ((volume (S ∩ unitBlock 0)).toReal +
                2 * (volume (S ∩ unitBlock 1)).toReal +
                2 * (volume (S ∩ unitBlock 2)).toReal)
               (2 * (volume (S ∩ unitBlock 1)).toReal +
                2 * (volume (S ∩ unitBlock 2)).toReal +
                (volume (S ∩ unitBlock 3)).toReal))
          (max (2 * (volume (S ∩ unitBlock 0)).toReal +
                (volume (S ∩ unitBlock 1)).toReal +
                2 * (volume (S ∩ unitBlock 3)).toReal)
               (2 * (volume (S ∩ unitBlock 0)).toReal +
                (volume (S ∩ unitBlock 2)).toReal +
                2 * (volume (S ∩ unitBlock 3)).toReal)) := by
  let x : Fin 4 → ℝ := fun j => (volume (S ∩ unitBlock j)).toReal
  have hvol_le : ∀ j : Fin 4, volume (S ∩ unitBlock j) ≤ 1 := fun j =>
    le_trans (measure_mono Set.inter_subset_right) (le_of_eq (volume_unitBlock j))
  have hvol_ne_top : ∀ j : Fin 4, volume (S ∩ unitBlock j) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hvol_le j)
  have hfin_i : ∀ i : Fin 4, (fourBorelMeasure i).toOuterMeasure S ≠ ⊤ := by
    intro i
    change (∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))) S ≠ ⊤
    rw [measure_finset_sum_apply]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_unitBlock j)]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lt_top_iff_ne_top.mpr (hvol_ne_top j))
  have hterm : ∀ i : Fin 4,
      ((fourBorelMeasure i).toOuterMeasure S).toReal =
        ∑ j : Fin 4, (fourWeights i j : ℝ) * x j := by
    intro i
    change ((∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))) S).toReal = _
    rw [measure_finset_sum_apply]
    rw [ENNReal.toReal_sum (fun j _ => by
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_unitBlock j)]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hvol_ne_top j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_unitBlock j),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, x]
  let g : Fin 4 → ℝ≥0∞ := fun i => (fourBorelMeasure i).toOuterMeasure S
  have hsup : nonatomicFourSup S = (g 0 ⊔ g 1) ⊔ (g 2 ⊔ g 3) := by
    rw [nonatomicFourSup, OuterMeasure.iSup_apply]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact le_trans le_sup_left le_sup_left
      · exact le_trans le_sup_right le_sup_left
      · exact le_trans le_sup_left le_sup_right
      · exact le_trans le_sup_right le_sup_right
    · exact sup_le (sup_le (le_iSup g 0) (le_iSup g 1)) (sup_le (le_iSup g 2) (le_iSup g 3))
  rw [hsup,
    ENNReal.toReal_max (ennreal_max_ne_top (hfin_i 0) (hfin_i 1))
      (ennreal_max_ne_top (hfin_i 2) (hfin_i 3)),
    ENNReal.toReal_max (hfin_i 0) (hfin_i 1),
    ENNReal.toReal_max (hfin_i 2) (hfin_i 3),
    hterm 0, hterm 1, hterm 2, hterm 3]
  simp only [Fin.sum_univ_four, fourWeights, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul, add_zero, zero_add, x]

theorem nonatomicFourSup_ne_top : nonatomicFourSup Set.univ ≠ ⊤ := by
  rw [nonatomicFourSup, OuterMeasure.iSup_apply]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le fun i => ?_) (show (8 : ℝ≥0∞) < ⊤ by norm_num))
  change (∑ j : Fin 4, (fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))) Set.univ ≤ 8
  rw [measure_finset_sum_apply]
  have h1 : ∀ j : Fin 4,
      ((fourWeights i j : ℝ≥0∞) • (volume.restrict (unitBlock j))) Set.univ =
        (fourWeights i j : ℝ≥0∞) := fun j => by
    simp [Measure.restrict_apply' (measurableSet_unitBlock j), volume_unitBlock j]
  simp only [h1]
  fin_cases i <;> simp [Fin.sum_univ_four, fourWeights] <;> norm_num

/-- **`M8b` (Nonatomic `[0, 4)` 4-Measure Supremum Realization)**:
The pointwise supremum `nonatomicFourSup = ⨆ i : Fin 4, (ν i).toOuterMeasure` of four
Lebesgue-density Borel measures on `[0, 4)` is finite and nonatomic (`∀ x, m {x} = 0`), yet
attains `Δ([0, 2)) = 1`, `Δ([0, 1) ∪ [2, 3)) = 1`, and `Δ([1, 3)) = 3`. -/
theorem nonatomic_interval_four_sup_witness :
    nonatomicFourSup Set.univ ≠ ⊤ ∧
    (∀ x : ℝ, nonatomicFourSup {x} = 0) ∧
    caratheodoryDefect nonatomicFourSup (Set.Ico (0 : ℝ) 2) = 1 ∧
    caratheodoryDefect nonatomicFourSup (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3) = 1 ∧
    caratheodoryDefect nonatomicFourSup ((Set.Ico (0 : ℝ) 2) ∆ (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3)) = 3 ∧
    (Set.Ico (0 : ℝ) 2) ∆ (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3) = Set.Ico (1 : ℝ) 3 := by
  set E : Set ℝ := Set.Ico (0 : ℝ) 2
  set F : Set ℝ := Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3
  have hEF_set : E ∆ F = Set.Ico (1 : ℝ) 3 := by
    ext t
    simp only [E, F, Set.mem_symmDiff, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro (⟨⟨h0, h2⟩, hnot⟩ | ⟨h1 | h2, hnot⟩)
      · push Not at hnot
        have h1 : 1 ≤ t := by
          by_contra hlt; push Not at hlt; exact absurd hlt (not_lt.mpr (hnot.1 h0))
        exact ⟨h1, by linarith⟩
      · exact (hnot ⟨h1.1, by linarith⟩).elim
      · exact ⟨by linarith, h2.2⟩
    · intro ⟨h1, h3⟩
      by_cases h2 : t < 2
      · left; exact ⟨⟨by linarith, h2⟩, by rintro (⟨_, hlt⟩ | ⟨hge, _⟩) <;> linarith⟩
      · right; exact ⟨Or.inr ⟨by linarith, h3⟩, by rintro ⟨_, hlt⟩; linarith⟩
  have hblock_inter_E : ∀ (A : Set ℝ) (j : Fin 4),
      (volume ((A ∩ E) ∩ unitBlock j)).toReal =
        if j = 0 ∨ j = 1 then (volume (A ∩ unitBlock j)).toReal else 0 := by
    intro A j
    fin_cases j
    · change (volume ((A ∩ E) ∩ unitBlock 0)).toReal = _
      have hset : (A ∩ E) ∩ unitBlock 0 = A ∩ unitBlock 0 := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_Ico, Fin.val_zero, Nat.cast_zero,
          zero_add]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by linarith⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A ∩ E) ∩ unitBlock 1)).toReal = _
      have hset : (A ∩ E) ∩ unitBlock 1 = A ∩ unitBlock 1 := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_Ico, Fin.val_one, Nat.cast_one]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith, by linarith⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A ∩ E) ∩ unitBlock 2)).toReal = _
      have hset : (A ∩ E) ∩ unitBlock 2 = ∅ := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false, Fin.val_two, Nat.cast_ofNat]; rintro ⟨⟨_, _, h2⟩, hge, _⟩; linarith
      rw [hset]; simp
    · change (volume ((A ∩ E) ∩ unitBlock 3)).toReal = _
      have hset : (A ∩ E) ∩ unitBlock 3 = ∅ := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨⟨_, _, h2⟩, hge, _⟩; change (3 : ℝ) ≤ t at hge; linarith
      rw [hset]; simp
  have hblock_diff_E : ∀ (A : Set ℝ) (j : Fin 4),
      (volume ((A \ E) ∩ unitBlock j)).toReal =
        if j = 2 ∨ j = 3 then (volume (A ∩ unitBlock j)).toReal else 0 := by
    intro A j
    fin_cases j
    · change (volume ((A \ E) ∩ unitBlock 0)).toReal = _
      have hset : (A \ E) ∩ unitBlock 0 = ∅ := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, Fin.val_zero, Nat.cast_zero, zero_add]
        rintro ⟨⟨_, hnot⟩, h0, h1⟩; exact hnot ⟨h0, by linarith⟩
      rw [hset]; simp
    · change (volume ((A \ E) ∩ unitBlock 1)).toReal = _
      have hset : (A \ E) ∩ unitBlock 1 = ∅ := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, Fin.val_one, Nat.cast_one]
        rintro ⟨⟨_, hnot⟩, h1, h2⟩; exact hnot ⟨by linarith, by linarith⟩
      rw [hset]; simp
    · change (volume ((A \ E) ∩ unitBlock 2)).toReal = _
      have hset : (A \ E) ∩ unitBlock 2 = A ∩ unitBlock 2 := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ico,
          Fin.val_two, Nat.cast_ofNat]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ⟨_, hlt⟩ => by linarith⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A \ E) ∩ unitBlock 3)).toReal = _
      have hset : (A \ E) ∩ unitBlock 3 = A ∩ unitBlock 3 := by
        ext t; simp only [E, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Ico]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ⟨_, hlt⟩ => ?_⟩, h.2⟩⟩
        have hge : (3 : ℝ) ≤ t := by simpa using h.2.1
        linarith
      rw [hset]; simp
  have hblock_inter_F : ∀ (A : Set ℝ) (j : Fin 4),
      (volume ((A ∩ F) ∩ unitBlock j)).toReal =
        if j = 0 ∨ j = 2 then (volume (A ∩ unitBlock j)).toReal else 0 := by
    intro A j
    fin_cases j
    · change (volume ((A ∩ F) ∩ unitBlock 0)).toReal = _
      have hset : (A ∩ F) ∩ unitBlock 0 = A ∩ unitBlock 0 := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_union, Set.mem_Ico,
          Fin.val_zero, Nat.cast_zero, zero_add]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inl h.2⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A ∩ F) ∩ unitBlock 1)).toReal = _
      have hset : (A ∩ F) ∩ unitBlock 1 = ∅ := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_union, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, Fin.val_one, Nat.cast_one]
        rintro ⟨⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩, hge, hlt⟩ <;> linarith
      rw [hset]; simp
    · change (volume ((A ∩ F) ∩ unitBlock 2)).toReal = _
      have hset : (A ∩ F) ∩ unitBlock 2 = A ∩ unitBlock 2 := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_union, Set.mem_Ico,
          Fin.val_two, Nat.cast_ofNat]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr ⟨h.2.1, by linarith⟩⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A ∩ F) ∩ unitBlock 3)).toReal = _
      have hset : (A ∩ F) ∩ unitBlock 3 = ∅ := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_union, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ⟨_, h1⟩ | ⟨_, h3⟩⟩, hge, _⟩
        · have : (3 : ℝ) ≤ t := by simpa using hge
          linarith
        · have : (3 : ℝ) ≤ t := by simpa using hge
          linarith
      rw [hset]; simp
  have hblock_diff_F : ∀ (A : Set ℝ) (j : Fin 4),
      (volume ((A \ F) ∩ unitBlock j)).toReal =
        if j = 1 ∨ j = 3 then (volume (A ∩ unitBlock j)).toReal else 0 := by
    intro A j
    fin_cases j
    · change (volume ((A \ F) ∩ unitBlock 0)).toReal = _
      have hset : (A \ F) ∩ unitBlock 0 = ∅ := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union,
          Set.mem_Ico, Set.mem_empty_iff_false, iff_false, Fin.val_zero, Nat.cast_zero, zero_add]
        rintro ⟨⟨_, hnot⟩, h0, h1⟩; exact hnot (Or.inl ⟨h0, h1⟩)
      rw [hset]; simp
    · change (volume ((A \ F) ∩ unitBlock 1)).toReal = _
      have hset : (A \ F) ∩ unitBlock 1 = A ∩ unitBlock 1 := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union,
          Set.mem_Ico, Fin.val_one, Nat.cast_one]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rintro (⟨_, hlt⟩ | ⟨hge, _⟩) <;> linarith⟩, h.2⟩⟩
      rw [hset]; simp
    · change (volume ((A \ F) ∩ unitBlock 2)).toReal = _
      have hset : (A \ F) ∩ unitBlock 2 = ∅ := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union,
          Set.mem_Ico, Set.mem_empty_iff_false, iff_false, Fin.val_two, Nat.cast_ofNat]
        rintro ⟨⟨_, hnot⟩, h2, h3⟩; exact hnot (Or.inr ⟨h2, by linarith⟩)
      rw [hset]; simp
    · change (volume ((A \ F) ∩ unitBlock 3)).toReal = _
      have hset : (A \ F) ∩ unitBlock 3 = A ∩ unitBlock 3 := by
        ext t; simp only [F, unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union,
          Set.mem_Ico]
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ?_⟩
        have hge : (3 : ℝ) ≤ t := by simpa using h.2.1
        exact ⟨⟨h.1, by rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> linarith⟩, h.2⟩
      rw [hset]; simp
  have hx_bounds : ∀ (A : Set ℝ) (j : Fin 4),
      0 ≤ (volume (A ∩ unitBlock j)).toReal ∧ (volume (A ∩ unitBlock j)).toReal ≤ 1 := by
    intro A j
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : volume (A ∩ unitBlock j) ≤ 1 :=
      le_trans (measure_mono Set.inter_subset_right) (le_of_eq (volume_unitBlock j))
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hE_le : caratheodoryDefect nonatomicFourSup E ≤ 1 := by
    refine ciSup_le fun A => ?_
    unfold splitDefect
    rw [nonatomicFourSup_toReal (A ∩ E), nonatomicFourSup_toReal (A \ E),
      nonatomicFourSup_toReal A]
    simp only [hblock_inter_E, hblock_diff_E]
    simpa using four_weight_split_le_one (hx_bounds A 0).1 (hx_bounds A 0).2
      (hx_bounds A 1).1 (hx_bounds A 1).2 (hx_bounds A 2).1 (hx_bounds A 2).2
      (hx_bounds A 3).1 (hx_bounds A 3).2
  have hF_le : caratheodoryDefect nonatomicFourSup F ≤ 1 := by
    refine ciSup_le fun A => ?_
    unfold splitDefect
    rw [nonatomicFourSup_toReal (A ∩ F), nonatomicFourSup_toReal (A \ F),
      nonatomicFourSup_toReal A]
    simp only [hblock_inter_F, hblock_diff_F]
    set x0 := (volume (A ∩ unitBlock 0)).toReal
    set x1 := (volume (A ∩ unitBlock 1)).toReal
    set x2 := (volume (A ∩ unitBlock 2)).toReal
    set x3 := (volume (A ∩ unitBlock 3)).toReal
    have hswap := four_weight_split_le_one (hx_bounds A 0).1 (hx_bounds A 0).2
      (hx_bounds A 2).1 (hx_bounds A 2).2 (hx_bounds A 1).1 (hx_bounds A 1).2
      (hx_bounds A 3).1 (hx_bounds A 3).2
    have hm1 : max (max (x0 + 2 * x2) (2 * x2)) (max (2 * x0) (2 * x0 + x2)) =
        max (max (x0 + 2 * x2) (2 * x2)) (max (2 * x0 + x2) (2 * x0)) := by
      rw [max_comm (2 * x0) (2 * x0 + x2)]
    have hm2 : max (max (2 * x1) (2 * x1 + x3)) (max (x1 + 2 * x3) (2 * x3)) =
        max (max (2 * x1) (2 * x1 + x3)) (max (2 * x3) (x1 + 2 * x3)) := by
      rw [max_comm (x1 + 2 * x3) (2 * x3)]
    have hm3 : max (max (x0 + 2 * x1 + 2 * x2) (2 * x1 + 2 * x2 + x3))
        (max (2 * x0 + x1 + 2 * x3) (2 * x0 + x2 + 2 * x3)) =
        max (max (x0 + 2 * x2 + 2 * x1) (2 * x2 + 2 * x1 + x3))
        (max (2 * x0 + x2 + 2 * x3) (2 * x0 + x1 + 2 * x3)) := by
      have ha1 : x0 + 2 * x1 + 2 * x2 = x0 + 2 * x2 + 2 * x1 := by ring
      have ha2 : 2 * x1 + 2 * x2 + x3 = 2 * x2 + 2 * x1 + x3 := by ring
      rw [ha1, ha2, max_comm (2 * x0 + x1 + 2 * x3) (2 * x0 + x2 + 2 * x3)]
    simp only [Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    rw [hm1, hm2, hm3]
    exact hswap
  have huniv_block : ∀ j : Fin 4, (volume (Set.univ ∩ unitBlock j)).toReal = 1 := fun j => by
    rw [Set.univ_inter, volume_unitBlock j]; simp
  have hE_ge : 1 ≤ caratheodoryDefect nonatomicFourSup E := by
    have h := splitDefect_le_caratheodoryDefect nonatomicFourSup nonatomicFourSup_ne_top Set.univ E
    have hval : splitDefect nonatomicFourSup Set.univ E = 1 := by
      unfold splitDefect
      rw [nonatomicFourSup_toReal (Set.univ ∩ E), nonatomicFourSup_toReal (Set.univ \ E),
        nonatomicFourSup_toReal Set.univ]
      simp only [hblock_inter_E, hblock_diff_E, huniv_block]
      norm_num
    linarith
  have hF_ge : 1 ≤ caratheodoryDefect nonatomicFourSup F := by
    have h := splitDefect_le_caratheodoryDefect nonatomicFourSup nonatomicFourSup_ne_top Set.univ F
    have hval : splitDefect nonatomicFourSup Set.univ F = 1 := by
      unfold splitDefect
      rw [nonatomicFourSup_toReal (Set.univ ∩ F), nonatomicFourSup_toReal (Set.univ \ F),
        nonatomicFourSup_toReal Set.univ]
      simp only [hblock_inter_F, hblock_diff_F, huniv_block]
      norm_num
    linarith
  have hE_eq : caratheodoryDefect nonatomicFourSup E = 1 := le_antisymm hE_le hE_ge
  have hF_eq : caratheodoryDefect nonatomicFourSup F = 1 := le_antisymm hF_le hF_ge
  have hEF_le : caratheodoryDefect nonatomicFourSup (E ∆ F) ≤ 3 := by
    have hasym := (caratheodoryDefect_asymmetric_quasi_triangle nonatomicFourSup
      nonatomicFourSup_ne_top E F).1
    rw [hE_eq, hF_eq] at hasym
    norm_num at hasym
    exact hasym
  have hEF_ge : 3 ≤ caratheodoryDefect nonatomicFourSup (E ∆ F) := by
    have h := splitDefect_le_caratheodoryDefect nonatomicFourSup nonatomicFourSup_ne_top Set.univ (E ∆ F)
    have hbi : ∀ j : Fin 4, (volume ((Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock j)).toReal =
        if j = 1 ∨ j = 2 then 1 else 0 := by
      intro j; fin_cases j
      · change (volume ((Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 0)).toReal = _
        have hset : (Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 0 = ∅ := by
          ext t; simp only [unitBlock, Set.univ_inter, Set.mem_inter_iff, Set.mem_Ico,
            Set.mem_empty_iff_false, iff_false, Fin.val_zero, Nat.cast_zero, zero_add]
          rintro ⟨⟨h1, _⟩, _, hlt⟩; linarith
        rw [hset]; simp
      · change (volume ((Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 1)).toReal = _
        have hset : (Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 1 = unitBlock 1 := by
          ext t; simp only [unitBlock, Set.univ_inter, Set.mem_inter_iff, Set.mem_Ico,
            Fin.val_one, Nat.cast_one]
          exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by linarith⟩, h⟩⟩
        rw [hset, volume_unitBlock 1]; simp
      · change (volume ((Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 2)).toReal = _
        have hset : (Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 2 = unitBlock 2 := by
          ext t; simp only [unitBlock, Set.univ_inter, Set.mem_inter_iff, Set.mem_Ico,
            Fin.val_two, Nat.cast_ofNat]
          exact ⟨fun h => h.2, fun h => ⟨⟨by linarith, by linarith⟩, h⟩⟩
        rw [hset, volume_unitBlock 2]; simp
      · change (volume ((Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 3)).toReal = _
        have hset : (Set.univ ∩ Set.Ico (1 : ℝ) 3) ∩ unitBlock 3 = ∅ := by
          ext t; simp only [unitBlock, Set.univ_inter, Set.mem_inter_iff, Set.mem_Ico,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h3⟩, hge, _⟩
          have : (3 : ℝ) ≤ t := by simpa using hge
          linarith
        rw [hset]; simp
    have hbd : ∀ j : Fin 4, (volume ((Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock j)).toReal =
        if j = 0 ∨ j = 3 then 1 else 0 := by
      intro j; fin_cases j
      · change (volume ((Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 0)).toReal = _
        have hset : (Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 0 = unitBlock 0 := by
          ext t; simp only [unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
            Set.mem_Ico, Fin.val_zero, Nat.cast_zero, zero_add]
          exact ⟨fun h => h.2, fun h => ⟨fun ⟨h1, _⟩ => by linarith, h⟩⟩
        rw [hset, volume_unitBlock 0]; simp
      · change (volume ((Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 1)).toReal = _
        have hset : (Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 1 = ∅ := by
          ext t; simp only [unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
            Set.mem_Ico, Set.mem_empty_iff_false, iff_false, Fin.val_one, Nat.cast_one]
          rintro ⟨hnot, h1, h2⟩; exact hnot ⟨h1, by linarith⟩
        rw [hset]; simp
      · change (volume ((Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 2)).toReal = _
        have hset : (Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 2 = ∅ := by
          ext t; simp only [unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
            Set.mem_Ico, Set.mem_empty_iff_false, iff_false, Fin.val_two, Nat.cast_ofNat]
          rintro ⟨hnot, h2, h3⟩; exact hnot ⟨by linarith, by linarith⟩
        rw [hset]; simp
      · change (volume ((Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 3)).toReal = _
        have hset : (Set.univ \ Set.Ico (1 : ℝ) 3) ∩ unitBlock 3 = unitBlock 3 := by
          ext t; simp only [unitBlock, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and,
            Set.mem_Ico]
          refine ⟨fun h => h.2, fun h => ⟨fun ⟨_, h3⟩ => ?_, h⟩⟩
          have : (3 : ℝ) ≤ t := by simpa using h.1
          linarith
        rw [hset, volume_unitBlock 3]; simp
    have hval : splitDefect nonatomicFourSup Set.univ (E ∆ F) = 3 := by
      unfold splitDefect
      rw [hEF_set, nonatomicFourSup_toReal (Set.univ ∩ Set.Ico (1 : ℝ) 3),
        nonatomicFourSup_toReal (Set.univ \ Set.Ico (1 : ℝ) 3), nonatomicFourSup_toReal Set.univ]
      simp only [hbi, hbd, huniv_block]
      norm_num
    linarith
  exact ⟨nonatomicFourSup_ne_top, nonatomicFourSup_singleton, hE_eq, hF_eq,
    le_antisymm hEF_le hEF_ge, hEF_set⟩

/-- **`M8c` (Sharp Snowflake Exponent Failure for ALL `p > log 2 / log 3`)**:
For EVERY `p > Real.log 2 / Real.log 3`, `snowflakeDist m p` strictly violates the triangle
inequality on BOTH the finite `Fin 4` witness AND the nonatomic `[0, 4)` witness (`3^p > 2`). -/
theorem snowflakeDist_triangle_fails_above_log3_2 {p : ℝ} (hp : Real.log 2 / Real.log 3 < p) :
    snowflakeDist witnessFin4Base p ({0, 1} : Set (Fin 4)) ({0, 2} : Set (Fin 4)) >
      snowflakeDist witnessFin4Base p ({0, 1} : Set (Fin 4)) ∅ +
        snowflakeDist witnessFin4Base p ∅ ({0, 2} : Set (Fin 4)) ∧
    snowflakeDist nonatomicFourSup p (Set.Ico (0 : ℝ) 2) (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3) >
      snowflakeDist nonatomicFourSup p (Set.Ico (0 : ℝ) 2) ∅ +
        snowflakeDist nonatomicFourSup p ∅ (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : Real.log 2 < p * Real.log 3 := (div_lt_iff₀ hlog3).mp hp
  have h3p : (2 : ℝ) < (3 : ℝ) ^ p := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp (p * Real.log 3) := Real.exp_lt_exp.mpr hmul
  have he1 : ({0, 1} : Set (Fin 4)) ∆ ∅ = {0, 1} := by ext x; simp [Set.mem_symmDiff]
  have he2 : (∅ : Set (Fin 4)) ∆ {0, 2} = {0, 2} := by ext x; simp [Set.mem_symmDiff]
  have hr1 : Set.Ico (0 : ℝ) 2 ∆ ∅ = Set.Ico (0 : ℝ) 2 := by ext x; simp [Set.mem_symmDiff]
  have hr2 : (∅ : Set ℝ) ∆ (Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3) =
      Set.Ico (0 : ℝ) 1 ∪ Set.Ico 2 3 := by ext x; simp [Set.mem_symmDiff]
  constructor
  · unfold snowflakeDist
    rw [he1, he2, witnessFin4Base_defects.1, witnessFin4Base_defects.2.1,
      witnessFin4Base_defects.2.2, Real.one_rpow]
    linarith
  · unfold snowflakeDist
    rw [hr1, hr2, nonatomic_interval_four_sup_witness.2.2.1,
      nonatomic_interval_four_sup_witness.2.2.2.1,
      nonatomic_interval_four_sup_witness.2.2.2.2.1, Real.one_rpow]
    linarith

end M8_SharpWitnesses

/-! ============================================================================
    SECTION 10 (`M10`): GENERIC SYMMETRIC `K`-QUASIMETRIC CONTRAST AND
    REGULARITY SEPARATION FOR CAUCHY COMPLETENESS OF `Quotient (caratheodoryRel m)`
    ============================================================================ -/

section M10_CompletenessDichotomy

/-! ### Part A: Contrast with Generic Symmetric `K`-Quasimetrics -/

/-- For every `K > 1` and every `p > 0`, there exists a symmetric `K`-quasimetric `d` on `Fin 3`
(`d x x = 0`, `d x y = d y x`, `0 ≤ d x y`, `d x z ≤ K * (d x y + d y z)`) whose direct power
`d ^ p` strictly violates the triangle inequality. -/
theorem symmetric_quasimetric_no_direct_power_metric {K p : ℝ} (hK : 1 < K) (hp : 0 < p) :
    ∃ d : Fin 3 → Fin 3 → ℝ,
      (∀ x, d x x = 0) ∧
      (∀ x y, 0 ≤ d x y) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ K * (d x y + d y z)) ∧
      (d 0 2) ^ p > (d 0 1) ^ p + (d 1 2) ^ p := by
  have hKp : 1 < K ^ p := Real.one_lt_rpow hK hp
  have hhalf_pos : 0 < (K ^ p - 1) / 2 := by linarith
  let ε : ℝ := min (1 / 2) (((K ^ p - 1) / 2) ^ (1 / p))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hhalf_pos _)
  have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεp_le : ε ^ p ≤ (K ^ p - 1) / 2 := by
    calc ε ^ p ≤ (((K ^ p - 1) / 2) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp.le
      _ = ((K ^ p - 1) / 2) ^ ((1 / p) * p) := (Real.rpow_mul hhalf_pos.le _ _).symm
      _ = (K ^ p - 1) / 2 := by rw [one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]
  let d : Fin 3 → Fin 3 → ℝ := fun x y =>
    if x = y then 0
    else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1
    else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then ε
    else K * (1 + ε)
  refine ⟨d, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [d]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [d] <;> positivity
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [d]
  · intro x y z
    have hK1ε : 0 < K * (1 + ε) := by positivity
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [d] <;> nlinarith
  · have hd01 : d 0 1 = 1 := by simp [d]
    have hd12 : d 1 2 = ε := by simp [d]
    have hd02 : d 0 2 = K * (1 + ε) := by simp [d]
    rw [hd01, hd12, hd02, Real.one_rpow]
    have hKlt : K < K * (1 + ε) := by nlinarith
    have hKplt : K ^ p < (K * (1 + ε)) ^ p :=
      Real.rpow_lt_rpow (by linarith) hKlt hp
    linarith

/-! ### Part B: Cauchy Completeness for Every Finite Measure-Induced Outer Measure (`M10a`) -/

section MeasureComplete

variable {X : Type*}

private lemma symmDiff_exists_step {F : ℕ → Set X} {n d : ℕ} {x : X}
    (hx : (x ∈ F n) ↔ (x ∉ F (n + d))) :
    ∃ k < d, x ∈ F (n + k + 1) ∆ F (n + k) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero] at hx
    exact absurd (fun h => (hx.mp h) h) (fun h => h (hx.mpr h))
  | succ d ih =>
    by_cases hstep : (x ∈ F (n + d)) ↔ (x ∈ F (n + d + 1))
    · have hx' : (x ∈ F n) ↔ (x ∉ F (n + d)) := by
        constructor
        · intro h1 h2; exact (hx.mp h1) (hstep.mp h2)
        · intro h1; exact hx.mpr (fun h2 => h1 (hstep.mpr h2))
      rcases ih hx' with ⟨k, hk, hmem⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
    · refine ⟨d, Nat.lt_succ_self d, ?_⟩
      simp only [Set.mem_symmDiff]
      tauto

private lemma symmDiff_liminf_subset (F : ℕ → Set X) (n : ℕ) :
    (⋃ N : ℕ, ⋂ k ≥ N, F k) ∆ F n ⊆ ⋃ k : ℕ, (F (n + k + 1) ∆ F (n + k)) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_iInter] at hx ⊢
  rcases hx with ⟨⟨N, hN⟩, hnotFn⟩ | ⟨hFn, hnotL⟩
  · let m := max n N
    have hm_in : x ∈ F m := hN m (le_max_right n N)
    have hmn : n + (m - n) = m := Nat.add_sub_of_le (le_max_left n N)
    have hiff : (x ∈ F n) ↔ (x ∉ F (n + (m - n))) := by
      rw [hmn]; exact ⟨fun h => absurd h hnotFn, fun h => absurd hm_in h⟩
    rcases symmDiff_exists_step hiff with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · push Not at hnotL
    rcases hnotL n with ⟨m, hnm, hm_out⟩
    have hmn : n + (m - n) = m := Nat.add_sub_of_le hnm
    have hiff : (x ∈ F n) ↔ (x ∉ F (n + (m - n))) := by
      rw [hmn]; exact ⟨fun _ => hm_out, fun _ => hFn⟩
    rcases symmDiff_exists_step hiff with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

private lemma caratheodoryDefect_measure_le_toReal [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) :
    caratheodoryDefect μ.toOuterMeasure S ≤ (μ S).toReal := by
  have hm : μ.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  rw [caratheodoryDefect_eq_global_cut_of_isSubmodular μ.toOuterMeasure hm
    (measure_toOuterMeasure_isSubmodular μ) S]
  have hle : (μ Sᶜ).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
  change (μ S).toReal + (μ Sᶜ).toReal - (μ Set.univ).toReal ≤ (μ S).toReal
  linarith

private lemma measurable_kernel_diff_measure [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : Set X) :
    let M := (toMeasurable μ Dᶜ)ᶜ
    MeasurableSet M ∧ M ⊆ D ∧
      (μ (D \ M)).toReal = caratheodoryDefect μ.toOuterMeasure D := by
  intro M
  have hM_meas : MeasurableSet M := (measurableSet_toMeasurable μ Dᶜ).compl
  have hM_sub : M ⊆ D := by
    intro x hx
    by_contra hnot
    exact hx (subset_toMeasurable μ Dᶜ hnot)
  have hMc_meas : μ Mᶜ = μ Dᶜ := by
    change μ (toMeasurable μ Dᶜ)ᶜᶜ = μ Dᶜ
    rw [compl_compl, measure_toMeasurable Dᶜ]
  have hsplitD : μ D = μ M + μ (D \ M) := by
    have h := measure_inter_add_sdiff (μ := μ) D hM_meas
    rw [Set.inter_eq_right.mpr hM_sub] at h
    exact h.symm
  have hsplitU : μ Set.univ = μ M + μ Mᶜ := by
    have h := measure_inter_add_sdiff (μ := μ) Set.univ hM_meas
    have huc : Set.univ \ M = Mᶜ := by ext x; simp
    rw [Set.univ_inter, huc] at h
    exact h.symm
  have hm : μ.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hdef : caratheodoryDefect μ.toOuterMeasure D =
      (μ D).toReal + (μ Dᶜ).toReal - (μ Set.univ).toReal :=
    caratheodoryDefect_eq_global_cut_of_isSubmodular μ.toOuterMeasure hm
      (measure_toOuterMeasure_isSubmodular μ) D
  have hD_toReal : (μ D).toReal = (μ M).toReal + (μ (D \ M)).toReal := by
    rw [hsplitD, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have hU_toReal : (μ Set.univ).toReal = (μ M).toReal + (μ Dᶜ).toReal := by
    rw [hsplitU, hMc_meas, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  refine ⟨hM_meas, hM_sub, ?_⟩
  linarith

private lemma symmDiff_sdiff_step_rel (A B C M : Set X) (hM : M ⊆ C ∆ B) :
    (A ∆ ((C ∆ B) \ M)) ∆ C = (A ∆ B) ∆ M := by
  ext x
  have hMx : x ∈ M → x ∈ C ∆ B := fun h => hM h
  simp only [Set.mem_symmDiff, Set.mem_sdiff] at hMx ⊢
  tauto

/-- **`M10a` (Cauchy Completeness for Every Finite Measure-Induced Outer Measure at `p = 1`)**:
For every measurable space `X` and every finite measure `μ : Measure X`, the quotient metric space
`(Quotient (caratheodoryRel μ.toOuterMeasure), submodularQuotientMetricSpace ...)` is a
`CompleteSpace`. -/
theorem measure_toOuterMeasure_quotient_complete [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    letI : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) :=
      submodularQuotientMetricSpace μ.toOuterMeasure (measure_ne_top μ Set.univ)
        (measure_toOuterMeasure_isSubmodular μ)
    CompleteSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := by
  let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) :=
    submodularQuotientMetricSpace μ.toOuterMeasure (measure_ne_top μ Set.univ)
      (measure_toOuterMeasure_isSubmodular μ)
  have hm : μ.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => by positivity) fun u hu => ?_
  let E : ℕ → Set X := fun n => Quotient.out (u n)
  have hEu : ∀ n, Quotient.mk (caratheodoryRel μ.toOuterMeasure) (E n) = u n :=
    fun n => Quotient.out_eq (u n)
  let D : ℕ → Set X := fun k => E (k + 1) ∆ E k
  let M : ℕ → Set X := fun k => (toMeasurable μ (D k)ᶜ)ᶜ
  let Dtilde : ℕ → Set X := fun k => D k \ M k
  have hM_meas : ∀ k, MeasurableSet (M k) :=
    fun k => (measurable_kernel_diff_measure μ (D k)).1
  have hM_sub : ∀ k, M k ⊆ D k :=
    fun k => (measurable_kernel_diff_measure μ (D k)).2.1
  have hDtilde_meas : ∀ k, (μ (Dtilde k)).toReal = caratheodoryDefect μ.toOuterMeasure (D k) :=
    fun k => (measurable_kernel_diff_measure μ (D k)).2.2
  have hD_bound : ∀ k, caratheodoryDefect μ.toOuterMeasure (D k) < (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 := hu k (k + 1) k (Nat.le_succ k) le_rfl
    rw [← hEu (k + 1), ← hEu k] at h1
    exact h1
  let F : ℕ → Set X := Nat.rec (E 0) (fun k Fk => Fk ∆ Dtilde k)
  have hF_step : ∀ k, F (k + 1) ∆ F k = Dtilde k := by
    intro k
    change (F k ∆ Dtilde k) ∆ F k = Dtilde k
    rw [symmDiff_comm (F k) (Dtilde k), symmDiff_symmDiff_cancel_right]
  have hF_rel : ∀ k, caratheodoryRel μ.toOuterMeasure (F k) (E k) := by
    intro k
    induction k with
    | zero =>
      change μ.toOuterMeasure.IsCaratheodory (E 0 ∆ E 0)
      rw [symmDiff_self]
      exact μ.toOuterMeasure.isCaratheodory_empty
    | succ k ih =>
      have hset : F (k + 1) ∆ E (k + 1) = (F k ∆ E k) ∆ M k :=
        symmDiff_sdiff_step_rel (F k) (E k) (E (k + 1)) (M k) (hM_sub k)
      change μ.toOuterMeasure.IsCaratheodory (F (k + 1) ∆ E (k + 1))
      rw [hset, ← caratheodoryDefect_eq_zero_iff μ.toOuterMeasure hm]
      have hMc : μ.toOuterMeasure.IsCaratheodory (M k) :=
        le_toOuterMeasure_caratheodory μ _ (hM_meas k)
      rw [caratheodoryDefect_symmDiff_caratheodory μ.toOuterMeasure hm (F k ∆ E k) (M k) hMc]
      exact (caratheodoryDefect_eq_zero_iff μ.toOuterMeasure hm (F k ∆ E k)).mpr ih
  let L : Set X := ⋃ N : ℕ, ⋂ k ≥ N, F k
  refine ⟨Quotient.mk (caratheodoryRel μ.toOuterMeasure) L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_tend : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.const_mul 2
  rw [Metric.tendsto_atTop] at hpow_tend
  rcases hpow_tend ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hEq : u n = Quotient.mk (caratheodoryRel μ.toOuterMeasure) (F n) := by
    rw [← hEu n]
    exact Quotient.sound ((caratheodoryRel μ.toOuterMeasure).symm (hF_rel n))
  rw [hEq]
  have hdist_eq : dist (Quotient.mk (caratheodoryRel μ.toOuterMeasure) (F n))
      (Quotient.mk (caratheodoryRel μ.toOuterMeasure) L) =
      caratheodoryDefect μ.toOuterMeasure (L ∆ F n) := by
    rw [symmDiff_comm]; rfl
  rw [hdist_eq]
  have hsub : L ∆ F n ⊆ ⋃ k : ℕ, Dtilde (n + k) := by
    have h1 := symmDiff_liminf_subset F n
    refine h1.trans (Set.iUnion_mono fun k => ?_)
    rw [hF_step (n + k)]
  have hmeas_le : μ (L ∆ F n) ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k)) := by
    calc μ (L ∆ F n) ≤ μ (⋃ k : ℕ, Dtilde (n + k)) := measure_mono hsub
      _ ≤ ∑' k : ℕ, μ (Dtilde (n + k)) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k)) := by
          refine tsum_le_tsum fun k => ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Dtilde (n + k)))]
          apply ENNReal.ofReal_le_ofReal
          rw [hDtilde_meas (n + k)]
          exact (hD_bound (n + k)).le
  have hgeom : (∑' k : ℕ, (1 / 2 : ℝ) ^ (n + k)) = 2 * (1 / 2 : ℝ) ^ n := by
    have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) = fun k => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add]
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) := by
    have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (n + k)) = fun k => (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_add]
    rw [hrew]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + k))) =
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, hgeom]
  have htoReal_le : (μ (L ∆ F n)).toReal ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [htsum_eq] at hmeas_le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_le
  have hdef_le : caratheodoryDefect μ.toOuterMeasure (L ∆ F n) ≤ 2 * (1 / 2 : ℝ) ^ n :=
    le_trans (caratheodoryDefect_measure_le_toReal μ _) htoReal_le
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  linarith

/-- **`M10a'` (Snowflake Cauchy Completeness for Every Finite Measure-Induced Outer Measure)**:
For every measurable space `X`, finite measure `μ : Measure X`, and `0 < p ≤ log 2 / log 3`,
the snowflake quotient metric space `(Quotient (caratheodoryRel μ.toOuterMeasure), d_Δ^p)` is
also a `CompleteSpace`. -/
theorem measure_toOuterMeasure_snowflake_quotient_complete [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3) :
    letI : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) :=
      snowflakeQuotientMetricSpace μ.toOuterMeasure (measure_ne_top μ Set.univ) hp0 hp
    CompleteSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := by
  let mP : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) :=
    snowflakeQuotientMetricSpace μ.toOuterMeasure (measure_ne_top μ Set.univ) hp0 hp
  let m1 : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) :=
    submodularQuotientMetricSpace μ.toOuterMeasure (measure_ne_top μ Set.univ)
      (measure_toOuterMeasure_isSubmodular μ)
  have hcomp1 : @CompleteSpace _ m1.toUniformSpace :=
    measure_toOuterMeasure_quotient_complete μ
  have hdist_rel : ∀ q₁ q₂ : Quotient (caratheodoryRel μ.toOuterMeasure),
      @dist _ mP.toDist q₁ q₂ = (@dist _ m1.toDist q₁ q₂) ^ p := fun q₁ q₂ =>
    Quotient.inductionOn₂ q₁ q₂ fun E F => rfl
  refine @Metric.complete_of_cauchySeq_tendsto _ mP.toPseudoMetricSpace fun u hu => ?_
  have hu1 : @CauchySeq _ _ m1.toUniformSpace _ u := by
    let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := m1
    rw [Metric.cauchySeq_iff]
    have huP : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, @dist _ mP.toDist (u m) (u n) < ε := by
      let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := mP
      exact Metric.cauchySeq_iff.mp hu
    intro ε hε
    rcases huP (ε ^ p) (Real.rpow_pos_of_pos hε p) with ⟨N, hN⟩
    refine ⟨N, fun m hmN n hnN => ?_⟩
    have hlt := hN m hmN n hnN
    rw [hdist_rel] at hlt
    have hnn : 0 ≤ @dist _ m1.toDist (u m) (u n) := @dist_nonneg _ m1.toPseudoMetricSpace _ _
    by_contra hge
    push Not at hge
    have : ε ^ p ≤ (@dist _ m1.toDist (u m) (u n)) ^ p := Real.rpow_le_rpow hε.le hge hp0.le
    linarith
  have hex : ∃ a, @Tendsto ℕ _ u atTop (@nhds _ m1.toUniformSpace.toTopologicalSpace a) := by
    let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := m1
    have _ : CompleteSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := hcomp1
    exact cauchySeq_tendsto_of_complete hu1
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := mP
  rw [Metric.tendsto_atTop]
  have ha1 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, @dist _ m1.toDist (u n) a < ε := by
    let _ : MetricSpace (Quotient (caratheodoryRel μ.toOuterMeasure)) := m1
    exact Metric.tendsto_atTop.mp ha
  intro ε hε
  rcases ha1 (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε (1 / p)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [hdist_rel]
  have hnn : 0 ≤ @dist _ m1.toDist (u n) a := @dist_nonneg _ m1.toPseudoMetricSpace _ _
  calc (@dist _ m1.toDist (u n) a) ^ p
      < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow hnn (hN n hn) hp0
    _ = ε ^ ((1 / p) * p) := (Real.rpow_mul hε.le _ _).symm
    _ = ε := by rw [one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]

end MeasureComplete

/-! ### Part C: Explicit Finite Submodular Outer Measure Failing Cauchy Completeness (`M10b`)
Attribution: The incomplete quotient counterexample was originally proposed by an external
contributor (the irrational-rotation outer measure `m(A) = λ*(A) + λ*(A ∪ T⁻¹A)` on `S¹`);
below is a Lean 4 formalization of the Cantor-space bit-flip analogue `cantorSubmodularOM`. -/

section SubmodularIncomplete

/-- Fair-coin probability measure on `Bool`: `(1/2) δ_true + (1/2) δ_false`. -/
noncomputable def fairBit : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem fairBit_isProbabilityMeasure : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact ENNReal.add_halves 1

theorem fairBit_map_not : fairBit.map Bool.not = fairBit := by
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  simp only [fairBit, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), smul_eq_mul, Set.indicator_apply,
    Pi.one_apply, Set.mem_preimage, Bool.not_true, Bool.not_false, add_comm]

/-- Fair-coin infinite product probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairBit)

theorem fairCoinMeasure_isProbabilityMeasure : IsProbabilityMeasure fairCoinMeasure := by
  have : ∀ _ : ℕ, IsProbabilityMeasure fairBit := fun _ => fairBit_isProbabilityMeasure
  unfold fairCoinMeasure
  infer_instance

/-- Coordinate-`k` bit-flip involution on Cantor space `ℕ → Bool`. -/
def flipBit (k : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => if i = k then !x i else x i

theorem flipBit_involutive (k : ℕ) : Function.Involutive (flipBit k) := by
  intro x; ext i; unfold flipBit; split_ifs <;> simp

theorem flipBit_measurable (k : ℕ) : Measurable (flipBit k) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i = k
  · subst hi
    change Measurable (fun x : ℕ → Bool => if i = i then !x i else x i)
    simp only [↓reduceIte]
    exact (measurable_of_countable Bool.not).comp (measurable_pi_apply i)
  · simpa [flipBit, hi] using measurable_pi_apply i

theorem flipBit_image_eq_preimage (k : ℕ) (S : Set (ℕ → Bool)) :
    flipBit k '' S = flipBit k ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Set.mem_preimage, flipBit_involutive k y] using hy
  · intro hx
    exact ⟨flipBit k x, hx, flipBit_involutive k x⟩

theorem fairCoinMeasure_map_flipBit (k : ℕ) :
    fairCoinMeasure.map (flipBit k) = fairCoinMeasure := by
  have : IsProbabilityMeasure fairBit := fairBit_isProbabilityMeasure
  unfold fairCoinMeasure
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairBit)
    (f := fun (i : ℕ) (b : Bool) => if i = k then !b else b)
    (fun i => measurable_of_countable _)
  change (Measure.infinitePi fun _ : ℕ => fairBit).map (fun x i => if i = k then !x i else x i) = _
  rw [h]
  congr 1
  ext i
  by_cases hi : i = k
  · simp [hi, fairBit_map_not]
  · simp [hi]

theorem fairCoinMeasure_flipBit_image (k : ℕ) {S : Set (ℕ → Bool)} (hS : MeasurableSet S) :
    fairCoinMeasure (flipBit k '' S) = fairCoinMeasure S := by
  rw [flipBit_image_eq_preimage, ← Measure.map_apply (flipBit_measurable k) hS,
    fairCoinMeasure_map_flipBit k]

/-- Orbit-symmetrized outer measure `ν_k(A) := μ(A ∪ flipBit k '' A)` on `ℕ → Bool`. -/
noncomputable def flipOuterMeasure (k : ℕ) : OuterMeasure (ℕ → Bool) where
  measureOf A := fairCoinMeasure (A ∪ flipBit k '' A)
  empty := by simp
  mono h := measure_mono (Set.union_subset_union h (Set.image_mono h))
  iUnion_nat s _ := by
    have hrew : (⋃ i, s i) ∪ flipBit k '' (⋃ i, s i) = ⋃ i, (s i ∪ flipBit k '' s i) := by
      rw [Set.image_iUnion, Set.iUnion_union_distrib]
    rw [hrew]
    exact measure_iUnion_le _

theorem flipOuterMeasure_univ (k : ℕ) : flipOuterMeasure k Set.univ = 1 := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  change fairCoinMeasure (Set.univ ∪ flipBit k '' Set.univ) = 1
  rw [Set.univ_union, measure_univ]

theorem flipOuterMeasure_isSubmodular (k : ℕ) : IsSubmodular (flipOuterMeasure k) := by
  intro A B
  change fairCoinMeasure ((A ∪ B) ∪ flipBit k '' (A ∪ B)) +
      fairCoinMeasure ((A ∩ B) ∪ flipBit k '' (A ∩ B)) ≤
    fairCoinMeasure (A ∪ flipBit k '' A) + fairCoinMeasure (B ∪ flipBit k '' B)
  have hu : (A ∪ B) ∪ flipBit k '' (A ∪ B) = (A ∪ flipBit k '' A) ∪ (B ∪ flipBit k '' B) := by
    rw [Set.image_union]; ext x; simp only [Set.mem_union]; tauto
  have hi : (A ∩ B) ∪ flipBit k '' (A ∩ B) ⊆ (A ∪ flipBit k '' A) ∩ (B ∪ flipBit k '' B) := by
    rintro x (⟨hA, hB⟩ | ⟨y, ⟨hA, hB⟩, rfl⟩)
    · exact ⟨Or.inl hA, Or.inl hB⟩
    · exact ⟨Or.inr ⟨y, hA, rfl⟩, Or.inr ⟨y, hB, rfl⟩⟩
  rw [hu]
  exact le_trans (add_le_add le_rfl (measure_mono hi))
    (measure_toOuterMeasure_isSubmodular fairCoinMeasure _ _)

/-- Explicit finite submodular (non-measure-induced) outer measure on Cantor space `ℕ → Bool`:
`m(A) := μ(A) + ∑' k, (1 / 2) ^ (k + 1) * ν_k(A)`. -/
noncomputable def cantorSubmodularOM : OuterMeasure (ℕ → Bool) where
  measureOf A := fairCoinMeasure A + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A
  empty := by simp
  mono h := add_le_add (measure_mono h)
    (tsum_le_tsum fun k => mul_le_mul_right ((flipOuterMeasure k).mono h) _)
  iUnion_nat s hs := by
    have h1 : fairCoinMeasure (⋃ i, s i) ≤ ∑' i, fairCoinMeasure (s i) := measure_iUnion_le s
    have h2 : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (⋃ i, s i)) ≤
        ∑' i : ℕ, ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (s i) := by
      calc (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (⋃ i, s i))
          ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * ∑' i, flipOuterMeasure k (s i) :=
            tsum_le_tsum fun k =>
              mul_le_mul_right ((flipOuterMeasure k).iUnion_nat s hs) _
        _ = ∑' k : ℕ, ∑' i : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (s i) := by
            congr 1; ext k; rw [ENNReal.tsum_mul_left]
        _ = ∑' i : ℕ, ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (s i) :=
            tsum_comm
    calc fairCoinMeasure (⋃ i, s i) +
          ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (⋃ i, s i)
        ≤ (∑' i, fairCoinMeasure (s i)) +
          ∑' i : ℕ, ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (s i) :=
          add_le_add h1 h2
      _ = ∑' i, (fairCoinMeasure (s i) +
          ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (s i)) :=
          (Summable.tsum_add CompleteLattice.summable CompleteLattice.summable).symm

private lemma ennreal_tsum_half_succ :
    (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) = 1 := by
  have h1 : (fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ (k + 1)) = fun k => (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
    ext k; rw [pow_succ']
  rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm]
  rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem cantorSubmodularOM_univ : cantorSubmodularOM Set.univ = 2 := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  change fairCoinMeasure Set.univ +
    ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k Set.univ = 2
  simp only [measure_univ, flipOuterMeasure_univ, mul_one, ennreal_tsum_half_succ]
  norm_num

theorem cantorSubmodularOM_ne_top : cantorSubmodularOM Set.univ ≠ ⊤ := by
  rw [cantorSubmodularOM_univ]; exact ENNReal.ofNat_ne_top

theorem cantorSubmodularOM_isSubmodular : IsSubmodular cantorSubmodularOM := by
  intro A B
  change (fairCoinMeasure (A ∪ B) +
      ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∪ B)) +
    (fairCoinMeasure (A ∩ B) +
      ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∩ B)) ≤
    (fairCoinMeasure A + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) +
    (fairCoinMeasure B + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k B)
  have hbase : fairCoinMeasure (A ∪ B) + fairCoinMeasure (A ∩ B) ≤
      fairCoinMeasure A + fairCoinMeasure B :=
    measure_toOuterMeasure_isSubmodular fairCoinMeasure A B
  have hseries :
      (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∪ B)) +
        (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∩ B)) ≤
      (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) +
        (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k B) := by
    rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun k => ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_right (flipOuterMeasure_isSubmodular k A B) _
  calc (fairCoinMeasure (A ∪ B) +
        ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∪ B)) +
      (fairCoinMeasure (A ∩ B) +
        ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∩ B))
      = (fairCoinMeasure (A ∪ B) + fairCoinMeasure (A ∩ B)) +
        ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∪ B)) +
         (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k (A ∩ B))) := by ring
    _ ≤ (fairCoinMeasure A + fairCoinMeasure B) +
        ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) +
         (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k B)) :=
        add_le_add hbase hseries
    _ = (fairCoinMeasure A + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) +
        (fairCoinMeasure B + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k B) := by ring

private lemma flipOuterMeasure_ne_top (k : ℕ) : flipOuterMeasure k Set.univ ≠ ⊤ := by
  rw [flipOuterMeasure_univ]; exact ENNReal.one_ne_top

theorem cantorSubmodularOM_defect_eq (S : Set (ℕ → Bool)) :
    caratheodoryDefect cantorSubmodularOM S =
      caratheodoryDefect fairCoinMeasure.toOuterMeasure S +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * caratheodoryDefect (flipOuterMeasure k) S := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  have hfm : fairCoinMeasure.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top fairCoinMeasure Set.univ
  rw [caratheodoryDefect_eq_global_cut_of_isSubmodular cantorSubmodularOM
      cantorSubmodularOM_ne_top cantorSubmodularOM_isSubmodular S,
    caratheodoryDefect_eq_global_cut_of_isSubmodular fairCoinMeasure.toOuterMeasure
      hfm (measure_toOuterMeasure_isSubmodular fairCoinMeasure) S]
  have hsumm_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ']
    rw [hrew]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htoReal_series : ∀ A : Set (ℕ → Bool),
      (cantorSubmodularOM A).toReal = (fairCoinMeasure A).toReal +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k A).toReal := by
    intro A
    have hser_le : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) ≤ 1 := by
      calc (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A)
          ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * 1 :=
            tsum_le_tsum fun k => mul_le_mul_right
              (by rw [← flipOuterMeasure_univ k]; exact (flipOuterMeasure k).mono (Set.subset_univ A))
              ((1 / 2 : ℝ≥0∞) ^ (k + 1))
        _ = ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) := by simp
        _ = 1 := ennreal_tsum_half_succ
    have hser_ne_top : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hser_le
    have hterm_ne_top : ∀ k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A ≠ ⊤ := fun k =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (outerMeasure_ne_top (flipOuterMeasure k) (flipOuterMeasure_ne_top k) A)
    change (fairCoinMeasure A + ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) * flipOuterMeasure k A).toReal = _
    rw [ENNReal.toReal_add (measure_ne_top fairCoinMeasure A) hser_ne_top,
      ENNReal.tsum_toReal_eq hterm_ne_top]
    congr 1; apply tsum_congr; intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
    simp
  rw [htoReal_series S, htoReal_series Sᶜ, htoReal_series Set.univ]
  have hsS : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k S).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsumm_half
    have hle : (flipOuterMeasure k S).toReal ≤ 1 := by
      simpa [flipOuterMeasure_univ] using
        ENNReal.toReal_mono (flipOuterMeasure_ne_top k) ((flipOuterMeasure k).mono (Set.subset_univ S))
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hsSc : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Sᶜ).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsumm_half
    have hle : (flipOuterMeasure k Sᶜ).toReal ≤ 1 := by
      simpa [flipOuterMeasure_univ] using
        ENNReal.toReal_mono (flipOuterMeasure_ne_top k) ((flipOuterMeasure k).mono (Set.subset_univ Sᶜ))
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
  have hsU : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Set.univ).toReal) := by
    simpa [flipOuterMeasure_univ] using hsumm_half
  have htsum_comb :
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k S).toReal) +
        (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Sᶜ).toReal) -
        (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Set.univ).toReal) =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * caratheodoryDefect (flipOuterMeasure k) S := by
    rw [← hsS.tsum_add hsSc, ← (hsS.add hsSc).tsum_sub hsU]
    apply tsum_congr; intro k
    rw [caratheodoryDefect_eq_global_cut_of_isSubmodular (flipOuterMeasure k)
      (flipOuterMeasure_ne_top k) (flipOuterMeasure_isSubmodular k) S]
    ring
  change (fairCoinMeasure S).toReal +
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k S).toReal) +
      ((fairCoinMeasure Sᶜ).toReal +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Sᶜ).toReal) -
      ((fairCoinMeasure Set.univ).toReal +
        ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (flipOuterMeasure k Set.univ).toReal) =
    (fairCoinMeasure S).toReal + (fairCoinMeasure Sᶜ).toReal - (fairCoinMeasure Set.univ).toReal +
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * caratheodoryDefect (flipOuterMeasure k) S
  linarith

/-- Parity of the first `n` coordinates on Cantor space `ℕ → Bool`. -/
def parityBit : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, x => xor (parityBit n x) (x n)

/-- Parity cylinder set `E_n := {x : ℕ → Bool | parityBit n x = true}`. -/
def paritySet (n : ℕ) : Set (ℕ → Bool) := {x | parityBit n x = true}

theorem parityBit_measurable (n : ℕ) : Measurable (parityBit n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hxor : Measurable (fun p : Bool × Bool => xor p.1 p.2) := measurable_of_countable _
    exact hxor.comp (ih.prodMk (measurable_pi_apply n))

theorem paritySet_measurable (n : ℕ) : MeasurableSet (paritySet n) :=
  (parityBit_measurable n) (MeasurableSet.singleton true)

theorem parityBit_flipBit (n k : ℕ) (x : ℕ → Bool) :
    parityBit n (flipBit k x) = if k < n then !parityBit n x else parityBit n x := by
  induction n with
  | zero => simp [parityBit]
  | succ n ih =>
    simp only [parityBit, ih, flipBit]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := Nat.lt_succ_of_lt hkn
      have hne : n ≠ k := by omega
      simp only [hkn, hkn1, hne, ↓reduceIte]
      cases parityBit n x <;> cases x n <;> rfl
    · by_cases hkeq : k = n
      · subst hkeq
        simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
        cases parityBit k x <;> cases x k <;> rfl
      · have hnot : ¬ k < n + 1 := by omega
        have hne : n ≠ k := by omega
        simp only [hkn, hnot, hne, ↓reduceIte]

theorem flipOuterMeasure_defect_measurable (k : ℕ) {S : Set (ℕ → Bool)} (hS : MeasurableSet S) :
    caratheodoryDefect (flipOuterMeasure k) S =
      (fairCoinMeasure (S ∆ (flipBit k '' S))).toReal := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  rw [caratheodoryDefect_eq_global_cut_of_isSubmodular (flipOuterMeasure k)
    (flipOuterMeasure_ne_top k) (flipOuterMeasure_isSubmodular k) S]
  have hSf_meas : MeasurableSet (flipBit k '' S) := by
    rw [flipBit_image_eq_preimage]; exact flipBit_measurable k hS
  have h1 : S ∪ flipBit k '' S = S ∪ (flipBit k '' S \ S) := by ext x; simp
  have h2 : Sᶜ ∪ flipBit k '' Sᶜ = Sᶜ ∪ (S \ flipBit k '' S) := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, flipBit_image_eq_preimage,
      Set.mem_preimage]
    tauto
  have hdisj1 : Disjoint S (flipBit k '' S \ S) :=
    Set.disjoint_left.mpr fun _ hA hB => hB.2 hA
  have hm1 : fairCoinMeasure (S ∪ flipBit k '' S) =
      fairCoinMeasure S + fairCoinMeasure (flipBit k '' S \ S) := by
    rw [h1, measure_union hdisj1 (hSf_meas.diff hS)]
  have hm2 : fairCoinMeasure (Sᶜ ∪ flipBit k '' Sᶜ) =
      fairCoinMeasure Sᶜ + fairCoinMeasure (S \ flipBit k '' S) := by
    rw [h2, measure_union (Set.disjoint_compl_left_iff_subset.mpr Set.sdiff_subset) (hS.diff hSf_meas)]
  have hmU : fairCoinMeasure Set.univ = fairCoinMeasure S + fairCoinMeasure Sᶜ := by
    have h := measure_inter_add_sdiff (μ := fairCoinMeasure) Set.univ hS
    have huc : Set.univ \ S = Sᶜ := by ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_compl_iff]
    rw [Set.univ_inter, huc] at h
    exact h.symm
  have hdisj_d : Disjoint (S \ flipBit k '' S) (flipBit k '' S \ S) :=
    Set.disjoint_left.mpr fun _ hA hB => hB.2 hA.1
  have hmd : fairCoinMeasure (S ∆ (flipBit k '' S)) =
      fairCoinMeasure (S \ flipBit k '' S) + fairCoinMeasure (flipBit k '' S \ S) :=
    measure_union hdisj_d (hSf_meas.diff hS)
  change (fairCoinMeasure (S ∪ flipBit k '' S)).toReal +
      (fairCoinMeasure (Sᶜ ∪ flipBit k '' Sᶜ)).toReal -
      (fairCoinMeasure (Set.univ ∪ flipBit k '' Set.univ)).toReal = _
  rw [Set.univ_union, hm1, hm2, hmU, hmd,
    ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _),
    ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _),
    ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _),
    ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _)]
  ring

theorem flipOuterMeasure_isCaratheodory_of_inv (k : ℕ) {S : Set (ℕ → Bool)}
    (hS : MeasurableSet S) (hinv : flipBit k '' S = S) :
    (flipOuterMeasure k).IsCaratheodory S := by
  rw [← caratheodoryDefect_eq_zero_iff (flipOuterMeasure k) (flipOuterMeasure_ne_top k),
    flipOuterMeasure_defect_measurable k hS, hinv, symmDiff_self]
  simp

private lemma ennreal_finset_sum_lt_of_lt {N : ℕ} {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hN : N ≠ 0) (hf : ∀ n ∈ Finset.range N, f n < c) :
    (∑ n ∈ Finset.range N, f n) < (N : ℝ≥0∞) * c := by
  induction N with
  | zero => exact absurd rfl hN
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    by_cases hm : m = 0
    · subst hm
      simpa using hf 0 (Finset.mem_range.mpr Nat.zero_lt_one)
    · exact ENNReal.add_lt_add
        (ih hm fun n hn => hf n (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn))))
        (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Every measurable subset of Cantor space `ℕ → Bool` can be approximated arbitrarily closely in
`fairCoinMeasure` by a measurable finite-coordinate cylinder set (invariant under `flipBit k`
for all `k ≥ K`). -/
theorem cantor_cylinder_approx {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, ∃ C : Set (ℕ → Bool),
      MeasurableSet C ∧ (∀ k ≥ K, flipBit k '' C = C) ∧ fairCoinMeasure (B ∆ C) < ε := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  let P : Set (ℕ → Bool) → Prop := fun A =>
    MeasurableSet A ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : ℕ, ∃ C : Set (ℕ → Bool),
      MeasurableSet C ∧ (∀ k ≥ K, flipBit k '' C = C) ∧ fairCoinMeasure (A ∆ C) < ε
  let ℳ : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := P
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε =>
        ⟨0, ∅, MeasurableSet.empty, fun _ _ => Set.image_empty _, by simpa using hε⟩⟩
      measurableSet_compl := fun A hA => ⟨hA.1.compl, fun ε hε => by
        rcases hA.2 ε hε with ⟨K, C, hCm, hCinv, hCdist⟩
        refine ⟨K, Cᶜ, hCm.compl, fun k hk => ?_, ?_⟩
        · rw [flipBit_image_eq_preimage, Set.preimage_compl, ← flipBit_image_eq_preimage, hCinv k hk]
        · have hcompl : Aᶜ ∆ Cᶜ = A ∆ C := by ext x; simp [Set.mem_symmDiff]
          rwa [hcompl]⟩
      measurableSet_iUnion := fun f hf =>
        ⟨MeasurableSet.iUnion (fun n => (hf n).1), fun ε hε => by
          have hε2_pos : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
          have hfin : fairCoinMeasure (⋃ n, f n) ≠ ⊤ := measure_ne_top fairCoinMeasure _
          let U : ℕ → Set (ℕ → Bool) := fun N => ⋃ n ∈ Finset.range N, f n
          have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
            Finset.measurableSet_biUnion _ fun n _ => (hf n).1
          have hU_mono : Monotone U := fun a b hab =>
            Set.biUnion_subset_biUnion_left fun n hn =>
              Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hab)
          have hU_union : (⋃ N, U N) = ⋃ n, f n := by
            ext x
            simp only [U, Set.mem_iUnion, Finset.mem_range]
            exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
          have htend : Tendsto (fun N => fairCoinMeasure (U N)) atTop
              (𝓝 (fairCoinMeasure (⋃ n, f n))) := by
            rw [← hU_union]; exact tendsto_measure_iUnion_atTop hU_mono
          obtain ⟨N, hN⟩ : ∃ N, fairCoinMeasure ((⋃ n, f n) \ U N) < ε / 2 := by
            by_cases h0 : fairCoinMeasure (⋃ n, f n) = 0
            · refine ⟨0, ?_⟩
              have : fairCoinMeasure ((⋃ n, f n) \ U 0) = 0 :=
                le_antisymm (le_trans (measure_mono Set.sdiff_subset) h0.le) bot_le
              rw [this]; exact hε2_pos
            · have hlt : fairCoinMeasure (⋃ n, f n) - ε / 2 < fairCoinMeasure (⋃ n, f n) :=
                ENNReal.sub_lt_self hfin h0 hε2_pos.ne'
              rcases (tendsto_order.mp htend).1 _ hlt |>.exists with ⟨N, hN⟩
              refine ⟨N, ?_⟩
              have hsub : U N ⊆ ⋃ n, f n := by
                intro x hx; rw [← hU_union]; exact Set.mem_iUnion.mpr ⟨N, hx⟩
              rw [measure_sdiff hsub (hU_meas N).nullMeasurableSet (measure_ne_top fairCoinMeasure _)]
              have h1 := ENNReal.lt_add_of_sub_lt_left (Or.inl hfin) hN
              exact ENNReal.sub_lt_of_lt_add (measure_mono hsub) h1
          have hstep : ∀ n : ℕ, ∃ K : ℕ, ∃ C : Set (ℕ → Bool),
              MeasurableSet C ∧ (∀ k ≥ K, flipBit k '' C = C) ∧
              fairCoinMeasure (f n ∆ C) < (ε / 2) / ((N + 1 : ℕ) : ℝ≥0∞) := by
            intro n
            apply (hf n).2
            exact ENNReal.div_pos hε2_pos.ne' (ENNReal.natCast_ne_top _)
          choose Kc Cc hCm hCinv hCdist using hstep
          let K : ℕ := (Finset.range N).sup Kc
          let C : Set (ℕ → Bool) := ⋃ n ∈ Finset.range N, Cc n
          refine ⟨K, C, Finset.measurableSet_biUnion _ fun n _ => hCm n, ?_, ?_⟩
          · intro k hk
            simp only [C, Set.image_iUnion]
            refine Set.iUnion₂_congr fun n hn => ?_
            exact hCinv n k (le_trans (Finset.le_sup (f := Kc) hn) hk)
          · have htri : (⋃ n, f n) ∆ C ⊆
                ((⋃ n, f n) \ U N) ∪ (⋃ n ∈ Finset.range N, (f n ∆ Cc n)) := by
              intro x hx
              simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion,
                Finset.mem_range, U, C] at hx ⊢
              rcases hx with ⟨⟨m, hfm⟩, hnotC⟩ | ⟨⟨m, hmN, hCm_x⟩, hnotU⟩
              · by_cases hm : m < N
                · exact Or.inr ⟨m, hm, Or.inl ⟨hfm, fun h => hnotC ⟨m, hm, h⟩⟩⟩
                · by_cases hU : ∃ n, ∃ (_ : n < N), x ∈ f n
                  · rcases hU with ⟨n, hnN, hfn⟩
                    exact Or.inr ⟨n, hnN, Or.inl ⟨hfn, fun h => hnotC ⟨n, hnN, h⟩⟩⟩
                  · exact Or.inl ⟨⟨m, hfm⟩, hU⟩
              · exact Or.inr ⟨m, hmN, Or.inr ⟨hCm_x, fun h => hnotU ⟨m, h⟩⟩⟩
            have hsum_lt : fairCoinMeasure (⋃ n ∈ Finset.range N, (f n ∆ Cc n)) < ε / 2 := by
              have hle1 : fairCoinMeasure (⋃ n ∈ Finset.range N, (f n ∆ Cc n)) ≤
                  ∑ n ∈ Finset.range N, fairCoinMeasure (f n ∆ Cc n) :=
                measure_biUnion_finset_le _ _
              by_cases hN0 : N = 0
              · subst hN0; simp [hε2_pos]
              · have hle2 : (∑ n ∈ Finset.range N, fairCoinMeasure (f n ∆ Cc n)) <
                    (N : ℝ≥0∞) * ((ε / 2) / ((N + 1 : ℕ) : ℝ≥0∞)) :=
                  ennreal_finset_sum_lt_of_lt hN0 fun n _ => hCdist n
                have hle3 : (N : ℝ≥0∞) * ((ε / 2) / ((N + 1 : ℕ) : ℝ≥0∞)) ≤ ε / 2 := by
                  rw [div_eq_mul_inv, ← mul_assoc, mul_comm (N : ℝ≥0∞), mul_assoc]
                  have hinv : (N : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ 1 := by
                    rw [← div_eq_mul_inv]
                    exact ENNReal.div_le_of_le_mul (by
                      rw [one_mul]; exact_mod_cast Nat.le_succ N)
                  calc (ε / 2) * ((N : ℝ≥0∞) * (((N + 1 : ℕ) : ℝ≥0∞))⁻¹)
                      ≤ (ε / 2) * 1 := mul_le_mul_right hinv (ε / 2)
                    _ = ε / 2 := mul_one _
                exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hle2 hle3)
            calc fairCoinMeasure ((⋃ n, f n) ∆ C)
                ≤ fairCoinMeasure (((⋃ n, f n) \ U N) ∪
                    (⋃ n ∈ Finset.range N, (f n ∆ Cc n))) := measure_mono htri
              _ ≤ fairCoinMeasure ((⋃ n, f n) \ U N) +
                    fairCoinMeasure (⋃ n ∈ Finset.range N, (f n ∆ Cc n)) := measure_union_le _ _
              _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hN hsum_lt
              _ = ε := ENNReal.add_halves ε⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) ≤ ℳ := by
    refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s _ => ?_
    refine ⟨measurable_pi_apply i MeasurableSet.of_discrete, fun ε hε => ?_⟩
    refine ⟨i + 1, (fun x : ℕ → Bool => x i) ⁻¹' s,
      measurable_pi_apply i MeasurableSet.of_discrete, ?_, by simpa using hε⟩
    intro k hk
    rw [flipBit_image_eq_preimage]
    ext x
    have hne : i ≠ k := by omega
    simp [Set.mem_preimage, flipBit, hne]
  exact (hle B hB).2

/-- The parity sequence `(paritySet n)` is Cauchy in `cantorSubmodularOM` with respect to
`caratheodoryDefect`, yet admits NO limit `E : Set (ℕ → Bool)` satisfying
`caratheodoryDefect cantorSubmodularOM (E ∆ paritySet n) → 0`. -/
theorem cantor_parity_cauchy_and_no_limit :
    (∀ n r : ℕ, n ≤ r →
      caratheodoryDefect cantorSubmodularOM (paritySet r ∆ paritySet n) ≤ (1 / 2 : ℝ) ^ n) ∧
    (¬ ∃ E : Set (ℕ → Bool),
      Tendsto (fun n => caratheodoryDefect cantorSubmodularOM (E ∆ paritySet n)) atTop (𝓝 0)) := by
  have _ := fairCoinMeasure_isProbabilityMeasure
  have hfm : fairCoinMeasure.toOuterMeasure Set.univ ≠ ⊤ := measure_ne_top fairCoinMeasure Set.univ
  constructor
  · intro n r hnr
    rw [cantorSubmodularOM_defect_eq]
    have hS_meas : MeasurableSet (paritySet r ∆ paritySet n) :=
      (paritySet_measurable r).symmDiff (paritySet_measurable n)
    have hbase0 : caratheodoryDefect fairCoinMeasure.toOuterMeasure (paritySet r ∆ paritySet n) = 0 :=
      (caratheodoryDefect_eq_zero_iff fairCoinMeasure.toOuterMeasure hfm _).mpr
        (le_toOuterMeasure_caratheodory fairCoinMeasure _ hS_meas)
    rw [hbase0, zero_add]
    have hzero_lt : ∀ k < n,
        caratheodoryDefect (flipOuterMeasure k) (paritySet r ∆ paritySet n) = 0 := by
      intro k hk
      rw [flipOuterMeasure_defect_measurable k hS_meas]
      have hinv : flipBit k '' (paritySet r ∆ paritySet n) = paritySet r ∆ paritySet n := by
        rw [flipBit_image_eq_preimage]
        ext x
        have hkr : k < r := lt_of_lt_of_le hk hnr
        simp only [Set.mem_preimage, Set.mem_symmDiff, paritySet, Set.mem_ofPred_eq,
          parityBit_flipBit, hk, hkr, ↓reduceIte]
        cases parityBit r x <;> cases parityBit n x <;> simp
      rw [hinv, symmDiff_self]; simp
    have hle1 : ∀ k : ℕ,
        caratheodoryDefect (flipOuterMeasure k) (paritySet r ∆ paritySet n) ≤ 1 := by
      intro k
      have h := caratheodoryDefect_le_univ (flipOuterMeasure k) (flipOuterMeasure_ne_top k)
        (paritySet r ∆ paritySet n)
      simpa [flipOuterMeasure_univ] using h
    have hsumm_lhs : Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * caratheodoryDefect (flipOuterMeasure k) (paritySet r ∆ paritySet n)) := by
      have hsumm_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
        have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ']
        rw [hrew]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (by positivity) (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top k) _))
        (fun k => by
          have := hle1 k
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)])
        hsumm_half
    have hsumm_rhs : Summable (fun k : ℕ => if k < n then (0 : ℝ) else (1 / 2 : ℝ) ^ (k + 1)) := by
      have hsumm_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
        have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ']
        rw [hrew]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [positivity; exact le_rfl]) hsumm_half
    have htsum_le : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
          caratheodoryDefect (flipOuterMeasure k) (paritySet r ∆ paritySet n)) ≤
        ∑' k : ℕ, (if k < n then (0 : ℝ) else (1 / 2 : ℝ) ^ (k + 1)) := by
      refine hsumm_lhs.tsum_le_tsum (fun k => ?_) hsumm_rhs
      split_ifs with hk
      · rw [hzero_lt k hk, mul_zero]
      · have := hle1 k; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    have htail_eq : (∑' k : ℕ, (if k < n then (0 : ℝ) else (1 / 2 : ℝ) ^ (k + 1))) =
        (1 / 2 : ℝ) ^ n := by
      have hshift : (∑' k : ℕ, (if k < n then (0 : ℝ) else (1 / 2 : ℝ) ^ (k + 1))) =
          ∑' j : ℕ, (1 / 2 : ℝ) ^ (n + j + 1) := by
        rw [← Summable.sum_add_tsum_nat_add n hsumm_rhs]
        have hsum0 : (∑ k ∈ Finset.range n, (if k < n then (0 : ℝ) else (1 / 2 : ℝ) ^ (k + 1))) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [ite_eq_left (Finset.mem_range.mp hk)]
        rw [hsum0, zero_add]
        apply tsum_congr; intro j
        have hnot : ¬ (j + n < n) := by omega
        rw [ite_eq_right hnot, add_comm j n]
      rw [hshift]
      have hrew : (fun j : ℕ => (1 / 2 : ℝ) ^ (n + j + 1)) =
          fun j => ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
        ext j; rw [pow_succ, pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  · rintro ⟨E, hE⟩
    have hsumm_term : ∀ S : Set (ℕ → Bool), Summable (fun k : ℕ =>
        (1 / 2 : ℝ) ^ (k + 1) * caratheodoryDefect (flipOuterMeasure k) S) := by
      intro S
      have hsumm_half : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
        have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_succ']
        rw [hrew]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (by positivity) (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top k) _))
        (fun k => by
          have h1 : caratheodoryDefect (flipOuterMeasure k) S ≤ 1 := by
            simpa [flipOuterMeasure_univ] using
              caratheodoryDefect_le_univ (flipOuterMeasure k) (flipOuterMeasure_ne_top k) S
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)])
        hsumm_half
    have hE_base0 : caratheodoryDefect fairCoinMeasure.toOuterMeasure E = 0 := by
      apply le_antisymm _ (caratheodoryDefect_nonneg fairCoinMeasure.toOuterMeasure hfm E)
      have hle_n : ∀ n : ℕ, caratheodoryDefect fairCoinMeasure.toOuterMeasure E ≤
          caratheodoryDefect cantorSubmodularOM (E ∆ paritySet n) := by
        intro n
        have hcar : fairCoinMeasure.toOuterMeasure.IsCaratheodory (paritySet n) :=
          le_toOuterMeasure_caratheodory fairCoinMeasure _ (paritySet_measurable n)
        rw [← caratheodoryDefect_symmDiff_caratheodory fairCoinMeasure.toOuterMeasure hfm E
          (paritySet n) hcar, cantorSubmodularOM_defect_eq]
        have hnn : 0 ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
            caratheodoryDefect (flipOuterMeasure k) (E ∆ paritySet n) :=
          tsum_nonneg fun k => mul_nonneg (by positivity)
            (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top k) _)
        linarith
      exact ge_of_tendsto hE (Eventually.of_forall hle_n)
    let B : Set (ℕ → Bool) := toMeasurable fairCoinMeasure E
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable fairCoinMeasure E
    have hEB_sub : E ⊆ B := subset_toMeasurable fairCoinMeasure E
    have hEB_null : fairCoinMeasure (B \ E) = 0 := by
      have hdef0 : (fairCoinMeasure E).toReal + (fairCoinMeasure Eᶜ).toReal -
          (fairCoinMeasure Set.univ).toReal = 0 := by
        change (fairCoinMeasure.toOuterMeasure E).toReal +
          (fairCoinMeasure.toOuterMeasure Eᶜ).toReal -
          (fairCoinMeasure.toOuterMeasure Set.univ).toReal = 0
        rw [← caratheodoryDefect_eq_global_cut_of_isSubmodular fairCoinMeasure.toOuterMeasure hfm
          (measure_toOuterMeasure_isSubmodular fairCoinMeasure) E]
        exact hE_base0
      have hB_eq : fairCoinMeasure B = fairCoinMeasure E := measure_toMeasurable E
      have hsplitU : fairCoinMeasure Set.univ = fairCoinMeasure B + fairCoinMeasure Bᶜ := by
        have h := measure_inter_add_sdiff (μ := fairCoinMeasure) Set.univ hB_meas
        have huc : Set.univ \ B = Bᶜ := by ext x; simp
        rw [Set.univ_inter, huc] at h
        exact h.symm
      have hsplitEc : fairCoinMeasure Eᶜ = fairCoinMeasure Bᶜ + fairCoinMeasure (B \ E) := by
        have h := measure_inter_add_sdiff (μ := fairCoinMeasure) Eᶜ hB_meas.compl
        rw [Set.inter_eq_right.mpr (Set.compl_subset_compl.mpr hEB_sub)] at h
        have hdiff : Eᶜ \ Bᶜ = B \ E := by ext x; simp; tauto
        rw [hdiff] at h
        exact h.symm
      have hU_r : (fairCoinMeasure Set.univ).toReal =
          (fairCoinMeasure E).toReal + (fairCoinMeasure Bᶜ).toReal := by
        rw [hsplitU, hB_eq,
          ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _)]
      have hEc_r : (fairCoinMeasure Eᶜ).toReal =
          (fairCoinMeasure Bᶜ).toReal + (fairCoinMeasure (B \ E)).toReal := by
        rw [hsplitEc,
          ENNReal.toReal_add (measure_ne_top fairCoinMeasure _) (measure_ne_top fairCoinMeasure _)]
      have h0_r : (fairCoinMeasure (B \ E)).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff _).mp h0_r |>.resolve_right (measure_ne_top fairCoinMeasure _)
    have hEB_diff : E ∆ B = B \ E := by
      ext x; have hx : x ∈ E → x ∈ B := fun h => hEB_sub h
      simp only [Set.mem_symmDiff, Set.mem_sdiff]; tauto
    have hEB_car : cantorSubmodularOM.IsCaratheodory (E ∆ B) := by
      rw [← caratheodoryDefect_eq_zero_iff cantorSubmodularOM cantorSubmodularOM_ne_top,
        cantorSubmodularOM_defect_eq]
      have h0 : fairCoinMeasure (E ∆ B) = 0 := by rw [hEB_diff]; exact hEB_null
      have hbase : caratheodoryDefect fairCoinMeasure.toOuterMeasure (E ∆ B) = 0 := by
        apply le_antisymm _ (caratheodoryDefect_nonneg _ hfm _)
        calc caratheodoryDefect fairCoinMeasure.toOuterMeasure (E ∆ B)
            ≤ (fairCoinMeasure (E ∆ B)).toReal := caratheodoryDefect_measure_le_toReal _ _
          _ = 0 := by simp [h0]
      have hflip0 : ∀ k : ℕ, caratheodoryDefect (flipOuterMeasure k) (E ∆ B) = 0 := by
        intro k
        apply le_antisymm _ (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top k) _)
        rw [caratheodoryDefect_eq_global_cut_of_isSubmodular (flipOuterMeasure k)
          (flipOuterMeasure_ne_top k) (flipOuterMeasure_isSubmodular k)]
        have hfk0 : flipOuterMeasure k (E ∆ B) = 0 := by
          let N := toMeasurable fairCoinMeasure (E ∆ B)
          have hN_meas : MeasurableSet N := measurableSet_toMeasurable fairCoinMeasure (E ∆ B)
          have hN0 : fairCoinMeasure N = 0 := by rw [measure_toMeasurable, h0]
          have hfk_sub : (E ∆ B) ∪ flipBit k '' (E ∆ B) ⊆ N ∪ flipBit k '' N :=
            Set.union_subset_union (subset_toMeasurable _ _)
              (Set.image_mono (subset_toMeasurable _ _))
          apply le_antisymm _ bot_le
          calc fairCoinMeasure ((E ∆ B) ∪ flipBit k '' (E ∆ B))
              ≤ fairCoinMeasure (N ∪ flipBit k '' N) := measure_mono hfk_sub
            _ ≤ fairCoinMeasure N + fairCoinMeasure (flipBit k '' N) := measure_union_le _ _
            _ = 0 := by rw [fairCoinMeasure_flipBit_image k hN_meas, hN0, add_zero]
        have hleU : (flipOuterMeasure k (E ∆ B)ᶜ).toReal ≤ (flipOuterMeasure k Set.univ).toReal :=
          ENNReal.toReal_mono (flipOuterMeasure_ne_top k)
            ((flipOuterMeasure k).mono (Set.subset_univ _))
        rw [hfk0, ENNReal.toReal_zero, zero_add]
        linarith
      simp [hbase, hflip0]
    have hB_tend : Tendsto (fun n => caratheodoryDefect cantorSubmodularOM (B ∆ paritySet n))
        atTop (𝓝 0) := by
      have heq : ∀ n, caratheodoryDefect cantorSubmodularOM (B ∆ paritySet n) =
          caratheodoryDefect cantorSubmodularOM (E ∆ paritySet n) := by
        intro n
        have hset : B ∆ paritySet n = (E ∆ paritySet n) ∆ (E ∆ B) := by
          ext x; simp only [Set.mem_symmDiff]; tauto
        rw [hset, caratheodoryDefect_symmDiff_caratheodory cantorSubmodularOM
          cantorSubmodularOM_ne_top _ _ hEB_car]
      simpa [heq] using hE
    have hflip_one : ∀ k : ℕ, fairCoinMeasure (B ∆ (flipBit k '' B)) = 1 := by
      intro k
      have hdefk0 : caratheodoryDefect (flipOuterMeasure k) (B ∆ paritySet (k + 1)) = 0 := by
        apply le_antisymm _ (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top k) _)
        have hle_ev : ∀ n ≥ k + 1,
            (1 / 2 : ℝ) ^ (k + 1) *
              caratheodoryDefect (flipOuterMeasure k) (B ∆ paritySet (k + 1)) ≤
            caratheodoryDefect cantorSubmodularOM (B ∆ paritySet n) := by
          intro n hn
          have hpn_inv : flipBit k '' (paritySet n ∆ paritySet (k + 1)) =
              paritySet n ∆ paritySet (k + 1) := by
            rw [flipBit_image_eq_preimage]
            ext x
            have hk1 : k < k + 1 := Nat.lt_succ_self k
            have hkn : k < n := lt_of_lt_of_le hk1 hn
            simp only [Set.mem_preimage, Set.mem_symmDiff, paritySet,
              Set.mem_ofPred_eq, parityBit_flipBit, hk1, hkn, ↓reduceIte]
            cases parityBit n x <;> cases parityBit (k + 1) x <;> simp
          have hpn_car : (flipOuterMeasure k).IsCaratheodory (paritySet n ∆ paritySet (k + 1)) :=
            flipOuterMeasure_isCaratheodory_of_inv k
              ((paritySet_measurable n).symmDiff (paritySet_measurable (k + 1))) hpn_inv
          have hsymm : B ∆ paritySet (k + 1) =
              (B ∆ paritySet n) ∆ (paritySet n ∆ paritySet (k + 1)) := by
            ext x; simp only [Set.mem_symmDiff]; tauto
          rw [hsymm, caratheodoryDefect_symmDiff_caratheodory (flipOuterMeasure k)
            (flipOuterMeasure_ne_top k) _ _ hpn_car, cantorSubmodularOM_defect_eq]
          have hbase_nn : 0 ≤ caratheodoryDefect fairCoinMeasure.toOuterMeasure (B ∆ paritySet n) :=
            caratheodoryDefect_nonneg _ hfm _
          have hterm_le_tsum : (1 / 2 : ℝ) ^ (k + 1) *
                caratheodoryDefect (flipOuterMeasure k) (B ∆ paritySet n) ≤
              ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) *
                caratheodoryDefect (flipOuterMeasure j) (B ∆ paritySet n) :=
            (hsumm_term (B ∆ paritySet n)).le_tsum k fun j _ =>
              mul_nonneg (by positivity)
                (caratheodoryDefect_nonneg _ (flipOuterMeasure_ne_top j) _)
          linarith
        have hprod_le : (1 / 2 : ℝ) ^ (k + 1) *
            caratheodoryDefect (flipOuterMeasure k) (B ∆ paritySet (k + 1)) ≤ 0 :=
          ge_of_tendsto hB_tend (eventually_atTop.mpr ⟨k + 1, hle_ev⟩)
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
        nlinarith
      have hS_meas : MeasurableSet (B ∆ paritySet (k + 1)) :=
        hB_meas.symmDiff (paritySet_measurable (k + 1))
      rw [flipOuterMeasure_defect_measurable k hS_meas] at hdefk0
      have hsymm_compl : (B ∆ paritySet (k + 1)) ∆ (flipBit k '' (B ∆ paritySet (k + 1))) =
          (B ∆ (flipBit k '' B))ᶜ := by
        ext x
        have hk1 : k < k + 1 := Nat.lt_succ_self k
        simp only [Set.mem_symmDiff, Set.mem_compl_iff, flipBit_image_eq_preimage,
          Set.mem_preimage, paritySet, Set.mem_ofPred_eq, parityBit_flipBit, hk1, ↓reduceIte]
        cases parityBit (k + 1) x <;> simp <;> tauto
      rw [hsymm_compl] at hdefk0
      have hcompl0 : fairCoinMeasure (B ∆ (flipBit k '' B))ᶜ = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hdefk0 |>.resolve_right (measure_ne_top fairCoinMeasure _)
      have hBf_meas : MeasurableSet (B ∆ (flipBit k '' B)) := by
        refine hB_meas.symmDiff ?_
        rw [flipBit_image_eq_preimage]; exact flipBit_measurable k hB_meas
      have hsplit := measure_inter_add_sdiff (μ := fairCoinMeasure) Set.univ hBf_meas
      have huc : Set.univ \ (B ∆ (flipBit k '' B)) = (B ∆ (flipBit k '' B))ᶜ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_compl_iff]
      rw [Set.univ_inter, huc, hcompl0, add_zero, measure_univ] at hsplit
      exact hsplit
    rcases cantor_cylinder_approx hB_meas (1 / 4 : ℝ≥0∞) (by norm_num) with
      ⟨K, C, hCm, hCinv, hCdist⟩
    have htri : B ∆ (flipBit K '' B) ⊆ (B ∆ C) ∪ flipBit K '' (B ∆ C) := by
      intro x hx
      have hCK : flipBit K '' C = C := hCinv K le_rfl
      have hxC : x ∈ C ↔ flipBit K x ∈ C := by
        constructor
        · intro h; rw [← hCK] at h; rcases h with ⟨y, hy, hyx⟩
          rw [← hyx, flipBit_involutive K y]; exact hy
        · intro h; rw [← hCK]; exact ⟨flipBit K x, h, flipBit_involutive K x⟩
      simp only [Set.mem_symmDiff, Set.mem_union, flipBit_image_eq_preimage,
        Set.mem_preimage] at hx ⊢
      tauto
    have hBC_meas : MeasurableSet (B ∆ C) := hB_meas.symmDiff hCm
    have hcontra : (1 : ℝ≥0∞) < 1 / 2 := by
      calc (1 : ℝ≥0∞) = fairCoinMeasure (B ∆ (flipBit K '' B)) := (hflip_one K).symm
        _ ≤ fairCoinMeasure ((B ∆ C) ∪ flipBit K '' (B ∆ C)) := measure_mono htri
        _ ≤ fairCoinMeasure (B ∆ C) + fairCoinMeasure (flipBit K '' (B ∆ C)) := measure_union_le _ _
        _ = fairCoinMeasure (B ∆ C) + fairCoinMeasure (B ∆ C) := by
            rw [fairCoinMeasure_flipBit_image K hBC_meas]
        _ < 1 / 4 + 1 / 4 := ENNReal.add_lt_add hCdist hCdist
        _ = 1 / 2 := by
            have : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) / 2 := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                mul_one, mul_one, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              norm_num
            rw [this, ENNReal.add_halves]
    have hnot : ¬ ((1 : ℝ≥0∞) < 1 / 2) := not_lt.mpr (by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num)
    exact hnot hcontra

/-- **`M10b` (Incompleteness Counterexample for a Finite Submodular Outer Measure)**:
On Cantor space `ℕ → Bool`, the finite submodular outer measure `cantorSubmodularOM` yields a
quotient metric space `Quotient (caratheodoryRel cantorSubmodularOM)` that is NOT a
`CompleteSpace` — neither under the `p = 1` metric `submodularQuotientMetricSpace` nor under
the snowflake metric `snowflakeQuotientMetricSpace` for any `0 < p ≤ log 2 / log 3`. -/
theorem submodular_quotient_not_complete :
    (¬ @CompleteSpace _
        (submodularQuotientMetricSpace cantorSubmodularOM cantorSubmodularOM_ne_top
          cantorSubmodularOM_isSubmodular).toUniformSpace) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp : p ≤ Real.log 2 / Real.log 3),
      ¬ @CompleteSpace _
          (snowflakeQuotientMetricSpace cantorSubmodularOM cantorSubmodularOM_ne_top
            hp0 hp).toUniformSpace) := by
  let u : ℕ → Quotient (caratheodoryRel cantorSubmodularOM) :=
    fun n => Quotient.mk (caratheodoryRel cantorSubmodularOM) (paritySet n)
  have hcauchy_bound := cantor_parity_cauchy_and_no_limit.1
  have hno_lim := cantor_parity_cauchy_and_no_limit.2
  constructor
  · intro hcomp
    let _ : MetricSpace (Quotient (caratheodoryRel cantorSubmodularOM)) :=
      submodularQuotientMetricSpace cantorSubmodularOM cantorSubmodularOM_ne_top
        cantorSubmodularOM_isSubmodular
    have _ : CompleteSpace (Quotient (caratheodoryRel cantorSubmodularOM)) := hcomp
    have hu : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at htend
      rcases htend ε hε with ⟨N, hN⟩
      refine ⟨N, fun a ha b hb => ?_⟩
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      change caratheodoryDefect cantorSubmodularOM (paritySet a ∆ paritySet b) < ε
      rcases le_total a b with hab | hba
      · rw [symmDiff_comm]
        exact lt_of_le_of_lt (hcauchy_bound a b hab)
          (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha) hlt)
      · exact lt_of_le_of_lt (hcauchy_bound b a hba)
          (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) hlt)
    rcases cauchySeq_tendsto_of_complete hu with ⟨q, hq⟩
    refine Quotient.inductionOn q (fun E hqE => hno_lim ⟨E, ?_⟩) hq
    rw [Metric.tendsto_atTop] at hqE ⊢
    intro ε hε
    rcases hqE ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    change caratheodoryDefect cantorSubmodularOM (paritySet n ∆ E) < ε at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (caratheodoryDefect_nonneg _ cantorSubmodularOM_ne_top _),
      symmDiff_comm]
    exact hlt
  · intro p hp0 hp hcomp
    let _ : MetricSpace (Quotient (caratheodoryRel cantorSubmodularOM)) :=
      snowflakeQuotientMetricSpace cantorSubmodularOM cantorSubmodularOM_ne_top hp0 hp
    have _ : CompleteSpace (Quotient (caratheodoryRel cantorSubmodularOM)) := hcomp
    have hu : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at htend
      rcases htend (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε _) with ⟨N, hN⟩
      refine ⟨N, fun a ha b hb => ?_⟩
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      change (caratheodoryDefect cantorSubmodularOM (paritySet a ∆ paritySet b)) ^ p < ε
      have hdef_lt : caratheodoryDefect cantorSubmodularOM (paritySet a ∆ paritySet b) <
          ε ^ (1 / p) := by
        rcases le_total a b with hab | hba
        · rw [symmDiff_comm]
          exact lt_of_le_of_lt (hcauchy_bound a b hab)
            (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha) hlt)
        · exact lt_of_le_of_lt (hcauchy_bound b a hba)
            (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) hlt)
      calc (caratheodoryDefect cantorSubmodularOM (paritySet a ∆ paritySet b)) ^ p
          < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow
            (caratheodoryDefect_nonneg _ cantorSubmodularOM_ne_top _) hdef_lt hp0
        _ = ε ^ ((1 / p) * p) := (Real.rpow_mul hε.le _ _).symm
        _ = ε := by rw [one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one]
    rcases cauchySeq_tendsto_of_complete hu with ⟨q, hq⟩
    refine Quotient.inductionOn q (fun E hqE => hno_lim ⟨E, ?_⟩) hq
    rw [Metric.tendsto_atTop] at hqE ⊢
    intro ε hε
    rcases hqE (ε ^ p) (Real.rpow_pos_of_pos hε p) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    change (caratheodoryDefect cantorSubmodularOM (paritySet n ∆ E)) ^ p < ε ^ p at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (caratheodoryDefect_nonneg _ cantorSubmodularOM_ne_top _),
      symmDiff_comm]
    by_contra hge
    push Not at hge
    have : ε ^ p ≤ (caratheodoryDefect cantorSubmodularOM (paritySet n ∆ E)) ^ p :=
      Real.rpow_le_rpow hε.le hge hp0.le
    linarith

/-- **`M10c` (`cantorSubmodularOM` is Not Measure-Induced)**:
There does not exist any measurable space structure on `ℕ → Bool` and measure
`μ : Measure (ℕ → Bool)` whose outer measure equals `cantorSubmodularOM`. -/
theorem cantorSubmodularOM_not_measure_induced :
    ¬ ∃ (_ : MeasurableSpace (ℕ → Bool)) (μ : Measure (ℕ → Bool)),
      μ.toOuterMeasure = cantorSubmodularOM := by
  rintro ⟨_, μ, hμ⟩
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change μ.toOuterMeasure Set.univ < ⊤
    rw [hμ, cantorSubmodularOM_univ]
    exact ENNReal.ofNat_lt_top
  have hcomp : ∀ (m : OuterMeasure (ℕ → Bool)) (ht : m Set.univ ≠ ⊤) (hm : IsSubmodular m),
      m = μ.toOuterMeasure → @CompleteSpace (Quotient (caratheodoryRel m))
        (submodularQuotientMetricSpace m ht hm).toUniformSpace := by rintro _ _ _ rfl; exact measure_toOuterMeasure_quotient_complete μ
  exact submodular_quotient_not_complete.1 (hcomp _ cantorSubmodularOM_ne_top cantorSubmodularOM_isSubmodular hμ.symm)

end SubmodularIncomplete

end M10_CompletenessDichotomy

end CaratheodorySplitDefectMetric
