module

public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
public import Mathlib.MeasureTheory.OuterMeasure.Operations
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Defs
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
formalizing the complete quantitative Carathéodory split-defect metric theory on finite
`MeasureTheory.OuterMeasure X`:

1. (`M1`) Pointwise split defect `splitDefect m A E` and global Carathéodory split defect
   `caratheodoryDefect m E := ⨆ A : Set X, splitDefect m A E`: bounds `0 ≤ Δ(E) ≤ (m univ).toReal`,
   zero-set characterization `Δ(E) = 0 ↔ m.IsCaratheodory E`, complement symmetry `Δ(Eᶜ) = Δ(E)`,
   exact pointwise-in-`A` invariance under `E △ M` for `m.IsCaratheodory M`, and `Δ(E △ M) = Δ(E)`;
2. (`M2`) Quantitative Carathéodory `σ`-algebra theorem: finite and countable `1`-subadditivity
   `Δ(⋃ n, E n) ≤ ∑' n, Δ(E n)` and `Δ(⋂ n, E n) ≤ ∑' n, Δ(E n)` (plus binary union/intersection);
3. (`M3`) Sharp asymmetric quasi-triangle inequality
   `Δ(E △ F) ≤ Δ(E) + Δ(F) + min (Δ E) (Δ F) ≤ (3 / 2) * (Δ(E) + Δ(F))`;
4. (`M4`) Exact three-Venn-region collapse theorem: if any of `E ∩ F`, `E \ F`, `F \ E`, or
   `(E ∪ F)ᶜ` is empty (in particular on any finite type with `Fintype.card X ≤ 3`, or when
   `E ⊆ F`, `Disjoint E F`, or `E ∪ F = univ`), then `Δ(E △ F) ≤ Δ(E) + Δ(F)` holds for EVERY
   finite outer measure `m`;
5. (`M5`) Submodular global-cut collapse & `K = 1` metric dichotomy: every measure-induced outer
   measure `μ.toOuterMeasure` is submodular (`IsSubmodular`), and for any finite submodular outer
   measure `m`, `A ↦ splitDefect m A E` is monotone in `A`, `Δ(E) = m(E) + m(Eᶜ) - m(univ)`
   (collapsing to `μ*(E) - μ_*(E)` for measures), `Δ(E △ F) ≤ Δ(E) + Δ(F)` holds at `K = 1`,
   inducing native Mathlib4 `PseudoMetricSpace (Set X)` and `MetricSpace (Quotient (caratheodoryRel m))`;
6. (`M6`) Real-analytic concave-barrier lemma via `HasDerivAt` and mean-value monotonicity:
   for all `0 < p ≤ Real.log 2 / Real.log 3` and `0 ≤ b ≤ a`, `(a + 2 * b) ^ p ≤ a ^ p + b ^ p`;
7. (`M7`) Universal snowflake `PseudoMetricSpace (Set X)` and quotient
   `MetricSpace (Quotient (caratheodoryRel m))` with distance `d(E, F) = Δ(E △ F) ^ p` for every
   finite outer measure `m` and every `0 < p ≤ Real.log 2 / Real.log 3`;
8. (`M8`) Complete asymmetric cone attainability on `Fin 4` for ALL `0 < d_F ≤ d_E`
   (`Δ(E) = d_E`, `Δ(F) = d_F`, `Δ(E △ F) = d_E + 2 * d_F`), nonatomic 4-measure supremum
   realization `⨆ i : Fin 4, (ν i).toOuterMeasure` on `[0, 4)` (`m {x} = 0`, `Δ([0,2)) = 1`,
   `Δ([0,1) ∪ [2,3)) = 1`, `Δ([1,3)) = 3`), and sharp triangle-inequality failure on both
   witnesses for EVERY `p > Real.log 2 / Real.log 3`;
9. (`M9`) Structural functoriality: positive homogeneity `Δ_{c • m}(E) = c * Δ_m(E)`, sum
   subadditivity `Δ_{m₁ + m₂}(E) ≤ Δ_{m₁}(E) + Δ_{m₂}(E)`, direct-sum additivity on `X ⊕ Y`,
   and pullback inequality `Δ_{m.comap f}(f ⁻¹' E) ≤ Δ_m(E)` with equality when `f` is surjective.
-/

namespace CaratheodorySplitDefectMetric

open Set MeasureTheory Filter
open scoped ENNReal NNReal symmDiff Classical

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
    SECTION 5 (`M5`): SUBMODULAR GLOBAL-CUT COLLAPSE & `K = 1` METRIC DICHOTOMY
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
`[0, t₀]` and `[t₀, 1]` around the unique critical point `t₀ := min (1 / (2^(1/(1-p)) - 2)) 1`. -/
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

/-- **`M8a` (Complete Asymmetric Cone Attainability on `Fin 4`)**:
For EVERY `0 < dF ≤ dE`, the finite outer measure
`m := (dE - dF) • witnessFin4Edge + dF • witnessFin4Base` on `Fin 4` satisfies
`Δ_m(E) = dE`, `Δ_m(F) = dF`, and `Δ_m(E ∆ F) = dE + 2 * dF` for `E = {0, 1}`, `F = {0, 2}`. -/
theorem asymmetric_cone_attainability_fin4 {dE dF : ℝ} (hdF : 0 < dF) (hle : dF ≤ dE) :
    ∃ (m : OuterMeasure (Fin 4)), m Set.univ ≠ ⊤ ∧
      let E : Set (Fin 4) := {0, 1}
      let F : Set (Fin 4) := {0, 2}
      caratheodoryDefect m E = dE ∧
      caratheodoryDefect m F = dF ∧
      caratheodoryDefect m (E ∆ F) = dE + 2 * dF := by
  let c1 : ℝ≥0 := ⟨dE - dF, by linarith⟩
  let c2 : ℝ≥0 := ⟨dF, hdF.le⟩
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

end CaratheodorySplitDefectMetric
