module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic

/-!
# Lebesgue Decomposition Skew Boolean Intersection Algebras (P4-05 / 28-1)

This module establishes that the canonical Lebesgue decomposition operations on
`σ`-finite measures over any measurable space `(X, ℱ)` — without any global
reference measure — form a left-handed, symmetric, normal, `∧`-distributive
**Skew Boolean Intersection Algebra (SBIA)** in the sense of Leech (1990) and
Bignall–Leech (1995), together with its exact measure-theoretic valuation,
total-variation commutator law, pushforward lax-defect conservation,
measurable-embedding rigidity, product-measure split dichotomy, exponential-tilting
`𝒟`-invariance, signed-measure SBIA extension, commutativity rigidity, and
non-`σ`-finite boundary.

## Main Definitions & Results
- **Core SBIA operations** (`lebMeet`, `lebDiff`, `lebJoin`, `lebInter`,
  `lebPreorder`, `lebD`, `lebLE`) and abstract `SkewBooleanIntersectionAlgebra`
  structure.
- **`M1` (`lebesgue_via_sum_density`)**: Local dominating-measure density reduction
  for all four SBIA operations on any finite tuple of `σ`-finite measures.
- **`M2` (`lebesgue_sbia_axioms`, `instSkewBooleanIntersectionAlgebraSigmaFiniteMeasure`)**:
  Complete verification of all left-handed, symmetric, normal, `∧`-distributive
  SBIA axioms and exact glb characterization of `lebInter`.
- **`M3` (`lebesgue_order_dictionary`)**: Exact equivalences relating `lebPreorder`,
  `lebD`, and Leech's natural partial order `lebLE` to `≪`, mutual equivalence,
  measurable restriction, and disjoint-complement submeasures.
- **`M4` (`lebesgue_modular_valuation_and_tv_commutator`)**: Exact modular valuation
  `(μ ∧ ν) + (μ ∨ ν) = μ + ν`, 3-part total-variation commutator identity, and
  probability-simplex `[1, 2]` excess law.
- **`M5` (`lebesgue_map_lax_conservation`)**: Pushforward lax inequalities and
  exact lax-defect conservation law for arbitrary measurable maps.
- **`M6` (`lebesgue_map_homomorphism_rigidity`)**: Exact SBIA homomorphisms for
  `MeasurableEmbedding`, injectivity necessity under `[MeasurableSingletonClass]`,
  and discrete-to-indiscrete separation counterexample.
- **`M7` (`lebesgue_prod_split_dichotomy`)**: Exact `∧`-preservation under
  `Measure.prod` paired with explicit `Bool × Bool` probability-measure
  counterexamples for `∨`, `\`, and `⊓`.
- **`M8` (`lebesgue_tilted_d_invariance_and_signed_extension`)**: `𝒟`-class
  invariance of `Measure.tilted` and full SBIA extension to `SignedMeasure X`
  with exact total-variation modular valuation.
- **`M9` (`lebesgue_commutativity_rigidity_and_non_sigma_finite_boundary`)**:
  TFAE commutativity and left-co-distributivity rigidity (`IsEmpty X`), failure of
  `HaveLebesgueDecomposition` for `Measure.count` vs `volume` on `ℝ` and
  `Set.Icc (0 : ℝ) 1`, and concrete `[Lean-Verified]` finite witnesses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace MathlibEven.V4.LebesgueSkewBooleanAlgebra

/-! ### Section 1: Abstract SBIA Structure and Core Lebesgue Operations -/

/-- An abstract left-handed, symmetric, normal, `∧`-distributive
**Skew Boolean Intersection Algebra (SBIA)** `(S; ∧, ∨, \, ⊓, 0)` in the sense of
Leech (1990) and Bignall–Leech (1995). -/
structure SkewBooleanIntersectionAlgebra (S : Type*) where
  smeet : S → S → S
  sjoin : S → S → S
  sdiff : S → S → S
  sinter : S → S → S
  zero : S
  smeet_assoc : ∀ a b c, smeet (smeet a b) c = smeet a (smeet b c)
  sjoin_assoc : ∀ a b c, sjoin (sjoin a b) c = sjoin a (sjoin b c)
  smeet_idem : ∀ a, smeet a a = a
  sjoin_idem : ∀ a, sjoin a a = a
  smeet_sjoin_left : ∀ a b, smeet a (sjoin a b) = a
  smeet_sjoin_right : ∀ a b, smeet (sjoin b a) a = a
  sjoin_smeet_left : ∀ a b, sjoin a (smeet a b) = a
  sjoin_smeet_right : ∀ a b, sjoin (smeet b a) a = a
  smeet_left_handed : ∀ a b, smeet (smeet a b) a = smeet a b
  sjoin_left_handed : ∀ a b, sjoin (sjoin a b) a = sjoin b a
  smeet_normal : ∀ a b c d, smeet (smeet (smeet a b) c) d = smeet (smeet (smeet a c) b) d
  smeet_comm_iff_sjoin_comm : ∀ a b, smeet a b = smeet b a ↔ sjoin a b = sjoin b a
  smeet_sjoin_distrib_left : ∀ a b c, smeet a (sjoin b c) = sjoin (smeet a b) (smeet a c)
  smeet_sjoin_distrib_right : ∀ a b c, smeet (sjoin b c) a = sjoin (smeet b a) (smeet c a)
  sjoin_smeet_distrib_right : ∀ a b c, sjoin (smeet b c) a = smeet (sjoin b a) (sjoin c a)
  smeet_zero : ∀ a, smeet a zero = zero
  zero_smeet : ∀ a, smeet zero a = zero
  sjoin_zero : ∀ a, sjoin a zero = a
  zero_sjoin : ∀ a, sjoin zero a = a
  sdiff_smeet_eq_zero : ∀ a b, smeet (sdiff a b) (smeet a b) = zero
  smeet_sdiff_eq_zero : ∀ a b, smeet (smeet a b) (sdiff a b) = zero
  sdiff_sjoin_smeet : ∀ a b, sjoin (sdiff a b) (smeet a b) = a
  smeet_sjoin_sdiff : ∀ a b, sjoin (smeet a b) (sdiff a b) = a
  sinter_le_left : ∀ a b, smeet (sinter a b) a = sinter a b ∧ smeet a (sinter a b) = sinter a b
  sinter_le_right : ∀ a b, smeet (sinter a b) b = sinter a b ∧ smeet b (sinter a b) = sinter a b
  le_sinter : ∀ a b c,
    (smeet c a = c ∧ smeet a c = c) →
    (smeet c b = c ∧ smeet b c = c) →
    (smeet c (sinter a b) = c ∧ smeet (sinter a b) c = c)

/-- The subtype of `σ`-finite measures on a measurable space `X`. -/
abbrev SigmaFiniteMeasure (X : Type*) [MeasurableSpace X] := { μ : Measure X // SigmaFinite μ }

section MeasureOps

variable {X : Type*} [MeasurableSpace X]

/-- Skew meet `μ ∧_Leb ν`: the `ν`-absolutely continuous part of `μ`. -/
noncomputable def lebMeet (μ ν : Measure X) : Measure X :=
  ν.withDensity (μ.rnDeriv ν)

/-- Skew difference `μ \_Leb ν`: the `ν`-singular part of `μ`. -/
noncomputable def lebDiff (μ ν : Measure X) : Measure X :=
  μ.singularPart ν

/-- Skew join `μ ∨_Leb ν`: `ν + μ_{⊥ ν}`. -/
noncomputable def lebJoin (μ ν : Measure X) : Measure X :=
  ν + μ.singularPart ν

/-- Symmetric intersection `μ ⊓_Leb ν`: restriction of `μ` to the locus where
`μ` and `ν` share the same Radon–Nikodym density with respect to `μ + ν`. -/
noncomputable def lebInter (μ ν : Measure X) : Measure X :=
  μ.restrict {x | μ.rnDeriv (μ + ν) x = ν.rnDeriv (μ + ν) x}

/-- Natural skew-lattice preorder `μ ⪯_Leb ν` (`μ ∧ ν = μ`). -/
def lebPreorder (μ ν : Measure X) : Prop :=
  lebMeet μ ν = μ

/-- Green's `𝒟`-equivalence `μ 𝒟 ν` (`μ ⪯ ν ∧ ν ⪯ μ`). -/
def lebD (μ ν : Measure X) : Prop :=
  lebPreorder μ ν ∧ lebPreorder ν μ

/-- Leech's natural partial order `μ ≤_Leb ν` (`μ ∧ ν = μ ∧ ν ∧ μ = μ`). -/
def lebLE (μ ν : Measure X) : Prop :=
  lebMeet μ ν = μ ∧ lebMeet ν μ = μ

lemma lebDiff_add_lebMeet (μ ν : Measure X) [μ.HaveLebesgueDecomposition ν] :
    lebDiff μ ν + lebMeet μ ν = μ :=
  Measure.singularPart_add_rnDeriv μ ν

lemma lebMeet_add_lebDiff (μ ν : Measure X) [μ.HaveLebesgueDecomposition ν] :
    lebMeet μ ν + lebDiff μ ν = μ :=
  Measure.rnDeriv_add_singularPart μ ν

lemma lebMeet_le_left (μ ν : Measure X) : lebMeet μ ν ≤ μ :=
  Measure.withDensity_rnDeriv_le μ ν

lemma lebDiff_le_left (μ ν : Measure X) : lebDiff μ ν ≤ μ :=
  Measure.singularPart_le μ ν

lemma lebInter_le_measure_left (μ ν : Measure X) : lebInter μ ν ≤ μ :=
  Measure.restrict_le_self

lemma lebMeet_ac_right (μ ν : Measure X) : lebMeet μ ν ≪ ν :=
  withDensity_absolutelyContinuous ν (μ.rnDeriv ν)

lemma lebDiff_mutuallySingular_right (μ ν : Measure X) : lebDiff μ ν ⟂ₘ ν :=
  Measure.mutuallySingular_singularPart μ ν

instance lebMeet_sigmaFinite (μ ν : Measure X) [SigmaFinite μ] :
    SigmaFinite (lebMeet μ ν) :=
  Measure.sigmaFinite_of_le μ (lebMeet_le_left μ ν)

instance lebDiff_sigmaFinite (μ ν : Measure X) [SigmaFinite μ] :
    SigmaFinite (lebDiff μ ν) :=
  Measure.sigmaFinite_of_le μ (lebDiff_le_left μ ν)

instance lebJoin_sigmaFinite (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    SigmaFinite (lebJoin μ ν) := by
  unfold lebJoin
  infer_instance

instance lebInter_sigmaFinite (μ ν : Measure X) [SigmaFinite μ] :
    SigmaFinite (lebInter μ ν) :=
  Measure.sigmaFinite_of_le μ (lebInter_le_measure_left μ ν)

instance lebMeet_isFiniteMeasure (μ ν : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (lebMeet μ ν) :=
  isFiniteMeasure_of_le μ (lebMeet_le_left μ ν)

instance lebDiff_isFiniteMeasure (μ ν : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (lebDiff μ ν) :=
  isFiniteMeasure_of_le μ (lebDiff_le_left μ ν)

instance lebJoin_isFiniteMeasure (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (lebJoin μ ν) := by
  unfold lebJoin
  infer_instance

instance lebInter_isFiniteMeasure (μ ν : Measure X) [IsFiniteMeasure μ] :
    IsFiniteMeasure (lebInter μ ν) :=
  isFiniteMeasure_of_le μ (lebInter_le_measure_left μ ν)

/-- Master Uniqueness of Lebesgue Decomposition for `σ`-finite measures:
if `μ = s + a` with `s ⟂ₘ ν` and `a ≪ ν`, then `s = lebDiff μ ν` and `a = lebMeet μ ν`. -/
theorem leb_decomp_unique {μ ν s a : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    (hadd : μ = s + a) (hs : s ⟂ₘ ν) (ha : a ≪ ν) :
    s = lebDiff μ ν ∧ a = lebMeet μ ν := by
  have ha_sf : SigmaFinite a := Measure.sigmaFinite_of_le μ (by rw [hadd]; exact (Measure.le_add_left le_rfl))
  have ha_eq : ν.withDensity (a.rnDeriv ν) = a := Measure.withDensity_rnDeriv_eq a ν ha
  have hadd' : μ = s + ν.withDensity (a.rnDeriv ν) := by rwa [ha_eq]
  have hs_eq : s = lebDiff μ ν :=
    Measure.eq_singularPart (Measure.measurable_rnDeriv a ν) hs hadd'
  have ha_eq' : a = lebMeet μ ν := by
    rw [← ha_eq]
    exact Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv a ν) hs hadd'
  exact ⟨hs_eq, ha_eq'⟩

/-! ### Section 2 (`M1`): Local Dominating-Measure Density Reduction -/

private lemma withDensity_indicator_eq_restrict (l : Measure X) {f : X → ℝ≥0∞}
    {S : Set X} (hS : MeasurableSet S) :
    (l.withDensity f).restrict S = l.withDensity (S.indicator f) := by
  ext A hA
  rw [Measure.restrict_apply hA, withDensity_apply _ (hA.inter hS),
    withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator (hA.inter hS)]
  congr 1
  ext x
  by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]

private lemma withDensity_mutuallySingular_of_vanish (l : Measure X) {f g : X → ℝ≥0∞}
    {S : Set X} (hS : MeasurableSet S) (hg : ∀ x ∈ S, g x = 0) :
    l.withDensity (S.indicator f) ⟂ₘ l.withDensity g := by
  refine ⟨Sᶜ, hS.compl, ?_, ?_⟩
  · rw [withDensity_apply _ hS.compl]
    have h0 : ∀ x ∈ Sᶜ, S.indicator f x = 0 := fun x hx => Set.indicator_of_notMem hx f
    exact setLIntegral_eq_zero hS.compl h0
  · rw [compl_compl, withDensity_apply _ hS]
    exact setLIntegral_eq_zero hS hg

private lemma withDensity_ac_of_pos_on (l : Measure X) {f g : X → ℝ≥0∞}
    {S : Set X} (hg : Measurable g) (hpos : ∀ x ∈ S, g x ≠ 0) :
    l.withDensity (S.indicator f) ≪ l.withDensity g := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hAg => ?_
  rw [withDensity_apply _ hA] at hAg ⊢
  have hge0 : ∀ᵐ x ∂(l.restrict A), g x = 0 :=
    (lintegral_eq_zero_iff hg).mp hAg
  have hfe0 : ∀ᵐ x ∂(l.restrict A), S.indicator f x = 0 := by
    filter_upwards [hge0] with x hx
    by_cases hxS : x ∈ S
    · exact absurd hx (hpos x hxS)
    · exact Set.indicator_of_notMem hxS f
  exact (lintegral_congr_ae hfe0).trans lintegral_zero

/-- Pointwise density formulas for all four Lebesgue SBIA operations on two
`σ`-finite `withDensity` measures sharing a common `σ`-finite dominating measure `l`. -/
theorem leb_ops_withDensity {l : Measure X} [SigmaFinite l] {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (l.withDensity f)] [SigmaFinite (l.withDensity g)] :
    lebMeet (l.withDensity f) (l.withDensity g) =
      l.withDensity (fun x => if g x = 0 then 0 else f x) ∧
    lebDiff (l.withDensity f) (l.withDensity g) =
      l.withDensity (fun x => if g x = 0 then f x else 0) ∧
    lebJoin (l.withDensity f) (l.withDensity g) =
      l.withDensity (fun x => if g x = 0 then f x else g x) ∧
    lebInter (l.withDensity f) (l.withDensity g) =
      l.withDensity (fun x => if f x = g x then f x else 0) := by
  set μ := l.withDensity f
  set ν := l.withDensity g
  set S : Set X := {x | g x ≠ 0}
  have hS : MeasurableSet S := hg (measurableSet_singleton 0).compl
  have hSc : MeasurableSet Sᶜ := hS.compl
  have h_ind_f : Sᶜ.indicator f + S.indicator f = f := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]
  have h_add : μ = l.withDensity (Sᶜ.indicator f) + l.withDensity (S.indicator f) := by
    rw [← withDensity_add_left (hf.indicator hSc), h_ind_f]
  have h_sing : l.withDensity (Sᶜ.indicator f) ⟂ₘ ν := by
    refine withDensity_mutuallySingular_of_vanish l hSc ?_
    intro x hx
    simpa [S] using hx
  have h_ac : l.withDensity (S.indicator f) ≪ ν := by
    refine withDensity_ac_of_pos_on l hg ?_
    intro x hx
    exact hx
  obtain ⟨hdiff_ind, hmeet_ind⟩ := leb_decomp_unique h_add h_sing h_ac
  have h_meet : lebMeet μ ν = l.withDensity (fun x => if g x = 0 then 0 else f x) := by
    rw [← hmeet_ind]
    congr 1
    ext x
    by_cases hx : g x = 0 <;> simp [S, hx]
  have h_diff : lebDiff μ ν = l.withDensity (fun x => if g x = 0 then f x else 0) := by
    rw [← hdiff_ind]
    congr 1
    ext x
    by_cases hx : g x = 0 <;> simp [S, hx]
  have h_join : lebJoin μ ν = l.withDensity (fun x => if g x = 0 then f x else g x) := by
    rw [lebJoin, show μ.singularPart ν = lebDiff μ ν from rfl, h_diff, ← withDensity_add_left hg]
    congr 1
    ext x
    by_cases hx : g x = 0 <;> simp [hx]
  have h_inter : lebInter μ ν = l.withDensity (fun x => if f x = g x then f x else 0) := by
    have hμ_le : μ ≤ μ + ν := (Measure.le_add_right le_rfl)
    have hν_le : ν ≤ μ + ν := (Measure.le_add_left le_rfl)
    have hμ_ac_sum : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le hμ_le
    have hν_ac_sum : ν ≪ μ + ν := Measure.absolutelyContinuous_of_le hν_le
    have h_sum_eq : μ + ν = l.withDensity (f + g) := (withDensity_add_left hf g).symm
    have h_f_mul : l.withDensity (fun x => (f x + g x) * μ.rnDeriv (μ + ν) x) =
        l.withDensity f := by
      change l.withDensity ((f + g) * μ.rnDeriv (μ + ν)) = l.withDensity f
      rw [withDensity_mul l (hf.add hg) (Measure.measurable_rnDeriv μ (μ + ν)),
        ← h_sum_eq, Measure.withDensity_rnDeriv_eq μ (μ + ν) hμ_ac_sum]
    have h_g_mul : l.withDensity (fun x => (f x + g x) * ν.rnDeriv (μ + ν) x) =
        l.withDensity g := by
      change l.withDensity ((f + g) * ν.rnDeriv (μ + ν)) = l.withDensity g
      rw [withDensity_mul l (hf.add hg) (Measure.measurable_rnDeriv ν (μ + ν)),
        ← h_sum_eq, Measure.withDensity_rnDeriv_eq ν (μ + ν) hν_ac_sum]
    have h_f_ae_lt : ∀ᵐ x ∂l, f x < ∞ := by
      have h1 : μ.rnDeriv l =ᵐ[l] f := Measure.rnDeriv_withDensity l hf
      filter_upwards [h1, Measure.rnDeriv_lt_top μ l] with x hx1 hx2
      rwa [← hx1]
    have h_g_ae_lt : ∀ᵐ x ∂l, g x < ∞ := by
      have h1 : ν.rnDeriv l =ᵐ[l] g := Measure.rnDeriv_withDensity l hg
      filter_upwards [h1, Measure.rnDeriv_lt_top ν l] with x hx1 hx2
      rwa [← hx1]
    have h_f_ae : (fun x => (f x + g x) * μ.rnDeriv (μ + ν) x) =ᵐ[l] f := by
      have h1 : (l.withDensity (fun x => (f x + g x) * μ.rnDeriv (μ + ν) x)).rnDeriv l =ᵐ[l]
          fun x => (f x + g x) * μ.rnDeriv (μ + ν) x :=
        Measure.rnDeriv_withDensity l ((hf.add hg).mul (Measure.measurable_rnDeriv μ (μ + ν)))
      have h2 : (l.withDensity f).rnDeriv l =ᵐ[l] f := Measure.rnDeriv_withDensity l hf
      rw [h_f_mul] at h1
      exact h1.symm.trans h2
    have h_g_ae : (fun x => (f x + g x) * ν.rnDeriv (μ + ν) x) =ᵐ[l] g := by
      have h1 : (l.withDensity (fun x => (f x + g x) * ν.rnDeriv (μ + ν) x)).rnDeriv l =ᵐ[l]
          fun x => (f x + g x) * ν.rnDeriv (μ + ν) x :=
        Measure.rnDeriv_withDensity l ((hf.add hg).mul (Measure.measurable_rnDeriv ν (μ + ν)))
      have h2 : (l.withDensity g).rnDeriv l =ᵐ[l] g := Measure.rnDeriv_withDensity l hg
      rw [h_g_mul] at h1
      exact h1.symm.trans h2
    set E : Set X := {x | μ.rnDeriv (μ + ν) x = ν.rnDeriv (μ + ν) x}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv μ (μ + ν))
        (Measure.measurable_rnDeriv ν (μ + ν))
    rw [lebInter, withDensity_indicator_eq_restrict l hE]
    refine withDensity_congr_ae ?_
    filter_upwards [h_f_ae, h_g_ae, h_f_ae_lt, h_g_ae_lt] with x hfx hgx hflt hglt
    by_cases hfg0 : f x + g x = 0
    · have hf0 : f x = 0 := (add_eq_zero.mp hfg0).1
      simp [E, hf0]
    · have hfg_top : f x + g x ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨hflt, hglt⟩).ne
      have hiff : μ.rnDeriv (μ + ν) x = ν.rnDeriv (μ + ν) x ↔ f x = g x :=
        calc μ.rnDeriv (μ + ν) x = ν.rnDeriv (μ + ν) x
            ↔ (f x + g x) * μ.rnDeriv (μ + ν) x = (f x + g x) * ν.rnDeriv (μ + ν) x :=
              (ENNReal.mul_right_inj hfg0 hfg_top).symm
          _ ↔ f x = g x := by rw [hfx, hgx]
      by_cases hxE : x ∈ E
      · have hfg_eq : f x = g x := hiff.mp hxE
        simp [hxE, hfg_eq]
      · have hfg_ne : f x ≠ g x := fun h => hxE (hiff.mpr h)
        simp [hxE, hfg_ne]
  exact ⟨h_meet, h_diff, h_join, h_inter⟩

/-- **`M1` (`lebesgue_via_sum_density`)**: Local Dominating-Measure Reduction.
For any `σ`-finite dominating measure `l` and any `σ`-finite measures `μ, ν ≪ l`,
all four Lebesgue SBIA operations admit exact pointwise formulas in terms of the
Radon–Nikodym densities `f = μ.rnDeriv l` and `g = ν.rnDeriv l`. -/
theorem lebesgue_via_sum_density {l μ ν : Measure X} [SigmaFinite l]
    [SigmaFinite μ] [SigmaFinite ν] (hμ : μ ≪ l) (hν : ν ≪ l) :
    lebMeet μ ν = l.withDensity (fun x => if ν.rnDeriv l x = 0 then 0 else μ.rnDeriv l x) ∧
    lebDiff μ ν = l.withDensity (fun x => if ν.rnDeriv l x = 0 then μ.rnDeriv l x else 0) ∧
    lebJoin μ ν = l.withDensity (fun x => if ν.rnDeriv l x = 0 then μ.rnDeriv l x else ν.rnDeriv l x) ∧
    lebInter μ ν = l.withDensity (fun x => if μ.rnDeriv l x = ν.rnDeriv l x then μ.rnDeriv l x else 0) := by
  have hμ_eq : l.withDensity (μ.rnDeriv l) = μ := Measure.withDensity_rnDeriv_eq μ l hμ
  have hν_eq : l.withDensity (ν.rnDeriv l) = ν := Measure.withDensity_rnDeriv_eq ν l hν
  have : SigmaFinite (l.withDensity (μ.rnDeriv l)) := by rwa [hμ_eq]
  have : SigmaFinite (l.withDensity (ν.rnDeriv l)) := by rwa [hν_eq]
  have h := leb_ops_withDensity (l := l) (Measure.measurable_rnDeriv μ l)
    (Measure.measurable_rnDeriv ν l)
  rwa [hμ_eq, hν_eq] at h

/-! ### Section 3 (`M2`): Complete SBIA Axioms on `σ`-Finite Measures -/

private lemma measurable_ite_zero_left {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then (0 : ℝ≥0∞) else f x) :=
  Measurable.ite (hg (measurableSet_singleton 0)) measurable_const hf

private lemma measurable_ite_zero_right {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then f x else (0 : ℝ≥0∞)) :=
  Measurable.ite (hg (measurableSet_singleton 0)) hf measurable_const

private lemma measurable_ite_join {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then f x else g x) :=
  Measurable.ite (hg (measurableSet_singleton 0)) hf hg

private lemma measurable_ite_inter {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if f x = g x then f x else (0 : ℝ≥0∞)) :=
  Measurable.ite (measurableSet_eq_fun hf hg) hf measurable_const

theorem lebMeet_assoc (μ ν ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebMeet (lebMeet μ ν) ρ = lebMeet μ (lebMeet ν ρ) := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  have hνe := Measure.withDensity_rnDeriv_eq ν l hν
  have hρe := Measure.withDensity_rnDeriv_eq ρ l hρ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hμν : lebMeet μ ν = l.withDensity (fun x => if g x = 0 then 0 else f x) :=
    (lebesgue_via_sum_density hμ hν).1
  have hνρ : lebMeet ν ρ = l.withDensity (fun x => if h x = 0 then 0 else g x) :=
    (lebesgue_via_sum_density hν hρ).1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else f x)) := by
    rw [← hμν]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then 0 else g x)) := by
    rw [← hνρ]; infer_instance
  have : SigmaFinite (l.withDensity f) := by rw [hμe]; infer_instance
  have : SigmaFinite (l.withDensity h) := by rw [hρe]; infer_instance
  rw [hμν, hνρ, ← hμe, ← hρe,
    (leb_ops_withDensity (measurable_ite_zero_left hf hg) hh).1,
    (leb_ops_withDensity hf (measurable_ite_zero_left hg hh)).1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebJoin_assoc (μ ν ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebJoin (lebJoin μ ν) ρ = lebJoin μ (lebJoin ν ρ) := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  have hρe := Measure.withDensity_rnDeriv_eq ρ l hρ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hμν : lebJoin μ ν = l.withDensity (fun x => if g x = 0 then f x else g x) :=
    (lebesgue_via_sum_density hμ hν).2.2.1
  have hνρ : lebJoin ν ρ = l.withDensity (fun x => if h x = 0 then g x else h x) :=
    (lebesgue_via_sum_density hν hρ).2.2.1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then f x else g x)) := by
    rw [← hμν]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then g x else h x)) := by
    rw [← hνρ]; infer_instance
  have : SigmaFinite (l.withDensity f) := by rw [hμe]; infer_instance
  have : SigmaFinite (l.withDensity h) := by rw [hρe]; infer_instance
  rw [hμν, hνρ, ← hμe, ← hρe,
    (leb_ops_withDensity (measurable_ite_join hf hg) hh).2.2.1,
    (leb_ops_withDensity hf (measurable_ite_join hg hh)).2.2.1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebMeet_idem (μ : Measure X) [SigmaFinite μ] : lebMeet μ μ = μ :=
  Measure.withDensity_rnDeriv_eq μ μ Measure.AbsolutelyContinuous.rfl

theorem lebJoin_idem (μ : Measure X) [SigmaFinite μ] : lebJoin μ μ = μ := by
  rw [lebJoin, Measure.singularPart_self, add_zero]

private lemma exists_withDensity_pair (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    ∃ (l : Measure X) (_ : SigmaFinite l) (f g : X → ℝ≥0∞),
      Measurable f ∧ Measurable g ∧
      SigmaFinite (l.withDensity f) ∧ SigmaFinite (l.withDensity g) ∧
      μ = l.withDensity f ∧ ν = l.withDensity g := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe : l.withDensity (μ.rnDeriv l) = μ := Measure.withDensity_rnDeriv_eq μ l hμ
  have hνe : l.withDensity (ν.rnDeriv l) = ν := Measure.withDensity_rnDeriv_eq ν l hν
  exact ⟨l, inferInstance, μ.rnDeriv l, ν.rnDeriv l,
    Measure.measurable_rnDeriv μ l, Measure.measurable_rnDeriv ν l,
    by rwa [hμe], by rwa [hνe], hμe.symm, hνe.symm⟩

theorem lebMeet_lebJoin_left (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet μ (lebJoin μ ν) = μ := by
  obtain ⟨l, _, f, g, hf, hg, _, _, rfl, rfl⟩ := exists_withDensity_pair μ ν
  have h1 := (leb_ops_withDensity (l := l) hf hg).2.2.1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then f x else g x)) := by
    rw [← h1]; infer_instance
  rw [h1, (leb_ops_withDensity (l := l) hf (measurable_ite_join hf hg)).1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebMeet_lebJoin_right (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet (lebJoin ν μ) μ = μ := by
  obtain ⟨l, _, f, g, hf, hg, _, _, rfl, rfl⟩ := exists_withDensity_pair μ ν
  have h1 := (leb_ops_withDensity (l := l) hg hf).2.2.1
  have : SigmaFinite (l.withDensity (fun x => if f x = 0 then g x else f x)) := by
    rw [← h1]; infer_instance
  rw [h1, (leb_ops_withDensity (l := l) (measurable_ite_join hg hf) hf).1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebJoin_lebMeet_left (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebJoin μ (lebMeet μ ν) = μ := by
  obtain ⟨l, _, f, g, hf, hg, _, _, rfl, rfl⟩ := exists_withDensity_pair μ ν
  have h1 := (leb_ops_withDensity (l := l) hf hg).1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else f x)) := by
    rw [← h1]; infer_instance
  rw [h1, (leb_ops_withDensity (l := l) hf (measurable_ite_zero_left hf hg)).2.2.1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebJoin_lebMeet_right (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebJoin (lebMeet ν μ) μ = μ := by
  rw [lebJoin, Measure.singularPart_eq_zero_of_ac (lebMeet_ac_right ν μ), add_zero]

theorem lebMeet_left_handed (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet (lebMeet μ ν) μ = lebMeet μ ν := by
  obtain ⟨l, _, f, g, hf, hg, _, _, rfl, rfl⟩ := exists_withDensity_pair μ ν
  have h1 := (leb_ops_withDensity (l := l) hf hg).1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else f x)) := by
    rw [← h1]; infer_instance
  rw [h1, (leb_ops_withDensity (l := l) (measurable_ite_zero_left hf hg) hf).1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebJoin_left_handed (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebJoin (lebJoin μ ν) μ = lebJoin ν μ := by
  obtain ⟨l, _, f, g, hf, hg, _, _, rfl, rfl⟩ := exists_withDensity_pair μ ν
  have h1 := (leb_ops_withDensity (l := l) hf hg).2.2.1
  have h2 := (leb_ops_withDensity (l := l) hg hf).2.2.1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then f x else g x)) := by
    rw [← h1]; infer_instance
  rw [h1, h2, (leb_ops_withDensity (l := l) (measurable_ite_join hf hg) hf).2.2.1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebMeet_normal (μ ν ρ σ : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite ρ] [SigmaFinite σ] :
    lebMeet (lebMeet (lebMeet μ ν) ρ) σ = lebMeet (lebMeet (lebMeet μ ρ) ν) σ := by
  set l := μ + ν + ρ + σ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le
    (le_trans (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le
    (le_trans (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl)) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hσ : σ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hνe := Measure.withDensity_rnDeriv_eq ν l hν
  have hρe := Measure.withDensity_rnDeriv_eq ρ l hρ
  have hσe := Measure.withDensity_rnDeriv_eq σ l hσ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l; set k := σ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hk := Measure.measurable_rnDeriv σ l
  have hμν : lebMeet μ ν = l.withDensity (fun x => if g x = 0 then 0 else f x) :=
    (lebesgue_via_sum_density hμ hν).1
  have hμρ : lebMeet μ ρ = l.withDensity (fun x => if h x = 0 then 0 else f x) :=
    (lebesgue_via_sum_density hμ hρ).1
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else f x)) := by
    rw [← hμν]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then 0 else f x)) := by
    rw [← hμρ]; infer_instance
  have : SigmaFinite (l.withDensity g) := by rw [hνe]; infer_instance
  have : SigmaFinite (l.withDensity h) := by rw [hρe]; infer_instance
  have : SigmaFinite (l.withDensity k) := by rw [hσe]; infer_instance
  have h1 : lebMeet (lebMeet μ ν) ρ =
      l.withDensity (fun x => if h x = 0 then 0 else if g x = 0 then 0 else f x) := by
    rw [hμν, ← hρe]
    exact (leb_ops_withDensity (measurable_ite_zero_left hf hg) hh).1
  have h2 : lebMeet (lebMeet μ ρ) ν =
      l.withDensity (fun x => if g x = 0 then 0 else if h x = 0 then 0 else f x) := by
    rw [hμρ, ← hνe]
    exact (leb_ops_withDensity (measurable_ite_zero_left hf hh) hg).1
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then 0 else if g x = 0 then 0 else f x)) := by
    rw [← h1]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else if h x = 0 then 0 else f x)) := by
    rw [← h2]; infer_instance
  rw [h1, h2, ← hσe,
    (leb_ops_withDensity (measurable_ite_zero_left (measurable_ite_zero_left hf hg) hh) hk).1,
    (leb_ops_withDensity (measurable_ite_zero_left (measurable_ite_zero_left hf hh) hg) hk).1]
  congr 1; ext x; split_ifs <;> rfl

theorem lebMeet_comm_iff_lebJoin_comm (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet μ ν = lebMeet ν μ ↔ lebJoin μ ν = lebJoin ν μ := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set f := μ.rnDeriv l; set g := ν.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l; have hg := Measure.measurable_rnDeriv ν l
  have hm1 := (lebesgue_via_sum_density hμ hν).1
  have hm2 := (lebesgue_via_sum_density hν hμ).1
  have hj1 := (lebesgue_via_sum_density hμ hν).2.2.1
  have hj2 := (lebesgue_via_sum_density hν hμ).2.2.1
  rw [hm1, hm2, hj1, hj2]
  have h1 : l.withDensity (fun x => if g x = 0 then 0 else f x) =
      l.withDensity (fun x => if f x = 0 then 0 else g x) ↔
      (fun x => if g x = 0 then 0 else f x) =ᵐ[l] (fun x => if f x = 0 then 0 else g x) := by
    constructor
    · intro h
      have h1a := Measure.rnDeriv_withDensity l (measurable_ite_zero_left hf hg)
      have h2a := Measure.rnDeriv_withDensity l (measurable_ite_zero_left hg hf)
      rw [h] at h1a
      exact h1a.symm.trans h2a
    · exact withDensity_congr_ae
  have h2 : l.withDensity (fun x => if g x = 0 then f x else g x) =
      l.withDensity (fun x => if f x = 0 then g x else f x) ↔
      (fun x => if g x = 0 then f x else g x) =ᵐ[l] (fun x => if f x = 0 then g x else f x) := by
    constructor
    · intro h
      have h1a := Measure.rnDeriv_withDensity l (measurable_ite_join hf hg)
      have h2a := Measure.rnDeriv_withDensity l (measurable_ite_join hg hf)
      rw [h] at h1a
      exact h1a.symm.trans h2a
    · exact withDensity_congr_ae
  rw [h1, h2]
  constructor
  · intro h
    filter_upwards [h] with x hx
    by_cases hfx : f x = 0 <;> by_cases hgx : g x = 0 <;> simp_all
  · intro h
    filter_upwards [h] with x hx
    by_cases hfx : f x = 0 <;> by_cases hgx : g x = 0 <;> simp_all

theorem lebMeet_lebJoin_distrib_left (μ ν ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebMeet μ (lebJoin ν ρ) = lebJoin (lebMeet μ ν) (lebMeet μ ρ) := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hνρ := (lebesgue_via_sum_density hν hρ).2.2.1
  have hμν := (lebesgue_via_sum_density hμ hν).1
  have hμρ := (lebesgue_via_sum_density hμ hρ).1
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then g x else h x)) := by
    rw [← hνρ]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if g x = 0 then 0 else f x)) := by
    rw [← hμν]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then 0 else f x)) := by
    rw [← hμρ]; infer_instance
  have : SigmaFinite (l.withDensity f) := by rw [hμe]; infer_instance
  rw [hνρ, hμν, hμρ]
  conv_lhs => rw [← hμe]
  rw [(leb_ops_withDensity hf (measurable_ite_join hg hh)).1,
    (leb_ops_withDensity (measurable_ite_zero_left hf hg) (measurable_ite_zero_left hf hh)).2.2.1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebMeet_lebJoin_distrib_right (μ ν ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebMeet (lebJoin ν ρ) μ = lebJoin (lebMeet ν μ) (lebMeet ρ μ) := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hνρ := (lebesgue_via_sum_density hν hρ).2.2.1
  have hνμ := (lebesgue_via_sum_density hν hμ).1
  have hρμ := (lebesgue_via_sum_density hρ hμ).1
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then g x else h x)) := by
    rw [← hνρ]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if f x = 0 then 0 else g x)) := by
    rw [← hνμ]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if f x = 0 then 0 else h x)) := by
    rw [← hρμ]; infer_instance
  have : SigmaFinite (l.withDensity f) := by rw [hμe]; infer_instance
  rw [hνρ, hνμ, hρμ]
  conv_lhs => rw [← hμe]
  rw [(leb_ops_withDensity (measurable_ite_join hg hh) hf).1,
    (leb_ops_withDensity (measurable_ite_zero_left hg hf) (measurable_ite_zero_left hh hf)).2.2.1]
  congr 1; ext x; split_ifs <;> simp_all

theorem lebJoin_lebMeet_distrib_right (μ ν ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebJoin (lebMeet ν ρ) μ = lebMeet (lebJoin ν μ) (lebJoin ρ μ) := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l; set h := ρ.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l
  have hg := Measure.measurable_rnDeriv ν l
  have hh := Measure.measurable_rnDeriv ρ l
  have hνρ := (lebesgue_via_sum_density hν hρ).1
  have hνμ := (lebesgue_via_sum_density hν hμ).2.2.1
  have hρμ := (lebesgue_via_sum_density hρ hμ).2.2.1
  have : SigmaFinite (l.withDensity (fun x => if h x = 0 then 0 else g x)) := by
    rw [← hνρ]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if f x = 0 then g x else f x)) := by
    rw [← hνμ]; infer_instance
  have : SigmaFinite (l.withDensity (fun x => if f x = 0 then h x else f x)) := by
    rw [← hρμ]; infer_instance
  have : SigmaFinite (l.withDensity f) := by rw [hμe]; infer_instance
  rw [hνρ, hνμ, hρμ]
  conv_lhs => rw [← hμe]
  rw [(leb_ops_withDensity (measurable_ite_zero_left hg hh) hf).2.2.1,
    (leb_ops_withDensity (measurable_ite_join hg hf) (measurable_ite_join hh hf)).1]
  congr 1; ext x; split_ifs <;> simp_all

@[simp] theorem lebMeet_zero (μ : Measure X) : lebMeet μ 0 = 0 := by
  simp [lebMeet]

@[simp] theorem zero_lebMeet (μ : Measure X) : lebMeet 0 μ = 0 := by
  have h : lebMeet (0 : Measure X) μ ≤ 0 := lebMeet_le_left 0 μ
  exact le_antisymm h (Measure.zero_le _)

@[simp] theorem lebJoin_zero (μ : Measure X) : lebJoin μ 0 = μ := by
  simp [lebJoin]

@[simp] theorem zero_lebJoin (μ : Measure X) : lebJoin 0 μ = μ := by
  simp [lebJoin]

@[simp] theorem lebDiff_zero (μ : Measure X) : lebDiff μ 0 = μ := by
  simp [lebDiff]

@[simp] theorem zero_lebDiff (μ : Measure X) : lebDiff 0 μ = 0 := by
  simp [lebDiff]

@[simp] theorem lebDiff_self (μ : Measure X) : lebDiff μ μ = 0 := by
  simp [lebDiff]

theorem lebDiff_lebMeet_eq_zero (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet (lebDiff μ ν) (lebMeet μ ν) = 0 := by
  have hms : lebDiff μ ν ⟂ₘ lebMeet μ ν :=
    (lebDiff_mutuallySingular_right μ ν).mono_ac Measure.AbsolutelyContinuous.rfl
      (lebMeet_ac_right μ ν)
  exact (Measure.withDensity_rnDeriv_eq_zero _ _).mpr hms

theorem lebMeet_lebDiff_eq_zero (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet (lebMeet μ ν) (lebDiff μ ν) = 0 := by
  have hms : lebMeet μ ν ⟂ₘ lebDiff μ ν :=
    ((lebDiff_mutuallySingular_right μ ν).mono_ac Measure.AbsolutelyContinuous.rfl
      (lebMeet_ac_right μ ν)).symm
  exact (Measure.withDensity_rnDeriv_eq_zero _ _).mpr hms

theorem lebDiff_lebJoin_lebMeet (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebJoin (lebDiff μ ν) (lebMeet μ ν) = μ := by
  have hms : lebDiff μ ν ⟂ₘ lebMeet μ ν :=
    (lebDiff_mutuallySingular_right μ ν).mono_ac Measure.AbsolutelyContinuous.rfl
      (lebMeet_ac_right μ ν)
  rw [lebJoin, (Measure.singularPart_eq_self).mpr hms, lebMeet_add_lebDiff]

theorem lebMeet_lebJoin_lebDiff (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebJoin (lebMeet μ ν) (lebDiff μ ν) = μ := by
  have hms : lebMeet μ ν ⟂ₘ lebDiff μ ν :=
    ((lebDiff_mutuallySingular_right μ ν).mono_ac Measure.AbsolutelyContinuous.rfl
      (lebMeet_ac_right μ ν)).symm
  rw [lebJoin, (Measure.singularPart_eq_self).mpr hms, lebDiff_add_lebMeet]

/-- Density characterization of Leech's natural partial order `lebLE`:
under any dominating `l`, `μ ≤_Leb ν ↔ ∀ᵐ x ∂l, μ.rnDeriv l x = 0 ∨ μ.rnDeriv l x = ν.rnDeriv l x`. -/
lemma lebLE_iff_ae_zero_or_eq {l μ ν : Measure X} [SigmaFinite l]
    [SigmaFinite μ] [SigmaFinite ν] (hμ : μ ≪ l) (hν : ν ≪ l) :
    lebLE μ ν ↔ ∀ᵐ x ∂l, μ.rnDeriv l x = 0 ∨ μ.rnDeriv l x = ν.rnDeriv l x := by
  have hμe := Measure.withDensity_rnDeriv_eq μ l hμ
  set f := μ.rnDeriv l; set g := ν.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l; have hg := Measure.measurable_rnDeriv ν l
  have hm1 := (lebesgue_via_sum_density hμ hν).1
  have hm2 := (lebesgue_via_sum_density hν hμ).1
  rw [lebLE, hm1, hm2]
  have h1 : l.withDensity (fun x => if g x = 0 then 0 else f x) = μ ↔
      (fun x => if g x = 0 then 0 else f x) =ᵐ[l] f := by
    rw [← hμe]
    constructor
    · intro h
      have ha := Measure.rnDeriv_withDensity l (measurable_ite_zero_left hf hg)
      have hb := Measure.rnDeriv_withDensity l hf
      rw [h] at ha
      exact ha.symm.trans hb
    · exact withDensity_congr_ae
  have h2 : l.withDensity (fun x => if f x = 0 then 0 else g x) = μ ↔
      (fun x => if f x = 0 then 0 else g x) =ᵐ[l] f := by
    rw [← hμe]
    constructor
    · intro h
      have ha := Measure.rnDeriv_withDensity l (measurable_ite_zero_left hg hf)
      have hb := Measure.rnDeriv_withDensity l hf
      rw [h] at ha
      exact ha.symm.trans hb
    · exact withDensity_congr_ae
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    filter_upwards [ha, hb] with x hax hbx
    by_cases hfx : f x = 0
    · exact Or.inl hfx
    · simp [hfx] at hbx
      exact Or.inr hbx.symm
  · intro h
    constructor
    · filter_upwards [h] with x hx
      rcases hx with hf0 | hfg
      · simp [hf0]
      · split_ifs <;> simp_all
    · filter_upwards [h] with x hx
      rcases hx with hf0 | hfg
      · simp [hf0]
      · split_ifs <;> simp_all

theorem lebLE_refl (μ : Measure X) [SigmaFinite μ] : lebLE μ μ :=
  ⟨lebMeet_idem μ, lebMeet_idem μ⟩

theorem lebLE_antisymm {μ ν : Measure X} (h1 : lebLE μ ν) (h2 : lebLE ν μ) : μ = ν := by
  rw [← h1.1, h2.2]

theorem lebLE_trans {μ ν ρ : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (h1 : lebLE μ ν) (h2 : lebLE ν ρ) : lebLE μ ρ := by
  set l := μ + ν + ρ
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  rw [lebLE_iff_ae_zero_or_eq hμ hν] at h1
  rw [lebLE_iff_ae_zero_or_eq hν hρ] at h2
  rw [lebLE_iff_ae_zero_or_eq hμ hρ]
  filter_upwards [h1, h2] with x hx1 hx2
  rcases hx1 with hfx | hfg
  · exact Or.inl hfx
  · rcases hx2 with hgx | hgh
    · exact Or.inl (hfg.trans hgx)
    · exact Or.inr (hfg.trans hgh)

theorem lebInter_le_left (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebLE (lebInter μ ν) μ := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hi_ac : lebInter μ ν ≪ l := (Measure.absolutelyContinuous_of_le (lebInter_le_measure_left μ ν)).trans hμ
  rw [lebLE_iff_ae_zero_or_eq hi_ac hμ]
  have hi_eq := (lebesgue_via_sum_density hμ hν).2.2.2
  have hi_rn : (lebInter μ ν).rnDeriv l =ᵐ[l]
      fun x => if μ.rnDeriv l x = ν.rnDeriv l x then μ.rnDeriv l x else 0 := by
    rw [hi_eq]
    exact Measure.rnDeriv_withDensity l (measurable_ite_inter
      (Measure.measurable_rnDeriv μ l) (Measure.measurable_rnDeriv ν l))
  filter_upwards [hi_rn] with x hx
  rw [hx]
  by_cases hfg : μ.rnDeriv l x = ν.rnDeriv l x <;> simp [hfg]

theorem lebInter_le_right (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebLE (lebInter μ ν) ν := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hi_ac : lebInter μ ν ≪ l := (Measure.absolutelyContinuous_of_le (lebInter_le_measure_left μ ν)).trans hμ
  rw [lebLE_iff_ae_zero_or_eq hi_ac hν]
  have hi_eq := (lebesgue_via_sum_density hμ hν).2.2.2
  have hi_rn : (lebInter μ ν).rnDeriv l =ᵐ[l]
      fun x => if μ.rnDeriv l x = ν.rnDeriv l x then μ.rnDeriv l x else 0 := by
    rw [hi_eq]
    exact Measure.rnDeriv_withDensity l (measurable_ite_inter
      (Measure.measurable_rnDeriv μ l) (Measure.measurable_rnDeriv ν l))
  filter_upwards [hi_rn] with x hx
  rw [hx]
  by_cases hfg : μ.rnDeriv l x = ν.rnDeriv l x <;> simp [hfg]

theorem le_lebInter_iff (μ ν ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebLE ρ (lebInter μ ν) ↔ lebLE ρ μ ∧ lebLE ρ ν := by
  constructor
  · intro h
    exact ⟨lebLE_trans h (lebInter_le_left μ ν), lebLE_trans h (lebInter_le_right μ ν)⟩
  · rintro ⟨h1, h2⟩
    set l := μ + ν + ρ
    have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
    have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
    have hρ : ρ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    have hi_ac : lebInter μ ν ≪ l :=
      (Measure.absolutelyContinuous_of_le (lebInter_le_measure_left μ ν)).trans hμ
    rw [lebLE_iff_ae_zero_or_eq hρ hμ] at h1
    rw [lebLE_iff_ae_zero_or_eq hρ hν] at h2
    rw [lebLE_iff_ae_zero_or_eq hρ hi_ac]
    have hi_eq := (lebesgue_via_sum_density hμ hν).2.2.2
    have hi_rn : (lebInter μ ν).rnDeriv l =ᵐ[l]
        fun x => if μ.rnDeriv l x = ν.rnDeriv l x then μ.rnDeriv l x else 0 := by
      rw [hi_eq]
      exact Measure.rnDeriv_withDensity l (measurable_ite_inter
        (Measure.measurable_rnDeriv μ l) (Measure.measurable_rnDeriv ν l))
    filter_upwards [h1, h2, hi_rn] with x hx1 hx2 hxi
    rw [hxi]
    rcases hx1 with hr0 | hrf
    · exact Or.inl hr0
    · rcases hx2 with hr0 | hrg
      · exact Or.inl hr0
      · have hfg : μ.rnDeriv l x = ν.rnDeriv l x := hrf.symm.trans hrg
        simp [hfg, hrf]

theorem lebInter_comm (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebInter μ ν = lebInter ν μ :=
  lebLE_antisymm
    ((le_lebInter_iff ν μ (lebInter μ ν)).mpr ⟨lebInter_le_right μ ν, lebInter_le_left μ ν⟩)
    ((le_lebInter_iff μ ν (lebInter ν μ)).mpr ⟨lebInter_le_right ν μ, lebInter_le_left ν μ⟩)

theorem lebInter_assoc (μ ν ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    lebInter (lebInter μ ν) ρ = lebInter μ (lebInter ν ρ) := by
  apply lebLE_antisymm
  · rw [le_lebInter_iff, le_lebInter_iff]
    exact ⟨lebLE_trans (lebInter_le_left _ _) (lebInter_le_left _ _),
      lebLE_trans (lebInter_le_left _ _) (lebInter_le_right _ _), lebInter_le_right _ _⟩
  · rw [le_lebInter_iff, le_lebInter_iff]
    exact ⟨⟨lebInter_le_left _ _, lebLE_trans (lebInter_le_right _ _) (lebInter_le_left _ _)⟩,
      lebLE_trans (lebInter_le_right _ _) (lebInter_le_right _ _)⟩

theorem lebInter_idem (μ : Measure X) [SigmaFinite μ] : lebInter μ μ = μ :=
  lebLE_antisymm (lebInter_le_left μ μ) ((le_lebInter_iff μ μ μ).mpr ⟨lebLE_refl μ, lebLE_refl μ⟩)

/-- **`M2` (`lebesgue_sbia_axioms`)**: Bundled verification of all Skew Boolean
Intersection Algebra (SBIA) laws on `σ`-finite measures over an arbitrary
measurable space `X`. -/
theorem lebesgue_sbia_axioms (μ ν ρ σ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] [SigmaFinite σ] :
    lebMeet (lebMeet μ ν) ρ = lebMeet μ (lebMeet ν ρ) ∧
    lebJoin (lebJoin μ ν) ρ = lebJoin μ (lebJoin ν ρ) ∧
    lebMeet μ μ = μ ∧
    lebJoin μ μ = μ ∧
    lebMeet μ (lebJoin μ ν) = μ ∧
    lebMeet (lebJoin ν μ) μ = μ ∧
    lebJoin μ (lebMeet μ ν) = μ ∧
    lebJoin (lebMeet ν μ) μ = μ ∧
    lebMeet (lebMeet μ ν) μ = lebMeet μ ν ∧
    lebJoin (lebJoin μ ν) μ = lebJoin ν μ ∧
    lebMeet (lebMeet (lebMeet μ ν) ρ) σ = lebMeet (lebMeet (lebMeet μ ρ) ν) σ ∧
    (lebMeet μ ν = lebMeet ν μ ↔ lebJoin μ ν = lebJoin ν μ) ∧
    lebMeet μ (lebJoin ν ρ) = lebJoin (lebMeet μ ν) (lebMeet μ ρ) ∧
    lebMeet (lebJoin ν ρ) μ = lebJoin (lebMeet ν μ) (lebMeet ρ μ) ∧
    lebJoin (lebMeet ν ρ) μ = lebMeet (lebJoin ν μ) (lebJoin ρ μ) ∧
    lebMeet (lebDiff μ ν) (lebMeet μ ν) = 0 ∧
    lebMeet (lebMeet μ ν) (lebDiff μ ν) = 0 ∧
    lebJoin (lebDiff μ ν) (lebMeet μ ν) = μ ∧
    lebJoin (lebMeet μ ν) (lebDiff μ ν) = μ ∧
    (lebLE ρ (lebInter μ ν) ↔ lebLE ρ μ ∧ lebLE ρ ν) :=
  ⟨lebMeet_assoc μ ν ρ, lebJoin_assoc μ ν ρ, lebMeet_idem μ, lebJoin_idem μ,
   lebMeet_lebJoin_left μ ν, lebMeet_lebJoin_right μ ν, lebJoin_lebMeet_left μ ν,
   lebJoin_lebMeet_right μ ν, lebMeet_left_handed μ ν, lebJoin_left_handed μ ν,
   lebMeet_normal μ ν ρ σ, lebMeet_comm_iff_lebJoin_comm μ ν,
   lebMeet_lebJoin_distrib_left μ ν ρ, lebMeet_lebJoin_distrib_right μ ν ρ,
   lebJoin_lebMeet_distrib_right μ ν ρ, lebDiff_lebMeet_eq_zero μ ν,
   lebMeet_lebDiff_eq_zero μ ν, lebDiff_lebJoin_lebMeet μ ν, lebMeet_lebJoin_lebDiff μ ν,
   le_lebInter_iff μ ν ρ⟩

/-- Canonical `SkewBooleanIntersectionAlgebra` structure on `SigmaFiniteMeasure X`. -/
noncomputable def instSkewBooleanIntersectionAlgebraSigmaFiniteMeasure :
    SkewBooleanIntersectionAlgebra (SigmaFiniteMeasure X) where
  smeet a b := ⟨lebMeet a.1 b.1, by have := a.2; infer_instance⟩
  sjoin a b := ⟨lebJoin a.1 b.1, by have := a.2; have := b.2; infer_instance⟩
  sdiff a b := ⟨lebDiff a.1 b.1, by have := a.2; infer_instance⟩
  sinter a b := ⟨lebInter a.1 b.1, by have := a.2; infer_instance⟩
  zero := ⟨0, inferInstance⟩
  smeet_assoc a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; exact lebMeet_assoc a.1 b.1 c.1)
  sjoin_assoc a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; exact lebJoin_assoc a.1 b.1 c.1)
  smeet_idem a := Subtype.ext (by have := a.2; exact lebMeet_idem a.1)
  sjoin_idem a := Subtype.ext (by have := a.2; exact lebJoin_idem a.1)
  smeet_sjoin_left a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebMeet_lebJoin_left a.1 b.1)
  smeet_sjoin_right a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebMeet_lebJoin_right a.1 b.1)
  sjoin_smeet_left a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebJoin_lebMeet_left a.1 b.1)
  sjoin_smeet_right a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebJoin_lebMeet_right a.1 b.1)
  smeet_left_handed a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebMeet_left_handed a.1 b.1)
  sjoin_left_handed a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebJoin_left_handed a.1 b.1)
  smeet_normal a b c d := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; have := d.2; exact lebMeet_normal a.1 b.1 c.1 d.1)
  smeet_comm_iff_sjoin_comm a b := by
    have := a.2; have := b.2
    simp only [Subtype.ext_iff]
    exact lebMeet_comm_iff_lebJoin_comm a.1 b.1
  smeet_sjoin_distrib_left a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; exact lebMeet_lebJoin_distrib_left a.1 b.1 c.1)
  smeet_sjoin_distrib_right a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; exact lebMeet_lebJoin_distrib_right a.1 b.1 c.1)
  sjoin_smeet_distrib_right a b c := Subtype.ext (by
    have := a.2; have := b.2; have := c.2; exact lebJoin_lebMeet_distrib_right a.1 b.1 c.1)
  smeet_zero a := Subtype.ext (lebMeet_zero a.1)
  zero_smeet a := Subtype.ext (zero_lebMeet a.1)
  sjoin_zero a := Subtype.ext (lebJoin_zero a.1)
  zero_sjoin a := Subtype.ext (zero_lebJoin a.1)
  sdiff_smeet_eq_zero a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebDiff_lebMeet_eq_zero a.1 b.1)
  smeet_sdiff_eq_zero a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebMeet_lebDiff_eq_zero a.1 b.1)
  sdiff_sjoin_smeet a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebDiff_lebJoin_lebMeet a.1 b.1)
  smeet_sjoin_sdiff a b := Subtype.ext (by
    have := a.2; have := b.2; exact lebMeet_lebJoin_lebDiff a.1 b.1)
  sinter_le_left a b := by
    have := a.2; have := b.2
    have h := lebInter_le_left a.1 b.1
    exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  sinter_le_right a b := by
    have := a.2; have := b.2
    have h := lebInter_le_right a.1 b.1
    exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  le_sinter a b c hca hcb := by
    have := a.2; have := b.2; have := c.2
    have h := (le_lebInter_iff a.1 b.1 c.1).mpr
      ⟨⟨congrArg Subtype.val hca.1, congrArg Subtype.val hca.2⟩,
       ⟨congrArg Subtype.val hcb.1, congrArg Subtype.val hcb.2⟩⟩
    exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

/-! ### Section 4 (`M3`): Order-Theoretic Dictionary -/

theorem lebPreorder_iff_ac (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebPreorder μ ν ↔ μ ≪ ν := by
  rw [lebPreorder, lebMeet, Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq]

theorem lebD_iff_equiv_ac (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebD μ ν ↔ μ ≪ ν ∧ ν ≪ μ := by
  rw [lebD, lebPreorder_iff_ac, lebPreorder_iff_ac]

theorem lebDiff_eq_zero_iff_ac (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebDiff μ ν = 0 ↔ μ ≪ ν :=
  Measure.singularPart_eq_zero μ ν

theorem lebMeet_eq_zero_iff_mutuallySingular (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet μ ν = 0 ↔ μ ⟂ₘ ν :=
  Measure.withDensity_rnDeriv_eq_zero μ ν

theorem lebLE_iff_exists_restrict (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebLE μ ν ↔ ∃ A : Set X, MeasurableSet A ∧ μ = ν.restrict A := by
  constructor
  · intro h
    set l := μ + ν
    have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    have hae := (lebLE_iff_ae_zero_or_eq hμ hν).mp h
    set A : Set X := {x | μ.rnDeriv l x ≠ 0}
    have hA : MeasurableSet A := (Measure.measurable_rnDeriv μ l) (measurableSet_singleton 0).compl
    refine ⟨A, hA, ?_⟩
    rw [← Measure.withDensity_rnDeriv_eq μ l hμ, ← Measure.withDensity_rnDeriv_eq ν l hν,
      withDensity_indicator_eq_restrict l hA]
    refine withDensity_congr_ae ?_
    filter_upwards [hae] with x hx
    rcases hx with hf0 | hfg
    · simp [A, hf0]
    · by_cases hfx : μ.rnDeriv l x = 0
      · simp [A, hfx]
      · rw [Set.indicator_of_mem hfx, hfg]
  · rintro ⟨A, hA, rfl⟩
    have h_ac : ν.restrict A ≪ ν := Measure.restrict_le_self.absolutelyContinuous
    set l := ν
    have hμe : l.withDensity (A.indicator 1) = ν.restrict A := by
      have h1 : l.withDensity (1 : X → ℝ≥0∞) = l := withDensity_one
      rw [← withDensity_indicator_eq_restrict l hA, h1]
    rw [lebLE_iff_ae_zero_or_eq h_ac Measure.AbsolutelyContinuous.rfl]
    have h1 : (ν.restrict A).rnDeriv ν =ᵐ[ν] A.indicator (1 : X → ℝ≥0∞) := by
      rw [← hμe]
      exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hA)
    have h2 : ν.rnDeriv ν =ᵐ[ν] 1 := Measure.rnDeriv_self ν
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hxA : x ∈ A <;> simp [hxA]

theorem lebLE_iff_le_and_mutuallySingular_sub (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    lebLE μ ν ↔ μ ≤ ν ∧ μ ⟂ₘ (ν - μ) := by
  rw [lebLE_iff_exists_restrict]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨Measure.restrict_le_self, ?_⟩
    refine ⟨Aᶜ, hA.compl, ?_, ?_⟩
    · rw [Measure.restrict_apply hA.compl, compl_inter_self, measure_empty]
    · rw [compl_compl, Measure.sub_apply hA Measure.restrict_le_self,
        Measure.restrict_apply_self, tsub_self]
  · rintro ⟨hle, hms⟩
    obtain ⟨S, hS, hμS, hsubSc⟩ := hms
    refine ⟨Sᶜ, hS.compl, ?_⟩
    ext B hB
    rw [Measure.restrict_apply hB]
    have hμB : μ B = μ (B ∩ Sᶜ) + μ (B ∩ S) := by
      rw [add_comm, ← measure_union
        (disjoint_left.mpr fun x (hx1 : x ∈ B ∩ S) (hx2 : x ∈ B ∩ Sᶜ) => hx2.2 hx1.2)
        (hB.inter hS.compl), inter_union_compl]
    have hμBS : μ (B ∩ S) = 0 := measure_mono_null inter_subset_right hμS
    have hsubBS : (ν - μ) (B ∩ Sᶜ) = 0 := measure_mono_null inter_subset_right hsubSc
    rw [Measure.sub_apply (hB.inter hS.compl) hle] at hsubBS
    have hμ_le_ν : μ (B ∩ Sᶜ) ≤ ν (B ∩ Sᶜ) := hle (B ∩ Sᶜ)
    have hν_le_μ : ν (B ∩ Sᶜ) ≤ μ (B ∩ Sᶜ) := tsub_eq_zero_iff_le.mp hsubBS
    rw [hμB, hμBS, add_zero]
    exact le_antisymm hμ_le_ν hν_le_μ

/-- **`M3` (`lebesgue_order_dictionary`)**: Exact order-theoretic dictionary
identifying `lebPreorder`, `lebD`, `lebLE`, and zero-laws with classical
measure-theoretic relations. -/
theorem lebesgue_order_dictionary (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (lebPreorder μ ν ↔ μ ≪ ν) ∧
    (lebD μ ν ↔ μ ≪ ν ∧ ν ≪ μ) ∧
    (lebLE μ ν ↔ ∃ A : Set X, MeasurableSet A ∧ μ = ν.restrict A) ∧
    (lebLE μ ν ↔ μ ≤ ν ∧ μ ⟂ₘ (ν - μ)) ∧
    (lebMeet μ ν = 0 ↔ μ ⟂ₘ ν) ∧
    (lebDiff μ ν = 0 ↔ μ ≪ ν) :=
  ⟨lebPreorder_iff_ac μ ν, lebD_iff_equiv_ac μ ν, lebLE_iff_exists_restrict μ ν,
   lebLE_iff_le_and_mutuallySingular_sub μ ν, lebMeet_eq_zero_iff_mutuallySingular μ ν,
   lebDiff_eq_zero_iff_ac μ ν⟩

/-! ### Section 5 (`M4`): Modular Valuation, 3-Part TV Commutator, and `[1, 2]` Excess Law -/

/-- Exact modular additive valuation on all `σ`-finite measures:
`(μ ∧_Leb ν) + (μ ∨_Leb ν) = μ + ν`. -/
theorem lebMeet_add_lebJoin (μ ν : Measure X) [μ.HaveLebesgueDecomposition ν] :
    lebMeet μ ν + lebJoin μ ν = μ + ν := by
  rw [lebJoin, ← add_assoc, add_comm (lebMeet μ ν) ν, add_assoc,
    show lebMeet μ ν + μ.singularPart ν = μ from lebMeet_add_lebDiff μ ν, add_comm]

/-- Helper: total variation of `l.withDensityᵥ f` for any integrable `f : X → ℝ`. -/
theorem totalVariation_withDensityᵥ {l : Measure X} {f : X → ℝ} (hf : Integrable f l) :
    SignedMeasure.totalVariation (l.withDensityᵥ f) =
      l.withDensity (fun x => ENNReal.ofReal |f x|) := by
  let g := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have hfg : f =ᵐ[l] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgi : Integrable g l := hf.congr hfg
  have hwd : l.withDensityᵥ f = l.withDensityᵥ g := WithDensityᵥEq.congr_ae hfg
  rw [hwd]
  have hp_fin : IsFiniteMeasure (l.withDensity (fun x => ENNReal.ofReal (g x))) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  have hn_fin : IsFiniteMeasure (l.withDensity (fun x => ENNReal.ofReal (-g x))) :=
    isFiniteMeasure_withDensity_ofReal hgi.neg.2
  have hms : l.withDensity (fun x => ENNReal.ofReal (g x)) ⟂ₘ
      l.withDensity (fun x => ENNReal.ofReal (-g x)) := by
    refine ⟨{x | g x ≤ 0}, measurableSet_le hgm measurable_const, ?_, ?_⟩
    · rw [withDensity_apply _ (measurableSet_le hgm measurable_const)]
      exact setLIntegral_eq_zero (measurableSet_le hgm measurable_const) fun x hx =>
        ENNReal.ofReal_eq_zero.mpr hx
    · rw [withDensity_apply _ (measurableSet_le hgm measurable_const).compl]
      exact setLIntegral_eq_zero (measurableSet_le hgm measurable_const).compl fun x hx => by
        have hpos : 0 < g x := lt_of_not_ge hx
        exact ENNReal.ofReal_eq_zero.mpr (by linarith)
  let j : JordanDecomposition X :=
    { posPart := l.withDensity (fun x => ENNReal.ofReal (g x))
      negPart := l.withDensity (fun x => ENNReal.ofReal (-g x))
      posPart_finite := hp_fin
      negPart_finite := hn_fin
      mutuallySingular := hms }
  let sg : SignedMeasure X := l.withDensityᵥ g
  have hj : sg = j.toSignedMeasure := by
    change l.withDensityᵥ g = _
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hgi]
    rfl
  have hjd : sg.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq hj
  change sg.totalVariation = _
  rw [SignedMeasure.totalVariation, hjd]
  change l.withDensity (fun x => ENNReal.ofReal (g x)) +
      l.withDensity (fun x => ENNReal.ofReal (-g x)) =
      l.withDensity (fun x => ENNReal.ofReal |f x|)
  rw [← withDensity_add_left (f := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hgm)]
  refine withDensity_congr_ae ?_
  filter_upwards [hfg] with x hx
  simp only [Pi.add_apply]
  rw [hx]
  rcases le_total 0 (g x) with h0 | h0
  · rw [abs_of_nonneg h0, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h0), add_zero]
  · rw [abs_of_nonpos h0, ENNReal.ofReal_eq_zero.mpr h0, zero_add]

private lemma integrable_toReal_rnDeriv_of_finite (μ l : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x => (μ.rnDeriv l x).toReal) l :=
  integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv μ l).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top μ l).ne

/-- Total-variation distance `‖μ - ν‖_TV` between two finite measures. -/
noncomputable def tvDist (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  ((μ.toSignedMeasure - ν.toSignedMeasure).totalVariation Set.univ).toReal

/-- Representation of `tvDist μ ν` as `∫ |dμ/dl - dν/dl| dl` for any finite dominating `l`. -/
theorem tvDist_eq_integral_abs {l μ ν : Measure X} [IsFiniteMeasure l]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ ≪ l) (hν : ν ≪ l) :
    tvDist μ ν = ∫ x, |(μ.rnDeriv l x).toReal - (ν.rnDeriv l x).toReal| ∂l := by
  have hf_int : Integrable (fun x => (μ.rnDeriv l x).toReal) l :=
    integrable_toReal_rnDeriv_of_finite μ l
  have hg_int : Integrable (fun x => (ν.rnDeriv l x).toReal) l :=
    integrable_toReal_rnDeriv_of_finite ν l
  have hμ_sm : μ.toSignedMeasure = l.withDensityᵥ (fun x => (μ.rnDeriv l x).toReal) := by
    have hlt : ∫⁻ x, μ.rnDeriv l x ∂l ≠ ∞ :=
      (Measure.lintegral_rnDeriv_lt_top μ l).ne
    have h1 := withDensityᵥ_toReal (Measure.measurable_rnDeriv μ l).aemeasurable hlt
    rw [h1]
    have h2 : l.withDensity (μ.rnDeriv l) = μ := Measure.withDensity_rnDeriv_eq μ l hμ
    exact Measure.toSignedMeasure_congr h2.symm
  have hν_sm : ν.toSignedMeasure = l.withDensityᵥ (fun x => (ν.rnDeriv l x).toReal) := by
    have hlt : ∫⁻ x, ν.rnDeriv l x ∂l ≠ ∞ :=
      (Measure.lintegral_rnDeriv_lt_top ν l).ne
    have h1 := withDensityᵥ_toReal (Measure.measurable_rnDeriv ν l).aemeasurable hlt
    rw [h1]
    have h2 : l.withDensity (ν.rnDeriv l) = ν := Measure.withDensity_rnDeriv_eq ν l hν
    exact Measure.toSignedMeasure_congr h2.symm
  have hsub : μ.toSignedMeasure - ν.toSignedMeasure =
      l.withDensityᵥ ((fun x => (μ.rnDeriv l x).toReal) - (fun x => (ν.rnDeriv l x).toReal)) := by
    rw [hμ_sm, hν_sm, ← withDensityᵥ_sub hf_int hg_int]
  rw [tvDist, hsub, totalVariation_withDensityᵥ (hf_int.sub hg_int),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => abs_nonneg _)
      (hf_int.sub hg_int).abs.aestronglyMeasurable]
  rfl

/-- Exact 3-Part Total-Variation Commutator Identity:
`‖μ - ν‖_TV = ‖μ ∧ ν - ν ∧ μ‖_TV + (μ \ ν)(X) + (ν \ μ)(X)`. -/
theorem tvDist_commutator_identity (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν =
      tvDist (lebMeet μ ν) (lebMeet ν μ) +
      (lebDiff μ ν Set.univ).toReal +
      (lebDiff ν μ Set.univ).toReal := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hm1_ac : lebMeet μ ν ≪ l := (Measure.absolutelyContinuous_of_le (lebMeet_le_left μ ν)).trans hμ
  have hm2_ac : lebMeet ν μ ≪ l := (Measure.absolutelyContinuous_of_le (lebMeet_le_left ν μ)).trans hν
  rw [tvDist_eq_integral_abs hμ hν, tvDist_eq_integral_abs hm1_ac hm2_ac]
  set f := μ.rnDeriv l; set g := ν.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l; have hg := Measure.measurable_rnDeriv ν l
  have hfi : Integrable (fun x => (f x).toReal) l := integrable_toReal_rnDeriv_of_finite μ l
  have hgi : Integrable (fun x => (g x).toReal) l := integrable_toReal_rnDeriv_of_finite ν l
  have hm1_rn : (lebMeet μ ν).rnDeriv l =ᵐ[l] fun x => if g x = 0 then 0 else f x := by
    rw [(lebesgue_via_sum_density hμ hν).1]
    exact Measure.rnDeriv_withDensity l (measurable_ite_zero_left hf hg)
  have hm2_rn : (lebMeet ν μ).rnDeriv l =ᵐ[l] fun x => if f x = 0 then 0 else g x := by
    rw [(lebesgue_via_sum_density hν hμ).1]
    exact Measure.rnDeriv_withDensity l (measurable_ite_zero_left hg hf)
  have hd1_val : (lebDiff μ ν Set.univ).toReal =
      ∫ x, (if g x = 0 then (f x).toReal else 0) ∂l := by
    rw [(lebesgue_via_sum_density hμ hν).2.1, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hnonneg : ∀ x, 0 ≤ (if g x = 0 then (f x).toReal else 0) := fun x => by
      split_ifs <;> positivity
    have hmeas : AEStronglyMeasurable (fun x => if g x = 0 then (f x).toReal else 0) l :=
      (Measurable.ite (hg (measurableSet_singleton 0))
        (ENNReal.measurable_toReal.comp hf) measurable_const).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hmeas]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ l] with x hflt
    change (if g x = 0 then f x else 0) = ENNReal.ofReal (if g x = 0 then (f x).toReal else 0)
    by_cases hgx : g x = 0
    · simp only [hgx, ↓reduceIte]; exact (ENNReal.ofReal_toReal hflt.ne).symm
    · simp [hgx]
  have hd2_val : (lebDiff ν μ Set.univ).toReal =
      ∫ x, (if f x = 0 then (g x).toReal else 0) ∂l := by
    rw [(lebesgue_via_sum_density hν hμ).2.1, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hnonneg : ∀ x, 0 ≤ (if f x = 0 then (g x).toReal else 0) := fun x => by
      split_ifs <;> positivity
    have hmeas : AEStronglyMeasurable (fun x => if f x = 0 then (g x).toReal else 0) l :=
      (Measurable.ite (hf (measurableSet_singleton 0))
        (ENNReal.measurable_toReal.comp hg) measurable_const).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hmeas]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν l] with x hglt
    change (if f x = 0 then g x else 0) = ENNReal.ofReal (if f x = 0 then (g x).toReal else 0)
    by_cases hfx : f x = 0
    · simp only [hfx, ↓reduceIte]; exact (ENNReal.ofReal_toReal hglt.ne).symm
    · simp [hfx]
  have hi_d1 : Integrable (fun x => if g x = 0 then (f x).toReal else 0) l := by
    refine hfi.mono' (Measurable.ite (hg (measurableSet_singleton 0))
      (ENNReal.measurable_toReal.comp hf) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    split_ifs <;> simp [abs_of_nonneg ENNReal.toReal_nonneg]
  have hi_d2 : Integrable (fun x => if f x = 0 then (g x).toReal else 0) l := by
    refine hgi.mono' (Measurable.ite (hf (measurableSet_singleton 0))
      (ENNReal.measurable_toReal.comp hg) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    split_ifs <;> simp [abs_of_nonneg ENNReal.toReal_nonneg]
  have hi_m : Integrable (fun x => |((lebMeet μ ν).rnDeriv l x).toReal -
      ((lebMeet ν μ).rnDeriv l x).toReal|) l :=
    ((integrable_toReal_rnDeriv_of_finite (lebMeet μ ν) l).sub
      (integrable_toReal_rnDeriv_of_finite (lebMeet ν μ) l)).abs
  rw [hd1_val, hd2_val]
  have hsum1 : (∫ x, |((lebMeet μ ν).rnDeriv l x).toReal - ((lebMeet ν μ).rnDeriv l x).toReal| ∂l) +
      (∫ x, (if g x = 0 then (f x).toReal else 0) ∂l) =
      ∫ x, (|((lebMeet μ ν).rnDeriv l x).toReal - ((lebMeet ν μ).rnDeriv l x).toReal| +
        (if g x = 0 then (f x).toReal else 0)) ∂l := (integral_add hi_m hi_d1).symm
  have hsum2 : (∫ x, (|((lebMeet μ ν).rnDeriv l x).toReal - ((lebMeet ν μ).rnDeriv l x).toReal| +
        (if g x = 0 then (f x).toReal else 0)) ∂l) +
      (∫ x, (if f x = 0 then (g x).toReal else 0) ∂l) =
      ∫ x, (|((lebMeet μ ν).rnDeriv l x).toReal - ((lebMeet ν μ).rnDeriv l x).toReal| +
        (if g x = 0 then (f x).toReal else 0) +
        (if f x = 0 then (g x).toReal else 0)) ∂l := (integral_add (hi_m.add hi_d1) hi_d2).symm
  rw [hsum1, hsum2]
  refine integral_congr_ae ?_
  filter_upwards [hm1_rn, hm2_rn] with x h1 h2
  rw [h1, h2]
  by_cases hfx : f x = 0 <;> by_cases hgx : g x = 0 <;>
    simp [hfx, hgx, abs_of_nonneg ENNReal.toReal_nonneg]

theorem tvDist_commutator_eq_zero_iff (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (lebMeet μ ν) (lebMeet ν μ) = 0 ↔ lebMeet μ ν = lebMeet ν μ := by
  constructor
  · intro h
    rw [tvDist, ENNReal.toReal_eq_zero_iff] at h
    have hlt : ((lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure).totalVariation
        Set.univ ≠ ∞ := measure_ne_top _ _
    have hz : ((lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure).totalVariation
        Set.univ = 0 := h.resolve_right hlt
    have hsm : (lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure = 0 := by
      ext A hA
      have hA0 : ((lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure).totalVariation A = 0 :=
        measure_mono_null (subset_univ A) hz
      exact SignedMeasure.null_of_totalVariation_zero _ hA0
    have heq : (lebMeet μ ν).toSignedMeasure = (lebMeet ν μ).toSignedMeasure := sub_eq_zero.mp hsm
    exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp heq
  · intro h
    simp [tvDist, h, SignedMeasure.totalVariation_zero]

theorem tvDist_eq_commutator_iff_lebD (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = tvDist (lebMeet μ ν) (lebMeet ν μ) ↔ lebD μ ν := by
  rw [tvDist_commutator_identity μ ν, lebD_iff_equiv_ac,
    ← lebDiff_eq_zero_iff_ac μ ν, ← lebDiff_eq_zero_iff_ac ν μ]
  have h1 : 0 ≤ (lebDiff μ ν Set.univ).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (lebDiff ν μ Set.univ).toReal := ENNReal.toReal_nonneg
  constructor
  · intro h
    have hsum : (lebDiff μ ν Set.univ).toReal + (lebDiff ν μ Set.univ).toReal = 0 := by linarith
    have hz1 : (lebDiff μ ν Set.univ).toReal = 0 := by linarith
    have hz2 : (lebDiff ν μ Set.univ).toReal = 0 := by linarith
    rw [ENNReal.toReal_eq_zero_iff] at hz1 hz2
    have h1' : lebDiff μ ν Set.univ = 0 := hz1.resolve_right (measure_ne_top _ _)
    have h2' : lebDiff ν μ Set.univ = 0 := hz2.resolve_right (measure_ne_top _ _)
    exact ⟨Measure.measure_univ_eq_zero.mp h1', Measure.measure_univ_eq_zero.mp h2'⟩
  · rintro ⟨h1', h2'⟩
    simp [h1', h2']

/-- Probability-simplex `[1, 2]` excess law and commutator bound. -/
theorem prob_lebJoin_excess_law (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (lebJoin μ ν Set.univ).toReal = 1 + (lebDiff μ ν Set.univ).toReal ∧
    (lebJoin μ ν Set.univ).toReal ∈ Set.Icc (1 : ℝ) 2 ∧
    ((lebJoin μ ν Set.univ).toReal = 1 ↔ μ ≪ ν) ∧
    ((lebJoin μ ν Set.univ).toReal = 2 ↔ μ ⟂ₘ ν) ∧
    |(lebJoin μ ν Set.univ).toReal - (lebJoin ν μ Set.univ).toReal| ≤
      tvDist (lebMeet μ ν) (lebMeet ν μ) := by
  have h_join_univ : (lebJoin μ ν Set.univ).toReal = 1 + (lebDiff μ ν Set.univ).toReal := by
    rw [lebJoin, add_apply, measure_univ,
      ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _), ENNReal.toReal_one]
    rfl
  have h_diff_le_one : (lebDiff μ ν Set.univ).toReal ≤ 1 := by
    have hle : lebDiff μ ν Set.univ ≤ μ Set.univ := lebDiff_le_left μ ν Set.univ
    rw [measure_univ (μ := μ)] at hle
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have h_diff_nonneg : 0 ≤ (lebDiff μ ν Set.univ).toReal := ENNReal.toReal_nonneg
  have h_mem : (lebJoin μ ν Set.univ).toReal ∈ Set.Icc (1 : ℝ) 2 := by
    constructor <;> linarith
  have h_eq_one : (lebJoin μ ν Set.univ).toReal = 1 ↔ μ ≪ ν := by
    rw [h_join_univ, ← lebDiff_eq_zero_iff_ac]
    constructor
    · intro h
      have hz : (lebDiff μ ν Set.univ).toReal = 0 := by linarith
      rw [ENNReal.toReal_eq_zero_iff] at hz
      exact Measure.measure_univ_eq_zero.mp (hz.resolve_right (measure_ne_top _ _))
    · intro h; simp [h]
  have h_eq_two : (lebJoin μ ν Set.univ).toReal = 2 ↔ μ ⟂ₘ ν := by
    have hsplit : (lebDiff μ ν Set.univ).toReal + (lebMeet μ ν Set.univ).toReal = 1 := by
      have h := congrArg (fun m : Measure X => (m Set.univ).toReal) (lebDiff_add_lebMeet μ ν)
      simp only [add_apply, measure_univ, ENNReal.toReal_one] at h
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
      exact h
    rw [h_join_univ, ← lebMeet_eq_zero_iff_mutuallySingular]
    constructor
    · intro h
      have hz : (lebMeet μ ν Set.univ).toReal = 0 := by linarith
      rw [ENNReal.toReal_eq_zero_iff] at hz
      exact Measure.measure_univ_eq_zero.mp (hz.resolve_right (measure_ne_top _ _))
    · intro h
      simp [h] at hsplit
      linarith
  have h_diff_bound : |(lebJoin μ ν Set.univ).toReal - (lebJoin ν μ Set.univ).toReal| ≤
      tvDist (lebMeet μ ν) (lebMeet ν μ) := by
    have hmod1 : (lebMeet μ ν Set.univ).toReal + (lebJoin μ ν Set.univ).toReal = 2 := by
      have h := congrArg (fun m : Measure X => (m Set.univ).toReal) (lebMeet_add_lebJoin μ ν)
      simp only [add_apply, measure_univ] at h
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at h
      linarith
    have hmod2 : (lebMeet ν μ Set.univ).toReal + (lebJoin ν μ Set.univ).toReal = 2 := by
      have h := congrArg (fun m : Measure X => (m Set.univ).toReal) (lebMeet_add_lebJoin ν μ)
      simp only [add_apply, measure_univ] at h
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at h
      linarith
    have hsub : (lebJoin μ ν Set.univ).toReal - (lebJoin ν μ Set.univ).toReal =
        -((lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure) Set.univ := by
      rw [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
        measureReal_def, measureReal_def]
      linarith
    rw [hsub, abs_neg]
    have hnorm := SignedMeasure.norm_le_totalVariation
      ((lebMeet μ ν).toSignedMeasure - (lebMeet ν μ).toSignedMeasure) Set.univ
    simpa [tvDist, Real.norm_eq_abs, measureReal_def] using hnorm
  exact ⟨h_join_univ, h_mem, h_eq_one, h_eq_two, h_diff_bound⟩

/-- **`M4` (`lebesgue_modular_valuation_and_tv_commutator`)**: Modular additive
valuation, 3-part total-variation commutator law, and probability-simplex `[1, 2]`
excess law. -/
theorem lebesgue_modular_valuation_and_tv_commutator (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    lebMeet μ ν + lebJoin μ ν = μ + ν ∧
    tvDist μ ν = tvDist (lebMeet μ ν) (lebMeet ν μ) +
      (lebDiff μ ν Set.univ).toReal + (lebDiff ν μ Set.univ).toReal ∧
    (lebJoin μ ν Set.univ).toReal ∈ Set.Icc (1 : ℝ) 2 ∧
    ((lebJoin μ ν Set.univ).toReal = 1 ↔ μ ≪ ν) ∧
    ((lebJoin μ ν Set.univ).toReal = 2 ↔ μ ⟂ₘ ν) ∧
    |(lebJoin μ ν Set.univ).toReal - (lebJoin ν μ Set.univ).toReal| ≤
      tvDist (lebMeet μ ν) (lebMeet ν μ) := by
  obtain ⟨_, hmem, h1, h2, hbd⟩ := prob_lebJoin_excess_law μ ν
  exact ⟨lebMeet_add_lebJoin μ ν, tvDist_commutator_identity μ ν, hmem, h1, h2, hbd⟩

/-! ### Section 6 (`M5`): Pushforward Lax-Defect Conservation Law -/

section Pushforward

variable {Y : Type*} [MeasurableSpace Y]

/-- Exact pushforward decomposition of `lebMeet` and `lebDiff` for any measurable map `T`. -/
theorem map_lebMeet_and_lebDiff_exact {T : X → Y} (hT : Measurable T)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite (μ.map T)] [SigmaFinite (ν.map T)] :
    lebDiff (μ.map T) (ν.map T) = lebDiff ((lebDiff μ ν).map T) (ν.map T) ∧
    lebMeet (μ.map T) (ν.map T) =
      (lebMeet μ ν).map T + lebMeet ((lebDiff μ ν).map T) (ν.map T) := by
  have : SigmaFinite ((lebDiff μ ν).map T) :=
    Measure.sigmaFinite_of_le (μ.map T) (Measure.map_mono (lebDiff_le_left μ ν) hT)
  have h_push : μ.map T =
      lebDiff ((lebDiff μ ν).map T) (ν.map T) +
      ((lebMeet μ ν).map T + lebMeet ((lebDiff μ ν).map T) (ν.map T)) := by
    conv_lhs => rw [← lebDiff_add_lebMeet μ ν, Measure.map_add _ _ hT]
    conv_lhs => rw [← lebDiff_add_lebMeet ((lebDiff μ ν).map T) (ν.map T)]
    abel
  have h_sing : lebDiff ((lebDiff μ ν).map T) (ν.map T) ⟂ₘ ν.map T :=
    lebDiff_mutuallySingular_right _ _
  have h_ac : (lebMeet μ ν).map T + lebMeet ((lebDiff μ ν).map T) (ν.map T) ≪ ν.map T :=
    ((lebMeet_ac_right μ ν).map hT).add_left (lebMeet_ac_right _ _)
  obtain ⟨hs, ha⟩ := leb_decomp_unique h_push h_sing h_ac
  exact ⟨hs.symm, ha.symm⟩

theorem map_lebJoin_add_defect {T : X → Y} (hT : Measurable T)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    [SigmaFinite (μ.map T)] [SigmaFinite (ν.map T)] :
    lebJoin (μ.map T) (ν.map T) + lebMeet ((lebDiff μ ν).map T) (ν.map T) =
      (lebJoin μ ν).map T := by
  have : SigmaFinite ((lebDiff μ ν).map T) :=
    Measure.sigmaFinite_of_le (μ.map T) (Measure.map_mono (lebDiff_le_left μ ν) hT)
  obtain ⟨hd, _⟩ := map_lebMeet_and_lebDiff_exact hT μ ν
  rw [lebJoin, lebJoin, Measure.map_add _ _ hT, add_assoc]
  congr 1
  change lebDiff (μ.map T) (ν.map T) + lebMeet ((lebDiff μ ν).map T) (ν.map T) = (lebDiff μ ν).map T
  rw [hd, lebDiff_add_lebMeet]

/-- Pushforward lax defect `δ_T(μ, ν) := ((T_*(μ \ ν)) ∧ T_* ν)(Y)`. -/
noncomputable def laxDefect (T : X → Y) (μ ν : Measure X) : ℝ :=
  (lebMeet ((lebDiff μ ν).map T) (ν.map T) Set.univ).toReal

/-- **`M5` (`lebesgue_map_lax_conservation`)**: Pushforward lax inequalities and
exact lax-defect conservation law for arbitrary measurable maps `T : X → Y` on
finite measures. -/
theorem lebesgue_map_lax_conservation {T : X → Y} (hT : Measurable T)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (lebMeet μ ν).map T ≤ lebMeet (μ.map T) (ν.map T) ∧
    lebDiff (μ.map T) (ν.map T) ≤ (lebDiff μ ν).map T ∧
    lebJoin (μ.map T) (ν.map T) ≤ (lebJoin μ ν).map T ∧
    0 ≤ laxDefect T μ ν ∧
    (lebMeet (μ.map T) (ν.map T) Set.univ).toReal - ((lebMeet μ ν).map T Set.univ).toReal =
      laxDefect T μ ν ∧
    ((lebDiff μ ν).map T Set.univ).toReal - (lebDiff (μ.map T) (ν.map T) Set.univ).toReal =
      laxDefect T μ ν ∧
    ((lebJoin μ ν).map T Set.univ).toReal - (lebJoin (μ.map T) (ν.map T) Set.univ).toReal =
      laxDefect T μ ν := by
  have : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  have : IsFiniteMeasure (ν.map T) := Measure.isFiniteMeasure_map ν T
  have : IsFiniteMeasure ((lebMeet μ ν).map T) := Measure.isFiniteMeasure_map _ T
  have : IsFiniteMeasure ((lebDiff μ ν).map T) := Measure.isFiniteMeasure_map _ T
  have : IsFiniteMeasure ((lebJoin μ ν).map T) := Measure.isFiniteMeasure_map _ T
  obtain ⟨hd, hm⟩ := map_lebMeet_and_lebDiff_exact hT μ ν
  have hj := map_lebJoin_add_defect hT μ ν
  have hle_m : (lebMeet μ ν).map T ≤ lebMeet (μ.map T) (ν.map T) := by
    rw [hm]; exact (Measure.le_add_right le_rfl)
  have hle_d : lebDiff (μ.map T) (ν.map T) ≤ (lebDiff μ ν).map T := by
    rw [hd]; exact lebDiff_le_left _ _
  have hle_j : lebJoin (μ.map T) (ν.map T) ≤ (lebJoin μ ν).map T := by
    rw [← hj]; exact (Measure.le_add_right le_rfl)
  have hdef_m : (lebMeet (μ.map T) (ν.map T) Set.univ).toReal -
      ((lebMeet μ ν).map T Set.univ).toReal = laxDefect T μ ν := by
    have h := congrArg (fun m : Measure Y => (m Set.univ).toReal) hm
    simp only [add_apply] at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    rw [laxDefect]; linarith
  have hdef_d : ((lebDiff μ ν).map T Set.univ).toReal -
      (lebDiff (μ.map T) (ν.map T) Set.univ).toReal = laxDefect T μ ν := by
    have h := congrArg (fun m : Measure Y => (m Set.univ).toReal)
      (lebDiff_add_lebMeet ((lebDiff μ ν).map T) (ν.map T))
    simp only [add_apply] at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hd] at h
    rw [laxDefect]; linarith
  have hdef_j : ((lebJoin μ ν).map T Set.univ).toReal -
      (lebJoin (μ.map T) (ν.map T) Set.univ).toReal = laxDefect T μ ν := by
    have h := congrArg (fun m : Measure Y => (m Set.univ).toReal) hj
    simp only [add_apply] at h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    rw [laxDefect]; linarith
  exact ⟨hle_m, hle_d, hle_j, ENNReal.toReal_nonneg, hdef_m, hdef_d, hdef_j⟩

/-! ### Section 7 (`M6`): Measurable-Embedding Rigidity & Separation Counterexample -/

theorem measurableEmbedding_map_sbia_hom {T : X → Y} (hT : MeasurableEmbedding T)
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    lebMeet (μ.map T) (ν.map T) = (lebMeet μ ν).map T ∧
    lebDiff (μ.map T) (ν.map T) = (lebDiff μ ν).map T ∧
    lebJoin (μ.map T) (ν.map T) = (lebJoin μ ν).map T ∧
    lebInter (μ.map T) (ν.map T) = (lebInter μ ν).map T := by
  have hm : lebMeet (μ.map T) (ν.map T) = (lebMeet μ ν).map T :=
    (hT.map_withDensity_rnDeriv μ ν).symm
  have hd : lebDiff (μ.map T) (ν.map T) = (lebDiff μ ν).map T :=
    hT.singularPart_map μ ν
  have hj : lebJoin (μ.map T) (ν.map T) = (lebJoin μ ν).map T := by
    rw [lebJoin, lebJoin, Measure.map_add _ _ hT.measurable, hT.singularPart_map μ ν]
  have : SigmaFinite (μ.map T) := hT.sigmaFinite_map
  have : SigmaFinite (ν.map T) := hT.sigmaFinite_map
  have : SigmaFinite ((lebInter μ ν).map T) := hT.sigmaFinite_map
  have hmeet_map : ∀ (α β : Measure X) [SigmaFinite α] [SigmaFinite β],
      lebMeet (α.map T) (β.map T) = (lebMeet α β).map T :=
    fun α β _ _ => (hT.map_withDensity_rnDeriv α β).symm
  have hi : lebInter (μ.map T) (ν.map T) = (lebInter μ ν).map T := by
    apply lebLE_antisymm
    · obtain ⟨B, hB, hBi⟩ := (lebLE_iff_exists_restrict (lebInter (μ.map T) (ν.map T)) (μ.map T)).mp
        (lebInter_le_left (μ.map T) (ν.map T))
      set A : Set X := T ⁻¹' B
      have hA : MeasurableSet A := hT.measurable hB
      have hmap_res : (μ.restrict A).map T = (μ.map T).restrict B := by
        ext S hS
        rw [Measure.restrict_apply hS, hT.map_apply, Measure.restrict_apply (hT.measurable hS),
          hT.map_apply, Set.preimage_inter]
      have h_eq : lebInter (μ.map T) (ν.map T) = (μ.restrict A).map T := by
        rw [hBi, hmap_res]
      have : SigmaFinite (μ.restrict A) := inferInstance
      have hle_μ : lebLE (μ.restrict A) μ :=
        (lebLE_iff_exists_restrict _ _).mpr ⟨A, hA, rfl⟩
      have hle_ν_map : lebLE ((μ.restrict A).map T) (ν.map T) := by
        rw [← h_eq]; exact lebInter_le_right _ _
      have hle_ν : lebLE (μ.restrict A) ν := by
        obtain ⟨h1, h2⟩ := hle_ν_map
        rw [hmeet_map (μ.restrict A) ν] at h1
        rw [hmeet_map ν (μ.restrict A)] at h2
        exact ⟨hT.map_injective h1, hT.map_injective h2⟩
      have hle_i : lebLE (μ.restrict A) (lebInter μ ν) :=
        (le_lebInter_iff μ ν (μ.restrict A)).mpr ⟨hle_μ, hle_ν⟩
      rw [h_eq]
      exact ⟨by rw [hmeet_map, hle_i.1], by rw [hmeet_map, hle_i.2]⟩
    · rw [le_lebInter_iff]
      have hl := lebInter_le_left μ ν
      have hr := lebInter_le_right μ ν
      exact ⟨⟨by rw [hmeet_map, hl.1], by rw [hmeet_map, hl.2]⟩,
             ⟨by rw [hmeet_map, hr.1], by rw [hmeet_map, hr.2]⟩⟩
  exact ⟨hm, hd, hj, hi⟩

/-- Converse rigidity under `[MeasurableSingletonClass X]`: if `T_*` preserves
`lebMeet` on finite measures, then `T` must be injective. -/
theorem injective_of_map_lebMeet_hom [MeasurableSingletonClass X] {T : X → Y}
    (hT : Measurable T)
    (hhom : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      lebMeet (μ.map T) (ν.map T) = (lebMeet μ ν).map T) :
    Function.Injective T := by
  intro x₁ x₂ hTx
  by_contra hne
  have hms : Measure.dirac x₁ ⟂ₘ Measure.dirac x₂ := by
    refine ⟨{x₂}, measurableSet_singleton x₂, ?_, ?_⟩
    · simp [hne]
    · simp
  have hlhs : lebMeet (Measure.dirac x₁) (Measure.dirac x₂) = 0 :=
    (lebMeet_eq_zero_iff_mutuallySingular _ _).mpr hms
  have h := hhom (Measure.dirac x₁) (Measure.dirac x₂)
  rw [Measure.map_dirac' hT x₁, Measure.map_dirac' hT x₂, hTx, lebMeet_idem, hlhs,
    Measure.map_zero] at h
  have h1 := congrArg (fun m : Measure Y => m Set.univ) h
  simp at h1

/-- Wrapper around `Bool` equipped with the indiscrete (bottom) `σ`-algebra `⊥`,
used to separate injective measurable maps from measurable embeddings. -/
structure IndiscreteBool where
  val : Bool

instance instMeasurableSpaceIndiscreteBool : MeasurableSpace IndiscreteBool := ⊥

/-- Separation counterexample: `IndiscreteBool.mk : (Bool, ⊤) → (IndiscreteBool, ⊥)`
is bijective and measurable, yet fails to preserve `lebMeet` on Dirac measures. -/
theorem discrete_to_indiscrete_not_lebMeet_hom :
    Function.Bijective IndiscreteBool.mk ∧
    Measurable IndiscreteBool.mk ∧
    lebMeet ((Measure.dirac true).map IndiscreteBool.mk)
      ((Measure.dirac false).map IndiscreteBool.mk) ≠
      (lebMeet (Measure.dirac true) (Measure.dirac false)).map IndiscreteBool.mk := by
  have hbij : Function.Bijective IndiscreteBool.mk :=
    ⟨fun _ _ h => congrArg IndiscreteBool.val h, fun ⟨b⟩ => ⟨b, rfl⟩⟩
  have hmeas : Measurable IndiscreteBool.mk := fun _ _ => trivial
  refine ⟨hbij, hmeas, ?_⟩
  have hms : (Measure.dirac true : Measure Bool) ⟂ₘ Measure.dirac false := by
    refine ⟨{false}, measurableSet_singleton false, ?_, ?_⟩ <;> simp
  have hzero : lebMeet (Measure.dirac true : Measure Bool) (Measure.dirac false) = 0 :=
    (lebMeet_eq_zero_iff_mutuallySingular _ _).mpr hms
  have hmap_eq : (Measure.dirac true : Measure Bool).map IndiscreteBool.mk =
      (Measure.dirac false : Measure Bool).map IndiscreteBool.mk := by
    ext s hs
    rcases (MeasurableSpace.measurableSet_bot_iff.mp hs) with rfl | rfl
    · simp
    · simp [Measure.map_apply hmeas MeasurableSet.univ]
  have : IsFiniteMeasure ((Measure.dirac true : Measure Bool).map IndiscreteBool.mk) :=
    Measure.isFiniteMeasure_map _ _
  intro hcontra
  rw [hzero, Measure.map_zero, ← hmap_eq, lebMeet_idem] at hcontra
  have h1 := congrArg (fun m : Measure IndiscreteBool => m Set.univ) hcontra
  simp [Measure.map_apply hmeas MeasurableSet.univ] at h1

/-- **`M6` (`lebesgue_map_homomorphism_rigidity`)**: Bundled statement of
measurable-embedding homomorphism preservation, injectivity necessity under
`[MeasurableSingletonClass]`, and discrete-to-indiscrete separation. -/
theorem lebesgue_map_homomorphism_rigidity [MeasurableSingletonClass X] :
    (∀ {T : X → Y} (_ : MeasurableEmbedding T) (μ ν : Measure X)
      [SigmaFinite μ] [SigmaFinite ν],
      lebMeet (μ.map T) (ν.map T) = (lebMeet μ ν).map T ∧
      lebDiff (μ.map T) (ν.map T) = (lebDiff μ ν).map T ∧
      lebJoin (μ.map T) (ν.map T) = (lebJoin μ ν).map T ∧
      lebInter (μ.map T) (ν.map T) = (lebInter μ ν).map T) ∧
    (∀ {T : X → Y} (_ : Measurable T),
      (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        lebMeet (μ.map T) (ν.map T) = (lebMeet μ ν).map T) →
      Function.Injective T) ∧
    (Function.Bijective IndiscreteBool.mk ∧
      Measurable IndiscreteBool.mk ∧
      lebMeet ((Measure.dirac true).map IndiscreteBool.mk)
        ((Measure.dirac false).map IndiscreteBool.mk) ≠
        (lebMeet (Measure.dirac true) (Measure.dirac false)).map IndiscreteBool.mk) :=
  ⟨fun hT μ ν _ _ => measurableEmbedding_map_sbia_hom hT μ ν,
   fun hT hhom => injective_of_map_lebMeet_hom hT hhom,
   discrete_to_indiscrete_not_lebMeet_hom⟩

end Pushforward

/-! ### Section 8 (`M7`): Product-Measure Split Dichotomy -/

section ProductDichotomy

variable {Y : Type*} [MeasurableSpace Y]

private lemma prod_mutuallySingular_left {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] (h : μ₁ ⟂ₘ ν₁) :
    μ₁.prod μ₂ ⟂ₘ ν₁.prod ν₂ := by
  obtain ⟨S, hS, hμS, hνSc⟩ := h
  refine ⟨S ×ˢ Set.univ, hS.prod MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.prod_prod, hμS, zero_mul]
  · have hc : (S ×ˢ (Set.univ : Set Y))ᶜ = Sᶜ ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    rw [hc, Measure.prod_prod, hνSc, zero_mul]

private lemma prod_mutuallySingular_right {μ₁ ν₁ : Measure X} {μ₂ ν₂ : Measure Y}
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] (h : μ₂ ⟂ₘ ν₂) :
    μ₁.prod μ₂ ⟂ₘ ν₁.prod ν₂ := by
  obtain ⟨S, hS, hμS, hνSc⟩ := h
  refine ⟨Set.univ ×ˢ S, MeasurableSet.univ.prod hS, ?_, ?_⟩
  · rw [Measure.prod_prod, hμS, mul_zero]
  · have hc : ((Set.univ : Set X) ×ˢ S)ᶜ = Set.univ ×ˢ Sᶜ := by
      ext ⟨x, y⟩; simp
    rw [hc, Measure.prod_prod, hνSc, mul_zero]

/-- Exact preservation of `lebMeet` under `Measure.prod` for all `σ`-finite measures. -/
theorem prod_lebMeet (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂] :
    lebMeet (μ₁.prod μ₂) (ν₁.prod ν₂) = (lebMeet μ₁ ν₁).prod (lebMeet μ₂ ν₂) := by
  set s₁ := lebDiff μ₁ ν₁; set a₁ := lebMeet μ₁ ν₁
  set s₂ := lebDiff μ₂ ν₂; set a₂ := lebMeet μ₂ ν₂
  have hadd : μ₁.prod μ₂ =
      (s₁.prod s₂ + s₁.prod a₂ + a₁.prod s₂) + a₁.prod a₂ := by
    conv_lhs => rw [← lebDiff_add_lebMeet μ₁ ν₁, ← lebDiff_add_lebMeet μ₂ ν₂]
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
    abel
  have hsing : s₁.prod s₂ + s₁.prod a₂ + a₁.prod s₂ ⟂ₘ ν₁.prod ν₂ :=
    ((prod_mutuallySingular_left (lebDiff_mutuallySingular_right μ₁ ν₁)).add_left
      (prod_mutuallySingular_left (lebDiff_mutuallySingular_right μ₁ ν₁))).add_left
      (prod_mutuallySingular_right (lebDiff_mutuallySingular_right μ₂ ν₂))
  have hac : a₁.prod a₂ ≪ ν₁.prod ν₂ :=
    (lebMeet_ac_right μ₁ ν₁).prod (lebMeet_ac_right μ₂ ν₂)
  exact (leb_decomp_unique hadd hsing hac).2.symm

/-- Explicit `Bool × Bool` probability counterexample showing `Measure.prod`
fails to preserve `lebJoin`. -/
theorem prod_lebJoin_counterexample :
    ∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebJoin (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebJoin μ₁ ν₁).prod (lebJoin μ₂ ν₂) := by
  refine ⟨Measure.dirac false, Measure.dirac true, Measure.dirac false, Measure.dirac true,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have hms1 : Measure.dirac false ⟂ₘ Measure.dirac true := by
    refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩ <;> simp
  have hms_prod : (Measure.dirac false).prod (Measure.dirac false) ⟂ₘ
      (Measure.dirac true).prod (Measure.dirac true) :=
    prod_mutuallySingular_left hms1
  intro hcontra
  have h_eval := congrArg (fun m : Measure (Bool × Bool) => m Set.univ) hcontra
  have hj1 : lebJoin (Measure.dirac false) (Measure.dirac true) Set.univ = 2 := by
    rw [lebJoin, add_apply, (Measure.singularPart_eq_self).mpr hms1, measure_univ, measure_univ]
    norm_num
  have hjl : lebJoin ((Measure.dirac false).prod (Measure.dirac false))
      ((Measure.dirac true).prod (Measure.dirac true)) Set.univ = 2 := by
    rw [lebJoin, add_apply, (Measure.singularPart_eq_self).mpr hms_prod,
      measure_univ, measure_univ]
    norm_num
  have hjr : ((lebJoin (Measure.dirac false) (Measure.dirac true)).prod
      (lebJoin (Measure.dirac false) (Measure.dirac true))) Set.univ = 4 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hj1]
    norm_num
  rw [hjl, hjr] at h_eval
  norm_num at h_eval

/-- Explicit `Bool × Bool` probability counterexample showing `Measure.prod`
fails to preserve `lebDiff`. -/
theorem prod_lebDiff_counterexample :
    ∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebDiff (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebDiff μ₁ ν₁).prod (lebDiff μ₂ ν₂) := by
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let ν₁ : Measure Bool := Measure.dirac false
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simp only [μ₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  refine ⟨μ₁, ν₁, ν₁, ν₁, hμ₁_prob, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hcontra
  have hr : lebDiff ν₁ ν₁ = 0 := lebDiff_self ν₁
  rw [hr, Measure.prod_zero] at hcontra
  have hnotac : ¬ (μ₁.prod ν₁ ≪ ν₁.prod ν₁) := by
    intro hac
    have h0 : (ν₁.prod ν₁) ({true} ×ˢ {false}) = 0 := by
      rw [Measure.prod_prod]
      simp [ν₁]
    have hpos : (μ₁.prod ν₁) ({true} ×ˢ {false}) = 1 / 2 := by
      rw [Measure.prod_prod]
      simp [μ₁, ν₁]
    have hzero := hac h0
    rw [hpos] at hzero
    exact (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0) hzero
  exact hnotac ((lebDiff_eq_zero_iff_ac _ _).mp hcontra)

/-- Explicit `Bool × Bool` probability counterexample showing `Measure.prod`
fails to preserve `lebInter` (`μ₁ = ν₂ = (1/3, 2/3)`, `μ₂ = ν₁ = (2/3, 1/3)`). -/
theorem prod_lebInter_counterexample :
    ∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebInter (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebInter μ₁ ν₁).prod (lebInter μ₂ ν₂) := by
  let f₁ : Bool → ℝ≥0∞ := fun b => if b then 2 / 3 else 1 / 3
  let g₁ : Bool → ℝ≥0∞ := fun b => if b then 1 / 3 else 2 / 3
  let c : Measure Bool := Measure.count
  have : IsFiniteMeasure c := ⟨by simp [c, Measure.count_apply]⟩
  let μ₁ : Measure Bool := c.withDensity f₁
  let ν₁ : Measure Bool := c.withDensity g₁
  have hμ₁_eval : ∀ b : Bool, μ₁ {b} = f₁ b := fun b => by
    rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
      Measure.count_singleton b, one_smul, lintegral_dirac' _ (measurable_of_countable _)]
  have hν₁_eval : ∀ b : Bool, ν₁ {b} = g₁ b := fun b => by
    rw [withDensity_apply _ (measurableSet_singleton b), Measure.restrict_singleton,
      Measure.count_singleton b, one_smul, lintegral_dirac' _ (measurable_of_countable _)]
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    have hu : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [hu, measure_union (by simp) (measurableSet_singleton true), hμ₁_eval, hμ₁_eval]
    simp only [f₁, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    have hu : (Set.univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> simp
    rw [hu, measure_union (by simp) (measurableSet_singleton true), hν₁_eval, hν₁_eval]
    simp only [g₁, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  refine ⟨μ₁, ν₁, ν₁, μ₁, hμ₁_prob, hν₁_prob, hν₁_prob, hμ₁_prob, ?_⟩
  have hi₁ : lebInter μ₁ ν₁ = 0 := by
    have h := (leb_ops_withDensity (l := c) (measurable_of_countable f₁)
      (measurable_of_countable g₁)).2.2.2
    rw [h]
    have h0 : (fun b => if f₁ b = g₁ b then f₁ b else (0 : ℝ≥0∞)) = 0 := by
      ext b; cases b <;> simp only [f₁, g₁, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
      · split_ifs with heq
        · exfalso
          have h1 := congrArg (· * 3) heq
          rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
            ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h1
          norm_num at h1
        · rfl
      · split_ifs with heq
        · exfalso
          have h1 := congrArg (· * 3) heq
          rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
            ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h1
          norm_num at h1
        · rfl
    rw [h0, withDensity_zero]
  have hprod_l : μ₁.prod ν₁ = (c.prod c).withDensity (fun p => f₁ p.1 * g₁ p.2) :=
    prod_withDensity (measurable_of_countable f₁) (measurable_of_countable g₁)
  have hprod_r : ν₁.prod μ₁ = (c.prod c).withDensity (fun p => g₁ p.1 * f₁ p.2) :=
    prod_withDensity (measurable_of_countable g₁) (measurable_of_countable f₁)
  have hprod_inter : lebInter (μ₁.prod ν₁) (ν₁.prod μ₁) =
      (c.prod c).withDensity (fun p =>
        if f₁ p.1 * g₁ p.2 = g₁ p.1 * f₁ p.2 then f₁ p.1 * g₁ p.2 else 0) := by
    rw [hprod_l, hprod_r]
    have : SigmaFinite ((c.prod c).withDensity (fun p => f₁ p.1 * g₁ p.2)) := by
      rw [← hprod_l]; infer_instance
    have : SigmaFinite ((c.prod c).withDensity (fun p => g₁ p.1 * f₁ p.2)) := by
      rw [← hprod_r]; infer_instance
    exact (leb_ops_withDensity (l := c.prod c)
      (measurable_of_countable _) (measurable_of_countable _)).2.2.2
  intro hcontra
  rw [hi₁, Measure.zero_prod] at hcontra
  have hpt := congrArg (fun m : Measure (Bool × Bool) => m {(false, false)}) hcontra
  rw [hprod_inter, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton] at hpt
  have hcc : (c.prod c) {(false, false)} = 1 := by
    have hs : ({(false, false)} : Set (Bool × Bool)) = {false} ×ˢ {false} := by
      ext ⟨a, b⟩; simp
    rw [hs, Measure.prod_prod, Measure.count_singleton false, one_mul]
  rw [hcc, one_smul, lintegral_dirac' _ (measurable_of_countable _)] at hpt
  simp only [f₁, g₁, Bool.false_eq_true, ↓reduceIte, mul_comm (1 / 3 : ℝ≥0∞) (2 / 3),
    FunLike.coe_zero, Pi.zero_apply] at hpt
  have hne : (2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
      (ENNReal.div_pos (by norm_num) (by norm_num)).ne'
  exact hne hpt

/-- **`M7` (`lebesgue_prod_split_dichotomy`)**: Exact preservation of `lebMeet`
under `Measure.prod` contrasted with explicit `Bool × Bool` probability-measure
counterexamples for `lebJoin`, `lebDiff`, and `lebInter`. -/
theorem lebesgue_prod_split_dichotomy :
    (∀ (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
      [SigmaFinite μ₁] [SigmaFinite ν₁] [SigmaFinite μ₂] [SigmaFinite ν₂],
      lebMeet (μ₁.prod μ₂) (ν₁.prod ν₂) = (lebMeet μ₁ ν₁).prod (lebMeet μ₂ ν₂)) ∧
    (∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebJoin (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebJoin μ₁ ν₁).prod (lebJoin μ₂ ν₂)) ∧
    (∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebDiff (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebDiff μ₁ ν₁).prod (lebDiff μ₂ ν₂)) ∧
    (∃ (μ₁ ν₁ μ₂ ν₂ : Measure Bool),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      lebInter (μ₁.prod μ₂) (ν₁.prod ν₂) ≠ (lebInter μ₁ ν₁).prod (lebInter μ₂ ν₂)) :=
  ⟨fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ => prod_lebMeet μ₁ ν₁ μ₂ ν₂,
   prod_lebJoin_counterexample, prod_lebDiff_counterexample, prod_lebInter_counterexample⟩

end ProductDichotomy

/-! ### Section 9 (`M8`): Exponential Tilting `𝒟`-Invariance & Signed-Measure SBIA Extension -/

/-- Exponential tilting preserves Green's `𝒟`-equivalence class whenever
`exp ∘ f` is `μ`-integrable. -/
theorem tilted_lebD (μ : Measure X) [SigmaFinite μ] {f : X → ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) μ) :
    lebD (μ.tilted f) μ := by
  have : IsZeroOrProbabilityMeasure (μ.tilted f) := isZeroOrProbabilityMeasure_tilted
  rw [lebD_iff_equiv_ac]
  exact ⟨tilted_absolutelyContinuous μ f, absolutelyContinuous_tilted hf⟩

/-- Any two `𝒟`-equivalent `σ`-finite measures act identically on the right of
`lebMeet` and `lebDiff`. -/
theorem lebMeet_and_lebDiff_right_congr_lebD {ρ μ ν : Measure X}
    [SigmaFinite ρ] [SigmaFinite μ] [SigmaFinite ν] (h : lebD μ ν) :
    lebMeet ρ μ = lebMeet ρ ν ∧ lebDiff ρ μ = lebDiff ρ ν := by
  obtain ⟨hμν, hνμ⟩ := (lebD_iff_equiv_ac μ ν).mp h
  have h1 : lebDiff ρ μ + lebMeet ρ μ = ρ := lebDiff_add_lebMeet ρ μ
  have hsing : lebDiff ρ μ ⟂ₘ ν :=
    (lebDiff_mutuallySingular_right ρ μ).mono_ac Measure.AbsolutelyContinuous.rfl hνμ
  have hac : lebMeet ρ μ ≪ ν := (lebMeet_ac_right ρ μ).trans hμν
  obtain ⟨hd, hm⟩ := leb_decomp_unique h1.symm hsing hac
  exact ⟨hm, hd⟩

/-- For any finite measure `μ` and bounded measurable `f : X → ℝ`, `μ.tilted f 𝒟 μ`
and `ρ ∧ (μ.tilted f) = ρ ∧ μ`, `ρ \ (μ.tilted f) = ρ \ μ` for every `σ`-finite `ρ`. -/
theorem bounded_measurable_tilted_lebD (μ ρ : Measure X) [IsFiniteMeasure μ] [SigmaFinite ρ]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    lebD (μ.tilted f) μ ∧
    lebMeet ρ (μ.tilted f) = lebMeet ρ μ ∧
    lebDiff ρ (μ.tilted f) = lebDiff ρ μ := by
  have hexp_int : Integrable (fun x => Real.exp (f x)) μ := by
    refine Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable
      (Real.exp C) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self (f x)).trans (hC x))
  have : IsZeroOrProbabilityMeasure (μ.tilted f) := isZeroOrProbabilityMeasure_tilted
  have hD := tilted_lebD μ hexp_int
  obtain ⟨hm, hd⟩ := lebMeet_and_lebDiff_right_congr_lebD (ρ := ρ) hD
  exact ⟨hD, hm, hd⟩

section SignedSBIA

/-- Signed skew meet `s ∧_Leb t`: the `|t|`-absolutely continuous part of `s`. -/
noncomputable def slebMeet (s t : SignedMeasure X) : SignedMeasure X :=
  t.totalVariation.withDensityᵥ (s.rnDeriv t.totalVariation)

/-- Signed skew difference `s \_Leb t`: the `|t|`-singular part of `s`. -/
noncomputable def slebDiff (s t : SignedMeasure X) : SignedMeasure X :=
  s.singularPart t.totalVariation

/-- Signed skew join `s ∨_Leb t`: `t + s_{⊥ |t|}`. -/
noncomputable def slebJoin (s t : SignedMeasure X) : SignedMeasure X :=
  t + s.singularPart t.totalVariation

/-- Signed symmetric intersection `s ⊓_Leb t`. -/
noncomputable def slebInter (s t : SignedMeasure X) : SignedMeasure X :=
  s.restrict {x | s.rnDeriv (s.totalVariation + t.totalVariation) x =
    t.rnDeriv (s.totalVariation + t.totalVariation) x}

/-- Signed natural partial order `s ≤_Leb t`. -/
def slebLE (s t : SignedMeasure X) : Prop :=
  slebMeet s t = s ∧ slebMeet t s = s

private lemma signed_restrict_withDensityᵥ (l : Measure X) {f : X → ℝ} (hf : Integrable f l)
    {S : Set X} (hS : MeasurableSet S) :
    (l.withDensityᵥ f).restrict S = l.withDensityᵥ (S.indicator f) := by
  have hfi : Integrable (S.indicator f) l := hf.indicator hS
  ext A hA
  rw [VectorMeasure.restrict_apply _ hS hA, withDensityᵥ_apply hf (hA.inter hS),
    withDensityᵥ_apply hfi hA, ← integral_indicator hA, ← integral_indicator (hA.inter hS)]
  congr 1; ext x; by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]

private lemma integrable_ite_zero_left {l : Measure X} {f g : X → ℝ}
    (hf : Integrable f l) (hg : Measurable g) :
    Integrable (fun x => if g x = 0 then (0 : ℝ) else f x) l := by
  have hS : MeasurableSet {x | g x ≠ 0} := hg (measurableSet_singleton 0).compl
  have heq : (fun x => if g x = 0 then (0 : ℝ) else f x) = {x | g x ≠ 0}.indicator f := by
    ext x; by_cases hx : g x = 0 <;> simp [hx]
  rw [heq]; exact hf.indicator hS

private lemma integrable_ite_zero_right {l : Measure X} {f g : X → ℝ}
    (hf : Integrable f l) (hg : Measurable g) :
    Integrable (fun x => if g x = 0 then f x else (0 : ℝ)) l := by
  have hS : MeasurableSet {x | g x = 0} := hg (measurableSet_singleton 0)
  have heq : (fun x => if g x = 0 then f x else (0 : ℝ)) = {x | g x = 0}.indicator f := by
    ext x; by_cases hx : g x = 0 <;> simp [hx]
  rw [heq]; exact hf.indicator hS

private lemma integrable_ite_join {l : Measure X} {f g : X → ℝ}
    (hf : Integrable f l) (hg : Integrable g l) (hgm : Measurable g) :
    Integrable (fun x => if g x = 0 then f x else g x) l := by
  have heq : (fun x => if g x = 0 then f x else g x) =
      (fun x => g x + (if g x = 0 then f x else 0)) := by
    ext x; by_cases hx : g x = 0 <;> simp [hx]
  rw [heq]; exact hg.add (integrable_ite_zero_right hf hgm)

private lemma integrable_ite_inter {l : Measure X} {f g : X → ℝ}
    (hf : Integrable f l) (hfm : Measurable f) (hgm : Measurable g) :
    Integrable (fun x => if f x = g x then f x else (0 : ℝ)) l := by
  have hS : MeasurableSet {x | f x = g x} := measurableSet_eq_fun hfm hgm
  have heq : (fun x => if f x = g x then f x else (0 : ℝ)) = {x | f x = g x}.indicator f := by
    ext x; by_cases hx : f x = g x <;> simp [hx]
  rw [heq]; exact hf.indicator hS

/-- Pointwise density formulas for all four signed-measure SBIA operations on
`l.withDensityᵥ f` and `l.withDensityᵥ g` for a `σ`-finite dominating measure `l`. -/
theorem sleb_ops_withDensityᵥ {l : Measure X} [SigmaFinite l] {f g : X → ℝ}
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f l) (hg : Integrable g l) :
    slebMeet (l.withDensityᵥ f) (l.withDensityᵥ g) =
      l.withDensityᵥ (fun x => if g x = 0 then 0 else f x) ∧
    slebDiff (l.withDensityᵥ f) (l.withDensityᵥ g) =
      l.withDensityᵥ (fun x => if g x = 0 then f x else 0) ∧
    slebJoin (l.withDensityᵥ f) (l.withDensityᵥ g) =
      l.withDensityᵥ (fun x => if g x = 0 then f x else g x) ∧
    slebInter (l.withDensityᵥ f) (l.withDensityᵥ g) =
      l.withDensityᵥ (fun x => if f x = g x then f x else 0) := by
  set s : SignedMeasure X := l.withDensityᵥ f
  set t : SignedMeasure X := l.withDensityᵥ g
  have ht_tv : t.totalVariation = l.withDensity (fun x => ENNReal.ofReal |g x|) :=
    totalVariation_withDensityᵥ hg
  have hs_tv : s.totalVariation = l.withDensity (fun x => ENNReal.ofReal |f x|) :=
    totalVariation_withDensityᵥ hf
  set S : Set X := {x | g x ≠ 0}
  have hS : MeasurableSet S := hgm (measurableSet_singleton 0).compl
  have hSc : MeasurableSet Sᶜ := hS.compl
  have h_s1 : Integrable (fun x => if g x = 0 then f x else 0) l :=
    integrable_ite_zero_right hf hgm
  have h_s2 : Integrable (fun x => if g x = 0 then 0 else f x) l :=
    integrable_ite_zero_left hf hgm
  have h_split : s = l.withDensityᵥ (fun x => if g x = 0 then f x else 0) +
      l.withDensityᵥ (fun x => if g x = 0 then 0 else f x) := by
    show l.withDensityᵥ f = _
    rw [← withDensityᵥ_add' h_s1 h_s2]
    congr 1; ext x; by_cases hx : g x = 0 <;> simp [hx]
  have h_sing : l.withDensityᵥ (fun x => if g x = 0 then f x else 0) ⟂ᵥ
      t.totalVariation.toENNRealVectorMeasure := by
    let s1 : SignedMeasure X := l.withDensityᵥ (fun x => if g x = 0 then f x else 0)
    change s1 ⟂ᵥ t.totalVariation.toENNRealVectorMeasure
    rw [SignedMeasure.mutuallySingular_ennreal_iff]
    simpa [show s1.totalVariation = l.withDensity (fun x => ENNReal.ofReal |if g x = 0 then f x else 0|) from
        totalVariation_withDensityᵥ h_s1, ht_tv] using
      (by
        refine ⟨S, hS, ?_, ?_⟩
        · rw [withDensity_apply _ hS]
          exact setLIntegral_eq_zero hS fun x hx => by
            have hgx : g x ≠ 0 := hx
            simp [hgx]
        · rw [withDensity_apply _ hSc]
          exact setLIntegral_eq_zero hSc fun x hx => by
            have hgx : g x = 0 := by simpa [S] using hx
            simp [hgx] : l.withDensity (fun x => ENNReal.ofReal |if g x = 0 then f x else 0|) ⟂ₘ
              l.withDensity (fun x => ENNReal.ofReal |g x|))
  have h_ac_tv : SignedMeasure.totalVariation (l.withDensityᵥ (fun x => if g x = 0 then 0 else f x)) ≪
      t.totalVariation := by
    rw [totalVariation_withDensityᵥ h_s2, ht_tv]
    have heq : (fun x => ENNReal.ofReal |if g x = 0 then (0 : ℝ) else f x|) =
        S.indicator (fun x => ENNReal.ofReal |f x|) := by
      ext x; by_cases hx : g x = 0 <;> simp [S, hx]
    rw [heq]
    exact withDensity_ac_of_pos_on l
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm)) fun x hx => by
      have hpos : (0 : ℝ) < |g x| := abs_pos.mpr hx
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have h_ac : l.withDensityᵥ (fun x => if g x = 0 then 0 else f x) ≪ᵥ
      t.totalVariation.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]
    simpa using h_ac_tv
  set a : SignedMeasure X := l.withDensityᵥ (fun x => if g x = 0 then 0 else f x)
  have ha_eq : t.totalVariation.withDensityᵥ (a.rnDeriv t.totalVariation) = a :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a t.totalVariation).mp h_ac
  have h_split' : s = l.withDensityᵥ (fun x => if g x = 0 then f x else 0) +
      t.totalVariation.withDensityᵥ (a.rnDeriv t.totalVariation) := by
    rwa [ha_eq]
  have h_diff : slebDiff s t = l.withDensityᵥ (fun x => if g x = 0 then f x else 0) :=
    (SignedMeasure.eq_singularPart _ _ h_sing h_split').symm
  have h_meet : slebMeet s t = a := by
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := s) (μ := t.totalVariation)
    change slebDiff s t + slebMeet s t = s at h1
    rw [h_diff] at h1
    have h2 : l.withDensityᵥ (fun x => if g x = 0 then f x else 0) + slebMeet s t =
        l.withDensityᵥ (fun x => if g x = 0 then f x else 0) + a := h1.trans h_split
    exact add_left_cancel h2
  have h_join : slebJoin s t = l.withDensityᵥ (fun x => if g x = 0 then f x else g x) := by
    rw [slebJoin, show s.singularPart t.totalVariation = slebDiff s t from rfl, h_diff,
      ← withDensityᵥ_add' hg h_s1]
    congr 1; ext x; by_cases hx : g x = 0 <;> simp [hx]
  have h_inter : slebInter s t = l.withDensityᵥ (fun x => if f x = g x then f x else 0) := by
    set w := s.totalVariation + t.totalVariation
    have hfm_abs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hfm
    have hgm_abs : Measurable (fun x => |g x|) := continuous_abs.measurable.comp hgm
    have hfg_abs : Measurable (fun x => ENNReal.ofReal (|f x| + |g x|)) :=
      ENNReal.measurable_ofReal.comp (hfm_abs.add hgm_abs)
    have hw_eq : w = l.withDensity (fun x => ENNReal.ofReal (|f x| + |g x|)) := by
      rw [show w = s.totalVariation + t.totalVariation from rfl, hs_tv, ht_tv,
        ← withDensity_add_left (f := fun x => ENNReal.ofReal |f x|)
          (ENNReal.measurable_ofReal.comp hfm_abs)]
      congr 1; ext x
      rw [Pi.add_apply, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    have hs_ac_w : s ≪ᵥ w.toENNRealVectorMeasure := by
      rw [SignedMeasure.absolutelyContinuous_ennreal_iff]
      simpa using Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl) : s.totalVariation ≤ w)
    have ht_ac_w : t ≪ᵥ w.toENNRealVectorMeasure := by
      rw [SignedMeasure.absolutelyContinuous_ennreal_iff]
      simpa using Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl) : t.totalVariation ≤ w)
    have hs_rn_eq : w.withDensityᵥ (s.rnDeriv w) = s :=
      (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq s w).mp hs_ac_w
    have ht_rn_eq : w.withDensityᵥ (t.rnDeriv w) = t :=
      (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq t w).mp ht_ac_w
    have h_f_int_smul : Integrable (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • s.rnDeriv w x) l := by
      have hi_s : Integrable (s.rnDeriv w) (l.withDensity (fun x => ENNReal.ofReal (|f x| + |g x|))) := by
        rw [← hw_eq]; exact SignedMeasure.integrable_rnDeriv s w
      exact (integrable_withDensity_iff_integrable_smul' hfg_abs
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi_s
    have h_g_int_smul : Integrable (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • t.rnDeriv w x) l := by
      have hi_t : Integrable (t.rnDeriv w) (l.withDensity (fun x => ENNReal.ofReal (|f x| + |g x|))) := by
        rw [← hw_eq]; exact SignedMeasure.integrable_rnDeriv t w
      exact (integrable_withDensity_iff_integrable_smul' hfg_abs
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi_t
    have h_f_int_mul : Integrable (fun x => (|f x| + |g x|) * s.rnDeriv w x) l := by
      convert h_f_int_smul using 1
      ext x; rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _)), smul_eq_mul]
    have h_g_int_mul : Integrable (fun x => (|f x| + |g x|) * t.rnDeriv w x) l := by
      convert h_g_int_smul using 1
      ext x; rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _)), smul_eq_mul]
    have h_f_mul_eq : l.withDensityᵥ (fun x => (|f x| + |g x|) * s.rnDeriv w x) = s := by
      have h_eq1 : l.withDensityᵥ (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • s.rnDeriv w x) =
          (l.withDensity (fun x => ENNReal.ofReal (|f x| + |g x|))).withDensityᵥ (s.rnDeriv w) :=
        withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hfg_abs.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) h_f_int_smul
      have h_eq2 : (fun x => (|f x| + |g x|) * s.rnDeriv w x) =
          (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • s.rnDeriv w x) := by
        ext x
        rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _)), smul_eq_mul]
      rw [h_eq2, h_eq1, ← hw_eq, hs_rn_eq]
    have h_g_mul_eq : l.withDensityᵥ (fun x => (|f x| + |g x|) * t.rnDeriv w x) = t := by
      have h_eq1 : l.withDensityᵥ (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • t.rnDeriv w x) =
          (l.withDensity (fun x => ENNReal.ofReal (|f x| + |g x|))).withDensityᵥ (t.rnDeriv w) :=
        withDensityᵥ_smul_eq_withDensityᵥ_withDensity' hfg_abs.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) h_g_int_smul
      have h_eq2 : (fun x => (|f x| + |g x|) * t.rnDeriv w x) =
          (fun x => (ENNReal.ofReal (|f x| + |g x|)).toReal • t.rnDeriv w x) := by
        ext x
        rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _)), smul_eq_mul]
      rw [h_eq2, h_eq1, ← hw_eq, ht_rn_eq]
    have h_f_ae : (fun x => (|f x| + |g x|) * s.rnDeriv w x) =ᵐ[l] f :=
      h_f_int_mul.ae_eq_of_withDensityᵥ_eq hf h_f_mul_eq
    have h_g_ae : (fun x => (|f x| + |g x|) * t.rnDeriv w x) =ᵐ[l] g :=
      h_g_int_mul.ae_eq_of_withDensityᵥ_eq hg h_g_mul_eq
    set E : Set X := {x | s.rnDeriv w x = t.rnDeriv w x}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (SignedMeasure.measurable_rnDeriv s w)
        (SignedMeasure.measurable_rnDeriv t w)
    rw [slebInter, signed_restrict_withDensityᵥ l hf hE]
    refine WithDensityᵥEq.congr_ae ?_
    filter_upwards [h_f_ae, h_g_ae] with x hfx hgx
    by_cases hfg0 : |f x| + |g x| = 0
    · have hf0 : f x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (f x), abs_nonneg (g x)])
      simp [E, hf0]
    · have hiff : s.rnDeriv w x = t.rnDeriv w x ↔ f x = g x :=
        calc s.rnDeriv w x = t.rnDeriv w x
            ↔ (|f x| + |g x|) * s.rnDeriv w x = (|f x| + |g x|) * t.rnDeriv w x :=
              (mul_right_inj' hfg0).symm
          _ ↔ f x = g x := by rw [hfx, hgx]
      by_cases hxE : x ∈ E
      · have hfg_eq : f x = g x := hiff.mp hxE
        simp [hxE, hfg_eq]
      · have hfg_ne : f x ≠ g x := fun h => hxE (hiff.mpr h)
        simp [hxE, hfg_ne]
  exact ⟨h_meet, h_diff, h_join, h_inter⟩

/-- Local dominating-measure density reduction for `SignedMeasure X`. -/
theorem signed_lebesgue_via_sum_density {l : Measure X} [SigmaFinite l]
    {s t : SignedMeasure X} (hs : s.totalVariation ≪ l) (ht : t.totalVariation ≪ l) :
    slebMeet s t = l.withDensityᵥ (fun x => if t.rnDeriv l x = 0 then 0 else s.rnDeriv l x) ∧
    slebDiff s t = l.withDensityᵥ (fun x => if t.rnDeriv l x = 0 then s.rnDeriv l x else 0) ∧
    slebJoin s t = l.withDensityᵥ (fun x => if t.rnDeriv l x = 0 then s.rnDeriv l x else t.rnDeriv l x) ∧
    slebInter s t = l.withDensityᵥ (fun x => if s.rnDeriv l x = t.rnDeriv l x then s.rnDeriv l x else 0) := by
  have hs_ac : s ≪ᵥ l.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]; simpa using hs
  have ht_ac : t ≪ᵥ l.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]; simpa using ht
  have hs_eq : l.withDensityᵥ (s.rnDeriv l) = s :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq s l).mp hs_ac
  have ht_eq : l.withDensityᵥ (t.rnDeriv l) = t :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq t l).mp ht_ac
  have h := sleb_ops_withDensityᵥ (l := l) (SignedMeasure.measurable_rnDeriv s l)
    (SignedMeasure.measurable_rnDeriv t l)
    (SignedMeasure.integrable_rnDeriv s l) (SignedMeasure.integrable_rnDeriv t l)
  rwa [hs_eq, ht_eq] at h

/-- Exact additive and total-variation modular valuations on `SignedMeasure X`:
`(s ∧ t) + (s ∨ t) = s + t` and `|s ∧ t| + |s ∨ t| = |s| + |t|`. -/
theorem slebMeet_add_slebJoin_and_totalVariation (s t : SignedMeasure X) :
    slebMeet s t + slebJoin s t = s + t ∧
    (slebMeet s t).totalVariation + (slebJoin s t).totalVariation =
      s.totalVariation + t.totalVariation := by
  have h_add : slebMeet s t + slebJoin s t = s + t := by
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := s) (μ := t.totalVariation)
    change slebDiff s t + slebMeet s t = s at h1
    rw [slebJoin]
    calc slebMeet s t + (t + slebDiff s t)
        = (slebDiff s t + slebMeet s t) + t := by abel
      _ = s + t := by rw [h1]
  set l := s.totalVariation + t.totalVariation
  have hs : s.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have ht : t.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hs_ac : s ≪ᵥ l.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]; simpa using hs
  have ht_ac : t ≪ᵥ l.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]; simpa using ht
  have hs_eq : l.withDensityᵥ (s.rnDeriv l) = s :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq s l).mp hs_ac
  have ht_eq : l.withDensityᵥ (t.rnDeriv l) = t :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq t l).mp ht_ac
  set f := s.rnDeriv l; set g := t.rnDeriv l
  have hf := SignedMeasure.integrable_rnDeriv s l
  have hg := SignedMeasure.integrable_rnDeriv t l
  have hfm := SignedMeasure.measurable_rnDeriv s l
  have hgm := SignedMeasure.measurable_rnDeriv t l
  have hm := (signed_lebesgue_via_sum_density hs ht).1
  have hj := (signed_lebesgue_via_sum_density hs ht).2.2.1
  have h_tv : (slebMeet s t).totalVariation + (slebJoin s t).totalVariation =
      s.totalVariation + t.totalVariation := by
    have hm_abs : Measurable (fun x => ENNReal.ofReal |if g x = 0 then (0 : ℝ) else f x|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        (Measurable.ite (hgm (measurableSet_singleton 0)) measurable_const hfm))
    have hf_abs : Measurable (fun x => ENNReal.ofReal |f x|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm)
    have hs_tv : s.totalVariation = l.withDensity (fun x => ENNReal.ofReal |f x|) := by
      rw [← hs_eq]; exact totalVariation_withDensityᵥ hf
    have ht_tv : t.totalVariation = l.withDensity (fun x => ENNReal.ofReal |g x|) := by
      rw [← ht_eq]; exact totalVariation_withDensityᵥ hg
    rw [hm, hj, totalVariation_withDensityᵥ (integrable_ite_zero_left hf hgm),
      totalVariation_withDensityᵥ (integrable_ite_join hf hg hgm),
      hs_tv, ht_tv, ← withDensity_add_left hm_abs, ← withDensity_add_left hf_abs]
    congr 1; ext x
    simp only [Pi.add_apply]
    change ENNReal.ofReal |if g x = 0 then 0 else f x| +
        ENNReal.ofReal |if g x = 0 then f x else g x| =
      ENNReal.ofReal |f x| + ENNReal.ofReal |g x|
    by_cases hgx : g x = 0 <;> simp [hgx, add_comm]
  exact ⟨h_add, h_tv⟩

/-- Helper lemma: signed `slebLE` density characterization. -/
private lemma slebLE_iff_ae_zero_or_eq {l : Measure X} [SigmaFinite l]
    {s t : SignedMeasure X} (hs : s.totalVariation ≪ l) (ht : t.totalVariation ≪ l) :
    slebLE s t ↔ ∀ᵐ x ∂l, s.rnDeriv l x = 0 ∨ s.rnDeriv l x = t.rnDeriv l x := by
  have hs_ac : s ≪ᵥ l.toENNRealVectorMeasure := by
    rw [SignedMeasure.absolutelyContinuous_ennreal_iff]; simpa using hs
  have hs_eq : l.withDensityᵥ (s.rnDeriv l) = s :=
    (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq s l).mp hs_ac
  set f := s.rnDeriv l; set g := t.rnDeriv l
  have hf := SignedMeasure.integrable_rnDeriv s l
  have hg := SignedMeasure.integrable_rnDeriv t l
  have hfm := SignedMeasure.measurable_rnDeriv s l
  have hgm := SignedMeasure.measurable_rnDeriv t l
  have hm1 : slebMeet s t = l.withDensityᵥ (fun x => if g x = 0 then 0 else f x) :=
    (signed_lebesgue_via_sum_density hs ht).1
  have hm2 : slebMeet t s = l.withDensityᵥ (fun x => if f x = 0 then 0 else g x) :=
    (signed_lebesgue_via_sum_density ht hs).1
  rw [slebLE, hm1, hm2]
  have heq1 : l.withDensityᵥ (fun x => if g x = 0 then 0 else f x) = s ↔
      (fun x => if g x = 0 then 0 else f x) =ᵐ[l] f := by
    rw [← hs_eq]
    exact (integrable_ite_zero_left hf hgm).withDensityᵥ_eq_iff hf
  have heq2 : l.withDensityᵥ (fun x => if f x = 0 then 0 else g x) = s ↔
      (fun x => if f x = 0 then 0 else g x) =ᵐ[l] f := by
    rw [← hs_eq]
    exact (integrable_ite_zero_left hg hfm).withDensityᵥ_eq_iff hf
  rw [heq1, heq2]
  constructor
  · rintro ⟨h1, h2⟩
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hfx : f x = 0
    · exact Or.inl hfx
    · simp [hfx] at hx2
      exact Or.inr hx2.symm
  · intro h
    constructor
    · filter_upwards [h] with x hx
      rcases hx with hf0 | hfg
      · simp [hf0]
      · split_ifs <;> simp_all
    · filter_upwards [h] with x hx
      rcases hx with hf0 | hfg
      · simp [hf0]
      · split_ifs <;> simp_all

private lemma measurable_ite_real_zero_left {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then (0 : ℝ) else f x) :=
  Measurable.ite (hg (measurableSet_singleton 0)) measurable_const hf

private lemma measurable_ite_real_zero_right {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then f x else (0 : ℝ)) :=
  Measurable.ite (hg (measurableSet_singleton 0)) hf measurable_const

private lemma measurable_ite_real_join {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => if g x = 0 then f x else g x) :=
  Measurable.ite (hg (measurableSet_singleton 0)) hf hg

private lemma exists_withDensityᵥ_pair (a b : SignedMeasure X) :
    ∃ (l : Measure X) (_ : SigmaFinite l) (f g : X → ℝ),
      Measurable f ∧ Measurable g ∧ Integrable f l ∧ Integrable g l ∧
      a = l.withDensityᵥ f ∧ b = l.withDensityᵥ g := by
  set l := a.totalVariation + b.totalVariation
  have ha : a.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hb : b.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  exact ⟨l, inferInstance, a.rnDeriv l, b.rnDeriv l,
    SignedMeasure.measurable_rnDeriv a l, SignedMeasure.measurable_rnDeriv b l,
    SignedMeasure.integrable_rnDeriv a l, SignedMeasure.integrable_rnDeriv b l,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using ha))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq b l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hb))).symm⟩

private lemma exists_withDensityᵥ_triple (a b c : SignedMeasure X) :
    ∃ (l : Measure X) (_ : SigmaFinite l) (f g h : X → ℝ),
      Measurable f ∧ Measurable g ∧ Measurable h ∧
      Integrable f l ∧ Integrable g l ∧ Integrable h l ∧
      a = l.withDensityᵥ f ∧ b = l.withDensityᵥ g ∧ c = l.withDensityᵥ h := by
  set l := a.totalVariation + b.totalVariation + c.totalVariation
  have ha : a.totalVariation ≪ l :=
    Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have hb : b.totalVariation ≪ l :=
    Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hc : c.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  exact ⟨l, inferInstance, a.rnDeriv l, b.rnDeriv l, c.rnDeriv l,
    SignedMeasure.measurable_rnDeriv a l, SignedMeasure.measurable_rnDeriv b l,
    SignedMeasure.measurable_rnDeriv c l,
    SignedMeasure.integrable_rnDeriv a l, SignedMeasure.integrable_rnDeriv b l,
    SignedMeasure.integrable_rnDeriv c l,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using ha))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq b l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hb))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq c l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hc))).symm⟩

private lemma exists_withDensityᵥ_quad (a b c d : SignedMeasure X) :
    ∃ (l : Measure X) (_ : SigmaFinite l) (f g h k : X → ℝ),
      Measurable f ∧ Measurable g ∧ Measurable h ∧ Measurable k ∧
      Integrable f l ∧ Integrable g l ∧ Integrable h l ∧ Integrable k l ∧
      a = l.withDensityᵥ f ∧ b = l.withDensityᵥ g ∧
      c = l.withDensityᵥ h ∧ d = l.withDensityᵥ k := by
  set l := a.totalVariation + b.totalVariation + c.totalVariation + d.totalVariation
  have ha : a.totalVariation ≪ l := Measure.absolutelyContinuous_of_le
    (le_trans (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)) (Measure.le_add_right le_rfl))
  have hb : b.totalVariation ≪ l := Measure.absolutelyContinuous_of_le
    (le_trans (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl)) (Measure.le_add_right le_rfl))
  have hc : c.totalVariation ≪ l :=
    Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
  have hd : d.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  exact ⟨l, inferInstance, a.rnDeriv l, b.rnDeriv l, c.rnDeriv l, d.rnDeriv l,
    SignedMeasure.measurable_rnDeriv a l, SignedMeasure.measurable_rnDeriv b l,
    SignedMeasure.measurable_rnDeriv c l, SignedMeasure.measurable_rnDeriv d l,
    SignedMeasure.integrable_rnDeriv a l, SignedMeasure.integrable_rnDeriv b l,
    SignedMeasure.integrable_rnDeriv c l, SignedMeasure.integrable_rnDeriv d l,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using ha))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq b l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hb))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq c l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hc))).symm,
    ((SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq d l).mp
      ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hd))).symm⟩

/-- Canonical `SkewBooleanIntersectionAlgebra` structure on `SignedMeasure X`. -/
noncomputable def instSkewBooleanIntersectionAlgebraSignedMeasure :
    SkewBooleanIntersectionAlgebra (SignedMeasure X) where
  smeet := slebMeet
  sjoin := slebJoin
  sdiff := slebDiff
  sinter := slebInter
  zero := 0
  smeet_assoc a b c := by
    obtain ⟨l, _, f, g, h, hf, hg, hh, hfi, hgi, hhi, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_triple a b c
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1, (sleb_ops_withDensityᵥ hg hh hgi hhi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg) hh
        (integrable_ite_zero_left hfi hg) hhi).1,
      (sleb_ops_withDensityᵥ hf (measurable_ite_real_zero_left hg hh)
        hfi (integrable_ite_zero_left hgi hh)).1]
    congr 1; ext x; split_ifs <;> simp_all
  sjoin_assoc a b c := by
    obtain ⟨l, _, f, g, h, hf, hg, hh, hfi, hgi, hhi, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_triple a b c
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.2.1, (sleb_ops_withDensityᵥ hg hh hgi hhi).2.2.1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_join hf hg) hh
        (integrable_ite_join hfi hgi hg) hhi).2.2.1,
      (sleb_ops_withDensityᵥ hf (measurable_ite_real_join hg hh)
        hfi (integrable_ite_join hgi hhi hh)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_idem a := by
    have ha : a ≪ᵥ a.totalVariation.toENNRealVectorMeasure :=
      (SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using Measure.AbsolutelyContinuous.rfl)
    exact (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a a.totalVariation).mp ha
  sjoin_idem a := by
    have ha : a ≪ᵥ a.totalVariation.toENNRealVectorMeasure :=
      (SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using Measure.AbsolutelyContinuous.rfl)
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := a) (μ := a.totalVariation)
    rw [(SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq a a.totalVariation).mp ha] at h1
    have hs0 : a.singularPart a.totalVariation = 0 :=
      add_right_cancel (h1.trans (zero_add a).symm)
    rw [slebJoin, hs0, add_zero]
  smeet_sjoin_left a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.2.1,
      (sleb_ops_withDensityᵥ hf (measurable_ite_real_join hf hg)
        hfi (integrable_ite_join hfi hgi hg)).1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_sjoin_right a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hg hf hgi hfi).2.2.1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_join hg hf) hf
        (integrable_ite_join hgi hfi hf) hfi).1]
    congr 1; ext x; split_ifs <;> simp_all
  sjoin_smeet_left a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ hf (measurable_ite_real_zero_left hf hg)
        hfi (integrable_ite_zero_left hfi hg)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  sjoin_smeet_right a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hg hf hgi hfi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hg hf) hf
        (integrable_ite_zero_left hgi hf) hfi).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_left_handed a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg) hf
        (integrable_ite_zero_left hfi hg) hfi).1]
    congr 1; ext x; split_ifs <;> simp_all
  sjoin_left_handed a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.2.1, (sleb_ops_withDensityᵥ hg hf hgi hfi).2.2.1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_join hf hg) hf
        (integrable_ite_join hfi hgi hg) hfi).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_normal a b c d := by
    obtain ⟨l, _, f, g, h, k, hf, hg, hh, hk, hfi, hgi, hhi, hki, rfl, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_quad a b c d
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1, (sleb_ops_withDensityᵥ hf hh hfi hhi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg) hh
        (integrable_ite_zero_left hfi hg) hhi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hh) hg
        (integrable_ite_zero_left hfi hh) hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left (measurable_ite_real_zero_left hf hg) hh) hk
        (integrable_ite_zero_left (integrable_ite_zero_left hfi hg) hh) hki).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left (measurable_ite_real_zero_left hf hh) hg) hk
        (integrable_ite_zero_left (integrable_ite_zero_left hfi hh) hg) hki).1]
    congr 1; ext x; split_ifs <;> rfl
  smeet_comm_iff_sjoin_comm a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1, (sleb_ops_withDensityᵥ hg hf hgi hfi).1,
      (sleb_ops_withDensityᵥ hf hg hfi hgi).2.2.1, (sleb_ops_withDensityᵥ hg hf hgi hfi).2.2.1,
      (integrable_ite_zero_left hfi hg).withDensityᵥ_eq_iff (integrable_ite_zero_left hgi hf),
      (integrable_ite_join hfi hgi hg).withDensityᵥ_eq_iff (integrable_ite_join hgi hfi hf)]
    constructor
    · intro h; filter_upwards [h] with x hx; by_cases h1 : f x = 0 <;> by_cases h2 : g x = 0 <;> simp_all
    · intro h; filter_upwards [h] with x hx; by_cases h1 : f x = 0 <;> by_cases h2 : g x = 0 <;> simp_all
  smeet_sjoin_distrib_left a b c := by
    obtain ⟨l, _, f, g, h, hf, hg, hh, hfi, hgi, hhi, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_triple a b c
    rw [(sleb_ops_withDensityᵥ hg hh hgi hhi).2.2.1,
      (sleb_ops_withDensityᵥ hf hg hfi hgi).1, (sleb_ops_withDensityᵥ hf hh hfi hhi).1,
      (sleb_ops_withDensityᵥ hf (measurable_ite_real_join hg hh) hfi
        (integrable_ite_join hgi hhi hh)).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg)
        (measurable_ite_real_zero_left hf hh)
        (integrable_ite_zero_left hfi hg) (integrable_ite_zero_left hfi hh)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_sjoin_distrib_right a b c := by
    obtain ⟨l, _, f, g, h, hf, hg, hh, hfi, hgi, hhi, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_triple a b c
    rw [(sleb_ops_withDensityᵥ hg hh hgi hhi).2.2.1,
      (sleb_ops_withDensityᵥ hg hf hgi hfi).1, (sleb_ops_withDensityᵥ hh hf hhi hfi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_join hg hh) hf
        (integrable_ite_join hgi hhi hh) hfi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hg hf)
        (measurable_ite_real_zero_left hh hf)
        (integrable_ite_zero_left hgi hf) (integrable_ite_zero_left hhi hf)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  sjoin_smeet_distrib_right a b c := by
    obtain ⟨l, _, f, g, h, hf, hg, hh, hfi, hgi, hhi, rfl, rfl, rfl⟩ :=
      exists_withDensityᵥ_triple a b c
    rw [(sleb_ops_withDensityᵥ hg hh hgi hhi).1,
      (sleb_ops_withDensityᵥ hg hf hgi hfi).2.2.1, (sleb_ops_withDensityᵥ hh hf hhi hfi).2.2.1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hg hh) hf
        (integrable_ite_zero_left hgi hh) hfi).2.2.1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_join hg hf)
        (measurable_ite_real_join hh hf)
        (integrable_ite_join hgi hfi hf) (integrable_ite_join hhi hfi hf)).1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_zero a := by
    rw [slebMeet, SignedMeasure.totalVariation_zero]
    ext A hA
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv a 0) hA]
    simp
  zero_smeet a := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, h0, rfl⟩ := exists_withDensityᵥ_pair 0 a
    have hf0 : f =ᵐ[l] 0 := hfi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
      (h0.symm.trans withDensityᵥ_zero.symm)
    conv_lhs => rw [h0]
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).1]
    refine (WithDensityᵥEq.congr_ae ?_).trans withDensityᵥ_zero
    filter_upwards [hf0] with x hx
    split_ifs <;> simp [hx]
  sjoin_zero a := by
    rw [slebJoin, SignedMeasure.totalVariation_zero, zero_add]
    have h1 := SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := a) (μ := (0 : Measure X))
    have h0 : (0 : Measure X).withDensityᵥ (a.rnDeriv 0) = 0 := by
      ext A hA; rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv a 0) hA]; simp
    rwa [h0, add_zero] at h1
  zero_sjoin a := by
    rw [slebJoin, SignedMeasure.singularPart_zero, add_zero]
  sdiff_smeet_eq_zero a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.1, (sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_right hf hg)
        (measurable_ite_real_zero_left hf hg)
        (integrable_ite_zero_right hfi hg) (integrable_ite_zero_left hfi hg)).1]
    have h0 : (fun x => if (if g x = 0 then (0 : ℝ) else f x) = 0
        then (0 : ℝ) else if g x = 0 then f x else 0) = 0 := by
      ext x; split_ifs <;> simp_all
    rw [h0, withDensityᵥ_zero]
  smeet_sdiff_eq_zero a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.1, (sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg)
        (measurable_ite_real_zero_right hf hg)
        (integrable_ite_zero_left hfi hg) (integrable_ite_zero_right hfi hg)).1]
    have h0 : (fun x => if (if g x = 0 then f x else (0 : ℝ)) = 0
        then (0 : ℝ) else if g x = 0 then 0 else f x) = 0 := by
      ext x; split_ifs <;> simp_all
    rw [h0, withDensityᵥ_zero]
  sdiff_sjoin_smeet a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.1, (sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_right hf hg)
        (measurable_ite_real_zero_left hf hg)
        (integrable_ite_zero_right hfi hg) (integrable_ite_zero_left hfi hg)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  smeet_sjoin_sdiff a b := by
    obtain ⟨l, _, f, g, hf, hg, hfi, hgi, rfl, rfl⟩ := exists_withDensityᵥ_pair a b
    rw [(sleb_ops_withDensityᵥ hf hg hfi hgi).2.1, (sleb_ops_withDensityᵥ hf hg hfi hgi).1,
      (sleb_ops_withDensityᵥ (measurable_ite_real_zero_left hf hg)
        (measurable_ite_real_zero_right hf hg)
        (integrable_ite_zero_left hfi hg) (integrable_ite_zero_right hfi hg)).2.2.1]
    congr 1; ext x; split_ifs <;> simp_all
  sinter_le_left a b := by
    set l := a.totalVariation + b.totalVariation
    have ha : a.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hb : b.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    have hfa := SignedMeasure.measurable_rnDeriv a l
    have hfb := SignedMeasure.measurable_rnDeriv b l
    have hia := SignedMeasure.integrable_rnDeriv a l
    have hi_eq := (signed_lebesgue_via_sum_density ha hb).2.2.2
    have hi_ac : (slebInter a b).totalVariation ≪ l := by
      rw [hi_eq, totalVariation_withDensityᵥ (integrable_ite_inter hia hfa hfb)]
      exact withDensity_absolutelyContinuous l _
    change slebLE (slebInter a b) a
    rw [slebLE_iff_ae_zero_or_eq hi_ac ha]
    have hi_rn : (slebInter a b).rnDeriv l =ᵐ[l]
        fun x => if a.rnDeriv l x = b.rnDeriv l x then a.rnDeriv l x else 0 := by
      have h1 : l.withDensityᵥ ((slebInter a b).rnDeriv l) = slebInter a b :=
        (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq _ l).mp
          ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hi_ac))
      exact (SignedMeasure.integrable_rnDeriv _ l).ae_eq_of_withDensityᵥ_eq
        (integrable_ite_inter hia hfa hfb) (h1.trans hi_eq)
    filter_upwards [hi_rn] with x hx
    rw [hx]; by_cases h : a.rnDeriv l x = b.rnDeriv l x <;> simp [h]
  sinter_le_right a b := by
    set l := a.totalVariation + b.totalVariation
    have ha : a.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    have hb : b.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    have hfa := SignedMeasure.measurable_rnDeriv a l
    have hfb := SignedMeasure.measurable_rnDeriv b l
    have hia := SignedMeasure.integrable_rnDeriv a l
    have hi_eq := (signed_lebesgue_via_sum_density ha hb).2.2.2
    have hi_ac : (slebInter a b).totalVariation ≪ l := by
      rw [hi_eq, totalVariation_withDensityᵥ (integrable_ite_inter hia hfa hfb)]
      exact withDensity_absolutelyContinuous l _
    change slebLE (slebInter a b) b
    rw [slebLE_iff_ae_zero_or_eq hi_ac hb]
    have hi_rn : (slebInter a b).rnDeriv l =ᵐ[l]
        fun x => if a.rnDeriv l x = b.rnDeriv l x then a.rnDeriv l x else 0 := by
      have h1 : l.withDensityᵥ ((slebInter a b).rnDeriv l) = slebInter a b :=
        (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq _ l).mp
          ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hi_ac))
      exact (SignedMeasure.integrable_rnDeriv _ l).ae_eq_of_withDensityᵥ_eq
        (integrable_ite_inter hia hfa hfb) (h1.trans hi_eq)
    filter_upwards [hi_rn] with x hx
    rw [hx]; by_cases h : a.rnDeriv l x = b.rnDeriv l x <;> simp [h]
  le_sinter a b c hca hcb := by
    set l := a.totalVariation + b.totalVariation + c.totalVariation
    have ha : a.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
    have hb : b.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (le_trans (Measure.le_add_left le_rfl) (Measure.le_add_right le_rfl))
    have hc : c.totalVariation ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
    have hfa := SignedMeasure.measurable_rnDeriv a l
    have hfb := SignedMeasure.measurable_rnDeriv b l
    have hia := SignedMeasure.integrable_rnDeriv a l
    have hi_eq := (signed_lebesgue_via_sum_density ha hb).2.2.2
    have hi_ac : (slebInter a b).totalVariation ≪ l := by
      rw [hi_eq, totalVariation_withDensityᵥ (integrable_ite_inter hia hfa hfb)]
      exact withDensity_absolutelyContinuous l _
    have h1 := (slebLE_iff_ae_zero_or_eq hc ha).mp hca
    have h2 := (slebLE_iff_ae_zero_or_eq hc hb).mp hcb
    change slebLE c (slebInter a b)
    rw [slebLE_iff_ae_zero_or_eq hc hi_ac]
    have hi_rn : (slebInter a b).rnDeriv l =ᵐ[l]
        fun x => if a.rnDeriv l x = b.rnDeriv l x then a.rnDeriv l x else 0 := by
      have h3 : l.withDensityᵥ ((slebInter a b).rnDeriv l) = slebInter a b :=
        (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq _ l).mp
          ((SignedMeasure.absolutelyContinuous_ennreal_iff _ _).mpr (by simpa using hi_ac))
      exact (SignedMeasure.integrable_rnDeriv _ l).ae_eq_of_withDensityᵥ_eq
        (integrable_ite_inter hia hfa hfb) (h3.trans hi_eq)
    filter_upwards [h1, h2, hi_rn] with x hx1 hx2 hxi
    rw [hxi]
    rcases hx1 with hc0 | hca'
    · exact Or.inl hc0
    · rcases hx2 with hc0 | hcb'
      · exact Or.inl hc0
      · have hab : a.rnDeriv l x = b.rnDeriv l x := hca'.symm.trans hcb'
        simp [hab, hca']

/-- Compatibility of `Measure.toSignedMeasure` as an SBIA homomorphism from finite
measures into `SignedMeasure X`. -/
theorem toSignedMeasure_sbia_hom (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    slebMeet μ.toSignedMeasure ν.toSignedMeasure = (lebMeet μ ν).toSignedMeasure ∧
    slebDiff μ.toSignedMeasure ν.toSignedMeasure = (lebDiff μ ν).toSignedMeasure ∧
    slebJoin μ.toSignedMeasure ν.toSignedMeasure = (lebJoin μ ν).toSignedMeasure ∧
    slebInter μ.toSignedMeasure ν.toSignedMeasure = (lebInter μ ν).toSignedMeasure := by
  set l := μ + ν
  have hμ : μ ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hν : ν ≪ l := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hμ_sm : μ.toSignedMeasure = l.withDensityᵥ (fun x => (μ.rnDeriv l x).toReal) := by
    have hlt : ∫⁻ x, μ.rnDeriv l x ∂l ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top μ l).ne
    rw [withDensityᵥ_toReal (Measure.measurable_rnDeriv μ l).aemeasurable hlt]
    exact Measure.toSignedMeasure_congr (Measure.withDensity_rnDeriv_eq μ l hμ).symm
  have hν_sm : ν.toSignedMeasure = l.withDensityᵥ (fun x => (ν.rnDeriv l x).toReal) := by
    have hlt : ∫⁻ x, ν.rnDeriv l x ∂l ≠ ∞ := (Measure.lintegral_rnDeriv_lt_top ν l).ne
    rw [withDensityᵥ_toReal (Measure.measurable_rnDeriv ν l).aemeasurable hlt]
    exact Measure.toSignedMeasure_congr (Measure.withDensity_rnDeriv_eq ν l hν).symm
  set f := μ.rnDeriv l; set g := ν.rnDeriv l
  have hf := Measure.measurable_rnDeriv μ l; have hg := Measure.measurable_rnDeriv ν l
  have hfr : Measurable (fun x => (f x).toReal) := ENNReal.measurable_toReal.comp hf
  have hgr : Measurable (fun x => (g x).toReal) := ENNReal.measurable_toReal.comp hg
  have hfi : Integrable (fun x => (f x).toReal) l := integrable_toReal_rnDeriv_of_finite μ l
  have hgi : Integrable (fun x => (g x).toReal) l := integrable_toReal_rnDeriv_of_finite ν l
  have h_ops := sleb_ops_withDensityᵥ hfr hgr hfi hgi
  have h_mops := lebesgue_via_sum_density hμ hν
  have h_flt : ∀ᵐ x ∂l, f x < ∞ := Measure.rnDeriv_lt_top μ l
  have h_glt : ∀ᵐ x ∂l, g x < ∞ := Measure.rnDeriv_lt_top ν l
  have toReal_zero_iff : ∀ {a : ℝ≥0∞}, a < ∞ → (a.toReal = 0 ↔ a = 0) := fun ha =>
    ⟨fun h => by rw [ENNReal.toReal_eq_zero_iff] at h; exact h.resolve_right ha.ne,
     fun h => by simp [h]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμ_sm, hν_sm, h_ops.1]
    have hlt : ∫⁻ x, (if g x = 0 then (0 : ℝ≥0∞) else f x) ∂l ≠ ∞ := by
      have hle : l.withDensity (fun x => if g x = 0 then 0 else f x) Set.univ < ∞ := by
        rw [← h_mops.1]; exact measure_lt_top _ _
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top] at hle
    have : IsFiniteMeasure (l.withDensity (fun x => if g x = 0 then (0 : ℝ≥0∞) else f x)) :=
      isFiniteMeasure_withDensity hlt
    have h1 := withDensityᵥ_toReal (measurable_ite_zero_left hf hg).aemeasurable hlt
    have h2 : l.withDensityᵥ (fun x => if (g x).toReal = 0 then 0 else (f x).toReal) =
        l.withDensityᵥ (fun x => (if g x = 0 then (0 : ℝ≥0∞) else f x).toReal) := by
      refine WithDensityᵥEq.congr_ae ?_
      filter_upwards [h_glt] with x hgx
      by_cases hg0 : g x = 0 <;> simp [hg0, toReal_zero_iff hgx]
    rw [h2, h1]
    exact Measure.toSignedMeasure_congr h_mops.1.symm
  · rw [hμ_sm, hν_sm, h_ops.2.1]
    have hlt : ∫⁻ x, (if g x = 0 then f x else (0 : ℝ≥0∞)) ∂l ≠ ∞ := by
      have hle : l.withDensity (fun x => if g x = 0 then f x else 0) Set.univ < ∞ := by
        rw [← h_mops.2.1]; exact measure_lt_top _ _
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top] at hle
    have : IsFiniteMeasure (l.withDensity (fun x => if g x = 0 then f x else (0 : ℝ≥0∞))) :=
      isFiniteMeasure_withDensity hlt
    have h1 := withDensityᵥ_toReal (measurable_ite_zero_right hf hg).aemeasurable hlt
    have h2 : l.withDensityᵥ (fun x => if (g x).toReal = 0 then (f x).toReal else 0) =
        l.withDensityᵥ (fun x => (if g x = 0 then f x else (0 : ℝ≥0∞)).toReal) := by
      refine WithDensityᵥEq.congr_ae ?_
      filter_upwards [h_glt] with x hgx
      by_cases hg0 : g x = 0 <;> simp [hg0, toReal_zero_iff hgx]
    rw [h2, h1]
    exact Measure.toSignedMeasure_congr h_mops.2.1.symm
  · rw [hμ_sm, hν_sm, h_ops.2.2.1]
    have hlt : ∫⁻ x, (if g x = 0 then f x else g x) ∂l ≠ ∞ := by
      have hle : l.withDensity (fun x => if g x = 0 then f x else g x) Set.univ < ∞ := by
        rw [← h_mops.2.2.1]; exact measure_lt_top _ _
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top] at hle
    have : IsFiniteMeasure (l.withDensity (fun x => if g x = 0 then f x else g x)) :=
      isFiniteMeasure_withDensity hlt
    have h1 := withDensityᵥ_toReal (measurable_ite_join hf hg).aemeasurable hlt
    have h2 : l.withDensityᵥ (fun x => if (g x).toReal = 0 then (f x).toReal else (g x).toReal) =
        l.withDensityᵥ (fun x => (if g x = 0 then f x else g x).toReal) := by
      refine WithDensityᵥEq.congr_ae ?_
      filter_upwards [h_glt] with x hgx
      by_cases hg0 : g x = 0 <;> simp [hg0, toReal_zero_iff hgx]
    rw [h2, h1]
    exact Measure.toSignedMeasure_congr h_mops.2.2.1.symm
  · rw [hμ_sm, hν_sm, h_ops.2.2.2]
    have hlt : ∫⁻ x, (if f x = g x then f x else (0 : ℝ≥0∞)) ∂l ≠ ∞ := by
      have hle : l.withDensity (fun x => if f x = g x then f x else 0) Set.univ < ∞ := by
        rw [← h_mops.2.2.2]; exact measure_lt_top _ _
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lt_top_iff_ne_top] at hle
    have : IsFiniteMeasure (l.withDensity (fun x => if f x = g x then f x else (0 : ℝ≥0∞))) :=
      isFiniteMeasure_withDensity hlt
    have h1 := withDensityᵥ_toReal (measurable_ite_inter hf hg).aemeasurable hlt
    have h2 : l.withDensityᵥ (fun x => if (f x).toReal = (g x).toReal then (f x).toReal else 0) =
        l.withDensityᵥ (fun x => (if f x = g x then f x else (0 : ℝ≥0∞)).toReal) := by
      refine WithDensityᵥEq.congr_ae ?_
      filter_upwards [h_flt, h_glt] with x hfx hgx
      have hiff : (f x).toReal = (g x).toReal ↔ f x = g x :=
        ENNReal.toReal_eq_toReal_iff' hfx.ne hgx.ne
      by_cases hfg : f x = g x <;> simp [hfg, hiff]
    rw [h2, h1]
    exact Measure.toSignedMeasure_congr h_mops.2.2.2.symm

/-- **`M8` (`lebesgue_tilted_d_invariance_and_signed_extension`)**: Bundled statement
of exponential-tilting `𝒟`-class invariance and signed-measure SBIA extension with
exact total-variation modular valuation and finite-measure embedding compatibility. -/
theorem lebesgue_tilted_d_invariance_and_signed_extension
    (μ ρ : Measure X) [IsFiniteMeasure μ] [SigmaFinite ρ]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s t : SignedMeasure X) :
    (lebD (μ.tilted f) μ ∧
      lebMeet ρ (μ.tilted f) = lebMeet ρ μ ∧
      lebDiff ρ (μ.tilted f) = lebDiff ρ μ) ∧
    (slebMeet s t + slebJoin s t = s + t ∧
      (slebMeet s t).totalVariation + (slebJoin s t).totalVariation =
        s.totalVariation + t.totalVariation) ∧
    (Nonempty (SkewBooleanIntersectionAlgebra (SignedMeasure X))) :=
  ⟨bounded_measurable_tilted_lebD μ ρ hf hC,
   slebMeet_add_slebJoin_and_totalVariation s t,
   ⟨instSkewBooleanIntersectionAlgebraSignedMeasure⟩⟩

end SignedSBIA

/-! ### Section 10 (`M9`): Commutativity Rigidity, Non-`σ`-Finite Boundary & Concrete Witnesses -/

/-- **`M9a` (`lebesgue_commutativity_rigidity_tfae`)**: On any measurable space `X`,
commutativity of `∧_Leb`, commutativity of `∨_Leb`, and left-distributivity of
`∨_Leb` over `∧_Leb` are each equivalent to `IsEmpty X`. -/
theorem lebesgue_commutativity_rigidity_tfae :
    List.TFAE [
      ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        lebMeet μ ν = lebMeet ν μ,
      ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        lebJoin μ ν = lebJoin ν μ,
      ∀ (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ],
        lebJoin μ (lebMeet ν ρ) = lebMeet (lebJoin μ ν) (lebJoin μ ρ),
      IsEmpty X
    ] := by
  tfae_have 1 ↔ 2 := by
    constructor
    · intro h μ ν _ _
      exact (lebMeet_comm_iff_lebJoin_comm μ ν).mp (h μ ν)
    · intro h μ ν _ _
      exact (lebMeet_comm_iff_lebJoin_comm μ ν).mpr (h μ ν)
  tfae_have 1 → 4 := by
    intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨x⟩ := hne
    let μ : Measure X := (2 : ℝ≥0∞) • Measure.dirac x
    let ν : Measure X := Measure.dirac x
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hμ_ac : μ ≪ ν := Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl 2
    have hν_ac : ν ≪ μ := by
      refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      simp only [μ, smul_apply, smul_eq_mul, mul_eq_zero] at hA
      exact hA.resolve_left (by norm_num)
    have h1 : lebMeet μ ν = μ := (lebPreorder_iff_ac μ ν).mpr hμ_ac
    have h2 : lebMeet ν μ = ν := (lebPreorder_iff_ac ν μ).mpr hν_ac
    have heq := h μ ν
    rw [h1, h2] at heq
    have hu := congrArg (fun m : Measure X => m Set.univ) heq
    simp [μ, ν] at hu
  tfae_have 3 → 4 := by
    intro h
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨x⟩ := hne
    let μ : Measure X := Measure.dirac x
    let ν : Measure X := (2 : ℝ≥0∞) • Measure.dirac x
    let ρ : Measure X := 0
    have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    have hμ_ac : μ ≪ ν := by
      refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      simp only [ν, smul_apply, smul_eq_mul, mul_eq_zero] at hA
      exact hA.resolve_left (by norm_num)
    have hν_ac : ν ≪ μ := Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl 2
    have hμν_j : lebJoin μ ν = ν := by
      rw [lebJoin, Measure.singularPart_eq_zero_of_ac hμ_ac, add_zero]
    have hνμ_m : lebMeet ν μ = ν := (lebPreorder_iff_ac ν μ).mpr hν_ac
    have heq := h μ ν ρ
    rw [lebMeet_zero, lebJoin_zero, hμν_j, hνμ_m] at heq
    have hu := congrArg (fun m : Measure X => m Set.univ) heq
    simp [μ, ν] at hu
  tfae_have 4 → 1 := by
    intro h μ ν _ _
    have : IsEmpty X := h
    ext A _
    have hA : A = ∅ := Set.eq_empty_of_isEmpty A
    simp [hA]
  tfae_have 4 → 3 := by
    intro h μ ν ρ _ _ _
    have : IsEmpty X := h
    ext A _
    have hA : A = ∅ := Set.eq_empty_of_isEmpty A
    simp [hA]
  tfae_finish

/-- **`M9b` (`not_haveLebesgueDecomposition_count_volume`)**: Non-`σ`-finite
boundary on `ℝ`: `Measure.count` fails to have a Lebesgue decomposition with
respect to Lebesgue measure `volume`. -/
theorem not_haveLebesgueDecomposition_count_volume :
    ¬ (Measure.count : Measure ℝ).HaveLebesgueDecomposition volume := by
  intro h
  have hspec := Measure.singularPart_add_rnDeriv (Measure.count : Measure ℝ) volume
  obtain ⟨S, _, hsS, hvSc⟩ := Measure.mutuallySingular_singularPart (Measure.count : Measure ℝ) volume
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty] at hvSc
    have h1 : volume (Set.Icc (0 : ℝ) 1) = 0 := measure_mono_null (Set.subset_univ _) hvSc
    rw [Real.volume_Icc] at h1
    norm_num at h1
  obtain ⟨x, hxS⟩ := hS_ne
  have hpt := congrArg (fun m : Measure ℝ => m {x}) hspec
  simp only [add_apply] at hpt
  rw [Measure.count_singleton x] at hpt
  have hsx : (Measure.count : Measure ℝ).singularPart volume {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hxS) hsS
  have hwdx : volume.withDensity ((Measure.count : Measure ℝ).rnDeriv volume) {x} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  rw [hsx, hwdx, add_zero] at hpt
  exact zero_ne_one hpt

/-- **`M9c` (`not_haveLebesgueDecomposition_count_volume_Icc`)**: Non-`σ`-finite
boundary restricted to the compact interval `Set.Icc (0 : ℝ) 1`. -/
theorem not_haveLebesgueDecomposition_count_volume_Icc :
    ¬ ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).HaveLebesgueDecomposition
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  intro h
  set μ : Measure ℝ := (Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hspec := Measure.singularPart_add_rnDeriv μ ν
  obtain ⟨S, _, hsS, hvSc⟩ := Measure.mutuallySingular_singularPart μ ν
  have hSI_ne : (S ∩ Set.Icc (0 : ℝ) 1).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Sᶜ := Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    have h1 : ν (Set.Icc (0 : ℝ) 1) = 0 := measure_mono_null hsub hvSc
    rw [show ν (Set.Icc (0 : ℝ) 1) = volume (Set.Icc (0 : ℝ) 1) by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self], Real.volume_Icc] at h1
    norm_num at h1
  obtain ⟨x, hxS, hxI⟩ := hSI_ne
  have hpt := congrArg (fun m : Measure ℝ => m {x}) hspec
  simp only [add_apply] at hpt
  have hμx : μ {x} = 1 := by
    rw [Measure.restrict_apply (measurableSet_singleton x),
      Set.singleton_inter_of_mem hxI, Measure.count_singleton x]
  have hsx : μ.singularPart ν {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hxS) hsS
  have hwdx : ν.withDensity (μ.rnDeriv ν) {x} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]
    have hνx : ν {x} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [hνx, zero_smul, lintegral_zero_measure]
  rw [hμx, hsx, hwdx, add_zero] at hpt
  exact zero_ne_one hpt

/-- **`M9` (`lebesgue_commutativity_rigidity_and_non_sigma_finite_boundary`)**:
Bundled commutativity/co-distributivity rigidity and non-`σ`-finite boundaries. -/
theorem lebesgue_commutativity_rigidity_and_non_sigma_finite_boundary :
    ((∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
        lebMeet μ ν = lebMeet ν μ) ↔ IsEmpty X) ∧
    ((∀ (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ],
        lebJoin μ (lebMeet ν ρ) = lebMeet (lebJoin μ ν) (lebJoin μ ρ)) ↔ IsEmpty X) ∧
    ¬ (Measure.count : Measure ℝ).HaveLebesgueDecomposition volume ∧
    ¬ ((Measure.count : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).HaveLebesgueDecomposition
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨lebesgue_commutativity_rigidity_tfae.out 1 4,
   lebesgue_commutativity_rigidity_tfae.out 3 4,
   not_haveLebesgueDecomposition_count_volume,
   not_haveLebesgueDecomposition_count_volume_Icc⟩

/-- Concrete `[Lean-Verified]` finite witness on `Fin 3` (`μ = (2, 1, 0)`, `ν = (1, 0, 3)`)
and pushforward lax-defect witness `T : Fin 3 → Fin 2` (`0, 1 ↦ 0; 2 ↦ 1`,
`μ' = (3, 2, 1)`, `ν' = (0, 5, 0)` with exact lax defect `3`). -/
theorem fin3_sbia_and_lax_defect_witness :
    let c : Measure (Fin 3) := Measure.count
    let f : Fin 3 → ℝ≥0∞ := ![2, 1, 0]
    let g : Fin 3 → ℝ≥0∞ := ![1, 0, 3]
    let μ : Measure (Fin 3) := c.withDensity f
    let ν : Measure (Fin 3) := c.withDensity g
    lebMeet μ ν ≠ lebMeet ν μ ∧
    lebJoin μ ν ≠ lebJoin ν μ ∧
    lebInter μ ν = 0 ∧
    lebMeet μ ν + lebJoin μ ν = μ + ν ∧
    (∃ (T : Fin 3 → Fin 2) (μ' ν' : Measure (Fin 3)),
      Measurable T ∧ IsFiniteMeasure μ' ∧ IsFiniteMeasure ν' ∧
      laxDefect T μ' ν' = 3) := by
  intro c f g μ ν
  have : IsFiniteMeasure c := ⟨by simp [c, Measure.count_apply]⟩
  have : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_count, tsum_fintype]
    simp [f, Fin.sum_univ_three]
  have : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_count, tsum_fintype]
    simp [g, Fin.sum_univ_three]
  have hops1 := leb_ops_withDensity (l := c) (measurable_of_countable f) (measurable_of_countable g)
  have hops2 := leb_ops_withDensity (l := c) (measurable_of_countable g) (measurable_of_countable f)
  have hmeet_ne : lebMeet μ ν ≠ lebMeet ν μ := by
    intro h
    have h0 := congrArg (fun m : Measure (Fin 3) => m {0}) h
    rw [hops1.1, hops2.1, withDensity_apply _ (measurableSet_singleton 0),
      withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, Measure.count_singleton (0 : Fin 3), one_smul,
      lintegral_dirac' _ (measurable_of_countable _),
      lintegral_dirac' _ (measurable_of_countable _)] at h0
    simp [f, g] at h0
  have hjoin_ne : lebJoin μ ν ≠ lebJoin ν μ := fun h =>
    hmeet_ne ((lebMeet_comm_iff_lebJoin_comm μ ν).mpr h)
  have hinter_zero : lebInter μ ν = 0 := by
    rw [hops1.2.2.2]
    have h0 : (fun x => if f x = g x then f x else (0 : ℝ≥0∞)) = 0 := by
      ext i; fin_cases i <;> simp [f, g]
    rw [h0, withDensity_zero]
  have hmod : lebMeet μ ν + lebJoin μ ν = μ + ν := lebMeet_add_lebJoin μ ν
  refine ⟨hmeet_ne, hjoin_ne, hinter_zero, hmod, ?_⟩
  let T : Fin 3 → Fin 2 := ![0, 0, 1]
  let f' : Fin 3 → ℝ≥0∞ := ![3, 2, 1]
  let g' : Fin 3 → ℝ≥0∞ := ![0, 5, 0]
  let μ' : Measure (Fin 3) := c.withDensity f'
  let ν' : Measure (Fin 3) := c.withDensity g'
  have hμ'_fin : IsFiniteMeasure μ' := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_count, tsum_fintype]; simp [f', Fin.sum_univ_three]
  have hν'_fin : IsFiniteMeasure ν' := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_count, tsum_fintype]; simp [g', Fin.sum_univ_three]
  refine ⟨T, μ', ν', measurable_of_countable T, hμ'_fin, hν'_fin, ?_⟩
  have hdiff' : lebDiff μ' ν' = (3 : ℝ≥0∞) • Measure.dirac 0 + (1 : ℝ≥0∞) • Measure.dirac 2 := by
    have hd := (leb_ops_withDensity (l := c) (measurable_of_countable f')
      (measurable_of_countable g')).2.1
    rw [hd]
    ext A hA
    rw [withDensity_apply _ hA, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← lintegral_indicator hA, lintegral_count,
      tsum_fintype, Fin.sum_univ_three]
    simp only [f', g', Measure.dirac_apply]
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;> simp [h0, h2]
  have hmap_diff : (lebDiff μ' ν').map T =
      (3 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) + (1 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) := by
    rw [hdiff', Measure.map_add _ _ (measurable_of_countable T),
      Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' (measurable_of_countable T) 0,
      Measure.map_dirac' (measurable_of_countable T) 2]
    · simp [T]
    all_goals exact (measurable_of_countable T).aemeasurable
  have hν'_eq : ν' = (5 : ℝ≥0∞) • Measure.dirac (1 : Fin 3) := by
    ext A hA
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul,
      ← lintegral_indicator hA, lintegral_count,
      tsum_fintype, Fin.sum_univ_three]
    simp only [g', Measure.dirac_apply]
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A <;>
      simp [h0, h1, h2]
  have hmap_ν' : ν'.map T = (5 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) := by
    rw [hν'_eq, Measure.map_smul, Measure.map_dirac' (measurable_of_countable T) 1]
    · simp [T]
    · exact (measurable_of_countable T).aemeasurable
  have h_decomp : lebMeet ((lebDiff μ' ν').map T) (ν'.map T) =
      (3 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) := by
    have hadd : (lebDiff μ' ν').map T =
        (1 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) + (3 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) := by
      rw [hmap_diff, add_comm]
    have hsing : (1 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) ⟂ₘ ν'.map T := by
      rw [hmap_ν']
      refine ⟨{0}, measurableSet_singleton 0, ?_, ?_⟩
      · simp
      · simp
    have hac : (3 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) ≪ ν'.map T := by
      rw [hmap_ν']
      refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      simp only [smul_apply, smul_eq_mul, mul_eq_zero] at hA ⊢
      exact Or.inr (hA.resolve_left (by norm_num))
    exact (leb_decomp_unique hadd hsing hac).2.symm
  rw [laxDefect, h_decomp]
  simp

end MeasureOps

end MathlibEven.V4.LebesgueSkewBooleanAlgebra

