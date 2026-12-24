module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Left Leibniz Embedding-Tensor Feedback Control (`17A32 → 93B52 / 93C55 / 93B05`)

Mathlib-native v5.1 module (`P4-02`, Case `17-2`; Lean `v4.37.0-rc1` + Mathlib `v4.37.0-rc1`)
formalizing the algebraic and control-theoretic theory of commutator-equivariant state-dependent
feedback gains `Θ : V →ₗ[k] Module.End k V` satisfying `Θ (Θ x y) = [Θ x, Θ y]`:

1. (`M1`) Closed-loop commutator equivariance, induced left Leibniz algebra `(V, ▷)`,
   self-annihilation `Θ (Θ x x) = 0`, `leibIdeal Θ ≤ ker Θ` over any `CommRing k` (including
   characteristic `2`), native Mathlib4 `LieRing` / `LieAlgebra k (V ⧸ Θ.leibIdeal)` instance on
   the canonical quotient, and the factored Lie representation
   `V ⧸ Θ.leibIdeal →ₗ⁅k⁆ Module.End k V`;
2. (`M2`) Discrete-time exact autonomous orbit-wise linearization for
   `x_{t+1} = x_t + h • Θ x_t x_t` over any `CommRing k`:
   `∀ t, Θ (x t) = Θ x₀` and `x t = ((1 + h • Θ x₀) ^ t) x₀`;
3. (`M3`) Continuous-time Markus quadratic ODE exact orbit linearization over Banach spaces `E`
   (and finite-dimensional `Fin n → ℝ`) via Mathlib's `NormedSpace.exp` and `HasDerivAt`:
   `x(t) := NormedSpace.exp (t • Θ x₀) x₀` satisfies `Θ (x t) = Θ x₀` and
   `HasDerivAt x (Θ (x t) (x t)) t` for all `t : ℝ`;
4. (`M4`) Strictly non-Lie existence window: autonomous quadratic drift `x ↦ Θ x x` is
   non-identically-zero iff `Θ.leibIdeal ≠ ⊥`, whereas Lie algebras (`leibIdeal = ⊥`) collapse
   both discrete and continuous autonomous flows to trivial frozen orbits `x_t ≡ x₀`;
5. (`M5`) Fiber-trapped controllability obstruction when `im(B) ≤ ker Θ`: gain invariance
   `Θ (x t) = Θ x₀`, coset trapping `x t - x₀ ∈ ker Θ`, full-state uncontrollability whenever
   `ker Θ ≠ ⊤`, exact affine LTI fiber recursion for `w t := x t - x₀`, and variation-of-constants
   expansion parameterized solely by the frozen quotient class `π(x₀) ∈ V ⧸ Θ.leibIdeal`;
6. (`M6`) General two-stage quotient-switching fiber reachability theorem for two-channel systems
   `x_{t+1} = x_t + h • Θ x_t x_t + Bq (uq t) + Bf (uf t)` with `im(Bf) ≤ ker Θ`: steering
   `π(x_{t₁})` into a controllable quotient stratum where the frozen fiber Kalman operator is
   surjective enables reaching every target in the switched fiber `x₁ + ker Θ` using only the
   fiber channel during Stage 2;
7. (`M7`) General Mathlib4 `LieModule` hemisemidirect product `g ⋉ M` (`hemisemidirectGain`) and
   concrete 5D `sl₂(ℚ) ⋉ V₂` instantiation (with explicit `LieEquiv` to
   `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`), proving:
   - exact quotient `LieEquiv` to `sl₂(ℚ)`,
   - exact Gaussian-spiral orbit `(1 - i)^t`,
   - exact hyperbolic Pell orbit `v₀(t)² - 2 v₁(t)² = (-1)^t`,
   - exact fiber Kalman matrix bridge (`sl2_fiberKalmanOp_eq_matrix_mulVec`) and determinant
     `det [b, (I + h ρ(X)) b] = h * c`,
   - `2`-step fiber surjectivity switch across the Borel hyperplane `c = 0` (with every `N`-step
     image trapped in `w₁ = 0` on `c = 0` via `sl2_borel_kalmanOp_snd_one_eq_zero`), and
   - explicit 3-step two-stage quotient-switching reachability witness from `c = 0`;
8. (`M8`) Exact symmetric-kernel characterization of weak orbit-freeze over any `CommRing k`
   with `IsUnit (2 : k)`: `(∀ x, Θ (Θ x x) = 0) ↔ (∀ x y, Θ (Θ x y + Θ y x) = 0)`;
9. (`M9`) Sharp bilinear boundaries:
   - 3D `ℚ³` weak-freeze non-equivariant counterexample (`orbit-freeze = True`, nontrivial drift,
     `equivariant = False`), and
   - 2D `ℚ²` single-entry perturbation `Θ(e₁)_{22} = 1` causing immediate divergence at `t = 2`
     (`25 ≠ 13`), exact recurrence `y_{t+1} = (y_t + 1)²`, and double-exponential growth
     `y_t + 1 ≥ 2 ^ (2 ^ t)`;
10. (`M10`) Exact Banach-space continuous-time weak orbit-freeze equivalence
    `(∀ x, Θ (Θ x x) = 0) ↔ (∀ x₀ t, Θ (exp (t • Θ x₀) x₀) = Θ x₀)` (`continuous_weak_orbit_freeze_iff`),
    iterated power annihilation (`continuous_weak_orbit_freeze_iter_pow`), and continuous Markus ODE
    linearization under weak orbit-freeze alone (`continuous_markus_ode_of_weak_freeze`).
-/

namespace LeibnizFeedbackLinearization

open Finset

/-! ============================================================================
    SECTION 1 (`M1`): COMMUTATOR EQUIVARIANCE, LEFT LEIBNIZ ALGEBRA &
    NATIVE MATHLIB4 `LieAlgebra k (V ⧸ Θ.leibIdeal)` QUOTIENT
    ============================================================================ -/

section M1_LeibnizAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Commutator-equivariance condition for a linear state-dependent feedback gain
`Θ : V →ₗ[k] Module.End k V`: `Θ (Θ x y) = [Θ x, Θ y] = Θ x * Θ y - Θ y * Θ x`. -/
def IsCommutatorEquivariant (Θ : V →ₗ[k] Module.End k V) : Prop :=
  ∀ x y : V, Θ (Θ x y) = Θ x * Θ y - Θ y * Θ x

/-- Equivalent formulation using Mathlib's associative Lie bracket `⁅Θ x, Θ y⁆` on
`Module.End k V`. -/
theorem isCommutatorEquivariant_iff_lieBracket (Θ : V →ₗ[k] Module.End k V) :
    IsCommutatorEquivariant Θ ↔ ∀ x y : V, Θ (Θ x y) = ⁅Θ x, Θ y⁆ := by
  rfl

/-- Induced bilinear product `x ▷ y := Θ x y` on `V`. -/
def leibProd (Θ : V →ₗ[k] Module.End k V) (x y : V) : V :=
  Θ x y

/-- A commutator-equivariant linear gain `Θ : V →ₗ[k] Module.End k V` (embedding tensor on `V`). -/
structure LeibnizGain (k : Type*) (V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  toLinearMap : V →ₗ[k] Module.End k V
  equivariant : IsCommutatorEquivariant toLinearMap

instance : CoeFun (LeibnizGain k V) (fun _ => V → Module.End k V) :=
  ⟨fun Θ => Θ.toLinearMap⟩

@[simp]
theorem LeibnizGain.coe_toLinearMap (Θ : LeibnizGain k V) (x : V) :
    Θ.toLinearMap x = Θ x := rfl

/-- Left Leibniz identity for `x ▷ y := Θ x y` over any commutative ring `k`
(including characteristic `2`). -/
theorem left_leibniz_identity {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) (x y z : V) :
    leibProd Θ x (leibProd Θ y z) =
      leibProd Θ (leibProd Θ x y) z + leibProd Θ y (leibProd Θ x z) := by
  have h := congrArg (fun f : Module.End k V => f z) (hΘ x y)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h
  dsimp [leibProd]
  rw [h]
  abel

/-- Self-annihilation `Θ (Θ x x) = 0` over any commutative ring `k` (including characteristic `2`). -/
theorem self_annihilation {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) (x : V) :
    Θ (Θ x x) = 0 := by
  rw [hΘ x x, sub_self]

/-- The Leibniz kernel ideal `Leib(V) = span_k { Θ x x | x ∈ V }`. -/
def leibIdeal (Θ : V →ₗ[k] Module.End k V) : Submodule k V :=
  Submodule.span k (Set.range fun x : V => Θ x x)

/-- The Leibniz ideal of a bundled `LeibnizGain` (kept as a `def` so `V ⧸ Θ.leibIdeal`
preserves `Θ` for typeclass synthesis of `LieRing` and `LieAlgebra`). -/
def LeibnizGain.leibIdeal (Θ : LeibnizGain k V) : Submodule k V :=
  LeibnizFeedbackLinearization.leibIdeal Θ.toLinearMap

theorem LeibnizGain.leibIdeal_eq (Θ : LeibnizGain k V) :
    Θ.leibIdeal = LeibnizFeedbackLinearization.leibIdeal Θ.toLinearMap := rfl

theorem mem_leibIdeal_self (Θ : V →ₗ[k] Module.End k V) (x : V) :
    Θ x x ∈ leibIdeal Θ :=
  Submodule.subset_span ⟨x, rfl⟩

/-- `Leib(V) ≤ ker Θ` over any commutative ring `k` (including characteristic `2`). -/
theorem leibIdeal_le_ker {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) :
    leibIdeal Θ ≤ LinearMap.ker Θ := by
  rw [leibIdeal, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact self_annihilation hΘ x

/-- Symmetric product `Θ a b + Θ b a` always lies in `Leib(V)` without dividing by `2`
(valid in all characteristics, including char `2`). -/
theorem symm_prod_mem_leibIdeal (Θ : V →ₗ[k] Module.End k V) (a b : V) :
    Θ a b + Θ b a ∈ leibIdeal Θ := by
  have hpol : Θ a b + Θ b a = Θ (a + b) (a + b) - Θ a a - Θ b b := by
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [hpol]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (mem_leibIdeal_self Θ (a + b)) (mem_leibIdeal_self Θ a))
    (mem_leibIdeal_self Θ b)

/-- `Leib(V)` is a left ideal (in fact annihilates `V` from the left): `z ∈ Leib(V) → Θ z y = 0`. -/
theorem leibIdeal_left_annihilates {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) {z : V} (hz : z ∈ leibIdeal Θ) (y : V) :
    Θ z y = 0 := by
  have hker : Θ z = 0 := leibIdeal_le_ker hΘ hz
  simp [hker]

/-- `Leib(V)` is a right ideal under `▷` over any commutative ring `k` (including char `2`):
`z ∈ Leib(V) → Θ x z ∈ Leib(V)`. -/
theorem leibIdeal_right_ideal {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) (x : V) {z : V} (hz : z ∈ leibIdeal Θ) :
    Θ x z ∈ leibIdeal Θ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, rfl⟩
    have hleib := left_leibniz_identity hΘ x y y
    dsimp [leibProd] at hleib
    rw [hleib]
    exact symm_prod_mem_leibIdeal Θ (Θ x y) y
  · simp
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ c hu

/-- `ker Θ` is a two-sided ideal: `z ∈ ker Θ → Θ x z ∈ ker Θ`. -/
theorem ker_right_ideal {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) (x : V) {z : V} (hz : z ∈ LinearMap.ker Θ) :
    Θ x z ∈ LinearMap.ker Θ := by
  rw [LinearMap.mem_ker] at hz ⊢
  rw [hΘ x z, hz, mul_zero, zero_mul, sub_self]

/-- Induced `k`-linear action of `x : V` on the quotient `V ⧸ Θ.leibIdeal`. -/
def LeibnizGain.quotAction (Θ : LeibnizGain k V) (x : V) :
    (V ⧸ Θ.leibIdeal) →ₗ[k] (V ⧸ Θ.leibIdeal) :=
  Submodule.liftQ Θ.leibIdeal (Θ.leibIdeal.mkQ.comp (Θ.toLinearMap x)) (by
    intro z hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact leibIdeal_right_ideal Θ.equivariant x hz)

/-- The `k`-linear map sending `x : V` to `Θ.quotAction x`. -/
def LeibnizGain.quotActionLinear (Θ : LeibnizGain k V) :
    V →ₗ[k] ((V ⧸ Θ.leibIdeal) →ₗ[k] (V ⧸ Θ.leibIdeal)) where
  toFun := Θ.quotAction
  map_add' x y := by
    apply Submodule.linearMap_qext Θ.leibIdeal
    ext z
    simp [LeibnizGain.quotAction]
  map_smul' c x := by
    apply Submodule.linearMap_qext Θ.leibIdeal
    ext z
    simp [LeibnizGain.quotAction]

/-- Bilinear Lie bracket map `(V ⧸ Θ.leibIdeal) →ₗ[k] (V ⧸ Θ.leibIdeal) →ₗ[k] (V ⧸ Θ.leibIdeal)`. -/
def LeibnizGain.quotBracketLinear (Θ : LeibnizGain k V) :
    (V ⧸ Θ.leibIdeal) →ₗ[k] ((V ⧸ Θ.leibIdeal) →ₗ[k] (V ⧸ Θ.leibIdeal)) :=
  Submodule.liftQ Θ.leibIdeal Θ.quotActionLinear (by
    intro z hz
    rw [LinearMap.mem_ker]
    apply Submodule.linearMap_qext Θ.leibIdeal
    ext y
    simp only [LeibnizGain.quotActionLinear, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    change Θ.quotAction z (Submodule.Quotient.mk y) = 0
    simp only [LeibnizGain.quotAction, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply]
    rw [leibIdeal_left_annihilates Θ.equivariant hz y]
    rfl)

/-- Native Mathlib4 `Bracket` instance on the canonical quotient `V ⧸ Θ.leibIdeal`. -/
instance LeibnizGain.instQuotBracket (Θ : LeibnizGain k V) :
    Bracket (V ⧸ Θ.leibIdeal) (V ⧸ Θ.leibIdeal) where
  bracket a b := Θ.quotBracketLinear a b

@[simp]
theorem LeibnizGain.quot_bracket_mk (Θ : LeibnizGain k V) (x y : V) :
    ⁅Θ.leibIdeal.mkQ x, Θ.leibIdeal.mkQ y⁆ = Θ.leibIdeal.mkQ (Θ x y) := by
  change Θ.quotBracketLinear (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = _
  simp [LeibnizGain.quotBracketLinear, LeibnizGain.quotActionLinear, LeibnizGain.quotAction]

/-- Native Mathlib4 `LieRing` instance on `V ⧸ Θ.leibIdeal` over any `CommRing k`
(including characteristic `2`). -/
instance LeibnizGain.instQuotLieRing (Θ : LeibnizGain k V) :
    LieRing (V ⧸ Θ.leibIdeal) where
  add_lie a b c := by
    change Θ.quotBracketLinear (a + b) c = Θ.quotBracketLinear a c + Θ.quotBracketLinear b c
    rw [map_add, LinearMap.add_apply]
  lie_add a b c := by
    change Θ.quotBracketLinear a (b + c) = Θ.quotBracketLinear a b + Θ.quotBracketLinear a c
    rw [map_add]
  lie_self a := by
    refine Submodule.Quotient.induction_on Θ.leibIdeal a fun x => ?_
    change ⁅Θ.leibIdeal.mkQ x, Θ.leibIdeal.mkQ x⁆ = 0
    rw [Θ.quot_bracket_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_leibIdeal_self Θ.toLinearMap x
  leibniz_lie a b c := by
    refine Submodule.Quotient.induction_on Θ.leibIdeal a fun x => ?_
    refine Submodule.Quotient.induction_on Θ.leibIdeal b fun y => ?_
    refine Submodule.Quotient.induction_on Θ.leibIdeal c fun z => ?_
    change ⁅Θ.leibIdeal.mkQ x, ⁅Θ.leibIdeal.mkQ y, Θ.leibIdeal.mkQ z⁆⁆ =
      ⁅⁅Θ.leibIdeal.mkQ x, Θ.leibIdeal.mkQ y⁆, Θ.leibIdeal.mkQ z⁆ +
      ⁅Θ.leibIdeal.mkQ y, ⁅Θ.leibIdeal.mkQ x, Θ.leibIdeal.mkQ z⁆⁆
    simp only [Θ.quot_bracket_mk, ← map_add]
    exact congrArg Θ.leibIdeal.mkQ (left_leibniz_identity Θ.equivariant x y z)

/-- Native Mathlib4 `LieAlgebra k (V ⧸ Θ.leibIdeal)` instance on the canonical quotient
`V ⧸ Θ.leibIdeal` over any `CommRing k` (including characteristic `2`). -/
instance LeibnizGain.instQuotLieAlgebra (Θ : LeibnizGain k V) :
    LieAlgebra k (V ⧸ Θ.leibIdeal) where
  lie_smul c a b := by
    change Θ.quotBracketLinear a (c • b) = c • Θ.quotBracketLinear a b
    rw [map_smul]

/-- The gain `Θ : V →ₗ[k] Module.End k V` factors through `V ⧸ Θ.leibIdeal` as a `k`-linear map. -/
def LeibnizGain.factorMap (Θ : LeibnizGain k V) :
    (V ⧸ Θ.leibIdeal) →ₗ[k] Module.End k V :=
  Submodule.liftQ Θ.leibIdeal Θ.toLinearMap (leibIdeal_le_ker Θ.equivariant)

@[simp]
theorem LeibnizGain.factorMap_mk (Θ : LeibnizGain k V) (x : V) :
    Θ.factorMap (Submodule.Quotient.mk x) = Θ x := rfl

@[simp]
theorem LeibnizGain.factorMap_mkQ (Θ : LeibnizGain k V) (x : V) :
    Θ.factorMap (Θ.leibIdeal.mkQ x) = Θ x := rfl

/-- The factored gain `Θ.factorMap` is a genuine Mathlib4 Lie algebra homomorphism
`(V ⧸ Θ.leibIdeal) →ₗ⁅k⁆ Module.End k V`. -/
def LeibnizGain.factorLieHom (Θ : LeibnizGain k V) :
    (V ⧸ Θ.leibIdeal) →ₗ⁅k⁆ Module.End k V where
  toLinearMap := Θ.factorMap
  map_lie' {a b} := by
    refine Submodule.Quotient.induction_on Θ.leibIdeal a fun x => ?_
    refine Submodule.Quotient.induction_on Θ.leibIdeal b fun y => ?_
    change Θ.factorMap ⁅Θ.leibIdeal.mkQ x, Θ.leibIdeal.mkQ y⁆ =
      ⁅Θ.factorMap (Θ.leibIdeal.mkQ x), Θ.factorMap (Θ.leibIdeal.mkQ y)⁆
    rw [Θ.quot_bracket_mk, Θ.factorMap_mkQ, Θ.factorMap_mkQ, Θ.factorMap_mkQ]
    exact Θ.equivariant x y

@[simp]
theorem LeibnizGain.factorLieHom_mk (Θ : LeibnizGain k V) (x : V) :
    Θ.factorLieHom (Submodule.Quotient.mk x) = Θ x := rfl

end M1_LeibnizAlgebra

/-! ============================================================================
    SECTION 2 (`M2`): DISCRETE-TIME EXACT AUTONOMOUS ORBIT-WISE LINEARIZATION
    ============================================================================ -/

section M2_DiscreteLinearization

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Single Euler-discretized autonomous quadratic feedback step `x ↦ x + h • Θ x x`. -/
def discreteStep (Θ : V →ₗ[k] Module.End k V) (h : k) (x : V) : V :=
  x + h • Θ x x

/-- Autonomous discrete-time orbit `x_{t+1} = x_t + h • Θ x_t x_t` initialized at `x₀`. -/
def discreteOrbit (Θ : V →ₗ[k] Module.End k V) (h : k) (x₀ : V) : ℕ → V
  | 0 => x₀
  | t + 1 => discreteStep Θ h (discreteOrbit Θ h x₀ t)

@[simp]
theorem discreteOrbit_zero (Θ : V →ₗ[k] Module.End k V) (h : k) (x₀ : V) :
    discreteOrbit Θ h x₀ 0 = x₀ := rfl

@[simp]
theorem discreteOrbit_succ (Θ : V →ₗ[k] Module.End k V) (h : k) (x₀ : V) (t : ℕ) :
    discreteOrbit Θ h x₀ (t + 1) =
      discreteOrbit Θ h x₀ t + h • Θ (discreteOrbit Θ h x₀ t) (discreteOrbit Θ h x₀ t) := rfl

/-- Weak orbit-freeze condition `∀ x, Θ (Θ x x) = 0`. -/
def HasWeakOrbitFreeze (Θ : V →ₗ[k] Module.End k V) : Prop :=
  ∀ x : V, Θ (Θ x x) = 0

/-- Under weak orbit-freeze, the gain operator `Θ (x t)` is frozen along every autonomous orbit. -/
theorem discreteOrbit_gain_invariant_of_weak_freeze {Θ : V →ₗ[k] Module.End k V}
    (hW : HasWeakOrbitFreeze Θ) (h : k) (x₀ : V) :
    ∀ t : ℕ, Θ (discreteOrbit Θ h x₀ t) = Θ x₀ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteOrbit_succ, map_add, map_smul, hW, smul_zero, add_zero, ih]

/-- Under weak orbit-freeze, every autonomous quadratic orbit coincides identically with the
linear power orbit `((1 + h • Θ x₀) ^ t) x₀`. -/
theorem discreteOrbit_exact_linearization_of_weak_freeze {Θ : V →ₗ[k] Module.End k V}
    (hW : HasWeakOrbitFreeze Θ) (h : k) (x₀ : V) :
    ∀ t : ℕ, discreteOrbit Θ h x₀ t = ((1 + h • Θ x₀) ^ t) x₀ := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [discreteOrbit_succ, discreteOrbit_gain_invariant_of_weak_freeze hW h x₀ t, ih, pow_succ']
    simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]

/-- **`M2` (Discrete-Time Exact Autonomous Orbit-Wise Linearization)**:
For any commutator-equivariant gain `Θ : LeibnizGain k V` over any commutative ring `k` and
step size `h : k`, the gain is invariant along every autonomous orbit and the nonlinear orbit
satisfies exact orbit-wise linearization `x_t = ((1 + h • Θ x₀) ^ t) x₀`. -/
theorem discrete_exact_orbit_linearization (Θ : LeibnizGain k V) (h : k) (x₀ : V) :
    (∀ t : ℕ, Θ (discreteOrbit Θ.toLinearMap h x₀ t) = Θ x₀) ∧
    (∀ t : ℕ, discreteOrbit Θ.toLinearMap h x₀ t = ((1 + h • Θ x₀) ^ t) x₀) :=
  ⟨discreteOrbit_gain_invariant_of_weak_freeze (self_annihilation Θ.equivariant) h x₀,
   discreteOrbit_exact_linearization_of_weak_freeze (self_annihilation Θ.equivariant) h x₀⟩

end M2_DiscreteLinearization

/-! ============================================================================
    SECTION 3 (`M3`): CONTINUOUS-TIME MARKUS QUADRATIC ODE EXACT ORBIT
    LINEARIZATION VIA `NormedSpace.exp` & `HasDerivAt`
    ============================================================================ -/

section M3_ContinuousLinearization

/-- A continuous commutator-equivariant feedback gain `Θ : E →L[ℝ] (E →L[ℝ] E)` on a real
Banach space `E` (in particular, any finite-dimensional real normed space `Fin n → ℝ`). -/
structure ContinuousLeibnizGain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toCLM : E →L[ℝ] (E →L[ℝ] E)
  equivariant : ∀ x y : E, toCLM (toCLM x y) = toCLM x * toCLM y - toCLM y * toCLM x

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CoeFun (ContinuousLeibnizGain E) (fun _ => E → (E →L[ℝ] E)) :=
  ⟨fun Θ => Θ.toCLM⟩

@[simp]
theorem ContinuousLeibnizGain.coe_toCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : ContinuousLeibnizGain E) (x : E) :
    Θ.toCLM x = Θ x := rfl

/-- Iterated power annihilation: for every `n : ℕ` and `x₀ : E`,
`Θ (((Θ x₀) ^ (n + 1)) x₀) = 0`. -/
theorem ContinuousLeibnizGain.iter_pow_annihilation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : ContinuousLeibnizGain E) (x₀ : E) :
    ∀ n : ℕ, Θ (((Θ x₀) ^ (n + 1)) x₀) = 0 := by
  intro n
  induction n with
  | zero =>
    rw [pow_one]
    have h := Θ.equivariant x₀ x₀
    simpa [sub_self] using h
  | succ n ih =>
    rw [pow_succ']
    change Θ (Θ x₀ (((Θ x₀) ^ (n + 1)) x₀)) = 0
    rw [Θ.equivariant x₀ (((Θ x₀) ^ (n + 1)) x₀), ih, mul_zero, zero_mul, sub_self]

/-- Continuous-time linearized orbit `x(t) := (NormedSpace.exp (t • Θ x₀)) x₀`. -/
noncomputable def continuousOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : ContinuousLeibnizGain E) (x₀ : E) (t : ℝ) : E :=
  (NormedSpace.exp (t • Θ x₀)) x₀

@[simp]
theorem continuousOrbit_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : ContinuousLeibnizGain E) (x₀ : E) :
    continuousOrbit Θ x₀ 0 = x₀ := by
  simp [continuousOrbit]

/-- Gain invariance along the continuous-time exponential orbit:
`∀ t : ℝ, Θ (continuousOrbit Θ x₀ t) = Θ x₀`. -/
theorem continuousOrbit_gain_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Θ : ContinuousLeibnizGain E) (x₀ : E) (t : ℝ) :
    Θ (continuousOrbit Θ x₀ t) = Θ x₀ := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    Θ.toCLM.comp (ContinuousLinearMap.apply ℝ E x₀)
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Θ x₀)).summable
  have hexp : NormedSpace.exp (t • Θ x₀) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n) :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • Θ x₀)
  change L (NormedSpace.exp (t • Θ x₀)) = Θ x₀
  rw [hexp, L.map_tsum hsum]
  rw [tsum_eq_single 0]
  · simp [L]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change Θ (((((m + 1).factorial : ℝ)⁻¹ • (t • Θ x₀) ^ (m + 1))) x₀) = 0
    rw [smul_pow, smul_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
      Θ.iter_pow_annihilation x₀ m, smul_zero]

/-- **`M3` (Continuous-Time Markus Quadratic ODE Exact Orbit Linearization)**:
On any real Banach space `E` (including any finite-dimensional `Fin n → ℝ`), the exponential
orbit `x(t) := NormedSpace.exp (t • Θ x₀) x₀` satisfies `Θ (x t) = Θ x₀`, `x(0) = x₀`, and
`HasDerivAt x (Θ (x t) (x t)) t` for ALL `t : ℝ`. -/
theorem continuous_markus_ode_exact_linearization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Θ : ContinuousLeibnizGain E) (x₀ : E) :
    continuousOrbit Θ x₀ 0 = x₀ ∧
    (∀ t : ℝ, Θ (continuousOrbit Θ x₀ t) = Θ x₀) ∧
    (∀ t : ℝ, HasDerivAt (continuousOrbit Θ x₀)
      (Θ (continuousOrbit Θ x₀ t) (continuousOrbit Θ x₀ t)) t) := by
  refine ⟨continuousOrbit_zero Θ x₀, continuousOrbit_gain_invariant Θ x₀, fun t => ?_⟩
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Θ x₀))
      (Θ x₀ * NormedSpace.exp (t • Θ x₀)) t :=
    hasDerivAt_exp_smul_const' (Θ x₀) t
  have h2 : HasDerivAt (continuousOrbit Θ x₀)
      ((Θ x₀ * NormedSpace.exp (t • Θ x₀)) x₀) t :=
    (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (Θ x₀ * NormedSpace.exp (t • Θ x₀)) x₀ =
      Θ (continuousOrbit Θ x₀ t) (continuousOrbit Θ x₀ t) := by
    rw [continuousOrbit_gain_invariant Θ x₀ t]
    rfl
  rwa [h3] at h2

/-- Finite-dimensional bridge: every algebraic `LeibnizGain ℝ (Fin n → ℝ)` canonically upgrades
to a `ContinuousLeibnizGain (Fin n → ℝ)`, unifying `M1`/`M2` and `M3` on `ℝⁿ`. -/
noncomputable def LeibnizGain.toContinuousFin {n : ℕ} (Θ : LeibnizGain ℝ (Fin n → ℝ)) :
    ContinuousLeibnizGain (Fin n → ℝ) where
  toCLM :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => LinearMap.toContinuousLinearMap (Θ.toLinearMap x)
        map_add' := fun x y => by ext v; simp
        map_smul' := fun c x => by ext v; simp }
  equivariant := fun x y => by
    ext v i
    have h := congrArg (fun f : Module.End ℝ (Fin n → ℝ) => f v i) (Θ.equivariant x y)
    simpa [mul_apply_eq_comp] using h

/-- Finite-dimensional `ℝⁿ` specialization of `M3` directly from an algebraic
`LeibnizGain ℝ (Fin n → ℝ)`. -/
theorem continuous_markus_ode_fin {n : ℕ} (Θ : LeibnizGain ℝ (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    ∀ t : ℝ, HasDerivAt (continuousOrbit Θ.toContinuousFin x₀)
      (Θ (continuousOrbit Θ.toContinuousFin x₀ t) (continuousOrbit Θ.toContinuousFin x₀ t)) t := by
  intro t
  have h := (continuous_markus_ode_exact_linearization Θ.toContinuousFin x₀).2.2 t
  simpa [LeibnizGain.toContinuousFin] using h

end M3_ContinuousLinearization

/-! ============================================================================
    SECTION 4 (`M4`): STRICTLY NON-LIE EXISTENCE WINDOW
    ============================================================================ -/

section M4_NonLieWindow

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Autonomous quadratic drift `x ↦ Θ x x` is non-identically-zero iff `Leib(V) ≠ ⊥`
(i.e. the induced left Leibniz algebra is strictly non-Lie). -/
theorem autonomous_drift_nontrivial_iff (Θ : LeibnizGain k V) :
    (∃ x : V, Θ x x ≠ 0) ↔ Θ.leibIdeal ≠ ⊥ := by
  constructor
  · rintro ⟨x, hx⟩ hbot
    have hmem : Θ x x ∈ Θ.leibIdeal := mem_leibIdeal_self Θ.toLinearMap x
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx hmem
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff, LeibnizGain.leibIdeal_eq, leibIdeal, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp [hall x]

/-- When `Θ.leibIdeal = ⊥` (the Lie algebra case), every discrete autonomous orbit is frozen
identically at `x₀`. -/
theorem lie_case_discrete_frozen (Θ : LeibnizGain k V) (hLie : Θ.leibIdeal = ⊥)
    (h : k) (x₀ : V) (t : ℕ) :
    discreteOrbit Θ.toLinearMap h x₀ t = x₀ := by
  have hall : ∀ x : V, Θ x x = 0 := by
    intro x
    have hmem : Θ x x ∈ Θ.leibIdeal := mem_leibIdeal_self Θ.toLinearMap x
    rw [hLie, Submodule.mem_bot] at hmem
    exact hmem
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [discreteOrbit_succ, ih, hall]

/-- Continuous-time Lie collapse: if `∀ x, Θ x x = 0`, then every continuous exponential orbit
is frozen identically at `x₀`. -/
theorem lie_case_continuous_frozen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Θ : ContinuousLeibnizGain E) (hLie : ∀ x : E, Θ x x = 0) (x₀ : E) (t : ℝ) :
    continuousOrbit Θ x₀ t = x₀ := by
  have hpow : ∀ n : ℕ, ((Θ x₀) ^ (n + 1)) x₀ = 0 := by
    intro n
    induction n with
    | zero => simpa using hLie x₀
    | succ n ih =>
      rw [pow_succ']
      change Θ x₀ (((Θ x₀) ^ (n + 1)) x₀) = 0
      rw [ih, map_zero]
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x₀
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Θ x₀)).summable
  have hexp : NormedSpace.exp (t • Θ x₀) =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n) :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • Θ x₀)
  change ev (NormedSpace.exp (t • Θ x₀)) = x₀
  rw [hexp, ev.map_tsum hsum, tsum_eq_single 0]
  · simp [ev]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change ((((m + 1).factorial : ℝ)⁻¹ • (t • Θ x₀) ^ (m + 1))) x₀ = 0
    rw [smul_pow, smul_smul, FunLike.coe_smul, Pi.smul_apply, hpow m, smul_zero]

/-- **`M4` (Strictly Non-Lie Existence Window)**:
Combining the non-triviality iff and the Lie-case triviality collapse. -/
theorem strictly_nonLie_existence_window (Θ : LeibnizGain k V) :
    ((∃ x : V, Θ x x ≠ 0) ↔ Θ.leibIdeal ≠ ⊥) ∧
    (Θ.leibIdeal = ⊥ → ∀ (h : k) (x₀ : V) (t : ℕ), discreteOrbit Θ.toLinearMap h x₀ t = x₀) :=
  ⟨autonomous_drift_nontrivial_iff Θ, lie_case_discrete_frozen Θ⟩

end M4_NonLieWindow

/-! ============================================================================
    SECTION 5 (`M5`): FIBER-TRAPPED CONTROLLABILITY OBSTRUCTION &
    AFFINE LTI FIBER REDUCTION
    ============================================================================ -/

section M5_FiberTrappedControl

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
variable {U : Type*} [AddCommGroup U] [Module k U]

/-- Controlled discrete-time orbit `x_{t+1} = x_t + h • Θ x_t x_t + B (u t)`. -/
def controlledOrbit (Θ : V →ₗ[k] Module.End k V) (h : k) (B : U →ₗ[k] V)
    (x₀ : V) (u : ℕ → U) : ℕ → V
  | 0 => x₀
  | t + 1 =>
      let xt := controlledOrbit Θ h B x₀ u t
      xt + h • Θ xt xt + B (u t)

@[simp]
theorem controlledOrbit_zero (Θ : V →ₗ[k] Module.End k V) (h : k) (B : U →ₗ[k] V)
    (x₀ : V) (u : ℕ → U) :
    controlledOrbit Θ h B x₀ u 0 = x₀ := rfl

@[simp]
theorem controlledOrbit_succ (Θ : V →ₗ[k] Module.End k V) (h : k) (B : U →ₗ[k] V)
    (x₀ : V) (u : ℕ → U) (t : ℕ) :
    controlledOrbit Θ h B x₀ u (t + 1) =
      controlledOrbit Θ h B x₀ u t +
        h • Θ (controlledOrbit Θ h B x₀ u t) (controlledOrbit Θ h B x₀ u t) + B (u t) := rfl

/-- When `im(B) ≤ ker Θ`, the gain `Θ (x t)` remains frozen at `Θ x₀` for arbitrary controls `u`. -/
theorem fiber_trapped_gain_invariant (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap)
    (x₀ : V) (u : ℕ → U) :
    ∀ t : ℕ, Θ (controlledOrbit Θ.toLinearMap h B x₀ u t) = Θ x₀ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hBu : Θ (B (u t)) = 0 := hB ⟨u t, rfl⟩
    simp only [controlledOrbit_succ, map_add, map_smul, LeibnizGain.coe_toLinearMap]
    rw [self_annihilation Θ.equivariant, smul_zero, add_zero, hBu, add_zero, ih]

/-- When `im(B) ≤ ker Θ`, every controlled trajectory stays trapped inside the affine coset
`x₀ + ker Θ` for all `t : ℕ` and arbitrary controls `u`. -/
theorem fiber_trapped_coset_invariant (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap)
    (x₀ : V) (u : ℕ → U) (t : ℕ) :
    controlledOrbit Θ.toLinearMap h B x₀ u t - x₀ ∈ LinearMap.ker Θ.toLinearMap := by
  rw [LinearMap.mem_ker, map_sub, LeibnizGain.coe_toLinearMap,
    fiber_trapped_gain_invariant Θ h B hB x₀ u t, sub_self]

/-- Full-state uncontrollability obstruction: whenever `im(B) ≤ ker Θ` and `ker Θ ≠ ⊤`,
no initial state `x₀` can reach every target state in `V`. -/
theorem fiber_trapped_uncontrollable (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap)
    (hker : LinearMap.ker Θ.toLinearMap ≠ ⊤) (x₀ : V) :
    ∃ x_target : V, ∀ (u : ℕ → U) (t : ℕ),
      controlledOrbit Θ.toLinearMap h B x₀ u t ≠ x_target := by
  have hex : ∃ y : V, y ∉ LinearMap.ker Θ.toLinearMap := by
    by_contra hall
    push Not at hall
    apply hker
    exact top_unique fun y _ => hall y
  rcases hex with ⟨y, hy⟩
  refine ⟨x₀ + y, fun u t hreach => ?_⟩
  have hmem := fiber_trapped_coset_invariant Θ h B hB x₀ u t
  rw [hreach, add_sub_cancel_left] at hmem
  exact hy hmem

/-- Frozen LTI transition operator `A(q) := 1 + h • Θ.factorMap q` parameterized solely by the
quotient class `q ∈ V ⧸ Θ.leibIdeal`. -/
def quotientTransitionOp (Θ : LeibnizGain k V) (h : k) (q : V ⧸ Θ.leibIdeal) :
    Module.End k V :=
  1 + h • Θ.factorMap q

@[simp]
theorem quotientTransitionOp_mk (Θ : LeibnizGain k V) (h : k) (x₀ : V) :
    quotientTransitionOp Θ h (Submodule.Quotient.mk x₀) = 1 + h • Θ x₀ := rfl

/-- Exact affine LTI recursion on the fiber displacement `w t := x_t - x₀`, parameterized
solely by the frozen quotient class `π(x₀) ∈ V ⧸ Θ.leibIdeal`. -/
theorem fiber_affine_lti_recursion (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap)
    (x₀ : V) (u : ℕ → U) (t : ℕ) :
    controlledOrbit Θ.toLinearMap h B x₀ u (t + 1) - x₀ =
      quotientTransitionOp Θ h (Submodule.Quotient.mk x₀)
        (controlledOrbit Θ.toLinearMap h B x₀ u t - x₀) +
        h • Θ x₀ x₀ + B (u t) := by
  have hinv := fiber_trapped_gain_invariant Θ h B hB x₀ u t
  rw [controlledOrbit_succ, hinv]
  simp only [quotientTransitionOp_mk, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, map_sub]
  abel

/-- Exact closed-form variation-of-constants expansion for fiber-trapped trajectories:
`x_t - x₀ = (A(π(x₀))^t - 1) x₀ + ∑_{j < t} A(π(x₀))^{t - 1 - j} (B (u j))`. -/
theorem fiber_variation_of_constants (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap)
    (x₀ : V) (u : ℕ → U) :
    ∀ t : ℕ,
      controlledOrbit Θ.toLinearMap h B x₀ u t - x₀ =
        ((quotientTransitionOp Θ h (Submodule.Quotient.mk x₀)) ^ t - 1) x₀ +
        ∑ j ∈ Finset.range t,
          ((quotientTransitionOp Θ h (Submodule.Quotient.mk x₀)) ^ (t - 1 - j)) (B (u j)) := by
  set A := quotientTransitionOp Θ h (Submodule.Quotient.mk x₀)
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [fiber_affine_lti_recursion Θ h B hB x₀ u t, ih]
    rw [Finset.sum_range_succ]
    have hsum_push :
        A (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) (B (u j))) =
        ∑ j ∈ Finset.range t, (A ^ (t - j)) (B (u j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < t := Finset.mem_range.mp hj
      have hexp : t - j = (t - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      rfl
    have hdrift : A (((A ^ t) - 1) x₀) + h • Θ x₀ x₀ = ((A ^ (t + 1)) - 1) x₀ := by
      have hA : A x₀ = x₀ + h • Θ x₀ x₀ := by
        simp [A, quotientTransitionOp_mk]
      rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, LinearMap.sub_apply,
        one_apply_eq_self, pow_succ', mul_apply_eq_comp, hA]
      abel
    simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, one_apply_eq_self, map_add]
    change A (((A ^ t) - 1) x₀) + A (∑ j ∈ Finset.range t, (A ^ (t - 1 - j)) (B (u j))) +
        h • Θ x₀ x₀ + B (u t) = _
    rw [hsum_push, add_right_comm (A (((A ^ t) - 1) x₀)) _ (h • Θ x₀ x₀), hdrift]
    abel

/-- **`M5` Bundle**: Gain invariance, coset trapping, uncontrollability obstruction, and
exact affine LTI fiber reduction parameterized by `π(x₀) ∈ V ⧸ Θ.leibIdeal`. -/
theorem fiber_trapped_obstruction_and_lti_reduction (Θ : LeibnizGain k V) (h : k) (B : U →ₗ[k] V)
    (hB : LinearMap.range B ≤ LinearMap.ker Θ.toLinearMap) :
    (∀ x₀ u t, Θ (controlledOrbit Θ.toLinearMap h B x₀ u t) = Θ x₀ ∧
      controlledOrbit Θ.toLinearMap h B x₀ u t - x₀ ∈ LinearMap.ker Θ.toLinearMap) ∧
    (LinearMap.ker Θ.toLinearMap ≠ ⊤ →
      ∀ x₀, ∃ x_target, ∀ u t, controlledOrbit Θ.toLinearMap h B x₀ u t ≠ x_target) ∧
    (∀ x₀ u t,
      controlledOrbit Θ.toLinearMap h B x₀ u (t + 1) - x₀ =
        quotientTransitionOp Θ h (Submodule.Quotient.mk x₀)
          (controlledOrbit Θ.toLinearMap h B x₀ u t - x₀) + h • Θ x₀ x₀ + B (u t)) :=
  ⟨fun x₀ u t =>
      ⟨fiber_trapped_gain_invariant Θ h B hB x₀ u t,
       fiber_trapped_coset_invariant Θ h B hB x₀ u t⟩,
   fiber_trapped_uncontrollable Θ h B hB,
   fiber_affine_lti_recursion Θ h B hB⟩

end M5_FiberTrappedControl

/-! ============================================================================
    SECTION 6 (`M6`): GENERAL TWO-STAGE QUOTIENT-SWITCHING FIBER REACHABILITY
    ============================================================================ -/

section M6_TwoStageReachability

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
variable {Uq : Type*} [AddCommGroup Uq] [Module k Uq]
variable {Uf : Type*} [AddCommGroup Uf] [Module k Uf]

/-- Two-channel controlled discrete-time dynamics:
`x_{t+1} = x_t + h • Θ x_t x_t + Bq (uq t) + Bf (uf t)`. -/
def twoChannelOrbit (Θ : V →ₗ[k] Module.End k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V)
    (x₀ : V) (uq : ℕ → Uq) (uf : ℕ → Uf) : ℕ → V
  | 0 => x₀
  | t + 1 =>
      let xt := twoChannelOrbit Θ h Bq Bf x₀ uq uf t
      xt + h • Θ xt xt + Bq (uq t) + Bf (uf t)

@[simp]
theorem twoChannelOrbit_zero (Θ : V →ₗ[k] Module.End k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V) (x₀ : V) (uq : ℕ → Uq) (uf : ℕ → Uf) :
    twoChannelOrbit Θ h Bq Bf x₀ uq uf 0 = x₀ := rfl

@[simp]
theorem twoChannelOrbit_succ (Θ : V →ₗ[k] Module.End k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V) (x₀ : V) (uq : ℕ → Uq) (uf : ℕ → Uf) (t : ℕ) :
    twoChannelOrbit Θ h Bq Bf x₀ uq uf (t + 1) =
      twoChannelOrbit Θ h Bq Bf x₀ uq uf t +
        h • Θ (twoChannelOrbit Θ h Bq Bf x₀ uq uf t) (twoChannelOrbit Θ h Bq Bf x₀ uq uf t) +
        Bq (uq t) + Bf (uf t) := rfl

/-- `ker Θ` is invariant under every power `(quotientTransitionOp Θ h q) ^ m`. -/
theorem ker_invariant_quotientTransitionOp_pow (Θ : LeibnizGain k V) (h : k)
    (q : V ⧸ Θ.leibIdeal) :
    ∀ (m : ℕ) {z : V}, z ∈ LinearMap.ker Θ.toLinearMap →
      ((quotientTransitionOp Θ h q) ^ m) z ∈ LinearMap.ker Θ.toLinearMap := by
  refine Submodule.Quotient.induction_on Θ.leibIdeal q fun x => ?_
  intro m
  induction m with
  | zero =>
    intro z hz
    simpa using hz
  | succ m ih =>
    intro z hz
    rw [pow_succ', mul_apply_eq_comp, quotientTransitionOp_mk]
    have hz' := ih hz
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]
    exact Submodule.add_mem _ hz'
      (Submodule.smul_mem _ h (ker_right_ideal Θ.equivariant x hz'))

/-- The autonomous drift term `(A(π(x₁))^N - 1) x₁` always lies in `ker Θ`. -/
theorem autonomous_displacement_mem_ker (Θ : LeibnizGain k V) (h : k) (x₁ : V) (N : ℕ) :
    ((quotientTransitionOp Θ h (Submodule.Quotient.mk x₁)) ^ N - 1) x₁ ∈
      LinearMap.ker Θ.toLinearMap := by
  have hlin := (discrete_exact_orbit_linearization Θ h x₁).2 N
  have hinv := (discrete_exact_orbit_linearization Θ h x₁).1 N
  rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.mem_ker, map_sub,
    quotientTransitionOp_mk, ← hlin]
  rw [LeibnizGain.coe_toLinearMap, hinv, sub_self]

/-- The `N`-step frozen fiber Kalman reachability operator at quotient class `q ∈ V ⧸ Θ.leibIdeal`,
mapping a finite fiber-control sequence `u : Fin N → Uf` to its accumulated displacement in `V`. -/
def fiberKalmanOp (Θ : LeibnizGain k V) (h : k) (Bf : Uf →ₗ[k] V)
    (q : V ⧸ Θ.leibIdeal) (N : ℕ) : (Fin N → Uf) →ₗ[k] V where
  toFun u := ∑ j : Fin N, ((quotientTransitionOp Θ h q) ^ (N - 1 - j.val)) (Bf (u j))
  map_add' u v := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Codomain-restricted `N`-step frozen fiber Kalman operator `(Fin N → Uf) →ₗ[k] ker Θ`. -/
def fiberKalmanMap (Θ : LeibnizGain k V) (h : k) (Bf : Uf →ₗ[k] V)
    (hBf : LinearMap.range Bf ≤ LinearMap.ker Θ.toLinearMap)
    (q : V ⧸ Θ.leibIdeal) (N : ℕ) : (Fin N → Uf) →ₗ[k] LinearMap.ker Θ.toLinearMap :=
  (fiberKalmanOp Θ h Bf q N).codRestrict (LinearMap.ker Θ.toLinearMap) fun u => by
    change (∑ j : Fin N, ((quotientTransitionOp Θ h q) ^ (N - 1 - j.val)) (Bf (u j))) ∈
      LinearMap.ker Θ.toLinearMap
    refine Submodule.sum_mem (LinearMap.ker Θ.toLinearMap) fun j _ => ?_
    exact ker_invariant_quotientTransitionOp_pow Θ h q (N - 1 - j.val) (hBf ⟨u j, rfl⟩)

/-- Turning off the quotient channel after `t₁` reduces the tail of `twoChannelOrbit` identically
to `controlledOrbit` initialized at `x₁ := twoChannelOrbit ... t₁`. -/
theorem twoChannelOrbit_tail_eq_controlledOrbit (Θ : V →ₗ[k] Module.End k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V) (x₀ : V) (uq : ℕ → Uq) (uf : ℕ → Uf) (t₁ : ℕ)
    (hzero : ∀ s : ℕ, uq (t₁ + s) = 0) :
    ∀ s : ℕ,
      twoChannelOrbit Θ h Bq Bf x₀ uq uf (t₁ + s) =
        controlledOrbit Θ h Bf (twoChannelOrbit Θ h Bq Bf x₀ uq uf t₁) (fun j => uf (t₁ + j)) s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, twoChannelOrbit_succ, hzero s, map_zero, add_zero, ih,
      controlledOrbit_succ]

/-- Two-channel trajectories agree up to time `t₁` whenever controls agree for all `t < t₁`. -/
theorem twoChannelOrbit_congr_lt (Θ : V →ₗ[k] Module.End k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V) (x₀ : V)
    {uq₁ uq₂ : ℕ → Uq} {uf₁ uf₂ : ℕ → Uf} (t₁ : ℕ)
    (hq : ∀ t < t₁, uq₁ t = uq₂ t) (hf : ∀ t < t₁, uf₁ t = uf₂ t) :
    twoChannelOrbit Θ h Bq Bf x₀ uq₁ uf₁ t₁ = twoChannelOrbit Θ h Bq Bf x₀ uq₂ uf₂ t₁ := by
  induction t₁ with
  | zero => rfl
  | succ t ih =>
    rw [twoChannelOrbit_succ, twoChannelOrbit_succ]
    rw [ih (fun i hi => hq i (Nat.lt_succ_of_lt hi)) (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
    rw [hq t (Nat.lt_succ_self t), hf t (Nat.lt_succ_self t)]

/-- **`M6` (General Two-Stage Quotient-Switching Fiber Reachability Theorem)**:
Suppose Stage 1 steers `x₀` at time `t₁` to a state `x₁` whose quotient class
`q₁ := π(x₁) ∈ V ⧸ Θ.leibIdeal` lies in a controllable stratum where the `N`-step frozen fiber
Kalman operator `fiberKalmanMap Θ h Bf hBf q₁ N` is surjective onto `ker Θ`. Then for **every**
target `x_target` in the switched fiber `x₁ + ker Θ`, there exist concatenated controls `(uq, uf)`
that turn off the quotient channel during Stage 2 (`uq t = 0` for all `t ≥ t₁`), remain locked
inside the switched fiber `x₁ + ker Θ` throughout Stage 2, and hit `x_target` at time `t₁ + N`. -/
theorem two_stage_quotient_switching_reachability
    (Θ : LeibnizGain k V) (h : k)
    (Bq : Uq →ₗ[k] V) (Bf : Uf →ₗ[k] V)
    (hBf : LinearMap.range Bf ≤ LinearMap.ker Θ.toLinearMap)
    (x₀ : V) (t₁ N : ℕ) (uq₁ : ℕ → Uq) (uf₁ : ℕ → Uf)
    (hsurj : Function.Surjective
      (fiberKalmanMap Θ h Bf hBf
        (Submodule.Quotient.mk (twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq₁ uf₁ t₁)) N))
    (x_target : V)
    (htarget : x_target - twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq₁ uf₁ t₁ ∈
      LinearMap.ker Θ.toLinearMap) :
    ∃ (uq : ℕ → Uq) (uf : ℕ → Uf),
      (∀ t ≥ t₁, uq t = 0) ∧
      (∀ s ≤ N, Θ (twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq uf (t₁ + s)) =
        Θ (twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq₁ uf₁ t₁)) ∧
      twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq uf (t₁ + N) = x_target := by
  set x₁ := twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq₁ uf₁ t₁
  set q₁ : V ⧸ Θ.leibIdeal := Submodule.Quotient.mk x₁
  set drift : V := ((quotientTransitionOp Θ h q₁) ^ N - 1) x₁
  have hdrift : drift ∈ LinearMap.ker Θ.toLinearMap :=
    autonomous_displacement_mem_ker Θ h x₁ N
  have hdiff : (x_target - x₁) - drift ∈ LinearMap.ker Θ.toLinearMap :=
    Submodule.sub_mem _ htarget hdrift
  obtain ⟨u₂, hu₂⟩ := hsurj ⟨(x_target - x₁) - drift, hdiff⟩
  let uq : ℕ → Uq := fun t => if t < t₁ then uq₁ t else 0
  let uf : ℕ → Uf := fun t =>
    if t < t₁ then uf₁ t
    else if hlt : t - t₁ < N then u₂ ⟨t - t₁, hlt⟩ else 0
  have huq_zero : ∀ t ≥ t₁, uq t = 0 := by
    intro t ht
    simp [uq, Nat.not_lt.mpr ht]
  have hx1_eq : twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq uf t₁ = x₁ := by
    refine twoChannelOrbit_congr_lt Θ.toLinearMap h Bq Bf x₀ t₁ ?_ ?_
    · intro t ht; simp [uq, ht]
    · intro t ht; simp [uf, ht]
  have htail : ∀ s : ℕ,
      twoChannelOrbit Θ.toLinearMap h Bq Bf x₀ uq uf (t₁ + s) =
        controlledOrbit Θ.toLinearMap h Bf x₁ (fun j => uf (t₁ + j)) s := by
    intro s
    rw [twoChannelOrbit_tail_eq_controlledOrbit Θ.toLinearMap h Bq Bf x₀ uq uf t₁
      (fun r => huq_zero (t₁ + r) (Nat.le_add_right t₁ r)) s, hx1_eq]
  refine ⟨uq, uf, huq_zero, ?_, ?_⟩
  · intro s _
    rw [htail s]
    exact fiber_trapped_gain_invariant Θ h Bf hBf x₁ (fun j => uf (t₁ + j)) s
  · rw [htail N]
    have hvoc := fiber_variation_of_constants Θ h Bf hBf x₁ (fun j => uf (t₁ + j)) N
    have hsum_eq :
        (∑ j ∈ Finset.range N,
          ((quotientTransitionOp Θ h q₁) ^ (N - 1 - j)) (Bf (uf (t₁ + j)))) =
        fiberKalmanOp Θ h Bf q₁ N u₂ := by
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        ((quotientTransitionOp Θ h q₁) ^ (N - 1 - j)) (Bf (uf (t₁ + j)))) N]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnotlt : ¬ (t₁ + j.val < t₁) := by omega
      have hsub : t₁ + j.val - t₁ = j.val := Nat.add_sub_cancel_left t₁ j.val
      have hufj : uf (t₁ + j.val) = u₂ j := by
        simp only [uf, hnotlt, ↓reduceIte, ↓reduceDIte, hsub, j.isLt, Fin.eta]
      rw [hufj]
    have hkalman : fiberKalmanOp Θ h Bf q₁ N u₂ = (x_target - x₁) - drift :=
      congrArg Subtype.val hu₂
    have hdisp : controlledOrbit Θ.toLinearMap h Bf x₁ (fun j => uf (t₁ + j)) N - x₁ =
        x_target - x₁ := by
      rw [hvoc, hsum_eq, hkalman]
      change drift + ((x_target - x₁) - drift) = x_target - x₁
      abel
    exact sub_left_inj.mp hdisp

end M6_TwoStageReachability

/-! ============================================================================
    SECTION 7 (`M7`): NATIVE MATHLIB4 `LieModule` HEMISEMIDIRECT PRODUCT
    `g ⋉ M` & CONCRETE 5D `sl₂(ℚ) ⋉ V₂` KALMAN SWITCH
    ============================================================================ -/

section M7_HemisemidirectAndSL2

section GeneralHemisemidirect

variable (k : Type*) [CommRing k]
variable (g : Type*) [LieRing g] [LieAlgebra k g]
variable (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M]

/-- The hemisemidirect product left Leibniz gain (Kinyon & Weinstein 2001) on `g × M` for any
Mathlib4 `LieAlgebra k g` and `LieModule k g M`:
`(X, v) ▷ (Y, w) = (⁅X, Y⁆, ⁅X, w⁆)`. -/
def hemisemidirectGain : LeibnizGain k (g × M) where
  toLinearMap :=
    { toFun := fun p =>
        { toFun := fun q => (⁅p.1, q.1⁆, ⁅p.1, q.2⁆)
          map_add' := fun q₁ q₂ => by ext <;> simp [lie_add]
          map_smul' := fun c q => by ext <;> simp [lie_smul] }
      map_add' := fun p₁ p₂ => by
        ext q <;> simp [add_lie]
      map_smul' := fun c p => by
        ext q <;> simp [smul_lie] }
  equivariant := fun p₁ p₂ => by
    apply LinearMap.ext
    intro q
    refine Prod.ext ?_ ?_
    · change ⁅⁅p₁.1, p₂.1⁆, q.1⁆ = ⁅p₁.1, ⁅p₂.1, q.1⁆⁆ - ⁅p₂.1, ⁅p₁.1, q.1⁆⁆
      rw [leibniz_lie p₁.1 p₂.1 q.1]
      abel
    · change ⁅⁅p₁.1, p₂.1⁆, q.2⁆ = ⁅p₁.1, ⁅p₂.1, q.2⁆⁆ - ⁅p₂.1, ⁅p₁.1, q.2⁆⁆
      rw [leibniz_lie p₁.1 p₂.1 q.2]
      abel

@[simp]
theorem hemisemidirectGain_apply (X Y : g) (v w : M) :
    hemisemidirectGain k g M (X, v) (Y, w) = (⁅X, Y⁆, ⁅X, w⁆) := rfl

/-- The Leibniz ideal of `g ⋉ M` always lies inside the fiber `{0} × M = ker fst`. -/
theorem hemisemidirect_leibIdeal_le_ker_fst :
    (hemisemidirectGain k g M).leibIdeal ≤ LinearMap.ker (LinearMap.fst k g M) := by
  rw [LeibnizGain.leibIdeal_eq, leibIdeal, Submodule.span_le]
  rintro _ ⟨⟨X, v⟩, rfl⟩
  simp [LinearMap.mem_ker]

/-- Canonical surjective Mathlib4 Lie algebra homomorphism `((g × M) ⧸ Leib) →ₗ⁅k⁆ g`
induced by the first projection `fst : g × M → g`. -/
def hemisemidirectQuotientProj :
    ((g × M) ⧸ (hemisemidirectGain k g M).leibIdeal) →ₗ⁅k⁆ g where
  toLinearMap :=
    Submodule.liftQ (hemisemidirectGain k g M).leibIdeal (LinearMap.fst k g M)
      (hemisemidirect_leibIdeal_le_ker_fst k g M)
  map_lie' {a b} := by
    refine Submodule.Quotient.induction_on (hemisemidirectGain k g M).leibIdeal a fun p => ?_
    refine Submodule.Quotient.induction_on (hemisemidirectGain k g M).leibIdeal b fun q => ?_
    change Submodule.liftQ (hemisemidirectGain k g M).leibIdeal (LinearMap.fst k g M)
      (hemisemidirect_leibIdeal_le_ker_fst k g M)
      ⁅(hemisemidirectGain k g M).leibIdeal.mkQ p, (hemisemidirectGain k g M).leibIdeal.mkQ q⁆ =
      ⁅p.1, q.1⁆
    rw [(hemisemidirectGain k g M).quot_bracket_mk]
    rfl

/-- When `Leib(g ⋉ M) = ker fst` (e.g., whenever `⁅g, M⁆ = M`), the canonical Lie quotient
`(g × M) ⧸ Leib` is canonically Lie-isomorphic (`LieEquiv`) to `g`. -/
noncomputable def hemisemidirectQuotientLieEquiv
    (hfull : (hemisemidirectGain k g M).leibIdeal = LinearMap.ker (LinearMap.fst k g M)) :
    ((g × M) ⧸ (hemisemidirectGain k g M).leibIdeal) ≃ₗ⁅k⁆ g :=
  LieEquiv.ofBijective (hemisemidirectQuotientProj k g M)
    ⟨fun a b => by
      refine Submodule.Quotient.induction_on (hemisemidirectGain k g M).leibIdeal a fun p => ?_
      refine Submodule.Quotient.induction_on (hemisemidirectGain k g M).leibIdeal b fun q hpq => ?_
      rw [Submodule.Quotient.eq, hfull, LinearMap.mem_ker, LinearMap.fst_apply, Prod.fst_sub,
        sub_eq_zero]
      exact hpq,
     fun X => ⟨Submodule.Quotient.mk (X, 0), rfl⟩⟩

end GeneralHemisemidirect

/-! ### Concrete 5D `sl₂(ℚ) ⋉ V₂` Instantiation -/

/-- Explicit 3-coordinate model of `sl₂(ℚ)`: a triple `(a, b, c)` represents the traceless
`2 × 2` matrix `[[a, b], [c, -a]]`. -/
@[ext]
structure SL2Q where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq

instance : AddCommGroup SL2Q where
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  add_assoc x y z := by
    refine SL2Q.ext ?_ ?_ ?_
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c) + z.c = x.c + (y.c + z.c); ring
  zero := ⟨0, 0, 0⟩
  zero_add x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c = x.c; ring
  add_zero x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 = x.c; ring
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  sub_eq_add_neg x y := by
    refine SL2Q.ext ?_ ?_ ?_
    · change x.a - y.a = x.a + -y.a; ring
    · change x.b - y.b = x.b + -y.b; ring
    · change x.c - y.c = x.c + -y.c; ring
  neg_add_cancel x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change -x.c + x.c = 0; ring
  add_comm x y := by
    refine SL2Q.ext ?_ ?_ ?_
    · change x.a + y.a = y.a + x.a; ring
    · change x.b + y.b = y.b + x.b; ring
    · change x.c + y.c = y.c + x.c; ring
  nsmul n x := ⟨(n : ℚ) * x.a, (n : ℚ) * x.b, (n : ℚ) * x.c⟩
  nsmul_zero x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change ((0 : ℕ) : ℚ) * x.a = 0; simp
    · change ((0 : ℕ) : ℚ) * x.b = 0; simp
    · change ((0 : ℕ) : ℚ) * x.c = 0; simp
  nsmul_succ n x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change ((n + 1 : ℕ) : ℚ) * x.a = (n : ℚ) * x.a + x.a; push_cast; ring
    · change ((n + 1 : ℕ) : ℚ) * x.b = (n : ℚ) * x.b + x.b; push_cast; ring
    · change ((n + 1 : ℕ) : ℚ) * x.c = (n : ℚ) * x.c + x.c; push_cast; ring
  zsmul n x := ⟨(n : ℚ) * x.a, (n : ℚ) * x.b, (n : ℚ) * x.c⟩
  zsmul_zero' x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change ((0 : ℤ) : ℚ) * x.a = 0; simp
    · change ((0 : ℤ) : ℚ) * x.b = 0; simp
    · change ((0 : ℤ) : ℚ) * x.c = 0; simp
  zsmul_succ' n x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change (((n.succ : ℕ) : ℤ) : ℚ) * x.a = ((n : ℤ) : ℚ) * x.a + x.a; push_cast; ring
    · change (((n.succ : ℕ) : ℤ) : ℚ) * x.b = ((n : ℤ) : ℚ) * x.b + x.b; push_cast; ring
    · change (((n.succ : ℕ) : ℤ) : ℚ) * x.c = ((n : ℤ) : ℚ) * x.c + x.c; push_cast; ring
  zsmul_neg' n x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change ((Int.negSucc n : ℤ) : ℚ) * x.a = -((((n.succ : ℕ) : ℤ) : ℚ) * x.a)
      push_cast; ring
    · change ((Int.negSucc n : ℤ) : ℚ) * x.b = -((((n.succ : ℕ) : ℤ) : ℚ) * x.b)
      push_cast; ring
    · change ((Int.negSucc n : ℤ) : ℚ) * x.c = -((((n.succ : ℕ) : ℤ) : ℚ) * x.c)
      push_cast; ring

@[simp] theorem SL2Q.zero_a : (0 : SL2Q).a = 0 := rfl
@[simp] theorem SL2Q.zero_b : (0 : SL2Q).b = 0 := rfl
@[simp] theorem SL2Q.zero_c : (0 : SL2Q).c = 0 := rfl
@[simp] theorem SL2Q.add_a (x y : SL2Q) : (x + y).a = x.a + y.a := rfl
@[simp] theorem SL2Q.add_b (x y : SL2Q) : (x + y).b = x.b + y.b := rfl
@[simp] theorem SL2Q.add_c (x y : SL2Q) : (x + y).c = x.c + y.c := rfl
@[simp] theorem SL2Q.sub_a (x y : SL2Q) : (x - y).a = x.a - y.a := rfl
@[simp] theorem SL2Q.sub_b (x y : SL2Q) : (x - y).b = x.b - y.b := rfl
@[simp] theorem SL2Q.sub_c (x y : SL2Q) : (x - y).c = x.c - y.c := rfl

instance : Module ℚ SL2Q where
  smul r x := ⟨r * x.a, r * x.b, r * x.c⟩
  one_smul x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change 1 * x.a = x.a; ring
    · change 1 * x.b = x.b; ring
    · change 1 * x.c = x.c; ring
  mul_smul r s x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change (r * s) * x.a = r * (s * x.a); ring
    · change (r * s) * x.b = r * (s * x.b); ring
    · change (r * s) * x.c = r * (s * x.c); ring
  smul_zero r := by
    refine SL2Q.ext ?_ ?_ ?_
    · change r * 0 = 0; ring
    · change r * 0 = 0; ring
    · change r * 0 = 0; ring
  smul_add r x y := by
    refine SL2Q.ext ?_ ?_ ?_
    · change r * (x.a + y.a) = r * x.a + r * y.a; ring
    · change r * (x.b + y.b) = r * x.b + r * y.b; ring
    · change r * (x.c + y.c) = r * x.c + r * y.c; ring
  add_smul r s x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change (r + s) * x.a = r * x.a + s * x.a; ring
    · change (r + s) * x.b = r * x.b + s * x.b; ring
    · change (r + s) * x.c = r * x.c + s * x.c; ring
  zero_smul x := by
    refine SL2Q.ext ?_ ?_ ?_
    · change 0 * x.a = 0; ring
    · change 0 * x.b = 0; ring
    · change 0 * x.c = 0; ring

@[simp] theorem SL2Q.smul_a (r : ℚ) (x : SL2Q) : (r • x).a = r * x.a := rfl
@[simp] theorem SL2Q.smul_b (r : ℚ) (x : SL2Q) : (r • x).b = r * x.b := rfl
@[simp] theorem SL2Q.smul_c (r : ℚ) (x : SL2Q) : (r • x).c = r * x.c := rfl

instance : Bracket SL2Q SL2Q where
  bracket x y :=
    ⟨x.b * y.c - y.b * x.c,
     2 * (x.a * y.b - y.a * x.b),
     2 * (x.c * y.a - y.c * x.a)⟩

@[simp] theorem SL2Q.bracket_a (x y : SL2Q) : ⁅x, y⁆.a = x.b * y.c - y.b * x.c := rfl
@[simp] theorem SL2Q.bracket_b (x y : SL2Q) : ⁅x, y⁆.b = 2 * (x.a * y.b - y.a * x.b) := rfl
@[simp] theorem SL2Q.bracket_c (x y : SL2Q) : ⁅x, y⁆.c = 2 * (x.c * y.a - y.c * x.a) := rfl

instance : LieRing SL2Q where
  add_lie x y z := by refine SL2Q.ext ?_ ?_ ?_ <;> simp <;> ring
  lie_add x y z := by refine SL2Q.ext ?_ ?_ ?_ <;> simp <;> ring
  lie_self x := by refine SL2Q.ext ?_ ?_ ?_ <;> simp
  leibniz_lie x y z := by refine SL2Q.ext ?_ ?_ ?_ <;> simp <;> ring

instance : LieAlgebra ℚ SL2Q where
  lie_smul r x y := by refine SL2Q.ext ?_ ?_ ?_ <;> simp <;> ring

/-- Matrix realization `SL2Q → Matrix (Fin 2) (Fin 2) ℚ` sending `(a, b, c) ↦ !![a, b; c, -a]`. -/
def SL2Q.toMatrix (x : SL2Q) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![x.a, x.b; x.c, -x.a]

/-- Explicit Mathlib4 Lie algebra isomorphism `SL2Q ≃ₗ⁅ℚ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
def sl2QEquivMathlib : SL2Q ≃ₗ⁅ℚ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ where
  toFun x := ⟨x.toMatrix, by
    change Matrix.trace x.toMatrix = 0
    simp [Matrix.trace, SL2Q.toMatrix]⟩
  invFun M := ⟨M.1 0 0, M.1 0 1, M.1 1 0⟩
  left_inv x := by ext <;> rfl
  right_inv M := by
    apply Subtype.ext
    ext i j
    have htr : M.1 0 0 + M.1 1 1 = 0 := by
      have h : Matrix.trace M.1 = 0 := M.2
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    fin_cases i <;> fin_cases j <;> simp [SL2Q.toMatrix]
    linarith
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2Q.toMatrix]
    ring
  map_smul' r x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2Q.toMatrix]
  map_lie' {x y} := by
    apply Subtype.ext
    ext i j
    change (SL2Q.toMatrix ⁅x, y⁆) i j = (x.toMatrix * y.toMatrix - y.toMatrix * x.toMatrix) i j
    fin_cases i <;> fin_cases j <;> simp [SL2Q.toMatrix] <;> ring

/-- Fundamental 2D representation of `SL2Q` on `Fin 2 → ℚ`:
`⁅(a, b, c), (v₀, v₁)⁆ = (a v₀ + b v₁, c v₀ - a v₁)`. -/
instance : Bracket SL2Q (Fin 2 → ℚ) where
  bracket x v := ![x.a * v 0 + x.b * v 1, x.c * v 0 - x.a * v 1]

@[simp]
theorem SL2Q.action_zero (x : SL2Q) (v : Fin 2 → ℚ) :
    ⁅x, v⁆ 0 = x.a * v 0 + x.b * v 1 := rfl

@[simp]
theorem SL2Q.action_one (x : SL2Q) (v : Fin 2 → ℚ) :
    ⁅x, v⁆ 1 = x.c * v 0 - x.a * v 1 := rfl

instance : LieRingModule SL2Q (Fin 2 → ℚ) where
  add_lie x y v := by
    ext i; fin_cases i <;> simp <;> ring
  lie_add x v w := by
    ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y v := by
    ext i; fin_cases i <;> simp <;> ring

instance : LieModule ℚ SL2Q (Fin 2 → ℚ) where
  smul_lie r x v := by
    ext i; fin_cases i <;> simp <;> ring
  lie_smul r x v := by
    ext i; fin_cases i <;> simp <;> ring

/-- The 5D hemisemidirect Leibniz gain on `SL2Q × (Fin 2 → ℚ)`. -/
def sl2Gain : LeibnizGain ℚ (SL2Q × (Fin 2 → ℚ)) :=
  hemisemidirectGain ℚ SL2Q (Fin 2 → ℚ)

/-- On `sl₂(ℚ) ⋉ V₂`, `Leib = ker fst = ker sl2Gain = {0} × V₂`. -/
theorem sl2Gain_leibIdeal_eq_ker_fst :
    sl2Gain.leibIdeal = LinearMap.ker (LinearMap.fst ℚ SL2Q (Fin 2 → ℚ)) := by
  refine le_antisymm (hemisemidirect_leibIdeal_le_ker_fst ℚ SL2Q (Fin 2 → ℚ)) ?_
  intro p hp
  rcases p with ⟨X, v⟩
  rw [LinearMap.mem_ker, LinearMap.fst_apply] at hp
  subst hp
  have he0 : ((0 : SL2Q), (![1, 0] : Fin 2 → ℚ)) ∈ sl2Gain.leibIdeal := by
    have hmem := mem_leibIdeal_self sl2Gain.toLinearMap (⟨1, 0, 0⟩, ![1, 0])
    have heq : sl2Gain (⟨1, 0, 0⟩, ![1, 0]) (⟨1, 0, 0⟩, ![1, 0]) =
        ((0 : SL2Q), (![1, 0] : Fin 2 → ℚ)) := by
      refine Prod.ext (by refine SL2Q.ext ?_ ?_ ?_ <;> simp [sl2Gain]) ?_
      ext i; fin_cases i <;> simp [sl2Gain]
    rwa [heq] at hmem
  have he1 : ((0 : SL2Q), (![0, 1] : Fin 2 → ℚ)) ∈ sl2Gain.leibIdeal := by
    have hmem := mem_leibIdeal_self sl2Gain.toLinearMap (⟨-1, 0, 0⟩, ![0, 1])
    have heq : sl2Gain (⟨-1, 0, 0⟩, ![0, 1]) (⟨-1, 0, 0⟩, ![0, 1]) =
        ((0 : SL2Q), (![0, 1] : Fin 2 → ℚ)) := by
      refine Prod.ext (by refine SL2Q.ext ?_ ?_ ?_ <;> simp [sl2Gain]) ?_
      ext i; fin_cases i <;> simp [sl2Gain]
    rwa [heq] at hmem
  have hdecomp : ((0 : SL2Q), v) =
      v 0 • ((0 : SL2Q), (![1, 0] : Fin 2 → ℚ)) + v 1 • ((0 : SL2Q), (![0, 1] : Fin 2 → ℚ)) := by
    refine Prod.ext (by simp) ?_
    ext i; fin_cases i <;> simp
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)

/-- On `sl₂(ℚ) ⋉ V₂`, `ker sl2Gain = ker fst = {0} × V₂`. -/
theorem sl2Gain_ker_eq_ker_fst :
    LinearMap.ker sl2Gain.toLinearMap = LinearMap.ker (LinearMap.fst ℚ SL2Q (Fin 2 → ℚ)) := by
  refine le_antisymm ?_ ?_
  · intro p hp
    rcases p with ⟨X, v⟩
    rw [LinearMap.mem_ker] at hp
    rw [LinearMap.mem_ker, LinearMap.fst_apply]
    have h1 := congrArg (fun f => (f (0, ![1, 0])).2 0) hp
    have h2 := congrArg (fun f => (f (0, ![0, 1])).2 0) hp
    have h3 := congrArg (fun f => (f (0, ![1, 0])).2 1) hp
    simp only [sl2Gain, hemisemidirectGain_apply, SL2Q.action_zero, SL2Q.action_one,
      LinearMap.zero_apply, Prod.snd_zero, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2 h3
    refine SL2Q.ext ?_ ?_ ?_ <;> simp <;> linarith
  · rw [← sl2Gain_leibIdeal_eq_ker_fst]
    exact leibIdeal_le_ker sl2Gain.equivariant

/-- Explicit Lie isomorphism `((SL2Q × V₂) ⧸ sl2Gain.leibIdeal) ≃ₗ⁅ℚ⁆ SL2Q`. -/
noncomputable def sl2QuotientLieEquiv :
    ((SL2Q × (Fin 2 → ℚ)) ⧸ sl2Gain.leibIdeal) ≃ₗ⁅ℚ⁆ SL2Q :=
  hemisemidirectQuotientLieEquiv ℚ SL2Q (Fin 2 → ℚ) sl2Gain_leibIdeal_eq_ker_fst

/-- Evaluation of `sl2QuotientLieEquiv` on quotient cosets, and composite Mathlib4 Lie
isomorphism `((SL2Q × V₂) ⧸ sl2Gain.leibIdeal) ≃ₗ⁅ℚ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
theorem sl2QuotientLieEquiv_comp_mathlib (X : SL2Q) (v : Fin 2 → ℚ) :
    (sl2QuotientLieEquiv.trans sl2QEquivMathlib (Submodule.Quotient.mk (X, v))).val =
      X.toMatrix := rfl

/-- Exact autonomous orbit recursion on `SL2Q × (Fin 2 → ℚ)`: the `sl₂` component is frozen at `X`
and the fiber satisfies `v_{t+1} = v_t + h • ⁅X, v_t⁆`. -/
theorem sl2_discreteOrbit_fst (h : ℚ) (X : SL2Q) (v₀ : Fin 2 → ℚ) :
    ∀ t : ℕ, (discreteOrbit sl2Gain.toLinearMap h (X, v₀) t).1 = X := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteOrbit_succ]
    change (discreteOrbit sl2Gain.toLinearMap h (X, v₀) t).1 +
      h • ⁅(discreteOrbit sl2Gain.toLinearMap h (X, v₀) t).1,
           (discreteOrbit sl2Gain.toLinearMap h (X, v₀) t).1⁆ = X
    rw [ih, lie_self, smul_zero, add_zero]

/-- **Gaussian-spiral orbit (`(1 - i)^t`)**: starting at `X_rot = (0, 1, -1) ∈ sl₂(ℚ)` and
`v₀ = (1, 0)` with step `h = 1`, the fiber state `v_t` satisfies
`(v_t 0 : ℂ) + (v_t 1 : ℂ) * I = (1 - I) ^ t` for ALL `t : ℕ`. -/
theorem sl2_gaussian_spiral_orbit :
    let x₀ : SL2Q × (Fin 2 → ℚ) := (⟨0, 1, -1⟩, ![1, 0])
    ∀ t : ℕ,
      let v := (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2
      ((v 0 : ℚ) : ℂ) + ((v 1 : ℚ) : ℂ) * Complex.I = (1 - Complex.I) ^ t := by
  intro x₀ t
  induction t with
  | zero =>
    simp [x₀]
  | succ t ih =>
    have hfst : (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1 = ⟨0, 1, -1⟩ :=
      sl2_discreteOrbit_fst 1 ⟨0, 1, -1⟩ ![1, 0] t
    set vt := (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2
    have h0 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ (t + 1)).2 0 = vt 0 + vt 1 := by
      rw [discreteOrbit_succ]
      change vt 0 + 1 * ((discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.a * vt 0 +
        (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.b * vt 1) = vt 0 + vt 1
      rw [hfst]; ring
    have h1 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ (t + 1)).2 1 = vt 1 - vt 0 := by
      rw [discreteOrbit_succ]
      change vt 1 + 1 * ((discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.c * vt 0 -
        (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.a * vt 1) = vt 1 - vt 0
      rw [hfst]; ring
    dsimp only
    rw [h0, h1, pow_succ, ← ih]
    push_cast
    linear_combination ((vt 1 : ℚ) : ℂ) * Complex.I_sq

/-- **Hyperbolic Pell orbit**: starting at `X_pell = (0, 2, 1) ∈ sl₂(ℚ)` and `v₀ = (1, 0)`
with step `h = 1`, the fiber state `v_t` satisfies the exact Pell equation
`(v_t 0)² - 2 * (v_t 1)² = (-1)^t` for ALL `t : ℕ` (with `v_4 = (17, 12)`). -/
theorem sl2_hyperbolic_pell_orbit :
    let x₀ : SL2Q × (Fin 2 → ℚ) := (⟨0, 2, 1⟩, ![1, 0])
    (∀ t : ℕ,
      let v := (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2
      (v 0) ^ 2 - 2 * (v 1) ^ 2 = (-1 : ℚ) ^ t) ∧
    (discreteOrbit sl2Gain.toLinearMap 1 x₀ 4).2 = ![17, 12] := by
  intro x₀
  have hstep0 : ∀ t : ℕ,
      (discreteOrbit sl2Gain.toLinearMap 1 x₀ (t + 1)).2 0 =
        (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 0 +
          2 * (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 1 := by
    intro t
    have hfst := sl2_discreteOrbit_fst 1 ⟨0, 2, 1⟩ ![1, 0] t
    rw [discreteOrbit_succ]
    change (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 0 +
      1 * ((discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.a *
            (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 0 +
           (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.b *
            (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 1) = _
    rw [hfst]; ring
  have hstep1 : ∀ t : ℕ,
      (discreteOrbit sl2Gain.toLinearMap 1 x₀ (t + 1)).2 1 =
        (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 0 +
          (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 1 := by
    intro t
    have hfst := sl2_discreteOrbit_fst 1 ⟨0, 2, 1⟩ ![1, 0] t
    rw [discreteOrbit_succ]
    change (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 1 +
      1 * ((discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.c *
            (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 0 -
           (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).1.a *
            (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2 1) = _
    rw [hfst]; ring
  have hpell : ∀ t : ℕ,
      let v := (discreteOrbit sl2Gain.toLinearMap 1 x₀ t).2
      (v 0) ^ 2 - 2 * (v 1) ^ 2 = (-1 : ℚ) ^ t := by
    intro t
    induction t with
    | zero => simp [x₀]
    | succ t ih =>
      dsimp only
      rw [hstep0 t, hstep1 t, pow_succ]
      linear_combination -ih
  refine ⟨hpell, ?_⟩
  have h00 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 0).2 0 = 1 := rfl
  have h01 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 0).2 1 = 0 := rfl
  have h10 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 1).2 0 = 1 := by
    rw [hstep0 0, h00, h01]; norm_num
  have h11 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 1).2 1 = 1 := by
    rw [hstep1 0, h00, h01]; norm_num
  have h20 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 2).2 0 = 3 := by
    rw [hstep0 1, h10, h11]; norm_num
  have h21 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 2).2 1 = 2 := by
    rw [hstep1 1, h10, h11]; norm_num
  have h30 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 3).2 0 = 7 := by
    rw [hstep0 2, h20, h21]; norm_num
  have h31 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 3).2 1 = 5 := by
    rw [hstep1 2, h20, h21]; norm_num
  have h40 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 4).2 0 = 17 := by
    rw [hstep0 3, h30, h31]; norm_num
  have h41 : (discreteOrbit sl2Gain.toLinearMap 1 x₀ 4).2 1 = 12 := by
    rw [hstep1 3, h30, h31]; norm_num
  ext i; fin_cases i
  · exact h40
  · exact h41

/-- Fiber input channel `Bf : ℚ →ₗ[ℚ] (SL2Q × (Fin 2 → ℚ))` injecting along `e₁ = (1, 0) ∈ V₂`. -/
def sl2FiberB : ℚ →ₗ[ℚ] (SL2Q × (Fin 2 → ℚ)) where
  toFun u := (0, ![u, 0])
  map_add' u v := Prod.ext (by simp) (by ext i; fin_cases i <;> simp)
  map_smul' r u := Prod.ext (by simp) (by ext i; fin_cases i <;> simp)

theorem sl2FiberB_range_le_ker :
    LinearMap.range sl2FiberB ≤ LinearMap.ker sl2Gain.toLinearMap := by
  rw [sl2Gain_ker_eq_ker_fst]
  rintro _ ⟨u, rfl⟩
  simp [sl2FiberB, LinearMap.mem_ker]

/-- Quotient steering channel `Bq : SL2Q →ₗ[ℚ] (SL2Q × (Fin 2 → ℚ))` injecting into the `sl₂` factor. -/
def sl2QuotB : SL2Q →ₗ[ℚ] (SL2Q × (Fin 2 → ℚ)) where
  toFun Y := (Y, 0)
  map_add' _ _ := Prod.ext rfl (by simp)
  map_smul' _ _ := Prod.ext rfl (by simp)

/-- Exact `2 × 2` fiber Kalman controllability matrix `[b, (I + h ρ(X)) b]` for `b = (1, 0)`. -/
def sl2FiberKalmanMatrix (h : ℚ) (X : SL2Q) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 1 + h * X.a; 0, h * X.c]

/-- Exact Kalman determinant formula `det [b, (I + h ρ(X)) b] = h * X.c`. -/
theorem sl2_fiber_kalman_det (h : ℚ) (X : SL2Q) :
    (sl2FiberKalmanMatrix h X).det = h * X.c := by
  rw [sl2FiberKalmanMatrix, Matrix.det_fin_two]
  simp

/-- Direct bridge connecting the `2`-step `sl2Gain` fiber Kalman operator to `sl2FiberKalmanMatrix`:
since `fiberKalmanOp ... 2 u = (I + h • ρ(X)) b • u 0 + b • u 1`, its fiber component equals
`(sl2FiberKalmanMatrix h X).mulVec ![u 1, u 0]`. -/
theorem sl2_fiberKalmanOp_eq_matrix_mulVec (h : ℚ) (X : SL2Q) (v₀ : Fin 2 → ℚ) (u : Fin 2 → ℚ) :
    (fiberKalmanOp sl2Gain h sl2FiberB (Submodule.Quotient.mk (X, v₀)) 2 u).2 =
      (sl2FiberKalmanMatrix h X).mulVec ![u 1, u 0] := by
  ext i
  change (∑ j : Fin 2,
    ((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (2 - 1 - j.val))
      (sl2FiberB (u j))).2 i = _
  rw [Fin.sum_univ_two]
  fin_cases i
  · change (u 0 + h * (X.a * u 0 + X.b * 0)) + u 1 =
      (sl2FiberKalmanMatrix h X).mulVec ![u 1, u 0] 0
    simp [sl2FiberKalmanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · change (0 + h * (X.c * u 0 - X.a * 0)) + 0 =
      (sl2FiberKalmanMatrix h X).mulVec ![u 1, u 0] 1
    simp [sl2FiberKalmanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Helper: on the Borel hyperplane `X.c = 0`, every power `(1 + h • sl2Gain (X, v₀))^m (0, w)`
with `w 1 = 0` has second fiber coordinate identically `0`. -/
theorem sl2_borel_pow_snd_one_eq_zero (h : ℚ) (X : SL2Q) (hc : X.c = 0) (v₀ : Fin 2 → ℚ) :
    ∀ (m : ℕ) (w : Fin 2 → ℚ), w 1 = 0 →
      (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ m) (0, w)).1 = 0 ∧
      (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ m) (0, w)).2 1 = 0 := by
  intro m
  induction m with
  | zero =>
    intro w hw
    simpa using hw
  | succ m ih =>
    intro w hw
    obtain ⟨h1, h2⟩ := ih w hw
    rw [pow_succ', mul_apply_eq_comp, quotientTransitionOp_mk]
    set p := ((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ m) (0, w)
    refine ⟨?_, ?_⟩
    · change p.1 + h • ⁅X, p.1⁆ = 0
      rw [h1, lie_zero, smul_zero, add_zero]
    · change p.2 1 + h * (X.c * p.2 0 - X.a * p.2 1) = 0
      rw [hc, h2]; ring

/-- On the Borel hyperplane `X.c = 0`, every `N`-step fiber Kalman image has second fiber
coordinate identically `0`. -/
theorem sl2_borel_kalmanOp_snd_one_eq_zero (h : ℚ) (X : SL2Q) (hc : X.c = 0)
    (v₀ : Fin 2 → ℚ) (N : ℕ) (u : Fin N → ℚ) :
    (fiberKalmanOp sl2Gain h sl2FiberB (Submodule.Quotient.mk (X, v₀)) N u).2 1 = 0 := by
  change (∑ j : Fin N,
    ((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (N - 1 - j.val))
      (sl2FiberB (u j))).2 1 = 0
  have hsum : ∀ s : Finset (Fin N),
      (∑ j ∈ s, ((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (N - 1 - j.val))
        (sl2FiberB (u j))).2 1 =
      ∑ j ∈ s, (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (N - 1 - j.val))
        (sl2FiberB (u j))).2 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.snd_add, Pi.add_apply, ih]
  rw [hsum]
  exact Finset.sum_eq_zero fun j _ =>
    (sl2_borel_pow_snd_one_eq_zero h X hc v₀ (N - 1 - j.val) ![u j, 0] rfl).2

/-- **`M7` (Quotient-Parameterized `2`-Step Fiber Surjectivity Switch across `c = 0`)**:
For `h ≠ 0`, the `2`-step frozen fiber Kalman operator at `(X, v₀)` is surjective onto `ker sl2Gain`
**if and only if** `X.c ≠ 0` (off the Borel hyperplane; on `X.c = 0`, every `N`-step Kalman image is
trapped in `w₁ = 0` by `sl2_borel_kalmanOp_snd_one_eq_zero`). -/
theorem sl2_kalman_rank_switch_iff (h : ℚ) (hh : h ≠ 0) (X : SL2Q) (v₀ : Fin 2 → ℚ) :
    Function.Surjective
      (fiberKalmanMap sl2Gain h sl2FiberB sl2FiberB_range_le_ker
        (Submodule.Quotient.mk (X, v₀)) 2) ↔ X.c ≠ 0 := by
  constructor
  · intro hsurj hc
    have hmem : ((0 : SL2Q), (![0, 1] : Fin 2 → ℚ)) ∈ LinearMap.ker sl2Gain.toLinearMap := by
      rw [sl2Gain_ker_eq_ker_fst, LinearMap.mem_ker]; rfl
    obtain ⟨u, hu⟩ := hsurj ⟨(0, ![0, 1]), hmem⟩
    have hval := congrArg (fun z : LinearMap.ker sl2Gain.toLinearMap => z.1.2 1) hu
    change (∑ j : Fin 2,
      (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (2 - 1 - j.val))
        (sl2FiberB (u j)))).2 1 = 1 at hval
    rw [Fin.sum_univ_two] at hval
    have h0 := (sl2_borel_pow_snd_one_eq_zero h X hc v₀ (2 - 1 - 0) ![u 0, 0] rfl).2
    have h1 := (sl2_borel_pow_snd_one_eq_zero h X hc v₀ (2 - 1 - 1) ![u 1, 0] rfl).2
    change (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (2 - 1 - 0))
        (0, ![u 0, 0])).2 1 +
      (((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (2 - 1 - 1))
        (0, ![u 1, 0])).2 1 = 1 at hval
    rw [h0, h1] at hval
    norm_num at hval
  · intro hc
    rintro ⟨⟨Y, w⟩, hker⟩
    rw [sl2Gain_ker_eq_ker_fst, LinearMap.mem_ker, LinearMap.fst_apply] at hker
    subst hker
    let u0 : ℚ := w 1 / (h * X.c)
    let u1 : ℚ := w 0 - (1 + h * X.a) * u0
    refine ⟨![u0, u1], ?_⟩
    apply Subtype.ext
    change (∑ j : Fin 2,
      ((quotientTransitionOp sl2Gain h (Submodule.Quotient.mk (X, v₀))) ^ (2 - 1 - j.val))
        (sl2FiberB (![u0, u1] j))) = (0, w)
    rw [Fin.sum_univ_two]
    have hhc : h * X.c ≠ 0 := mul_ne_zero hh hc
    refine Prod.ext ?_ ?_
    · refine SL2Q.ext ?_ ?_ ?_
      · change (0 : ℚ) + h * (X.b * 0 - 0 * X.c) + 0 = 0; ring
      · change (0 : ℚ) + h * (2 * (X.a * 0 - 0 * X.b)) + 0 = 0; ring
      · change (0 : ℚ) + h * (2 * (X.c * 0 - 0 * X.a)) + 0 = 0; ring
    · ext i; fin_cases i
      · change (u0 + h * (X.a * u0 + X.b * 0)) + u1 = w 0
        dsimp only [u1]; ring
      · change (0 + h * (X.c * u0 - X.a * 0)) + 0 = w 1
        dsimp only [u0]
        field_simp [hhc]
        ring

/-- Explicit 3-step two-stage quotient-switching reachability witness on `sl₂(ℚ) ⋉ V₂`:
starting in the uncontrollable Borel stratum `x₀ = ((0, 0, 0), (0, 0))` (`c = 0`), a single
quotient pulse places the state at `c = 1 ≠ 0`, and Stage 2 steers **any** target fiber vector
`w : Fin 2 → ℚ` to `((0, 0, 1), w)` at `t = 3` using only the fiber channel after `t = 1`. -/
theorem sl2_two_stage_reachability_witness (w : Fin 2 → ℚ) :
    let x₀ : SL2Q × (Fin 2 → ℚ) := (0, 0)
    ∃ (uq : ℕ → SL2Q) (uf : ℕ → ℚ),
      (∀ t ≥ 1, uq t = 0) ∧
      twoChannelOrbit sl2Gain.toLinearMap 1 sl2QuotB sl2FiberB x₀ uq uf 3 = (⟨0, 0, 1⟩, w) := by
  intro x₀
  let uq₁ : ℕ → SL2Q := fun _ => ⟨0, 0, 1⟩
  let uf₁ : ℕ → ℚ := fun _ => 0
  have hx1 : twoChannelOrbit sl2Gain.toLinearMap 1 sl2QuotB sl2FiberB x₀ uq₁ uf₁ 1 =
      (⟨0, 0, 1⟩, 0) := by
    rw [twoChannelOrbit_succ, twoChannelOrbit_zero]
    refine Prod.ext ?_ ?_
    · refine SL2Q.ext ?_ ?_ ?_
      · change (0 : ℚ) + 1 * (0 * 0 - 0 * 0) + 0 + 0 = 0; ring
      · change (0 : ℚ) + 1 * (2 * (0 * 0 - 0 * 0)) + 0 + 0 = 0; ring
      · change (0 : ℚ) + 1 * (2 * (0 * 0 - 0 * 0)) + 1 + 0 = 1; ring
    · ext i; fin_cases i
      · change (0 : ℚ) + 1 * (0 * 0 + 0 * 0) + 0 + 0 = 0; ring
      · change (0 : ℚ) + 1 * (0 * 0 - 0 * 0) + 0 + 0 = 0; ring
  have hsurj : Function.Surjective
      (fiberKalmanMap sl2Gain 1 sl2FiberB sl2FiberB_range_le_ker
        (Submodule.Quotient.mk
          (twoChannelOrbit sl2Gain.toLinearMap 1 sl2QuotB sl2FiberB x₀ uq₁ uf₁ 1)) 2) := by
    rw [hx1]
    exact (sl2_kalman_rank_switch_iff 1 one_ne_zero ⟨0, 0, 1⟩ 0).mpr one_ne_zero
  have htarget : (⟨0, 0, 1⟩, w) -
      twoChannelOrbit sl2Gain.toLinearMap 1 sl2QuotB sl2FiberB x₀ uq₁ uf₁ 1 ∈
      LinearMap.ker sl2Gain.toLinearMap := by
    rw [hx1, sl2Gain_ker_eq_ker_fst, LinearMap.mem_ker]
    change (⟨0, 0, 1⟩ : SL2Q) - ⟨0, 0, 1⟩ = 0
    exact sub_self _
  obtain ⟨uq, uf, hzero, _, hhit⟩ :=
    two_stage_quotient_switching_reachability sl2Gain 1 sl2QuotB sl2FiberB
      sl2FiberB_range_le_ker x₀ 1 2 uq₁ uf₁ hsurj (⟨0, 0, 1⟩, w) htarget
  exact ⟨uq, uf, hzero, hhit⟩

end M7_HemisemidirectAndSL2

/-! ============================================================================
    SECTION 8 (`M8`): EXACT SYMMETRIC-KERNEL CHARACTERIZATION OF WEAK
    ORBIT-FREEZE VS. FULL LEIBNIZ EQUIVARIANCE
    ============================================================================ -/

section M8_WeakOrbitFreeze

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Full commutator equivariance implies weak orbit-freeze (over any `CommRing k`). -/
theorem equivariant_implies_weak_freeze {Θ : V →ₗ[k] Module.End k V}
    (hΘ : IsCommutatorEquivariant Θ) :
    HasWeakOrbitFreeze Θ :=
  self_annihilation hΘ

/-- **`M8` (Exact Symmetric-Kernel Characterization of Weak Orbit-Freeze)**:
Over any commutative ring `k` in which `2` is invertible (`IsUnit (2 : k)`, in particular any
field of characteristic `≠ 2`), weak orbit-freeze `∀ x, Θ (Θ x x) = 0` holds **if and only if**
the symmetric product annihilates into `ker Θ`: `∀ x y, Θ (Θ x y + Θ y x) = 0`. -/
theorem weak_orbit_freeze_iff_symmetric_kernel
    (h2 : IsUnit (2 : k)) (Θ : V →ₗ[k] Module.End k V) :
    HasWeakOrbitFreeze Θ ↔ ∀ x y : V, Θ (Θ x y + Θ y x) = 0 := by
  constructor
  · intro hW x y
    have hpol : Θ x y + Θ y x = Θ (x + y) (x + y) - Θ x x - Θ y y := by
      simp only [map_add, LinearMap.add_apply]
      abel
    rw [hpol, map_sub, map_sub, hW (x + y), hW x, hW y, sub_self, sub_zero]
  · intro hsym x
    have hxx : Θ (Θ x x + Θ x x) = 0 := hsym x x
    rw [map_add, ← two_smul k (Θ (Θ x x))] at hxx
    obtain ⟨u, hu⟩ := h2
    have hmul := congrArg (fun A : Module.End k V => ((u⁻¹ : kˣ) : k) • A) hxx
    rw [smul_zero, smul_smul, ← hu, Units.inv_mul, one_smul] at hmul
    exact hmul

end M8_WeakOrbitFreeze

/-! ============================================================================
    SECTION 9 (`M9`): SHARP BILINEAR BOUNDARIES — 3D WEAK-FREEZE NON-EQUIVARIANT
    COUNTEREXAMPLE & 2D DOUBLE-EXPONENTIAL BLOW-UP PERTURBATION
    ============================================================================ -/

section M9_SharpBoundaries

/-- 3D counterexample gain on `ℚ³`:
`Θ₃ (x₀, x₁, x₂) (y₀, y₁, y₂) = (0, x₀ y₁ - x₁ y₀, x₁ y₁)`.
It satisfies weak orbit-freeze identically (with nontrivial quadratic drift `Θ₃ e₁ e₁ = e₂`),
yet violates full commutator equivariance at `(e₀, e₁)`. -/
def weakFreezeNotEquivGain : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) where
  toFun x :=
    { toFun := fun y => ![0, x 0 * y 1 - x 1 * y 0, x 1 * y 1]
      map_add' := fun y z => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by
        ext i; fin_cases i <;> simp <;> ring }
  map_add' x y := by
    ext z i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext z i; fin_cases i <;> simp <;> ring

/-- **`M9a` (3D Weak-Freeze Non-Equivariant Counterexample)**:
`weakFreezeNotEquivGain` satisfies weak orbit-freeze (`∀ x, Θ₃ (Θ₃ x x) = 0`) and hence exact
discrete orbit-wise linearization, has nontrivial quadratic drift (`Θ₃ e₁ e₁ = e₂ ≠ 0`),
and strictly fails commutator equivariance (`Θ₃ (Θ₃ e₀ e₁) ≠ [Θ₃ e₀, Θ₃ e₁]`). -/
theorem counterexample_3D_weak_freeze_not_equivariant :
    HasWeakOrbitFreeze weakFreezeNotEquivGain ∧
    weakFreezeNotEquivGain ![0, 1, 0] ![0, 1, 0] ≠ 0 ∧
    ¬ IsCommutatorEquivariant weakFreezeNotEquivGain := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext y i
    have h1 : x 0 * x 1 - x 1 * x 0 = 0 := by ring
    fin_cases i
    · simp [weakFreezeNotEquivGain]
    · simp [weakFreezeNotEquivGain, h1]
    · simp [weakFreezeNotEquivGain, h1]
  · intro hzero
    have h2 := congrArg (fun v : Fin 3 → ℚ => v 2) hzero
    simp [weakFreezeNotEquivGain] at h2
  · intro heq
    have hfail := congrArg (fun f : Module.End ℚ (Fin 3 → ℚ) => f ![0, 1, 0] 2)
      (heq ![1, 0, 0] ![0, 1, 0])
    simp [weakFreezeNotEquivGain, mul_apply_eq_comp] at hfail
    norm_num at hfail

/-- Base 2D equivariant Leibniz gain on `ℚ²`: `Θ_base (a, b) (c, d) = (0, a c + a d)`. -/
def baseGain2D : (Fin 2 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 2 → ℚ) where
  toFun x :=
    { toFun := fun y => ![0, x 0 * y 0 + x 0 * y 1]
      map_add' := fun y z => by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c y => by
        ext i; fin_cases i
        · simp
        · simp; ring }
  map_add' x y := by
    ext z i; fin_cases i
    · simp
    · simp; ring
  map_smul' c x := by
    ext z i; fin_cases i
    · simp
    · simp; ring

theorem baseGain2D_equivariant : IsCommutatorEquivariant baseGain2D := by
  intro x y
  ext z i
  fin_cases i
  · simp [baseGain2D]
  · simp [baseGain2D, mul_apply_eq_comp]; ring

/-- Single-entry perturbation of `baseGain2D` setting `Θ(e₁)_{22} = 1`:
`Θ_pert (a, b) (c, d) = (0, a c + (a + b) d)`. -/
def pertGain2D : (Fin 2 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 2 → ℚ) where
  toFun x :=
    { toFun := fun y => ![0, x 0 * y 0 + (x 0 + x 1) * y 1]
      map_add' := fun y z => by
        ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c y => by
        ext i; fin_cases i
        · simp
        · simp; ring }
  map_add' x y := by
    ext z i; fin_cases i
    · simp
    · simp; ring
  map_smul' c x := by
    ext z i; fin_cases i
    · simp
    · simp; ring

/-- Exact 0-th coordinate invariance for the perturbed 2D orbit initialized at `(1, 1)`. -/
theorem pertGain2D_orbit_fst (t : ℕ) :
    discreteOrbit pertGain2D 1 ![1, 1] t 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteOrbit_succ]
    change discreteOrbit pertGain2D 1 ![1, 1] t 0 + 1 * 0 = 1
    rw [ih]; ring

/-- **`M9b` (2D Perturbation Immediate Divergence & Double-Exponential Blow-Up)**:
Perturbing `baseGain2D` in a single matrix entry `Θ(e₁)_{22} = 1` produces `pertGain2D`, whose
nonlinear orbit from `x₀ = (1, 1)` (`h = 1`):
1. violates weak orbit-freeze (hence also commutator equivariance via `equivariant_implies_weak_freeze`);
2. satisfies the exact quadratic recurrence `y_{t+1} = (y_t + 1)²` for all `t : ℕ`;
3. diverges immediately at `t = 2` from the linearized prediction (`25 ≠ 13`); and
4. exhibits double-exponential blow-up `y_t + 1 ≥ 2 ^ (2 ^ t)` for all `t : ℕ`. -/
theorem counterexample_2D_perturbation_blowup :
    IsCommutatorEquivariant baseGain2D ∧
    ¬ HasWeakOrbitFreeze pertGain2D ∧
    (∀ t : ℕ,
      let y := fun s => discreteOrbit pertGain2D 1 ![1, 1] s 1
      y (t + 1) = (y t + 1) ^ 2) ∧
    discreteOrbit pertGain2D 1 ![1, 1] 2 1 = 25 ∧
    ((((1 : Module.End ℚ (Fin 2 → ℚ)) + (1 : ℚ) • pertGain2D ![1, 1]) ^ 2) ![1, 1]) 1 = 13 ∧
    (discreteOrbit pertGain2D 1 ![1, 1] 2 1 ≠
      ((((1 : Module.End ℚ (Fin 2 → ℚ)) + (1 : ℚ) • pertGain2D ![1, 1]) ^ 2) ![1, 1]) 1) ∧
    (∀ t : ℕ, (2 : ℚ) ^ (2 ^ t) ≤ discreteOrbit pertGain2D 1 ![1, 1] t 1 + 1) := by
  have hrec : ∀ t : ℕ,
      discreteOrbit pertGain2D 1 ![1, 1] (t + 1) 1 =
        (discreteOrbit pertGain2D 1 ![1, 1] t 1 + 1) ^ 2 := by
    intro t
    have h0 := pertGain2D_orbit_fst t
    rw [discreteOrbit_succ]
    set yt := discreteOrbit pertGain2D 1 ![1, 1] t 1
    change yt + 1 * (discreteOrbit pertGain2D 1 ![1, 1] t 0 *
        discreteOrbit pertGain2D 1 ![1, 1] t 0 +
      (discreteOrbit pertGain2D 1 ![1, 1] t 0 + yt) * yt) = (yt + 1) ^ 2
    rw [h0]
    ring
  have hy1 : discreteOrbit pertGain2D 1 ![1, 1] 1 1 = 4 := by
    rw [hrec 0]; simp [discreteOrbit_zero]; norm_num
  have hy2 : discreteOrbit pertGain2D 1 ![1, 1] 2 1 = 25 := by
    rw [hrec 1, hy1]; norm_num
  have hlin2 : ((((1 : Module.End ℚ (Fin 2 → ℚ)) + (1 : ℚ) • pertGain2D ![1, 1]) ^ 2) ![1, 1]) 1 = 13 := by
    rw [sq, mul_apply_eq_comp]
    simp [pertGain2D]
    norm_num
  have hnotW : ¬ HasWeakOrbitFreeze pertGain2D := by
    intro hW
    have h := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) => f ![0, 1] 1) (hW ![0, 1])
    simp [pertGain2D] at h
  have hblow : ∀ t : ℕ, (2 : ℚ) ^ (2 ^ t) ≤ discreteOrbit pertGain2D 1 ![1, 1] t 1 + 1 := by
    intro t
    induction t with
    | zero =>
      simp [discreteOrbit_zero]
      norm_num
    | succ t ih =>
      rw [hrec t]
      have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ (2 ^ t) := by positivity
      have hsq : ((2 : ℚ) ^ (2 ^ t)) ^ 2 ≤ (discreteOrbit pertGain2D 1 ![1, 1] t 1 + 1) ^ 2 :=
        pow_le_pow_left₀ hpos ih 2
      have hpow : (2 : ℚ) ^ (2 ^ (t + 1)) = ((2 : ℚ) ^ (2 ^ t)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow]
      linarith
  refine ⟨baseGain2D_equivariant, hnotW, hrec, hy2, hlin2, ?_, hblow⟩
  rw [hy2, hlin2]
  norm_num

end M9_SharpBoundaries

/-! ============================================================================
    SECTION 10 (`M10`): CONTINUOUS-TIME WEAK ORBIT-FREEZE EQUIVALENCE
    (RESOLUTION OF CONTINUOUS-TIME WEAK ORBIT-FREEZE VS. EQUIVARIANCE)
    ============================================================================ -/

section M10_ContinuousWeakOrbitFreeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated power annihilation under weak orbit-freeze alone (NO commutator equivariance
required): over `ℝ`, `∀ x, Θ (Θ x x) = 0` implies `∀ x₀ n, Θ (((Θ x₀) ^ (n + 1)) x₀) = 0` via
polarization (`Θ (Θ x y + Θ y x) = 0`) and induction on `n`. -/
theorem continuous_weak_orbit_freeze_iter_pow
    (Θ : E →L[ℝ] (E →L[ℝ] E)) (hW : ∀ x : E, Θ (Θ x x) = 0) (x₀ : E) :
    ∀ n : ℕ, Θ (((Θ x₀) ^ (n + 1)) x₀) = 0 := by
  have hsym : ∀ x y : E, Θ (Θ x y + Θ y x) = 0 := by
    intro x y
    have hpol : Θ x y + Θ y x = Θ (x + y) (x + y) - Θ x x - Θ y y := by
      simp only [map_add, add_apply]
      abel
    rw [hpol, map_sub, map_sub, hW (x + y), hW x, hW y, sub_self, sub_zero]
  intro n
  induction n with
  | zero =>
    rw [pow_one]
    exact hW x₀
  | succ n ih =>
    rw [pow_succ']
    set y : E := ((Θ x₀) ^ (n + 1)) x₀
    change Θ (Θ x₀ y) = 0
    have hxy := hsym x₀ y
    rw [map_add, ih, zero_apply, map_zero, add_zero] at hxy
    exact hxy

/-- **`M10` (Exact Continuous-Time Weak Orbit-Freeze Equivalence on Real Banach Spaces)**:
For EVERY real Banach space `E` and continuous linear gain `Θ : E →L[ℝ] (E →L[ℝ] E)`,
weak orbit-freeze `∀ x, Θ (Θ x x) = 0` is **necessary and sufficient** for continuous-time
gain invariance along all exponential orbits:
`(∀ x, Θ (Θ x x) = 0) ↔ (∀ x₀ : E, ∀ t : ℝ, Θ ((NormedSpace.exp (t • Θ x₀)) x₀) = Θ x₀)`.
(Continuous-time Markus quadratic ODE linearization follows in `continuous_markus_ode_of_weak_freeze`.) -/
theorem continuous_weak_orbit_freeze_iff
    [CompleteSpace E] (Θ : E →L[ℝ] (E →L[ℝ] E)) :
    (∀ x : E, Θ (Θ x x) = 0) ↔
    (∀ x₀ : E, ∀ t : ℝ, Θ ((NormedSpace.exp (t • Θ x₀)) x₀) = Θ x₀) := by
  constructor
  · intro hW x₀ t
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      Θ.comp (ContinuousLinearMap.apply ℝ E x₀)
    have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n)) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Θ x₀)).summable
    have hexp : NormedSpace.exp (t • Θ x₀) =
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • (t • Θ x₀) ^ n) :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (t • Θ x₀)
    change L (NormedSpace.exp (t • Θ x₀)) = Θ x₀
    rw [hexp, L.map_tsum hsum]
    rw [tsum_eq_single 0]
    · simp [L]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change Θ (((((m + 1).factorial : ℝ)⁻¹ • (t • Θ x₀) ^ (m + 1))) x₀) = 0
      rw [smul_pow, smul_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
        continuous_weak_orbit_freeze_iter_pow Θ hW x₀ m, smul_zero]
  · intro hinv x₀
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Θ x₀))
        (Θ x₀ * NormedSpace.exp ((0 : ℝ) • Θ x₀)) 0 :=
      hasDerivAt_exp_smul_const' (Θ x₀) 0
    have h2 : HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • Θ x₀)) x₀)
        ((Θ x₀ * NormedSpace.exp ((0 : ℝ) • Θ x₀)) x₀) 0 :=
      (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun u : ℝ => Θ ((NormedSpace.exp (u • Θ x₀)) x₀))
        (Θ ((Θ x₀ * NormedSpace.exp ((0 : ℝ) • Θ x₀)) x₀)) 0 :=
      Θ.hasFDerivAt.comp_hasDerivAt 0 h2
    have hconst : (fun u : ℝ => Θ ((NormedSpace.exp (u • Θ x₀)) x₀)) = fun _ => Θ x₀ :=
      funext (hinv x₀)
    have h0 : HasDerivAt (fun u : ℝ => Θ ((NormedSpace.exp (u • Θ x₀)) x₀)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) (Θ x₀)
    have heq := h3.unique h0
    simpa using heq

/-- Corollary: weak orbit-freeze alone suffices for exact continuous-time Markus quadratic ODE
linearization `HasDerivAt x (Θ (x t) (x t)) t` on any real Banach space `E`. -/
theorem continuous_markus_ode_of_weak_freeze
    [CompleteSpace E] (Θ : E →L[ℝ] (E →L[ℝ] E)) (hW : ∀ x : E, Θ (Θ x x) = 0) (x₀ : E) :
    let x : ℝ → E := fun t => (NormedSpace.exp (t • Θ x₀)) x₀
    x 0 = x₀ ∧ (∀ t : ℝ, Θ (x t) = Θ x₀) ∧ (∀ t : ℝ, HasDerivAt x (Θ (x t) (x t)) t) := by
  have hinv := (continuous_weak_orbit_freeze_iff Θ).mp hW x₀
  refine ⟨by simp, hinv, fun t => ?_⟩
  have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Θ x₀))
      (Θ x₀ * NormedSpace.exp (t • Θ x₀)) t :=
    hasDerivAt_exp_smul_const' (Θ x₀) t
  have h2 : HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • Θ x₀)) x₀)
      ((Θ x₀ * NormedSpace.exp (t • Θ x₀)) x₀) t :=
    (ContinuousLinearMap.apply ℝ E x₀).hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (Θ x₀ * NormedSpace.exp (t • Θ x₀)) x₀ =
      Θ ((NormedSpace.exp (t • Θ x₀)) x₀) ((NormedSpace.exp (t • Θ x₀)) x₀) := by
    rw [hinv t]; rfl
  rwa [h3] at h2

end M10_ContinuousWeakOrbitFreeze

end LeibnizFeedbackLinearization
