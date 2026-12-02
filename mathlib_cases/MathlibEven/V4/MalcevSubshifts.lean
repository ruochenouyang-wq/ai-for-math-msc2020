module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Mal'cev Subshifts: Arbitrary-Geometry Difunctional Gluing, Loop-Ledrappier Collapse, Automatic SFT, Dense Periodic Points, and Non-Quasigroup / Non-Unishift Separation

Unified Lean 4 + Mathlib (`v4.37.0-rc1`) formalization for **Case `08-2` (`08B05, 08A40 → 37B10`)**
under the v4.0 acceptance and verification standard.

## Overview of Main Results
- **Section 1 (M1 — Arbitrary-Geometry Mal'cev Difunctional Gluing)**:
  `malcev_gluing_is_difunctional` and `malcev_preserves_rel2_comp_difunctional`: for arbitrary
  index types `(I, H, J)` and any coordinatewise Mal'cev-preserved validity predicate, the
  cross-boundary gluing relation is automatically difunctional (`G L R ∧ G L' R ∧ G L' R' → G L R'`).
- **Section 2 (M2 — Loop-Ledrappier Abelian Collapse Obstruction)**:
  `malcev_loop_ledrappier_forces_abelian` (and Mathlib `CommGroup` realization
  `malcev_loop_ledrappier_commGroup`): any unital magma whose Ledrappier constraint `x · y = z`
  is preserved by a Mal'cev operation collapses to an abelian group. Witnessed explicitly by the
  5-element non-associative loop `mulL5` (`L5_no_malcev_polymorphism`).
- **Section 3 (M3 — Non-Group, Non-Quasigroup 3-Symbol 2D Mal'cev SFT `Rled` & Failure Boundary `Rex`)**:
  Formalizes `Rled`, its non-quasigroup Mal'cev polymorphism `pBlk`, exact congruence-inflation
  characterization `Rled_is_congruence_inflation`, non-`ℤ₃`-group separation `Rled_not_Z3_group_shift`,
  difunctional gluing `Rled_strip_gluing_difunctional`, exact counts `14` and `41`
  (`Rled_and_Gled_exact_counts`, zero `native_decide`), and the 1-step vs. 2-step Golden Mean
  failure boundary `Rex` (`Rex_1step_difunctional`, `Rex_2step_not_difunctional`,
  `Rex_no_malcev_polymorphism`).
- **Section 4 (M4 — Automatic SFT Main Theorem for Arbitrary 1D Mal'cev Subshifts)**:
  `follower_difunctional` and `malcev_1d_subshift_is_sft`: every closed shift-invariant 1D subshift
  over `Fin k` admitting any Mal'cev polymorphism has finite memory `N₀` (proved via descending
  `Finset.card` stabilization of the follower-set equivalence relation `EqFollow X n`).
- **Section 5 (M5 — Pure Relational Equivalence & Finite Semigroup Idempotent Lemmas)**:
  `serial_transitive_difunctional_is_equiv` (in the relational-algebra tradition of Riguet 1948 and
  Schmidt–Ströhlein 1993) and `finite_semigroup_has_idempotent` for any `[Fintype V]`.
- **Section 6 (M6 — Automatic Dense Periodic Points Main Theorem)**:
  `malcev_1d_dense_periodic_points`: every legal finite word of arbitrary length `L` in any 1D
  Mal'cev subshift extends to a globally valid periodic configuration of period `P ≥ 1`.
- **Section 7 (M7 — Global Subshift-Level Strict Separation Specimens `Xalt` & `Xalt2D`)**:
  `Xalt_malcev_not_quasigroup_not_unishift`, `Xalt_is_sft_memory_one`, and
  `Xalt2D_non_unishift_malcev_2d`: 3-symbol irreducible Mal'cev SFTs (1D and 2D) that are NOT
  unishifts (Salo 2024/2025; global extension counts `2` vs. `1`) and admit NO quasigroup
  polymorphism (strictly extending Kitchens 1987, Kitchens–Schmidt 1989, and Sobottka 2007).
- **Section 8 (M8 — Non-SFT Obstruction Corollary: Even Shift)**:
  `even_shift_no_malcev_polymorphism`: the classical non-SFT sofic Even Shift fails `IsSFTMemory`
  for every `N₀` and hence admits no Mal'cev polymorphism.
-/

@[expose] public section

open Classical

namespace MalcevSubshifts

/-! ## Section 1 (M1): Universal Mal'cev Operations and Arbitrary-Geometry Difunctional Gluing -/

section DifunctionalGluing

/-- A ternary operation `p` on a type `A` is a **Mal'cev operation** (Mal'cev 1954;
Burris–Sankappanavar 1981, Ch. II §12) if it satisfies the two identities
`p x x y = y` and `p x y y = x` for all `x, y : A`. -/
def IsMalcev {A : Type u} (p : A → A → A → A) : Prop :=
  ∀ x y : A, p x x y = y ∧ p x y y = x

/-- A binary relation `G : U → V → Prop` is **difunctional** (Riguet 1948; Schmidt–Ströhlein 1993,
§4.4) if `G ∘ G⁻¹ ∘ G ⊆ G`, i.e., `G u v → G u' v → G u' v' → G u v'`. -/
def IsDifunctional {U : Type u} {V : Type v} (G : U → V → Prop) : Prop :=
  ∀ u u' : U, ∀ v v' : V, G u v → G u' v → G u' v' → G u v'

/-- Pointwise (coordinatewise) application of a ternary operation `p` to configurations `I → A`. -/
def lift3 {A : Type u} {I : Type w} (p : A → A → A → A)
    (f g h : I → A) : I → A :=
  fun i => p (f i) (g i) (h i)

/-- Left Mal'cev identity lifted coordinatewise to `I → A`. -/
theorem lift3_malcev_left {A : Type u} {I : Type w} {p : A → A → A → A}
    (hp : IsMalcev p) (f g : I → A) : lift3 p f f g = g := by
  funext i
  exact (hp (f i) (g i)).1

/-- Right Mal'cev identity lifted coordinatewise to `I → A`. -/
theorem lift3_malcev_right {A : Type u} {I : Type w} {p : A → A → A → A}
    (hp : IsMalcev p) (f g : I → A) : lift3 p f g g = f := by
  funext i
  exact (hp (f i) (g i)).2

/-- Coordinatewise polymorphism preservation of a validity predicate over left boundary `I`,
hidden interior `H`, and right boundary `J`. -/
def PreservesValid {A : Type u} {I H J : Type w} (p : A → A → A → A)
    (Valid : (I → A) → (H → A) → (J → A) → Prop) : Prop :=
  ∀ L1 L2 L3 h1 h2 h3 R1 R2 R3,
    Valid L1 h1 R1 → Valid L2 h2 R2 → Valid L3 h3 R3 →
    Valid (lift3 p L1 L2 L3) (lift3 p h1 h2 h3) (lift3 p R1 R2 R3)

/-- Cross-boundary gluing relation obtained by existentially projecting out the hidden region `H`. -/
def Gluing {A : Type u} {I H J : Type w}
    (Valid : (I → A) → (H → A) → (J → A) → Prop) (L : I → A) (R : J → A) : Prop :=
  ∃ h : H → A, Valid L h R

/-- **Main Theorem M1 (`malcev_gluing_is_difunctional`)**:
For arbitrary alphabet `A`, arbitrary boundary/hidden index types `(I, H, J)`, any Mal'cev
operation `p`, and any coordinatewise `p`-preserved validity predicate `Valid`, the induced
cross-boundary gluing relation `Gluing Valid` is difunctional. -/
theorem malcev_gluing_is_difunctional {A : Type u} {I H J : Type w}
    (p : A → A → A → A) (hp : IsMalcev p)
    (Valid : (I → A) → (H → A) → (J → A) → Prop)
    (hpres : PreservesValid p Valid) :
    IsDifunctional (Gluing Valid) := by
  intro L L' R R' ⟨h1, hv1⟩ ⟨h2, hv2⟩ ⟨h3, hv3⟩
  refine ⟨lift3 p h1 h2 h3, ?_⟩
  have h := hpres L L' L' h1 h2 h3 R R R' hv1 hv2 hv3
  rw [lift3_malcev_right hp L L', lift3_malcev_left hp R R'] at h
  exact h

/-- Preservation of a binary relation `R : A → A → Prop` by a ternary operation `p`. -/
def PreservesRel2 {A : Type u} (p : A → A → A → A) (R : A → A → Prop) : Prop :=
  ∀ x1 x2 x3 y1 y2 y3,
    R x1 y1 → R x2 y2 → R x3 y3 → R (p x1 x2 x3) (p y1 y2 y3)

/-- Two-step relational composition `R ∘ R`. -/
def RelComp {A : Type u} (R : A → A → Prop) (x z : A) : Prop :=
  ∃ y : A, R x y ∧ R y z

/-- **Key Lemma (`malcev_preserves_rel2_comp_difunctional`)**:
If a binary relation `R` on `A` is preserved by a Mal'cev operation `p`, then its 2-step
composition `RelComp R` is automatically difunctional. -/
theorem malcev_preserves_rel2_comp_difunctional {A : Type u}
    (p : A → A → A → A) (hp : IsMalcev p) (R : A → A → Prop) (hpres : PreservesRel2 p R) :
    IsDifunctional (RelComp R) := by
  intro x x' z z' ⟨y1, h1a, h1b⟩ ⟨y2, h2a, h2b⟩ ⟨y3, h3a, h3b⟩
  refine ⟨p y1 y2 y3, ?_, ?_⟩
  · have h := hpres x x' x' y1 y2 y3 h1a h2a h3a
    rw [(hp x x').2] at h
    exact h
  · have h := hpres y1 y2 y3 z z z' h1b h2b h3b
    rw [(hp z z').1] at h
    exact h

end DifunctionalGluing

/-! ## Section 2 (M2): Loop-Ledrappier Abelian Collapse Obstruction -/

section LoopLedrappierCollapse

/-- A ternary operation `p` preserves the multiplication graph `{(x, y, x · y)}` of a binary
operation `mul : A → A → A` (equivalently, `p` is a homomorphism `(A, mul)^3 → (A, mul)`). -/
def PreservesMulGraph {A : Type u} (p : A → A → A → A) (mul : A → A → A) : Prop :=
  ∀ x1 x2 x3 y1 y2 y3 : A,
    mul (p x1 x2 x3) (p y1 y2 y3) = p (mul x1 y1) (mul x2 y2) (mul x3 y3)

/-- **Main Theorem M2 (`malcev_loop_ledrappier_forces_abelian`)**:
If ANY unital magma `(A, mul, e)` has its Ledrappier-type constraint `x · y = z` preserved by
ANY Mal'cev polymorphism `p`, then:
1. `p a e b = mul a b` for all `a, b`;
2. `mul` is commutative (`mul a b = mul b a`);
3. `mul` is associative (`mul (mul a b) c = mul a (mul b c)`);
4. every element `a` has the two-sided inverse `p e a e`.
Hence `(A, mul, e)` collapses to an abelian group (an Eckmann–Hilton / Toyoda–Bruck style
universal-algebraic obstruction ruling out non-associative loop and non-abelian group
Ledrappier SFTs). -/
theorem malcev_loop_ledrappier_forces_abelian {A : Type u}
    (mul : A → A → A) (e : A)
    (hid : ∀ x : A, mul e x = x ∧ mul x e = x)
    (p : A → A → A → A) (hp : IsMalcev p)
    (hpres : PreservesMulGraph p mul) :
    (∀ a b : A, p a e b = mul a b) ∧
    (∀ a b : A, mul a b = mul b a) ∧
    (∀ a b c : A, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a : A, mul a (p e a e) = e ∧ mul (p e a e) a = e) := by
  have hpe : ∀ a b : A, p a e b = mul a b := by
    intro a b
    have h := hpres a e e e e b
    rw [(hp a e).2, (hp e b).1, (hid a).2, (hid e).1, (hid b).1] at h
    exact h.symm
  have hcomm : ∀ a b : A, mul a b = mul b a := by
    intro a b
    have h := hpres e e a b e e
    rw [(hp e a).1, (hp b e).2, (hid b).1, (hid e).1, (hid a).2, hpe b a] at h
    exact h
  have hassoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c) := by
    intro a b c
    have h := hpres a e b e e c
    rw [hpe a b, (hp e c).1, (hid a).2, (hid e).1, hpe a (mul b c)] at h
    exact h
  have hinv : ∀ a : A, mul a (p e a e) = e ∧ mul (p e a e) a = e := by
    intro a
    have hL : mul (p e a e) a = e := by
      have h := hpres e a e e e a
      rw [(hp e a).1, (hid e).1, (hid a).2, (hid a).1, (hp e a).2] at h
      exact h
    exact ⟨(hcomm a (p e a e)).trans hL, hL⟩
  exact ⟨hpe, hcomm, hassoc, hinv⟩

/-- Mathlib `CommGroup` packaging of `malcev_loop_ledrappier_forces_abelian`: any unital magma
whose multiplication graph admits a Mal'cev polymorphism carries a genuine Mathlib `CommGroup`
structure with the exact same multiplication `mul` and identity `e`. -/
@[instance_reducible]
def malcev_loop_ledrappier_commGroup {A : Type u}
    (mul : A → A → A) (e : A)
    (hid : ∀ x : A, mul e x = x ∧ mul x e = x)
    (p : A → A → A → A) (hp : IsMalcev p)
    (hpres : PreservesMulGraph p mul) : CommGroup A :=
  let h := malcev_loop_ledrappier_forces_abelian mul e hid p hp hpres
  { mul := mul
    one := e
    inv := fun a => p e a e
    mul_assoc := h.2.2.1
    one_mul := fun a => (hid a).1
    mul_one := fun a => (hid a).2
    inv_mul_cancel := fun a => (h.2.2.2 a).2
    mul_comm := h.2.1 }

/-- Verification that `malcev_loop_ledrappier_commGroup` recovers the original operation, unit,
and Mal'cev-induced inverse. -/
theorem malcev_loop_ledrappier_commGroup_spec {A : Type u}
    (mul : A → A → A) (e : A)
    (hid : ∀ x : A, mul e x = x ∧ mul x e = x)
    (p : A → A → A → A) (hp : IsMalcev p)
    (hpres : PreservesMulGraph p mul) :
    letI := malcev_loop_ledrappier_commGroup mul e hid p hp hpres
    (∀ x y : A, x * y = mul x y) ∧ (1 : A) = e ∧ (∀ x : A, x⁻¹ = p e x e) :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- Explicit 5-element non-associative loop `L5` on `Fin 5` with two-sided identity `0`. -/
def mulL5 (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => ⟨0, by omega⟩
  | 1, 2 => ⟨3, by omega⟩
  | 1, 3 => ⟨4, by omega⟩
  | 1, 4 => ⟨2, by omega⟩
  | 2, 1 => ⟨4, by omega⟩
  | 2, 2 => ⟨0, by omega⟩
  | 2, 3 => ⟨1, by omega⟩
  | 2, 4 => ⟨3, by omega⟩
  | 3, 1 => ⟨2, by omega⟩
  | 3, 2 => ⟨4, by omega⟩
  | 3, 3 => ⟨0, by omega⟩
  | 3, 4 => ⟨1, by omega⟩
  | 4, 1 => ⟨3, by omega⟩
  | 4, 2 => ⟨1, by omega⟩
  | 4, 3 => ⟨2, by omega⟩
  | 4, 4 => ⟨0, by omega⟩
  | _, _ => ⟨0, by omega⟩

/-- `0` is a two-sided identity for `mulL5`. -/
theorem mulL5_identity : ∀ x : Fin 5, mulL5 0 x = x ∧ mulL5 x 0 = x := by
  decide

/-- Latin-square row property for `mulL5`: every left translation `y ↦ mulL5 a y` is bijective. -/
theorem mulL5_latin_rows :
    ∀ a b : Fin 5, ∃ y : Fin 5, mulL5 a y = b ∧ ∀ y' : Fin 5, mulL5 a y' = b → y' = y := by
  decide

/-- Latin-square column property for `mulL5`: every right translation `x ↦ mulL5 x a` is bijective. -/
theorem mulL5_latin_cols :
    ∀ a b : Fin 5, ∃ x : Fin 5, mulL5 x a = b ∧ ∀ x' : Fin 5, mulL5 x' a = b → x' = x := by
  decide

/-- Explicit witness that `mulL5` is non-associative: `(1 · 1) · 2 = 2 ≠ 4 = 1 · (1 · 2)`. -/
theorem mulL5_not_associative :
    mulL5 (mulL5 ⟨1, by omega⟩ ⟨1, by omega⟩) ⟨2, by omega⟩ ≠
    mulL5 ⟨1, by omega⟩ (mulL5 ⟨1, by omega⟩ ⟨2, by omega⟩) := by
  decide

/-- **Corollary M2 (`L5_no_malcev_polymorphism`)**:
The 5-element loop `mulL5` admits NO Mal'cev polymorphism preserving its multiplication graph. -/
theorem L5_no_malcev_polymorphism :
    ∀ p : Fin 5 → Fin 5 → Fin 5 → Fin 5, IsMalcev p → ¬ PreservesMulGraph p mulL5 := by
  intro p hp hpres
  have hassoc := (malcev_loop_ledrappier_forces_abelian mulL5 0 mulL5_identity p hp hpres).2.2.1
  exact mulL5_not_associative (hassoc ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)

end LoopLedrappierCollapse

/-! ## Section 3 (M3): Non-Group, Non-Quasigroup 3-Symbol 2D Mal'cev SFT (`Rled`) & 1-Step vs. 2-Step Failure Boundary (`Rex`) -/

section RledAndRex

/-- Quotient projection `π₃ : Fin 3 → Bool` identifying `{0, 1} ↦ false` and `2 ↦ true`. -/
def pi3 (x : Fin 3) : Bool :=
  x.val == 2

/-- L-shaped 2D SFT local constraint on `Fin 3`: `π₃(x) ⊕ π₃(y) ⊕ π₃(z) = false` (14 allowed triples). -/
def Rled (x y z : Fin 3) : Bool :=
  !(xor (xor (pi3 x) (pi3 y)) (pi3 z))

/-- Congruence-inflation characterization of `Rled`: `Rled` is the exact pullback of the binary
Ledrappier constraint `a ⊕ b ⊕ c = false` along the 2-to-1 congruence map `pi3 : Fin 3 → Bool`. -/
theorem Rled_is_congruence_inflation (x y z : Fin 3) :
    Rled x y z = true ↔ xor (xor (pi3 x) (pi3 y)) (pi3 z) = false := by
  unfold Rled
  cases xor (xor (pi3 x) (pi3 y)) (pi3 z) <;> simp

/-- Explicit non-quasigroup Mal'cev polymorphism `pBlk` on `Fin 3` lifting `ℤ₂` affine Mal'cev
across `pi3`. -/
def pBlk (x y z : Fin 3) : Fin 3 :=
  if x == y then z
  else if y == z then x
  else if xor (xor (pi3 x) (pi3 y)) (pi3 z) then ⟨2, by omega⟩
  else if x.val < 2 && y.val < 2 && z.val < 2 then
    if (x.val + y.val + z.val) % 2 == 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  else y

/-- `pBlk` satisfies the Mal'cev identities on `Fin 3`. -/
theorem pBlk_is_malcev : IsMalcev pBlk := by
  intro x y
  revert x y
  decide

/-- `pBlk` fails the middle-argument cancellation (quasigroup) property:
`pBlk 0 1 2 = 2 = pBlk 0 0 2` even though `1 ≠ 0`. -/
theorem pBlk_not_quasigroup :
    pBlk ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
    pBlk ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ := by
  decide

/-- `pi3` is a homomorphism from `(Fin 3, pBlk)` onto `(Bool, xor ∘ xor)`. -/
theorem pi3_pBlk (x y z : Fin 3) :
    pi3 (pBlk x y z) = xor (xor (pi3 x) (pi3 y)) (pi3 z) := by
  revert x y z
  decide

/-- `pBlk` preserves the 2D L-shaped SFT constraint `Rled`. -/
theorem pBlk_preserves_Rled :
    ∀ x1 y1 z1 x2 y2 z2 x3 y3 z3 : Fin 3,
      Rled x1 y1 z1 = true → Rled x2 y2 z2 = true → Rled x3 y3 z3 = true →
      Rled (pBlk x1 x2 x3) (pBlk y1 y2 y3) (pBlk z1 z2 z3) = true := by
  intro x1 y1 z1 x2 y2 z2 x3 y3 z3 h1 h2 h3
  dsimp [Rled] at h1 h2 h3 ⊢
  rw [pi3_pBlk, pi3_pBlk, pi3_pBlk]
  revert h1 h2 h3
  generalize pi3 x1 = a1; generalize pi3 y1 = b1; generalize pi3 z1 = c1
  generalize pi3 x2 = a2; generalize pi3 y2 = b2; generalize pi3 z2 = c2
  generalize pi3 x3 = a3; generalize pi3 y3 = b3; generalize pi3 z3 = c3
  revert a1 b1 c1 a2 b2 c2 a3 b3 c3
  decide

/-- The `ℤ₃` affine Mal'cev operation `(x - y + z) mod 3` on `Fin 3`. -/
def pZ3 (x y z : Fin 3) : Fin 3 :=
  ⟨(x.val + 3 - y.val + z.val) % 3, Nat.mod_lt _ (by omega)⟩

/-- `Rled` is NOT preserved by the `ℤ₃` group Mal'cev operation `pZ3`:
`(1, 0, 1), (2, 0, 2), (1, 1, 0) ∈ Rled`, yet their `pZ3`-image `(0, 1, 2) ∉ Rled`. -/
theorem Rled_not_Z3_group_shift :
    Rled ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧
    Rled ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ = true ∧
    Rled ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ = true ∧
    Rled (pZ3 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩)
         (pZ3 ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩)
         (pZ3 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩) = false := by
  decide

/-- Valid 2-row strip with left boundary `L : Fin 2 → Fin 3`, hidden midpoint `h : Fin 1 → Fin 3`,
and right boundary `R : Fin 2 → Fin 3` glued by two `Rled` L-tiles. -/
def ValidStrip (L : Fin 2 → Fin 3) (h : Fin 1 → Fin 3) (R : Fin 2 → Fin 3) : Prop :=
  Rled (L ⟨0, by omega⟩) (h ⟨0, by omega⟩) (L ⟨1, by omega⟩) = true ∧
  Rled (h ⟨0, by omega⟩) (R ⟨0, by omega⟩) (R ⟨1, by omega⟩) = true

/-- `pBlk` preserves `ValidStrip` coordinatewise. -/
theorem pBlk_preserves_ValidStrip : PreservesValid pBlk ValidStrip := by
  intro L1 L2 L3 h1 h2 h3 R1 R2 R3 ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ ⟨ha3, hb3⟩
  exact ⟨pBlk_preserves_Rled _ _ _ _ _ _ _ _ _ ha1 ha2 ha3,
         pBlk_preserves_Rled _ _ _ _ _ _ _ _ _ hb1 hb2 hb3⟩

/-- **Main Theorem M3a (`Rled_strip_gluing_difunctional`)**:
The cross-midpoint gluing relation of `Rled` is strictly difunctional, deduced directly from
`malcev_gluing_is_difunctional`. -/
theorem Rled_strip_gluing_difunctional : IsDifunctional (Gluing ValidStrip) :=
  malcev_gluing_is_difunctional pBlk pBlk_is_malcev ValidStrip pBlk_preserves_ValidStrip

/-- Exact kernel-checked cardinalities (without `native_decide`): `|Rled| = 14` and `|Gled| = 41`. -/
theorem Rled_and_Gled_exact_counts :
    ((List.finRange 3).flatMap fun x =>
      (List.finRange 3).flatMap fun y =>
        (List.finRange 3).filter fun z => Rled x y z).length = 14 ∧
    ((List.finRange 3).flatMap fun x00 =>
      (List.finRange 3).flatMap fun x01 =>
        (List.finRange 3).flatMap fun x20 =>
          (List.finRange 3).filter fun x11 =>
            (List.finRange 3).any fun m => Rled x00 m x01 && Rled m x20 x11).length = 41 := by
  decide

/-- 1-step transition relation of the 2-block presentation of the Golden Mean shift on `Fin 3`
(`0 = "10"`, `1 = "00"`, `2 = "01"`). -/
def Rex (x y : Fin 3) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 0 ∧ y.val = 2) ∨
  (x.val = 1 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 2) ∨
  (x.val = 2 ∧ y.val = 0)

/-- `Rex` is difunctional at 1 step. -/
theorem Rex_1step_difunctional : IsDifunctional Rex := by
  intro u u' v v' h1 h2 h3
  dsimp [Rex] at h1 h2 h3 ⊢
  omega

/-- `Rex` fails difunctionality at 2 steps (`RelComp Rex`):
`2 → 0 → 1`, `0 → 1 → 1`, and `0 → 2 → 0` hold, yet there is no 2-step path `2 → m → 0`. -/
theorem Rex_2step_not_difunctional : ¬ IsDifunctional (RelComp Rex) := by
  intro hdif
  have h1 : RelComp Rex ⟨2, by omega⟩ ⟨1, by omega⟩ :=
    ⟨⟨0, by omega⟩, by dsimp [Rex]; omega, by dsimp [Rex]; omega⟩
  have h2 : RelComp Rex ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    ⟨⟨1, by omega⟩, by dsimp [Rex]; omega, by dsimp [Rex]; omega⟩
  have h3 : RelComp Rex ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    ⟨⟨2, by omega⟩, by dsimp [Rex]; omega, by dsimp [Rex]; omega⟩
  rcases hdif ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ h1 h2 h3 with ⟨m, hm1, hm2⟩
  dsimp [Rex] at hm1 hm2
  omega

/-- **Main Theorem M3b (`Rex_no_malcev_polymorphism`)**:
Although `Rex` is 1-step difunctional, it admits NO Mal'cev polymorphism whatsoever, because
2-step difunctionality fails. -/
theorem Rex_no_malcev_polymorphism :
    ∀ p : Fin 3 → Fin 3 → Fin 3 → Fin 3, IsMalcev p → ¬ PreservesRel2 p Rex := by
  intro p hp hpres
  exact Rex_2step_not_difunctional (malcev_preserves_rel2_comp_difunctional p hp Rex hpres)

end RledAndRex

/-! ## Section 4 (M4): Automatic SFT Main Theorem for Arbitrary 1D Mal'cev Subshifts -/

section AutomaticSFT

/-- Bi-infinite 1D configuration `ℤ → Fin k` over a finite alphabet of size `k`. -/
abbrev Conf (k : ℕ) := ℤ → Fin k

/-- Left shift of a configuration `x` by `t : ℤ`: `(shiftBy t x) n = x (n + t)`. -/
def shiftBy {k : ℕ} (t : ℤ) (x : Conf k) : Conf k :=
  fun n => x (n + t)

/-- A closed shift-invariant 1D subshift `X ⊆ (Fin k)^ℤ` (Lind–Marcus 1995, Ch. 1 & Ch. 6):
1. Shift invariance: `x ∈ X → shiftBy t x ∈ X` for all `t : ℤ`;
2. Closure in the product topology: if every finite contiguous factor `x[a .. a + L - 1]` occurs
   in some `y ∈ X`, then `x ∈ X`. -/
structure IsSubshift1D {k : ℕ} (X : Conf k → Prop) : Prop where
  shift_inv : ∀ (x : Conf k) (t : ℤ), X x → X (shiftBy t x)
  closed : ∀ (x : Conf k),
    (∀ (a : ℤ) (L : ℕ), ∃ y : Conf k, X y ∧ ∀ i : Fin L, y (a + (i.val : ℤ)) = x (a + (i.val : ℤ))) →
    X x

/-- Coordinatewise polymorphism preservation of a 1D subshift `X`. -/
def PreservesSubshift1D {k : ℕ} (m : Fin k → Fin k → Fin k → Fin k) (X : Conf k → Prop) : Prop :=
  ∀ x y z : Conf k, X x → X y → X z → X (fun n => m (x n) (y n) (z n))

/-- A 1D subshift `X` is a **subshift of finite type (SFT) of memory `N₀`** (window length `N₀ + 1`;
Lind–Marcus 1995, Def. 2.1.1) if every configuration whose length-`(N₀ + 1)` windows all occur in
`X` belongs to `X`. -/
def IsSFTMemory {k : ℕ} (X : Conf k → Prop) (N₀ : ℕ) : Prop :=
  ∀ x : Conf k,
    (∀ t : ℤ, ∃ y : Conf k, X y ∧ ∀ i : Fin (N₀ + 1), y (t + (i.val : ℤ)) = x (t + (i.val : ℤ))) →
    X x

/-- Finite word of length `L` over `Fin k`. -/
abbrev Word (k L : ℕ) := Fin L → Fin k

/-- Language membership `w ∈ L_L(X)`: `w` occurs at positions `0 .. L - 1` of some `y ∈ X`. -/
def InLang {k : ℕ} (X : Conf k → Prop) (L : ℕ) (w : Word k L) : Prop :=
  ∃ y : Conf k, X y ∧ ∀ i : Fin L, y (i.val : ℤ) = w i

/-- One-letter right follower relation: `a ∈ F_n(w)` iff the word `w · a` occurs in `X`. -/
def Follow {k : ℕ} (X : Conf k → Prop) (n : ℕ) (w : Word k n) (a : Fin k) : Prop :=
  ∃ y : Conf k, X y ∧ (∀ i : Fin n, y (i.val : ℤ) = w i) ∧ y (n : ℤ) = a

/-- Length-`m` suffix of a length-`n` word (`m ≤ n`). -/
def suffixWord {k m n : ℕ} (h : m ≤ n) (w : Word k n) : Word k m :=
  fun i => w ⟨n - m + i.val, by omega⟩

/-- Follower-set co-occurrence relation at memory `n`: symbols `a` and `b` share a common
length-`n` left context `w` in `X`. -/
def EqFollow {k : ℕ} (X : Conf k → Prop) (n : ℕ) (a b : Fin k) : Prop :=
  ∃ w : Word k n, Follow X n w a ∧ Follow X n w b

/-- **Key Lemma M4 (`follower_difunctional`)**:
Under any Mal'cev polymorphism `m` preserving `X`, the length-`n` follower relation `Follow X n`
is difunctional: if two length-`n` words `u, v` share ONE follower `a`, they have the EXACT SAME
follower set. -/
theorem follower_difunctional {k : ℕ} {X : Conf k → Prop} {m : Fin k → Fin k → Fin k → Fin k}
    (hm : IsMalcev m) (hpres : PreservesSubshift1D m X)
    (n : ℕ) (u v : Word k n) (a b : Fin k)
    (hua : Follow X n u a) (hva : Follow X n v a) (hvb : Follow X n v b) :
    Follow X n u b := by
  rcases hua with ⟨y1, hy1X, hy1u, hy1a⟩
  rcases hva with ⟨y2, hy2X, hy2v, hy2a⟩
  rcases hvb with ⟨y3, hy3X, hy3v, hy3b⟩
  refine ⟨fun t => m (y1 t) (y2 t) (y3 t), hpres y1 y2 y3 hy1X hy2X hy3X, ?_, ?_⟩
  · intro i
    dsimp only
    rw [hy1u i, hy2v i, hy3v i, (hm (u i) (v i)).2]
  · dsimp only
    rw [hy1a, hy2a, hy3b, (hm a b).1]

/-- Key supporting lemma: every follower of a word `w` is also a follower of any suffix of `w`. -/
lemma follow_suffix {k : ℕ} {X : Conf k → Prop} (hX : IsSubshift1D X)
    {m n : ℕ} (hle : m ≤ n) (w : Word k n) (a : Fin k)
    (hf : Follow X n w a) : Follow X m (suffixWord hle w) a := by
  rcases hf with ⟨y, hyX, hyw, hya⟩
  refine ⟨shiftBy ((n - m : ℕ) : ℤ) y, hX.shift_inv y _ hyX, ?_, ?_⟩
  · intro i
    dsimp only [shiftBy, suffixWord]
    have heq : (i.val : ℤ) + ((n - m : ℕ) : ℤ) = ((n - m + i.val : ℕ) : ℤ) := by omega
    rw [heq]
    exact hyw ⟨n - m + i.val, by omega⟩
  · dsimp only [shiftBy]
    have heq : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [heq]
    exact hya

/-- Key supporting lemma: the co-occurrence relation `EqFollow X n` refines (shrinks) as `n` grows. -/
lemma eqFollow_anti {k : ℕ} {X : Conf k → Prop} (hX : IsSubshift1D X)
    {m n : ℕ} (hle : m ≤ n) {a b : Fin k} (h : EqFollow X n a b) : EqFollow X m a b := by
  rcases h with ⟨w, hwa, hwb⟩
  exact ⟨suffixWord hle w, follow_suffix hX hle w a hwa, follow_suffix hX hle w b hwb⟩

/-- Key supporting lemma: every antitone sequence `f : ℕ → ℕ` eventually stabilizes. -/
lemma nat_antitone_stabilizes (f : ℕ → ℕ) (hanti : ∀ m n, m ≤ n → f n ≤ f m) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → f n = f N₀ := by
  suffices ∀ B : ℕ, (∃ N, f N ≤ B) → ∃ N₀, ∀ n, N₀ ≤ n → f n = f N₀ from
    this (f 0) ⟨0, le_rfl⟩
  intro B
  induction B with
  | zero =>
    rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have := hanti N n hn
    omega
  | succ b ih =>
    rintro ⟨N, hN⟩
    by_cases hdrop : ∃ n, N ≤ n ∧ f n ≤ b
    · rcases hdrop with ⟨n, _, hnb⟩
      exact ih ⟨n, hnb⟩
    · refine ⟨N, fun n hn => ?_⟩
      have hle := hanti N n hn
      have hgt : ¬ (f n ≤ b) := fun h => hdrop ⟨n, hn, h⟩
      omega

/-- **Main Theorem M4 (`malcev_1d_subshift_is_sft`) — Automatic SFT Theorem**:
For EVERY finite alphabet `Fin k`, EVERY closed shift-invariant 1D subshift `X ⊆ (Fin k)^ℤ`
preserved coordinatewise by ANY Mal'cev operation `m` is automatically a subshift of finite type
of some finite memory `N₀` (proved without compactness, via `Finset.card` stabilization of the
descending co-occurrence chain `EqFollow X n`). -/
theorem malcev_1d_subshift_is_sft {k : ℕ} (X : Conf k → Prop) (hX : IsSubshift1D X)
    (m : Fin k → Fin k → Fin k → Fin k) (hm : IsMalcev m) (hpres : PreservesSubshift1D m X) :
    ∃ N₀ : ℕ, IsSFTMemory X N₀ := by
  let S : ℕ → Finset (Fin k × Fin k) := fun n =>
    Finset.univ.filter (fun p : Fin k × Fin k => EqFollow X n p.1 p.2)
  have hS_anti : ∀ n1 n2, n1 ≤ n2 → S n2 ⊆ S n1 := by
    intro n1 n2 hle p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact eqFollow_anti hX hle hp
  have hcard_anti : ∀ n1 n2, n1 ≤ n2 → (S n2).card ≤ (S n1).card :=
    fun n1 n2 hle => Finset.card_le_card (hS_anti n1 n2 hle)
  rcases nat_antitone_stabilizes (fun n => (S n).card) hcard_anti with ⟨N₀, hstab⟩
  have heq_stab : ∀ n, N₀ ≤ n → ∀ a b : Fin k, EqFollow X N₀ a b → EqFollow X n a b := by
    intro n hn a b hN0
    have hEqS : S n = S N₀ := Finset.eq_of_subset_of_card_le (hS_anti N₀ n hn) (hstab n hn).ge
    have hmem : (a, b) ∈ S N₀ := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hN0
    rw [← hEqS] at hmem
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  -- Core extension step: once `EqFollow` stabilizes at `N₀`, every legal word `w` of length `n ≥ N₀`
  -- has the exact same follower set as its length-`N₀` suffix!
  have hext : ∀ n (hn : N₀ ≤ n) (w : Word k n) (b : Fin k),
      InLang X n w → Follow X N₀ (suffixWord hn w) b → Follow X n w b := by
    intro n hn w b hwin hfb
    rcases hwin with ⟨y, hyX, hyw⟩
    let a : Fin k := y (n : ℤ)
    have hwa : Follow X n w a := ⟨y, hyX, hyw, rfl⟩
    have hua : Follow X N₀ (suffixWord hn w) a := follow_suffix hX hn w a hwa
    have heqN0 : EqFollow X N₀ a b := ⟨suffixWord hn w, hua, hfb⟩
    rcases heq_stab n hn a b heqN0 with ⟨w', hw'a, hw'b⟩
    exact follower_difunctional hm hpres n w w' a b hwa hw'a hw'b
  refine ⟨N₀, fun x hloc => ?_⟩
  apply hX.closed x
  intro a L
  induction L with
  | zero =>
    rcases hloc a with ⟨y, hyX, _⟩
    exact ⟨y, hyX, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | succ n ih =>
    by_cases hle : n + 1 ≤ N₀ + 1
    · rcases hloc a with ⟨y, hyX, hy⟩
      exact ⟨y, hyX, fun i => hy ⟨i.val, by omega⟩⟩
    · have hn : N₀ ≤ n := by omega
      rcases ih with ⟨y0, hy0X, hy0⟩
      let w : Word k n := fun i => x (a + (i.val : ℤ))
      have hwin : InLang X n w := by
        refine ⟨shiftBy a y0, hX.shift_inv y0 a hy0X, fun i => ?_⟩
        dsimp only [shiftBy, w]
        have heq : (i.val : ℤ) + a = a + (i.val : ℤ) := by omega
        rw [heq]; exact hy0 i
      rcases hloc (a + ((n - N₀ : ℕ) : ℤ)) with ⟨yl, hylX, hyl⟩
      have hfb : Follow X N₀ (suffixWord hn w) (x (a + (n : ℤ))) := by
        refine ⟨shiftBy (a + ((n - N₀ : ℕ) : ℤ)) yl, hX.shift_inv yl _ hylX, ?_, ?_⟩
        · intro i
          dsimp only [shiftBy, suffixWord, w]
          have h1 : (i.val : ℤ) + (a + ((n - N₀ : ℕ) : ℤ)) =
                    (a + ((n - N₀ : ℕ) : ℤ)) + (i.val : ℤ) := by omega
          rw [h1, hyl ⟨i.val, by omega⟩]
          congr 1; dsimp only; omega
        · dsimp only [shiftBy]
          have h1 : (N₀ : ℤ) + (a + ((n - N₀ : ℕ) : ℤ)) =
                    (a + ((n - N₀ : ℕ) : ℤ)) + (N₀ : ℤ) := by omega
          have h2 : (a + ((n - N₀ : ℕ) : ℤ)) + (N₀ : ℤ) = a + (n : ℤ) := by omega
          rw [h1, hyl ⟨N₀, by omega⟩, h2]
      rcases hext n hn w (x (a + (n : ℤ))) hwin hfb with ⟨y1, hy1X, hy1w, hy1n⟩
      refine ⟨shiftBy (-a) y1, hX.shift_inv y1 (-a) hy1X, fun i => ?_⟩
      dsimp only [shiftBy]
      have hidx : a + (i.val : ℤ) + -a = (i.val : ℤ) := by omega
      rw [hidx]
      by_cases hi : i.val < n
      · exact hy1w ⟨i.val, hi⟩
      · have hieq : i.val = n := by omega
        rw [hieq]; exact hy1n

end AutomaticSFT

/-! ## Section 5 (M5): Pure Relational Equivalence & Finite Semigroup Idempotent Lemmas -/

section RelationalAndSemigroupLemmas

/-- **Main Lemma M5a (`serial_transitive_difunctional_is_equiv`)**:
On ANY type `V` (finite or infinite!), every left-serial, right-serial, transitive, difunctional
binary relation `R` is automatically reflexive and symmetric (hence an equivalence relation;
cf. Riguet 1948, Schmidt–Ströhlein 1993). -/
theorem serial_transitive_difunctional_is_equiv {V : Type u} (R : V → V → Prop)
    (hleft : ∀ x, ∃ y, R x y) (hright : ∀ x, ∃ a, R a x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdif : IsDifunctional R) :
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x) := by
  have hrefl : ∀ x, R x x := by
    intro x
    rcases hright x with ⟨a, hax⟩
    rcases hleft x with ⟨y, hxy⟩
    exact hdif x a y x hxy (htrans a x y hax hxy) hax
  refine ⟨hrefl, fun x y hxy => ?_⟩
  exact hdif y x y x (hrefl y) hxy (hrefl x)

/-- Mathlib `Equivalence` packaging of `serial_transitive_difunctional_is_equiv`. -/
theorem serial_transitive_difunctional_equivalence {V : Type u} (R : V → V → Prop)
    (hleft : ∀ x, ∃ y, R x y) (hright : ∀ x, ∃ a, R a x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hdif : IsDifunctional R) :
    Equivalence R :=
  let h := serial_transitive_difunctional_is_equiv R hleft hright htrans hdif
  ⟨h.1, @h.2, @htrans⟩

/-- `n`-fold relational power `E^n` of a binary relation `E : V → V → Prop`. -/
def relPow {V : Type u} (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, relPow E n u w ∧ E w v

/-- Key supporting lemma: relational powers satisfy `E^(a + b) = E^a ∘ E^b`. -/
lemma relPow_add {V : Type u} (E : V → V → Prop) (a b : ℕ) (u v : V) :
    relPow E (a + b) u v ↔ ∃ w, relPow E a u w ∧ relPow E b w v := by
  induction b generalizing v with
  | zero =>
    constructor
    · intro h; exact ⟨v, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  | succ t ih =>
    have h1 : a + (t + 1) = (a + t) + 1 := by omega
    rw [h1]
    constructor
    · rintro ⟨z, hz, hzv⟩
      rcases (ih z).mp hz with ⟨w, huw, hwz⟩
      exact ⟨w, huw, ⟨z, hwz, hzv⟩⟩
    · rintro ⟨w, huw, ⟨z, hwz, hzv⟩⟩
      exact ⟨z, (ih z).mpr ⟨w, huw, hwz⟩, hzv⟩

/-- Key supporting lemma: `relPow E n u v` unpacks to an explicit `n`-step path from `u` to `v`. -/
lemma relPow_exists_path {V : Type u} (E : V → V → Prop) :
    ∀ (n : ℕ) (u v : V), relPow E n u v →
      ∃ path : ℕ → V, path 0 = u ∧ path n = v ∧ ∀ j, j < n → E (path j) (path (j + 1))
  | 0, u, v, h => by
    subst h
    exact ⟨fun _ => u, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, u, v, ⟨w, hnw, hwv⟩ => by
    rcases relPow_exists_path E n u w hnw with ⟨p0, hp0, hpn, hstep⟩
    refine ⟨fun j => if j ≤ n then p0 j else v, ?_, ?_, ?_⟩
    · simp [hp0]
    · have : ¬ (n + 1 ≤ n) := by omega
      simp [this]
    · intro j hj
      by_cases hlt : j < n
      · have h1 : j ≤ n := by omega
        have h2 : j + 1 ≤ n := by omega
        simp [h1, h2]
        exact hstep j hlt
      · have heq : j = n := by omega
        have h1 : j ≤ n := by omega
        have h2 : ¬ (j + 1 ≤ n) := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [heq, hpn]
        exact hwv

/-- **Main Lemma M5b (`finite_semigroup_has_idempotent`)**:
For ANY finite type `V` (`[Fintype V]`) and ANY binary relation `E : V → V → Prop`, the finite
semigroup `{E^n : n ≥ 1}` under relational composition contains a positive idempotent power
`p ≥ 1` satisfying `E^(p + p) = E^p` (hence `E^p` is transitive!). Proved cleanly via Mathlib's
infinite pigeonhole principle `Finite.exists_ne_map_eq_of_infinite`. -/
theorem finite_semigroup_has_idempotent {V : Type u} [Fintype V] (E : V → V → Prop) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ u v : V, relPow E (p + p) u v ↔ relPow E p u v := by
  let enc : ℕ → (V × V → Bool) := fun n pair => decide (relPow E (n + 1) pair.1 pair.2)
  rcases Finite.exists_ne_map_eq_of_infinite enc with ⟨a0, b0, hne, henc⟩
  have hordered : ∃ a b : ℕ, a < b ∧ enc a = enc b := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a0, b0, hlt, henc⟩
    · exact ⟨b0, a0, hgt, henc.symm⟩
  rcases hordered with ⟨a, b, hab, heq_enc⟩
  have hrel_eq : ∀ u v : V, relPow E (a + 1) u v ↔ relPow E (b + 1) u v := by
    intro u v
    have hval := congrFun heq_enc (u, v)
    dsimp only [enc] at hval
    constructor
    · intro h
      have ht : decide (relPow E (a + 1) u v) = true := decide_eq_true h
      rw [hval] at ht
      exact of_decide_eq_true ht
    · intro h
      have ht : decide (relPow E (b + 1) u v) = true := decide_eq_true h
      rw [← hval] at ht
      exact of_decide_eq_true ht
  let i : ℕ := a + 1
  let d : ℕ := b - a
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  have hstep_d : ∀ t, i ≤ t → ∀ u v : V, relPow E (t + d) u v ↔ relPow E t u v := by
    intro t ht u v
    have hsplit1 : t + d = (b + 1) + (t - i) := by dsimp only [i, d]; omega
    have hsplit2 : t = (a + 1) + (t - i) := by dsimp only [i]; omega
    have h1 : relPow E (t + d) u v ↔ ∃ w, relPow E (b + 1) u w ∧ relPow E (t - i) w v := by
      rw [← relPow_add, ← hsplit1]
    have h2 : relPow E t u v ↔ ∃ w, relPow E (a + 1) u w ∧ relPow E (t - i) w v := by
      rw [← relPow_add, ← hsplit2]
    rw [h1, h2]
    constructor
    · rintro ⟨w, hw1, hw2⟩; exact ⟨w, (hrel_eq u w).mpr hw1, hw2⟩
    · rintro ⟨w, hw1, hw2⟩; exact ⟨w, (hrel_eq u w).mp hw1, hw2⟩
  have hmult_d : ∀ q t, i ≤ t → ∀ u v : V, relPow E (t + q * d) u v ↔ relPow E t u v := by
    intro q
    induction q with
    | zero => intro t _ u v; simp
    | succ r ih =>
      intro t ht u v
      have h1 : t + (r + 1) * d = (t + r * d) + d := by ring
      rw [h1, hstep_d (t + r * d) (by omega), ih t ht]
  let p : ℕ := i * d
  have hp_pos : 1 ≤ p := Nat.mul_pos (by dsimp only [i]; omega) hd_pos
  have hp_ge_i : i ≤ p := Nat.le_mul_of_pos_right i hd_pos
  exact ⟨p, hp_pos, fun u v => hmult_d i p hp_ge_i u v⟩

end RelationalAndSemigroupLemmas

/-! ## Section 6 (M6): Automatic Dense Periodic Points Main Theorem -/

section DensePeriodicPoints

/-- A 1D configuration `x : Conf k` is **periodic** with period `P ≥ 1` if `x (n + P) = x n`
for all `n : ℤ`. -/
def IsPeriodicConf {k : ℕ} (x : Conf k) (P : ℕ) : Prop :=
  1 ≤ P ∧ ∀ n : ℤ, x (n + (P : ℤ)) = x n

/-- **Main Theorem M6 (`malcev_1d_dense_periodic_points`) — Dense Periodic Points for ALL 1D Mal'cev Subshifts**:
For EVERY finite alphabet `Fin k` and EVERY closed shift-invariant 1D subshift `X ⊆ (Fin k)^ℤ`
admitting ANY Mal'cev polymorphism `m` (requiring NO group, NO quasigroup, and NO unishift
hypothesis): EVERY legal finite word `w ∈ L_L(X)` of arbitrary length `L` extends to a globally
valid periodic configuration `x ∈ X` of period `P ≥ 1` matching `w` on `0 .. L - 1`! -/
theorem malcev_1d_dense_periodic_points {k : ℕ} (X : Conf k → Prop) (hX : IsSubshift1D X)
    (m : Fin k → Fin k → Fin k → Fin k) (hm : IsMalcev m) (hpres : PreservesSubshift1D m X) :
    ∀ (L : ℕ) (w : Word k L), InLang X L w →
      ∃ (x : Conf k) (P : ℕ), X x ∧ IsPeriodicConf x P ∧ ∀ i : Fin L, x (i.val : ℤ) = w i := by
  rcases malcev_1d_subshift_is_sft X hX m hm hpres with ⟨N₀, hsft⟩
  -- Upgrade memory to `M := N₀ + 1 ≥ 1` so every Rauzy block has length at least 1.
  let M : ℕ := N₀ + 1
  have hsftM : IsSFTMemory X M := by
    intro x hloc
    apply hsft x
    intro t
    rcases hloc t with ⟨y, hyX, hy⟩
    exact ⟨y, hyX, fun i => hy ⟨i.val, by dsimp only [M]; omega⟩⟩
  -- Rauzy 1-step transition relation `E` directly on the finite type `Word k M = Fin M → Fin k`!
  let E : Word k M → Word k M → Prop := fun u v =>
    ∃ y : Conf k, X y ∧
      (∀ i : Fin M, y (i.val : ℤ) = u i) ∧
      (∀ i : Fin M, y ((i.val : ℤ) + 1) = v i)
  let mW : Word k M → Word k M → Word k M → Word k M := lift3 m
  have hmW : IsMalcev mW := fun u v => ⟨lift3_malcev_left hm u v, lift3_malcev_right hm u v⟩
  have hE_pres : PreservesRel2 mW E := by
    rintro u1 u2 u3 v1 v2 v3 ⟨y1, hy1X, hy1a, hy1b⟩ ⟨y2, hy2X, hy2a, hy2b⟩ ⟨y3, hy3X, hy3a, hy3b⟩
    refine ⟨fun t => m (y1 t) (y2 t) (y3 t), hpres y1 y2 y3 hy1X hy2X hy3X, ?_, ?_⟩
    · intro i; dsimp only [mW, lift3]; rw [hy1a i, hy2a i, hy3a i]
    · intro i; dsimp only [mW, lift3]; rw [hy1b i, hy2b i, hy3b i]
  have hpow_pres : ∀ n, PreservesRel2 mW (relPow E n) := by
    intro n
    induction n with
    | zero =>
      rintro a1 a2 a3 b1 b2 b3 rfl rfl rfl; rfl
    | succ r ih =>
      rintro a1 a2 a3 b1 b2 b3 ⟨w1, h1a, h1b⟩ ⟨w2, h2a, h2b⟩ ⟨w3, h3a, h3b⟩
      exact ⟨mW w1 w2 w3, ih _ _ _ _ _ _ h1a h2a h3a, hE_pres _ _ _ _ _ _ h1b h2b h3b⟩
  have hpow_dif : ∀ n, IsDifunctional (relPow E n) := by
    intro n x x' y y' hxy hx'y hx'y'
    have h := hpow_pres n x x' x' y y y' hxy hx'y hx'y'
    rw [(hmW x x').2, (hmW y y').1] at h
    exact h
  -- By Lemma M5b (`finite_semigroup_has_idempotent`), `E` has a positive idempotent power `p ≥ 1`!
  rcases finite_semigroup_has_idempotent E with ⟨p, hp_pos, hp_idem⟩
  -- Every valid configuration `y ∈ X` generates a `t`-step path in `E` between its length-`M` blocks.
  have hblock_path : ∀ (y : Conf k), X y → ∀ (s : ℤ) (t : ℕ),
      relPow E t (fun i : Fin M => y (s + (i.val : ℤ)))
                 (fun i : Fin M => y (s + (t : ℤ) + (i.val : ℤ))) := by
    intro y hyX s t
    induction t with
    | zero =>
      simp only [relPow, Nat.cast_zero, add_zero]
    | succ r ih =>
      refine ⟨fun i : Fin M => y (s + (r : ℤ) + (i.val : ℤ)), ih, ?_⟩
      refine ⟨shiftBy (s + (r : ℤ)) y, hX.shift_inv y _ hyX, ?_, ?_⟩
      · intro i; dsimp only [shiftBy]; congr 1; omega
      · intro i; dsimp only [shiftBy]; congr 1; omega
  -- Restrict `E^p` to the subtype `V` of legal length-`M` words, where it is left- & right-serial!
  let V := { u : Word k M // InLang X M u }
  let R : V → V → Prop := fun u v => relPow E p u.val v.val
  have hR_left : ∀ u : V, ∃ v : V, R u v := by
    rintro ⟨u, ⟨y, hyX, hyu⟩⟩
    let v : Word k M := fun i => y ((p : ℤ) + (i.val : ℤ))
    have hv_val : InLang X M v := by
      refine ⟨shiftBy (p : ℤ) y, hX.shift_inv y _ hyX, fun i => ?_⟩
      dsimp only [v, shiftBy]; congr 1; omega
    have hu_eq : (fun i : Fin M => y (0 + (i.val : ℤ))) = u := by
      funext i; simp [hyu i]
    have hv_eq : (fun i : Fin M => y (0 + (p : ℤ) + (i.val : ℤ))) = v := by
      funext i; simp [v]
    have hrel := hblock_path y hyX 0 p
    rw [hu_eq, hv_eq] at hrel
    exact ⟨⟨v, hv_val⟩, hrel⟩
  have hR_right : ∀ u : V, ∃ a : V, R a u := by
    rintro ⟨u, ⟨y, hyX, hyu⟩⟩
    let a : Word k M := fun i => y (-(p : ℤ) + (i.val : ℤ))
    have ha_val : InLang X M a := by
      refine ⟨shiftBy (-(p : ℤ)) y, hX.shift_inv y _ hyX, fun i => ?_⟩
      dsimp only [a, shiftBy]; congr 1; omega
    have hu_eq : (fun i : Fin M => y (-(p : ℤ) + (p : ℤ) + (i.val : ℤ))) = u := by
      funext i
      have h0 : -(p : ℤ) + (p : ℤ) + (i.val : ℤ) = (i.val : ℤ) := by omega
      rw [h0, hyu i]
    have hrel := hblock_path y hyX (-(p : ℤ)) p
    rw [hu_eq] at hrel
    exact ⟨⟨a, ha_val⟩, hrel⟩
  have hR_trans : ∀ u v w : V, R u v → R v w → R u w := by
    intro u v w huv hvw
    exact (hp_idem u.val w.val).mp ((relPow_add E p p u.val w.val).mpr ⟨v.val, huv, hvw⟩)
  have hR_dif : IsDifunctional R := fun x x' y y' h1 h2 h3 =>
    hpow_dif p x.val x'.val y.val y'.val h1 h2 h3
  -- By Lemma M5a (`serial_transitive_difunctional_is_equiv`), `E^p` is symmetric on legal blocks!
  have hR_symm := (serial_transitive_difunctional_is_equiv R hR_left hR_right hR_trans hR_dif).2
  have hmult_p : ∀ q, 1 ≤ q → ∀ u v, relPow E (q * p) u v ↔ relPow E p u v := by
    intro q hq
    induction q with
    | zero => omega
    | succ r ih =>
      intro u v
      cases r with
      | zero => simp
      | succ s =>
        have hsplit : (s + 2) * p = (s + 1) * p + p := by ring
        rw [hsplit, relPow_add]
        constructor
        · rintro ⟨w, hw1, hw2⟩
          exact (hp_idem u v).mp ((relPow_add E p p u v).mpr ⟨w, (ih (by omega) u w).mp hw1, hw2⟩)
        · intro h
          rcases (relPow_add E p p u v).mp ((hp_idem u v).mpr h) with ⟨w, hw1, hw2⟩
          exact ⟨w, (ih (by omega) u w).mpr hw1, hw2⟩
  -- Take ANY legal word `w : Word k L` witnessed by `y ∈ X` and close it into a cycle of period `P = q*p + p`!
  intro L w ⟨y, hyX, hyw⟩
  let q : ℕ := L / p + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hqp_ge_L : L ≤ q * p := by
    dsimp only [q]
    have hmod := Nat.div_add_mod L p
    have hlt : L % p < p := Nat.mod_lt L hp_pos
    have hmul : (L / p + 1) * p = p * (L / p) + p := by ring
    omega
  let u0 : Word k M := fun i => y (0 + (i.val : ℤ))
  let z0 : Word k M := fun i => y (0 + ((q * p : ℕ) : ℤ) + (i.val : ℤ))
  have hu0_val : InLang X M u0 := ⟨y, hyX, fun i => by simp [u0]⟩
  have hz0_val : InLang X M z0 := by
    refine ⟨shiftBy ((q * p : ℕ) : ℤ) y, hX.shift_inv y _ hyX, fun i => ?_⟩
    dsimp only [z0, shiftBy]; congr 1; omega
  have hpath_fwd : relPow E p u0 z0 :=
    (hmult_p q hq_pos u0 z0).mp (hblock_path y hyX 0 (q * p))
  have hpath_back : relPow E p z0 u0 := hR_symm ⟨u0, hu0_val⟩ ⟨z0, hz0_val⟩ hpath_fwd
  rcases relPow_exists_path E p z0 u0 hpath_back with ⟨back, hback0, hbackp, hback_step⟩
  let P : ℕ := q * p + p
  have hP_pos : 1 ≤ P := by dsimp only [P]; omega
  let B : ℤ → Word k M := fun n =>
    let r := (n % (P : ℤ)).toNat
    if r < q * p then (fun i : Fin M => y ((r : ℤ) + (i.val : ℤ))) else back (r - q * p)
  have hB_per : ∀ n : ℤ, B (n + (P : ℤ)) = B n := by
    intro n
    dsimp only [B]
    rw [Int.add_emod_right n (P : ℤ)]
  have hB_edge : ∀ n : ℤ, E (B n) (B (n + 1)) := by
    intro n
    have hP_int : (0 : ℤ) < (P : ℤ) := by omega
    let r : ℕ := (n % (P : ℤ)).toNat
    have hr_lt : r < P := by
      have h1 : 0 ≤ n % (P : ℤ) := Int.emod_nonneg n (by omega)
      have h2 : n % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos n hP_int
      dsimp only [r]; omega
    have hmod_r : n % (P : ℤ) = (r : ℤ) := by
      have h1 : 0 ≤ n % (P : ℤ) := Int.emod_nonneg n (by omega)
      dsimp only [r]; omega
    have hr_next : ((n + 1) % (P : ℤ)).toNat = if r + 1 < P then r + 1 else 0 := by
      have hstep : (n + 1) % (P : ℤ) = ((r : ℤ) + 1) % (P : ℤ) := by
        have hr_mod : (r : ℤ) % (P : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [Int.add_emod n 1, hmod_r, Int.add_emod (r : ℤ) 1, hr_mod]
      rw [hstep]
      by_cases hlt : r + 1 < P
      · simp only [hlt, ↓reduceIte]
        have h1 : ((r : ℤ) + 1) % (P : ℤ) = (r : ℤ) + 1 :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]; omega
      · simp only [hlt, ↓reduceIte]
        have h1 : (r : ℤ) + 1 = (P : ℤ) := by omega
        rw [h1, Int.emod_self]; omega
    have hBn : B n = if r < q * p then (fun i : Fin M => y ((r : ℤ) + (i.val : ℤ))) else back (r - q * p) := rfl
    have hBn1 : B (n + 1) =
        if (if r + 1 < P then r + 1 else 0) < q * p
        then (fun i : Fin M => y ((((if r + 1 < P then r + 1 else 0) : ℕ) : ℤ) + (i.val : ℤ)))
        else back ((if r + 1 < P then r + 1 else 0) - q * p) := by
      dsimp only [B]; rw [hr_next]
    rw [hBn, hBn1]
    by_cases h1 : r + 1 < q * p
    · have h1a : r < q * p := by omega
      have h1b : r + 1 < P := by dsimp only [P]; omega
      simp only [h1a, h1b, h1, ↓reduceIte]
      refine ⟨shiftBy (r : ℤ) y, hX.shift_inv y _ hyX, ?_, ?_⟩
      · intro i; dsimp only [shiftBy]; congr 1; omega
      · intro i; dsimp only [shiftBy]; congr 1; omega
    · by_cases h2 : r < q * p
      · have hreq : r + 1 = q * p := by omega
        have h1b : r + 1 < P := by dsimp only [P]; omega
        simp only [h2, h1b, h1, ↓reduceIte]
        have hsub0 : r + 1 - q * p = 0 := by omega
        rw [hsub0, hback0]
        refine ⟨shiftBy (r : ℤ) y, hX.shift_inv y _ hyX, ?_, ?_⟩
        · intro i; dsimp only [shiftBy]; congr 1; omega
        · intro i; dsimp only [shiftBy, z0]; congr 1; omega
      · by_cases h3 : r + 1 < P
        · have hnot : ¬ (r + 1 < q * p) := by omega
          simp only [h2, h3, hnot, ↓reduceIte]
          have hj : r - q * p < p := by dsimp only [P] at h3; omega
          have hnext : r + 1 - q * p = (r - q * p) + 1 := by omega
          rw [hnext]
          exact hback_step (r - q * p) hj
        · have hreq : r + 1 = P := by omega
          have h0lt : 0 < q * p := Nat.mul_pos hq_pos hp_pos
          simp only [h2, h3, h0lt, ↓reduceIte]
          have hj : r - q * p = p - 1 := by dsimp only [P] at hreq; omega
          have hstep := hback_step (p - 1) (by omega)
          have hp_eq : p - 1 + 1 = p := by omega
          rw [hp_eq, hbackp] at hstep
          rw [hj]
          have hu_eq : (fun i : Fin M => y (((0 : ℕ) : ℤ) + (i.val : ℤ))) = u0 := rfl
          rw [hu_eq]
          exact hstep
  -- Read off the 0-th coordinate of `B n` to obtain the periodic configuration `x_per ∈ X`.
  let x_per : Conf k := fun n => B n ⟨0, by dsimp only [M]; omega⟩
  have hx_per : IsPeriodicConf x_per P := ⟨hP_pos, fun n => by dsimp only [x_per]; rw [hB_per n]⟩
  have hB_shift_eq : ∀ (n : ℤ) (j : ℕ) (hj : j + 1 < M),
      B n ⟨j + 1, hj⟩ = B (n + 1) ⟨j, by omega⟩ := by
    intro n j hj
    rcases hB_edge n with ⟨yn, _, hyn0, hyn1⟩
    have h1 := hyn0 ⟨j + 1, hj⟩
    have h2 := hyn1 ⟨j, by omega⟩
    have hidx : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    rw [hidx] at h1
    rw [← h1, h2]
  have hB_match : ∀ (i : ℕ) (hi : i < M) (t : ℤ),
      B t ⟨i, hi⟩ = x_per (t + (i : ℤ)) := by
    intro i
    induction i with
    | zero => intro _ t; dsimp only [x_per]; simp
    | succ j ih =>
      intro hj t
      rw [hB_shift_eq t j hj, ih (by omega) (t + 1)]
      congr 1; omega
  have hx_in_X : X x_per := by
    apply hsftM x_per
    intro t
    rcases hB_edge t with ⟨yt, hytX, hyt0, hyt1⟩
    refine ⟨shiftBy (-t) yt, hX.shift_inv yt (-t) hytX, fun i => ?_⟩
    dsimp only [shiftBy]
    have hidx : t + (i.val : ℤ) + -t = (i.val : ℤ) := by omega
    rw [hidx]
    by_cases hi : i.val < M
    · rw [hyt0 ⟨i.val, hi⟩, hB_match i.val hi t]
    · have hM1 : M - 1 < M := by dsimp only [M]; omega
      have h1 := hyt1 ⟨M - 1, hM1⟩
      have hidx2 : ((M - 1 : ℕ) : ℤ) + 1 = (i.val : ℤ) := by dsimp only [M] at *; omega
      rw [hidx2] at h1
      rw [h1, hB_match (M - 1) hM1 (t + 1)]
      congr 1; omega
  refine ⟨x_per, P, hx_in_X, hx_per, fun i => ?_⟩
  dsimp only [x_per, B]
  have hi_lt_P : i.val < P := by dsimp only [P]; omega
  have hi_lt_qp : i.val < q * p := by omega
  have hmod : (i.val : ℤ) % (P : ℤ) = (i.val : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have htoNat : ((i.val : ℤ) % (P : ℤ)).toNat = i.val := by rw [hmod]; omega
  simp only [htoNat, hi_lt_qp, ↓reduceIte]
  exact hyw i

end DensePeriodicPoints

/-! ## Section 7 (M7): Global Subshift-Level Strict Separation Beyond Quasigroups & Salo's Unishifts (`Xalt` & `Xalt2D`) -/

section SeparationSpecimens

/-- Explicit non-quasigroup Mal'cev operation `mAlt` on `Fin 3` respecting the congruence
`{{0, 1}, {2}}`. -/
def mAlt (x y z : Fin 3) : Fin 3 :=
  if x == y then z
  else if y == z then x
  else
    let bx := x.val == 2
    let by_ := y.val == 2
    let bz := z.val == 2
    if bx == by_ && by_ == bz then
      ⟨(x.val + y.val + z.val) % 2, by omega⟩
    else if bx == by_ then z
    else if by_ == bz then x
    else if by_ then ⟨2, by omega⟩
    else y

/-- Alternating bipartite transition relation `Ealt = {(0,2), (1,2), (2,0), (2,1)}` on `Fin 3`,
with non-uniform out-degrees (`deg⁺(0) = deg⁺(1) = 1`, `deg⁺(2) = 2`). -/
def Ealt (a b : Fin 3) : Prop :=
  (a.val < 2 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val < 2)

instance (a b : Fin 3) : Decidable (Ealt a b) := by
  unfold Ealt; infer_instance

/-- Topologically transitive (period-2 irreducible) 1D Mal'cev SFT `Xalt ⊆ (Fin 3)^ℤ`. -/
def Xalt (x : Conf 3) : Prop :=
  ∀ n : ℤ, Ealt (x n) (x (n + 1))

/-- Quasigroup (Latin-square cancellation) property for a binary operation on `Fin 3`. -/
def IsQuasigroup (q : Fin 3 → Fin 3 → Fin 3) : Prop :=
  (∀ a b1 b2, q a b1 = q a b2 → b1 = b2) ∧
  (∀ a1 a2 b, q a1 b = q a2 b → a1 = a2)

/-- Key supporting lemma: no quasigroup operation on `Fin 3` can map the four witness pairs
`(0, 2), (1, 2)` paired with `(2, 0), (2, 1)` into `Ealt`. -/
lemma no_quasigroup_on_Ealt_witnesses (q : Fin 3 → Fin 3 → Fin 3) (hq : IsQuasigroup q)
    (e00 : Ealt (q 0 2) (q 2 0)) (e01 : Ealt (q 0 2) (q 2 1))
    (e10 : Ealt (q 1 2) (q 2 0)) (e11 : Ealt (q 1 2) (q 2 1)) : False := by
  have hne : q 2 0 ≠ q 2 1 := fun heq => by
    have : (0 : Fin 3) = 1 := hq.1 2 0 1 heq
    cases this
  have hq02 : q 0 2 = 2 := by
    dsimp [Ealt] at e00 e01
    rcases e00 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rcases e01 with ⟨_, h3⟩ | ⟨h3, _⟩
      · exact absurd (Fin.ext (by omega)) hne
      · omega
    · exact Fin.ext h1
  have hq12 : q 1 2 = 2 := by
    dsimp [Ealt] at e10 e11
    rcases e10 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rcases e11 with ⟨_, h3⟩ | ⟨h3, _⟩
      · exact absurd (Fin.ext (by omega)) hne
      · omega
    · exact Fin.ext h1
  have h01 : (0 : Fin 3) = 1 := hq.2 0 1 2 (by rw [hq02, hq12])
  cases h01

/-- Explicit memory-1 SFT verification for `Xalt` (certifying that `Xalt` is a 1-step 1D SFT,
hence also a 1D avoshift in the sense of Salo 2024/2025, while failing the uniform-extension
unishift condition). -/
theorem Xalt_is_sft_memory_one : IsSFTMemory Xalt 1 := by
  intro x hloc n
  rcases hloc n with ⟨y, hyX, hy⟩
  have h0 := hy ⟨0, by omega⟩
  have h1 := hy ⟨1, by omega⟩
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
  rw [← h0, ← h1]
  exact hyX n

/-- **Main Theorem M7a (`Xalt_malcev_not_quasigroup_not_unishift`)**:
`Xalt` is a topologically transitive closed 1D subshift that:
1. Is preserved coordinatewise by the Mal'cev operation `mAlt`;
2. Is irreducible (every pair `(a, b)` connects in 1 or 2 steps of `Ealt`);
3. Is **NOT a Salo unishift** at the global single-site extension level (modifying `x₀ ∈ Xalt` at
   site `0` yields **2** valid extensions `{0, 1}`, while modifying at site `1` yields **1** valid
   extension `{2}`; likewise right follower sets have sizes `1` vs. `2`);
4. Admits **NO quasigroup polymorphism** on `Xalt` itself, strictly separating Mal'cev subshifts
   from Sobottka's (2007) quasigroup shifts. -/
theorem Xalt_malcev_not_quasigroup_not_unishift :
    IsSubshift1D Xalt ∧
    IsMalcev mAlt ∧
    PreservesSubshift1D mAlt Xalt ∧
    (∀ a b : Fin 3, Ealt a b ∨ ∃ c : Fin 3, Ealt a c ∧ Ealt c b) ∧
    (∃ x₀ : Conf 3, Xalt x₀ ∧
      (∀ c : Fin 3, Xalt (fun n => if n = 0 then c else x₀ n) ↔ c = 0 ∨ c = 1) ∧
      (∀ c : Fin 3, Xalt (fun n => if n = 1 then c else x₀ n) ↔ c = 2) ∧
      (∀ b : Fin 3, Follow Xalt 1 (fun _ => 0) b ↔ b = 2) ∧
      (∀ b : Fin 3, Follow Xalt 1 (fun _ => 2) b ↔ b = 0 ∨ b = 1)) ∧
    (¬ ∃ q : Fin 3 → Fin 3 → Fin 3, IsQuasigroup q ∧
      ∀ x y : Conf 3, Xalt x → Xalt y → Xalt (fun n => q (x n) (y n))) := by
  have hmAlt : IsMalcev mAlt := by
    intro x y; revert x y; decide
  have hE_pres : ∀ a1 b1 a2 b2 a3 b3 : Fin 3,
      Ealt a1 b1 → Ealt a2 b2 → Ealt a3 b3 → Ealt (mAlt a1 a2 a3) (mAlt b1 b2 b3) := by
    decide
  have hSub : IsSubshift1D Xalt := by
    refine ⟨fun x t hx n => ?_, fun x hloc n => ?_⟩
    · dsimp only [shiftBy]
      have h1 : n + 1 + t = (n + t) + 1 := by omega
      rw [h1]; exact hx (n + t)
    · rcases hloc n 2 with ⟨y, hyX, hy⟩
      have h0 := hy ⟨0, by omega⟩
      have h1 := hy ⟨1, by omega⟩
      simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
      rw [← h0, ← h1]; exact hyX n
  have hPres : PreservesSubshift1D mAlt Xalt := fun x y z hx hy hz n =>
    hE_pres _ _ _ _ _ _ (hx n) (hy n) (hz n)
  have hTrans : ∀ a b : Fin 3, Ealt a b ∨ ∃ c : Fin 3, Ealt a c ∧ Ealt c b := by decide
  let alt1D (a b : Fin 3) : Conf 3 := fun n => if n % 2 = 0 then a else b
  have halt_valid : ∀ a b : Fin 3, Ealt a b → Ealt b a → Xalt (alt1D a b) := by
    intro a b hab hba n
    dsimp only [alt1D]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, hab]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [h, h1, hba]
  have hx02 : Xalt (alt1D 0 2) := halt_valid 0 2 (by decide) (by decide)
  have hx12 : Xalt (alt1D 1 2) := halt_valid 1 2 (by decide) (by decide)
  have hx20 : Xalt (alt1D 2 0) := halt_valid 2 0 (by decide) (by decide)
  have hx21 : Xalt (alt1D 2 1) := halt_valid 2 1 (by decide) (by decide)
  have hNonUni : ∃ x₀ : Conf 3, Xalt x₀ ∧
      (∀ c : Fin 3, Xalt (fun n => if n = 0 then c else x₀ n) ↔ c = 0 ∨ c = 1) ∧
      (∀ c : Fin 3, Xalt (fun n => if n = 1 then c else x₀ n) ↔ c = 2) ∧
      (∀ b : Fin 3, Follow Xalt 1 (fun _ => 0) b ↔ b = 2) ∧
      (∀ b : Fin 3, Follow Xalt 1 (fun _ => 2) b ↔ b = 0 ∨ b = 1) := by
    refine ⟨alt1D 0 2, hx02, ?_, ?_, ?_, ?_⟩
    · intro c
      constructor
      · intro hX
        have h0 := hX 0
        dsimp only [alt1D] at h0
        simp [Ealt] at h0
        rcases c with ⟨cv, hcv⟩
        match cv with
        | 0 => left; rfl
        | 1 => right; rfl
        | _ + 2 => omega
      · rintro (rfl | rfl) n
        · by_cases h0 : n = 0
          · subst h0; simp [alt1D, Ealt]
          · by_cases h1 : n + 1 = 0
            · have hn : n = -1 := by omega
              subst hn; simp [alt1D, Ealt]
            · simp only [h0, h1, ↓reduceIte]; exact hx02 n
        · by_cases h0 : n = 0
          · subst h0; simp [alt1D, Ealt]
          · by_cases h1 : n + 1 = 0
            · have hn : n = -1 := by omega
              subst hn; simp [alt1D, Ealt]
            · simp only [h0, h1, ↓reduceIte]; exact hx02 n
    · intro c
      constructor
      · intro hX
        have h0 := hX 0
        dsimp only [alt1D] at h0
        simp [Ealt] at h0
        exact Fin.ext h0
      · rintro rfl n
        have heq : (fun m : ℤ => if m = 1 then (2 : Fin 3) else alt1D 0 2 m) = alt1D 0 2 := by
          funext m
          by_cases h : m = 1
          · subst h; simp [alt1D]
          · simp [h]
        rw [heq]; exact hx02 n
    · intro b
      constructor
      · rintro ⟨y, hyX, hy0, hy1⟩
        have h0 := hy0 ⟨0, by omega⟩
        simp only [Nat.cast_zero] at h0
        simp only [Nat.cast_one] at hy1
        have he := hyX 0
        rw [h0, show (0 : ℤ) + 1 = (1 : ℤ) from rfl, hy1] at he
        dsimp [Ealt] at he
        rcases he with ⟨_, hb⟩ | ⟨h02, _⟩
        · exact Fin.ext hb
        · omega
      · rintro rfl
        refine ⟨alt1D 0 2, hx02, fun i => ?_, by simp [alt1D]⟩
        fin_cases i; simp [alt1D]
    · intro b
      constructor
      · rintro ⟨y, hyX, hy0, hy1⟩
        have h0 := hy0 ⟨0, by omega⟩
        simp only [Nat.cast_zero] at h0
        simp only [Nat.cast_one] at hy1
        have he := hyX 0
        rw [h0, show (0 : ℤ) + 1 = (1 : ℤ) from rfl, hy1] at he
        dsimp [Ealt] at he
        rcases he with ⟨h2, _⟩ | ⟨_, hlt⟩
        · omega
        · rcases b with ⟨bv, hbv⟩
          match bv with
          | 0 => left; rfl
          | 1 => right; rfl
          | _ + 2 => omega
      · rintro (rfl | rfl)
        · refine ⟨alt1D 2 0, hx20, fun i => ?_, by simp [alt1D]⟩
          fin_cases i; simp [alt1D]
        · refine ⟨alt1D 2 1, hx21, fun i => ?_, by simp [alt1D]⟩
          fin_cases i; simp [alt1D]
  have hNoQ : ¬ ∃ q : Fin 3 → Fin 3 → Fin 3, IsQuasigroup q ∧
      ∀ x y : Conf 3, Xalt x → Xalt y → Xalt (fun n => q (x n) (y n)) := by
    rintro ⟨q, hq, hqpres⟩
    have e00 := hqpres _ _ hx02 hx20 0
    have e01 := hqpres _ _ hx02 hx21 0
    have e10 := hqpres _ _ hx12 hx20 0
    have e11 := hqpres _ _ hx12 hx21 0
    simp [alt1D] at e00 e01 e10 e11
    exact no_quasigroup_on_Ealt_witnesses q hq e00 e01 e10 e11
  exact ⟨hSub, hmAlt, hPres, hTrans, hNonUni, hNoQ⟩

/-- 2D (`ℤ²`) checkerboard lift `Xalt2D`: both horizontal and vertical adjacent edges lie in `Ealt`. -/
def Xalt2D (x : ℤ × ℤ → Fin 3) : Prop :=
  ∀ i j : ℤ, Ealt (x (i, j)) (x (i + 1, j)) ∧ Ealt (x (i, j)) (x (i, j + 1))

/-- **Main Theorem M7b (`Xalt2D_non_unishift_malcev_2d`)**:
In 2D (`ℤ²`), `Xalt2D` is preserved coordinatewise by `mAlt`, contains a period-`(2, 2)`
checkerboard configuration `cb`, is **NOT a 2D Salo unishift** (single-site extension counts
`2` at `(0, 0)` vs. `1` at `(1, 0)`), and admits **NO quasigroup polymorphism** on `Xalt2D`! -/
theorem Xalt2D_non_unishift_malcev_2d :
    (∀ x y z, Xalt2D x → Xalt2D y → Xalt2D z → Xalt2D (fun p => mAlt (x p) (y p) (z p))) ∧
    (∃ cb : ℤ × ℤ → Fin 3, Xalt2D cb ∧
      (∀ i j, cb (i + 2, j) = cb (i, j) ∧ cb (i, j + 2) = cb (i, j)) ∧
      (∀ c : Fin 3, Xalt2D (fun p => if p = (0, 0) then c else cb p) ↔ c = 0 ∨ c = 1) ∧
      (∀ c : Fin 3, Xalt2D (fun p => if p = (1, 0) then c else cb p) ↔ c = 2)) ∧
    (¬ ∃ q : Fin 3 → Fin 3 → Fin 3, IsQuasigroup q ∧
      ∀ x y : ℤ × ℤ → Fin 3, Xalt2D x → Xalt2D y → Xalt2D (fun p => q (x p) (y p))) := by
  have hE_pres : ∀ a1 b1 a2 b2 a3 b3 : Fin 3,
      Ealt a1 b1 → Ealt a2 b2 → Ealt a3 b3 → Ealt (mAlt a1 a2 a3) (mAlt b1 b2 b3) := by
    decide
  let cb2D (a b : Fin 3) : ℤ × ℤ → Fin 3 := fun p => if (p.1 + p.2) % 2 = 0 then a else b
  have hcb_valid : ∀ a b : Fin 3, Ealt a b → Ealt b a → Xalt2D (cb2D a b) := by
    intro a b hab hba i j
    dsimp only [cb2D]
    by_cases h : (i + j) % 2 = 0
    · have h1 : (i + 1 + j) % 2 ≠ 0 := by omega
      have h2 : (i + (j + 1)) % 2 ≠ 0 := by omega
      simp [h, h1, h2, hab]
    · have h1 : (i + 1 + j) % 2 = 0 := by omega
      have h2 : (i + (j + 1)) % 2 = 0 := by omega
      simp [h, h1, h2, hba]
  have hcb02 : Xalt2D (cb2D 0 2) := hcb_valid 0 2 (by decide) (by decide)
  have hcb12 : Xalt2D (cb2D 1 2) := hcb_valid 1 2 (by decide) (by decide)
  have hcb20 : Xalt2D (cb2D 2 0) := hcb_valid 2 0 (by decide) (by decide)
  have hcb21 : Xalt2D (cb2D 2 1) := hcb_valid 2 1 (by decide) (by decide)
  refine ⟨fun x y z hx hy hz i j =>
      ⟨hE_pres _ _ _ _ _ _ (hx i j).1 (hy i j).1 (hz i j).1,
       hE_pres _ _ _ _ _ _ (hx i j).2 (hy i j).2 (hz i j).2⟩,
    ?_, ?_⟩
  · refine ⟨cb2D 0 2, hcb02, fun i j => ?_, ?_, ?_⟩
    · dsimp only [cb2D]
      have h1 : (i + 2 + j) % 2 = (i + j) % 2 := by omega
      have h2 : (i + (j + 2)) % 2 = (i + j) % 2 := by omega
      simp [h1, h2]
    · intro c
      constructor
      · intro hX
        have h0 := (hX 0 0).1
        dsimp only [cb2D] at h0
        simp [Ealt] at h0
        rcases c with ⟨cv, hcv⟩
        match cv with
        | 0 => left; rfl
        | 1 => right; rfl
        | _ + 2 => omega
      · rintro (rfl | rfl) i j
        · constructor
          · by_cases h1 : (i, j) = (0, 0)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [cb2D, Ealt]
            · by_cases h2 : (i + 1, j) = (0, 0)
              · rcases Prod.mk.inj h2 with ⟨hi, rfl⟩
                have : i = -1 := by omega
                subst this; simp [cb2D, Ealt]
              · simp only [h1, h2, ↓reduceIte]; exact (hcb02 i j).1
          · by_cases h1 : (i, j) = (0, 0)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [cb2D, Ealt]
            · by_cases h2 : (i, j + 1) = (0, 0)
              · rcases Prod.mk.inj h2 with ⟨rfl, hj⟩
                have : j = -1 := by omega
                subst this; simp [cb2D, Ealt]
              · simp only [h1, h2, ↓reduceIte]; exact (hcb02 i j).2
        · constructor
          · by_cases h1 : (i, j) = (0, 0)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [cb2D, Ealt]
            · by_cases h2 : (i + 1, j) = (0, 0)
              · rcases Prod.mk.inj h2 with ⟨hi, rfl⟩
                have : i = -1 := by omega
                subst this; simp [cb2D, Ealt]
              · simp only [h1, h2, ↓reduceIte]; exact (hcb02 i j).1
          · by_cases h1 : (i, j) = (0, 0)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp [cb2D, Ealt]
            · by_cases h2 : (i, j + 1) = (0, 0)
              · rcases Prod.mk.inj h2 with ⟨rfl, hj⟩
                have : j = -1 := by omega
                subst this; simp [cb2D, Ealt]
              · simp only [h1, h2, ↓reduceIte]; exact (hcb02 i j).2
    · intro c
      constructor
      · intro hX
        have h0 := (hX 0 0).1
        dsimp only [cb2D] at h0
        simp [Ealt] at h0
        exact Fin.ext h0
      · rintro rfl i j
        have heq : (fun p : ℤ × ℤ => if p = (1, 0) then (2 : Fin 3) else cb2D 0 2 p) = cb2D 0 2 := by
          funext p
          by_cases h : p = (1, 0)
          · subst h; simp [cb2D]
          · simp [h]
        rw [heq]; exact hcb02 i j
  · rintro ⟨q, hq, hqpres⟩
    have e00 := (hqpres _ _ hcb02 hcb20 0 0).1
    have e01 := (hqpres _ _ hcb02 hcb21 0 0).1
    have e10 := (hqpres _ _ hcb12 hcb20 0 0).1
    have e11 := (hqpres _ _ hcb12 hcb21 0 0).1
    simp [cb2D] at e00 e01 e10 e11
    exact no_quasigroup_on_Ealt_witnesses q hq e00 e01 e10 e11

end SeparationSpecimens

/-! ## Section 8 (M8): Non-SFT Obstruction Corollary — The Classical Even Shift -/

section EvenShiftObstruction

/-- The classical **Even Shift** on `Fin 2` (Lind–Marcus 1995, Example 1.2.4): between any two
consecutive `1`s separated only by `0`s, the number of intervening `0`s is even. -/
def EvenShift (x : Conf 2) : Prop :=
  ∀ i j : ℤ, i < j → x i = 1 → x j = 1 →
    (∀ t : ℤ, i < t → t < j → x t = 0) →
    (j - i - 1) % 2 = 0

/-- **Main Theorem M8 (`even_shift_no_malcev_polymorphism`)**:
The Even Shift is a closed shift-invariant 1D subshift that fails `IsSFTMemory EvenShift N₀` for
EVERY `N₀ : ℕ`, and therefore (by `malcev_1d_subshift_is_sft`) admits NO Mal'cev polymorphism. -/
theorem even_shift_no_malcev_polymorphism :
    IsSubshift1D EvenShift ∧
    (∀ N₀ : ℕ, ¬ IsSFTMemory EvenShift N₀) ∧
    (¬ ∃ m : Fin 2 → Fin 2 → Fin 2 → Fin 2, IsMalcev m ∧ PreservesSubshift1D m EvenShift) := by
  have hSub : IsSubshift1D EvenShift := by
    refine ⟨fun x t hx i j hij hi hj hmid => ?_, fun x hloc i j hij hi hj hmid => ?_⟩
    · dsimp only [shiftBy] at hi hj hmid
      have hres := hx (i + t) (j + t) (by omega) hi hj (fun s hs1 hs2 => by
        have := hmid (s - t) (by omega) (by omega)
        have heq : s - t + t = s := by omega
        rwa [heq] at this)
      have : j + t - (i + t) - 1 = j - i - 1 := by omega
      rw [this] at hres; exact hres
    · let L : ℕ := (j - i + 1).toNat
      rcases hloc i L with ⟨y, hyE, hy⟩
      have hL : (L : ℤ) = j - i + 1 := by dsimp only [L]; omega
      have hyi : y i = 1 := by
        have h0 := hy ⟨0, by dsimp only [L]; omega⟩
        simp only [Nat.cast_zero, add_zero] at h0
        rw [h0, hi]
      have hyj : y j = 1 := by
        have hlast := hy ⟨L - 1, by dsimp only [L]; omega⟩
        have hidx : i + ((L - 1 : ℕ) : ℤ) = j := by omega
        rw [hidx] at hlast; rw [hlast, hj]
      have hymid : ∀ t, i < t → t < j → y t = 0 := by
        intro t ht1 ht2
        have ht := hy ⟨(t - i).toNat, by dsimp only [L]; omega⟩
        have hidx : i + (((t - i).toNat : ℕ) : ℤ) = t := by omega
        rw [hidx] at ht; rw [ht]; exact hmid t ht1 ht2
      exact hyE i j hij hyi hyj hymid
  have hNotSFT : ∀ N₀ : ℕ, ¬ IsSFTMemory EvenShift N₀ := by
    intro N₀ hsft
    let gap : ℤ := 2 * (N₀ : ℤ) + 2
    let xbad : Conf 2 := fun n => if n = 0 ∨ n = gap then 1 else 0
    have hx_valid : EvenShift xbad := by
      apply hsft xbad
      intro t
      by_cases h0 : t ≤ 0 ∧ 0 ≤ t + (N₀ : ℤ)
      · let y1 : Conf 2 := fun n => if n = 0 then 1 else 0
        have hy1 : EvenShift y1 := by
          intro i j hij hi hj _
          dsimp only [y1] at hi hj
          have hi0 : i = 0 := by
            by_cases h : i = 0
            · exact h
            · simp [h] at hi
          have hj0 : j = 0 := by
            by_cases h : j = 0
            · exact h
            · simp [h] at hj
          omega
        refine ⟨y1, hy1, fun i => ?_⟩
        dsimp only [y1, xbad]
        have hne_gap : t + (i.val : ℤ) ≠ gap := by dsimp only [gap]; omega
        simp [hne_gap]
      · let y2 : Conf 2 := fun n => if n = gap then 1 else 0
        have hy2 : EvenShift y2 := by
          intro i j hij hi hj _
          dsimp only [y2] at hi hj
          have hi0 : i = gap := by
            by_cases h : i = gap
            · exact h
            · simp [h] at hi
          have hj0 : j = gap := by
            by_cases h : j = gap
            · exact h
            · simp [h] at hj
          omega
        refine ⟨y2, hy2, fun i => ?_⟩
        dsimp only [y2, xbad]
        have hne0 : t + (i.val : ℤ) ≠ 0 := by omega
        simp [hne0]
    have hx0 : xbad 0 = 1 := by simp [xbad]
    have hxgap : xbad gap = 1 := by simp [xbad]
    have hxmid : ∀ t : ℤ, 0 < t → t < gap → xbad t = 0 := by
      intro t ht1 ht2
      have h1 : t ≠ 0 := by omega
      have h2 : t ≠ gap := by omega
      simp [xbad, h1, h2]
    have hcontra := hx_valid 0 gap (by dsimp only [gap]; omega) hx0 hxgap hxmid
    dsimp only [gap] at hcontra
    omega
  refine ⟨hSub, hNotSFT, fun ⟨m, hm, hpres⟩ => ?_⟩
  rcases malcev_1d_subshift_is_sft EvenShift hSub m hm hpres with ⟨N₀, hsft⟩
  exact hNotSFT N₀ hsft

end EvenShiftObstruction

end MalcevSubshifts
