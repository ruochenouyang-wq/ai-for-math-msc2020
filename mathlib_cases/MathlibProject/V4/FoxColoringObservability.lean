module

public import Mathlib.Algebra.Quandle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Case P4-01 (`57-2`: `57K10 → 93B07`): Symmetric 2-of-3 Local Observability for Odd-Prime Fox Knot Colorings

MSC2020 Cross-Domain Route:
`57K10` (Knot theory: Fox `p`-colorings, dihedral quandles, Wirtinger propagation, Reidemeister moves, bridge number)
-> `93B07` (Observability: structural observability, minimal sensor placement, and local-vs-global reconstruction gaps).

Native Lean 4 (`v4.37.0-rc1`) + Mathlib4 formalization covering all mandatory checklist items `M1`–`M10`:
- `M1`: Native `Submodule (ZMod p) (Fin n → ZMod p)` (`foxColoringSpace`), `Module.finrank` nullity (`foxNullity`),
  and exact equivalence with Mathlib's `Quandle.Dihedral p` (`Mathlib.Algebra.Quandle`).
- `M2`: Formal `LinearEquiv` (and `foxNullity` invariance) under Reidemeister I, II, and III moves for every prime `p`,
  powered directly by the three quandle axioms (`Quandle.fix`, `Quandle.dihedralAct.inv`, `Shelf.self_distrib`).
- `M3`: Directed Wirtinger closure `wirtClosure` and symmetric 2-of-3 closure `symClosure` on `Finset (Fin n)`
  (on reduced diagrams, `symObsNum D = b_L(H_D)`, the lazy hypergraph burning number of Bonato et al. 2025,
  TCS 1056, 115529), odd-prime soundness, restriction injectivity, and `foxNullity p D ≤ symObsNum D ≤ wirtNum D`.
- `M4`: General non-degenerate lower bound `2 ≤ symObsNum D` for every reduced diagram (`n ≥ 2`).
- `M5`: Strict simultaneous three-tier separation `1 < 2 < 3` on the 6-arc Borromean link for EVERY odd prime `p`.
- `M6`: Sharp characteristic-2 inversion boundary `foxNullity 2 borromeanDiagram = 3 > 2 = symObsNum borromeanDiagram`.
- `M7`: Strict separation below directed Wirtinger number on the 8-arc, 8-crossing diagrams `knot85Diagram` (`8_5`)
  and `knot820Diagram` (`8_20`): `symObsNum = 2 < 3 = wirtNum`, `foxNullity 3 = 2`, `foxNullity 7 = 2`, explicit
  propagation with reverse forcing `(2; 4, 1) → 2`.
- `M8`: General 1-arc-identified 1-sum gluing (`connectSum`) theorems: unconditional lower bounds, optimal-seed
  subadditivity / exact additivity for both `symObsNum` and `wirtNum`, and exact `foxNullity` additivity for every prime `p`.
- `M9`: Infinite linear-gap 1-sum family `iterated85 k` (`7(k + 1) + 1` arcs, `8(k + 1)` crossings; arc `0` shared across
  all `k + 1` copies, hence an abstract 1-sum hypergraph/diagram gluing rather than a planar `8m`-arc knot diagram) for
  ALL `k : ℕ`, proving `foxNullity 3 (iterated85 k) = k + 2`, `symObsNum (iterated85 k) = k + 2`,
  `wirtNum (iterated85 k) = 2 * (k + 1) + 1`, and `wirtNum (iterated85 k) - symObsNum (iterated85 k) = k + 1`.
-/

@[expose] public section

namespace FoxColoringObservability

open scoped Quandles

/-! ============================================================================
    SECTION 1: KNOT DIAGRAMS, NATIVE `ZMod p` FOX SUBMODULE & `Quandle.Dihedral`
               BRIDGE (`M1`)
    ============================================================================ -/

/-- A crossing in a knot or link diagram on `Fin n` arcs, specified by its over-arc `over`
    and two under-arcs `u1`, `u2`. -/
structure Crossing (n : ℕ) where
  over : Fin n
  u1 : Fin n
  u2 : Fin n
  deriving DecidableEq

/-- A combinatorial knot/link diagram with `n` arcs (`Fin n`) and a finite list of crossings. -/
structure KnotDiagram (n : ℕ) where
  crossings : List (Crossing n)

/-- A coloring `c : Fin n → ZMod p` satisfies the Fox `p`-coloring equation at every crossing:
    `2 * c(over) = c(u1) + c(u2)` in `ZMod p`. -/
def IsFoxColoring (p : ℕ) {n : ℕ} (D : KnotDiagram n) (c : Fin n → ZMod p) : Prop :=
  ∀ cr ∈ D.crossings, (2 : ZMod p) * c cr.over = c cr.u1 + c cr.u2

/-- The native Mathlib `Submodule (ZMod p) (Fin n → ZMod p)` of Fox `p`-colorings of `D`. -/
def foxColoringSpace (p : ℕ) [Fact p.Prime] {n : ℕ} (D : KnotDiagram n) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := { c | IsFoxColoring p D c }
  zero_mem' := by
    intro cr _
    simp
  add_mem' {a b} ha hb := by
    intro cr hcr
    have h1 := ha cr hcr
    have h2 := hb cr hcr
    change (2 : ZMod p) * (a cr.over + b cr.over) = (a cr.u1 + b cr.u1) + (a cr.u2 + b cr.u2)
    linear_combination h1 + h2
  smul_mem' r {c} hc := by
    intro cr hcr
    have h1 := hc cr hcr
    change (2 : ZMod p) * (r * c cr.over) = r * c cr.u1 + r * c cr.u2
    linear_combination r * h1

/-- Global algebraic observability dimension (Fox `p`-nullity):
    `ν_p(D) := Module.finrank (ZMod p) (foxColoringSpace p D)`. -/
noncomputable def foxNullity (p : ℕ) [Fact p.Prime] {n : ℕ} (D : KnotDiagram n) : ℕ :=
  Module.finrank (ZMod p) (foxColoringSpace p D)

/-- Every constant assignment is a Fox `p`-coloring of any diagram `D`. -/
def constColoring (p : ℕ) [Fact p.Prime] {n : ℕ} (D : KnotDiagram n) (a : ZMod p) :
    foxColoringSpace p D :=
  ⟨fun _ => a, fun _ _ => by ring⟩

/-- Canonical transport from `ZMod p` to Mathlib's `Quandle.Dihedral p`. -/
def toDihedral {p : ℕ} (x : ZMod p) : Quandle.Dihedral p := x

/-- Bridge to Mathlib's `Quandle.Dihedral p` (`Mathlib.Algebra.Quandle`):
    a dihedral quandle coloring assigns each arc an element of `Quandle.Dihedral p`
    such that `c(over) ◃ c(u1) = c(u2)` at every crossing. -/
def IsDihedralQuandleColoring (p : ℕ) {n : ℕ} (D : KnotDiagram n)
    (c : Fin n → Quandle.Dihedral p) : Prop :=
  ∀ cr ∈ D.crossings, (c cr.over ◃ c cr.u1) = c cr.u2

/-- The Mathlib dihedral quandle `Quandle.Dihedral p` is involutory (`Rack.IsInvolutory`). -/
theorem dihedralQuandle_isInvolutory (p : ℕ) : Rack.IsInvolutory (Quandle.Dihedral p) :=
  fun x => Quandle.dihedralAct.inv p x

/-- Because `Quandle.Dihedral p` is involutory, `a ◃ b = c ↔ a ◃ c = b` (under-arc symmetry). -/
theorem dihedralQuandle_act_symm (p : ℕ) (a b c : Quandle.Dihedral p) :
    (a ◃ b = c) ↔ (a ◃ c = b) := by
  constructor
  · intro h; rw [← h]; exact dihedralQuandle_isInvolutory p a b
  · intro h; rw [← h]; exact dihedralQuandle_isInvolutory p a c

/-- **THEOREM 1 (`foxColoring_iff_dihedralQuandleColoring`)** (`M1`):
    A function `c : Fin n → ZMod p` belongs to the native `Submodule` `foxColoringSpace p D`
    if and only if `toDihedral ∘ c` is a `Quandle.Dihedral p` coloring of `D`. -/
theorem foxColoring_iff_dihedralQuandleColoring (p : ℕ) [Fact p.Prime] {n : ℕ}
    (D : KnotDiagram n) (c : Fin n → ZMod p) :
    c ∈ foxColoringSpace p D ↔ IsDihedralQuandleColoring p D (fun i => toDihedral (c i)) := by
  constructor
  · intro hc cr hcr
    have h : (2 : ZMod p) * c cr.over = c cr.u1 + c cr.u2 := hc cr hcr
    change (2 : ZMod p) * c cr.over - c cr.u1 = c cr.u2
    linear_combination h
  · intro hq cr hcr
    have h : (2 : ZMod p) * c cr.over - c cr.u1 = c cr.u2 := hq cr hcr
    linear_combination h

/-- For any diagram on `n ≥ 1` arcs, the constant colorings give `1 ≤ foxNullity p D`. -/
theorem one_le_foxNullity (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (D : KnotDiagram n) :
    1 ≤ foxNullity p D := by
  let ι : ZMod p →ₗ[ZMod p] foxColoringSpace p D := {
    toFun := constColoring p D
    map_add' := fun _ _ => by ext i; rfl
    map_smul' := fun _ _ => by ext i; rfl
  }
  have hinj : Function.Injective ι := by
    intro a b hEq
    exact congrArg (fun f => f.1 ⟨0, hn⟩) hEq
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hle
  exact hle

/-! ============================================================================
    SECTION 2: FORMAL REIDEMEISTER I, II, III INVARIANCE (`LinearEquiv` &
               `foxNullity` INVARIANCE FOR ALL PRIMES `p`, `M2`)
    ============================================================================ -/

/-- Map a crossing along an arc relabeling `φ : Fin m → Fin n`. -/
def Crossing.map {m n : ℕ} (φ : Fin m → Fin n) (cr : Crossing m) : Crossing n :=
  ⟨φ cr.over, φ cr.u1, φ cr.u2⟩

/-- Collapse map for Reidemeister I: sends the new kink arc `Fin.last n` back to `a`,
    keeping all original arcs `i.castSucc` fixed. -/
def r1Collapse {n : ℕ} (a : Fin n) (j : Fin (n + 1)) : Fin n :=
  if h : j.val < n then ⟨j.val, h⟩ else a

/-- Reidemeister I relation: `D'` adds a kink crossing `(a.castSucc, a.castSucc, Fin.last n)`
    and all remaining crossings of `D'` project onto `D.crossings` via `r1Collapse a`. -/
structure IsReidemeister1 {n : ℕ} (D : KnotDiagram n) (D' : KnotDiagram (n + 1)) (a : Fin n) where
  kink_mem : Crossing.mk a.castSucc a.castSucc (Fin.last n) ∈ D'.crossings
  other_proj : ∀ cr' ∈ D'.crossings,
    cr' = Crossing.mk a.castSucc a.castSucc (Fin.last n) ∨
    cr'.map (r1Collapse a) ∈ D.crossings
  orig_lift : ∀ cr ∈ D.crossings, ∃ cr' ∈ D'.crossings, cr'.map (r1Collapse a) = cr

/-- **Reidemeister I `LinearEquiv`**: `foxColoringSpace p D ≃ₗ[ZMod p] foxColoringSpace p D'`
    for EVERY prime `p` (powered by `Quandle.fix`: `a ◃ a = a`). -/
def reidemeister1_linearEquiv (p : ℕ) [Fact p.Prime] {n : ℕ}
    {D : KnotDiagram n} {D' : KnotDiagram (n + 1)} {a : Fin n} (hR1 : IsReidemeister1 D D' a) :
    foxColoringSpace p D ≃ₗ[ZMod p] foxColoringSpace p D' where
  toFun c := ⟨fun j => c.1 (r1Collapse a j), by
    intro cr' hcr'
    rcases hR1.other_proj cr' hcr' with rfl | hmem
    · have h1 : r1Collapse a a.castSucc = a := by
        simp [r1Collapse, a.isLt]
      have h2 : r1Collapse a (Fin.last n) = a := by
        simp [r1Collapse]
      simp only [h1, h2]
      have hfix : (toDihedral (c.1 a) : Quandle.Dihedral p) ◃ toDihedral (c.1 a) = toDihedral (c.1 a) :=
        Quandle.fix
      have hq : (2 : ZMod p) * c.1 a - c.1 a = c.1 a := hfix
      linear_combination hq
    · exact c.2 (cr'.map (r1Collapse a)) hmem⟩
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  invFun c' := ⟨fun i => c'.1 i.castSucc, by
    intro cr hcr
    have hlast : c'.1 (Fin.last n) = c'.1 a.castSucc := by
      have hk := c'.2 _ hR1.kink_mem
      linear_combination -hk
    have hcol : ∀ j : Fin (n + 1), c'.1 j = c'.1 (r1Collapse a j).castSucc := fun j => by
      by_cases hj : j.val < n
      · have hEq : (r1Collapse a j).castSucc = j := Fin.ext (by simp [r1Collapse, hj])
        rw [hEq]
      · have hjlast : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
        subst hjlast
        have hEq : r1Collapse a (Fin.last n) = a := by simp [r1Collapse]
        rw [hEq]; exact hlast
    rcases hR1.orig_lift cr hcr with ⟨cr', hcr', hmap⟩
    have hcr_eq := c'.2 cr' hcr'
    rw [hcol cr'.over, hcol cr'.u1, hcol cr'.u2] at hcr_eq
    rw [← hmap]
    exact hcr_eq⟩
  left_inv c := by
    ext i
    have hEq : r1Collapse a i.castSucc = i := Fin.ext (by simp [r1Collapse, i.isLt])
    change c.1 (r1Collapse a i.castSucc) = c.1 i
    rw [hEq]
  right_inv c' := by
    ext j
    have hlast : c'.1 (Fin.last n) = c'.1 a.castSucc := by
      have hk := c'.2 _ hR1.kink_mem
      linear_combination -hk
    by_cases hj : j.val < n
    · have hEq : (r1Collapse a j).castSucc = j := Fin.ext (by simp [r1Collapse, hj])
      change c'.1 (r1Collapse a j).castSucc = c'.1 j
      rw [hEq]
    · have hjlast : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      subst hjlast
      have hEq : r1Collapse a (Fin.last n) = a := by simp [r1Collapse]
      change c'.1 (r1Collapse a (Fin.last n)).castSucc = c'.1 (Fin.last n)
      rw [hEq]; exact hlast.symm

/-- Collapse map for Reidemeister II: sends original arcs `i < n` to `i`, and `b' = n + 1` back to `b`. -/
def r2Collapse {n : ℕ} (b : Fin n) (j : Fin (n + 2)) : Fin n :=
  if h : j.val < n then ⟨j.val, h⟩ else b

/-- Reidemeister II relation: strand `a` slides over strand `b`, introducing the trapped middle
    under-arc `m = (Fin.last n).castSucc` (index `n`) and exiting arc `b' = Fin.last (n + 1)`
    (index `n + 1`) with the two crossings `(a, b, m)` and `(a, m, b')`. -/
structure IsReidemeister2 {n : ℕ} (D : KnotDiagram n) (D' : KnotDiagram (n + 2)) (a b : Fin n) where
  c1_mem : Crossing.mk a.castSucc.castSucc b.castSucc.castSucc (Fin.last n).castSucc ∈ D'.crossings
  c2_mem : Crossing.mk a.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ∈ D'.crossings
  other_proj : ∀ cr' ∈ D'.crossings,
    cr' = Crossing.mk a.castSucc.castSucc b.castSucc.castSucc (Fin.last n).castSucc ∨
    cr' = Crossing.mk a.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ∨
    (cr'.over ≠ (Fin.last n).castSucc ∧ cr'.u1 ≠ (Fin.last n).castSucc ∧
      cr'.u2 ≠ (Fin.last n).castSucc ∧ cr'.map (r2Collapse b) ∈ D.crossings)
  orig_lift : ∀ cr ∈ D.crossings, ∃ cr' ∈ D'.crossings,
    cr'.over ≠ (Fin.last n).castSucc ∧ cr'.u1 ≠ (Fin.last n).castSucc ∧
    cr'.u2 ≠ (Fin.last n).castSucc ∧ cr'.map (r2Collapse b) = cr

/-- **Reidemeister II `LinearEquiv`**: `foxColoringSpace p D ≃ₗ[ZMod p] foxColoringSpace p D'`
    for EVERY prime `p` (powered by `Quandle.dihedralAct.inv`: `a ◃ (a ◃ b) = b`). -/
def reidemeister2_linearEquiv (p : ℕ) [Fact p.Prime] {n : ℕ}
    {D : KnotDiagram n} {D' : KnotDiagram (n + 2)} {a b : Fin n} (hR2 : IsReidemeister2 D D' a b) :
    foxColoringSpace p D ≃ₗ[ZMod p] foxColoringSpace p D' :=
  let liftFn (c : Fin n → ZMod p) (j : Fin (n + 2)) : ZMod p :=
    if h : j.val < n then c ⟨j.val, h⟩
    else if j.val = n then Quandle.dihedralAct p (c a) (c b)
    else c b
  have hlift_not_mid : ∀ (c : Fin n → ZMod p) (j : Fin (n + 2)),
      j ≠ (Fin.last n).castSucc → liftFn c j = c (r2Collapse b j) := by
    intro c j hj
    by_cases hlt : j.val < n
    · simp [liftFn, r2Collapse, hlt]
    · have hne : j.val ≠ n := fun h => hj (Fin.ext h)
      simp [liftFn, r2Collapse, hlt, hne]
  have hmid_eq : ∀ c' : foxColoringSpace p D',
      c'.1 (Fin.last n).castSucc = Quandle.dihedralAct p (c'.1 a.castSucc.castSucc) (c'.1 b.castSucc.castSucc) := by
    intro c'
    have h1 := c'.2 _ hR2.c1_mem
    change c'.1 (Fin.last n).castSucc = (2 : ZMod p) * c'.1 a.castSucc.castSucc - c'.1 b.castSucc.castSucc
    linear_combination -h1
  have hlast_eq : ∀ c' : foxColoringSpace p D',
      c'.1 (Fin.last (n + 1)) = c'.1 b.castSucc.castSucc := by
    intro c'
    have h1 := c'.2 _ hR2.c1_mem
    have h2 := c'.2 _ hR2.c2_mem
    have hinv := Quandle.dihedralAct.inv p (c'.1 a.castSucc.castSucc) (c'.1 b.castSucc.castSucc)
    dsimp only [Quandle.dihedralAct] at hinv
    linear_combination h1 - h2
  { toFun := fun c => ⟨liftFn c.1, by
      intro cr' hcr'
      rcases hR2.other_proj cr' hcr' with rfl | rfl | ⟨ho, hu1, hu2, hmem⟩
      · have ha : liftFn c.1 a.castSucc.castSucc = c.1 a := by simp [liftFn, a.isLt]
        have hb : liftFn c.1 b.castSucc.castSucc = c.1 b := by simp [liftFn, b.isLt]
        have hm : liftFn c.1 (Fin.last n).castSucc = (2 : ZMod p) * c.1 a - c.1 b := by
          simp [liftFn, Quandle.dihedralAct]
        simp only [ha, hb, hm]; ring
      · have ha : liftFn c.1 a.castSucc.castSucc = c.1 a := by simp [liftFn, a.isLt]
        have hm : liftFn c.1 (Fin.last n).castSucc = (2 : ZMod p) * c.1 a - c.1 b := by
          simp [liftFn, Quandle.dihedralAct]
        have hl : liftFn c.1 (Fin.last (n + 1)) = c.1 b := by
          have hne : ¬ (n + 1 < n) := by omega
          simp [liftFn, hne]
        simp only [ha, hm, hl]; ring
      · rw [hlift_not_mid c.1 _ ho, hlift_not_mid c.1 _ hu1, hlift_not_mid c.1 _ hu2]
        exact c.2 (cr'.map (r2Collapse b)) hmem⟩
    map_add' := fun c₁ c₂ => by
      ext j; simp only [liftFn, Submodule.coe_add, Pi.add_apply]
      split_ifs
      · rfl
      · simp only [Quandle.dihedralAct]; ring
      · rfl
    map_smul' := fun r c => by
      ext j; simp only [liftFn, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · rfl
      · simp only [Quandle.dihedralAct]; ring
      · rfl
    invFun := fun c' => ⟨fun i => c'.1 i.castSucc.castSucc, by
      intro cr hcr
      have hcol : ∀ j : Fin (n + 2), j ≠ (Fin.last n).castSucc →
          c'.1 j = c'.1 (r2Collapse b j).castSucc.castSucc := by
        intro j hj
        by_cases hlt : j.val < n
        · have hEq : (r2Collapse b j).castSucc.castSucc = j := Fin.ext (by simp [r2Collapse, hlt])
          rw [hEq]
        · have hne : j.val ≠ n := fun h => hj (Fin.ext h)
          have hjl : j = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
          subst hjl
          have hEq : r2Collapse b (Fin.last (n + 1)) = b := by
            have hnot : ¬ (n + 1 < n) := by omega
            simp [r2Collapse, hnot]
          rw [hEq]; exact hlast_eq c'
      rcases hR2.orig_lift cr hcr with ⟨cr', hcr', ho, hu1, hu2, hmap⟩
      have hcr_eq := c'.2 cr' hcr'
      rw [hcol _ ho, hcol _ hu1, hcol _ hu2] at hcr_eq
      rw [← hmap]
      exact hcr_eq⟩
    left_inv := fun c => by
      ext i
      change liftFn c.1 i.castSucc.castSucc = c.1 i
      simp [liftFn, i.isLt]
    right_inv := fun c' => by
      ext j
      change liftFn (fun i => c'.1 i.castSucc.castSucc) j = c'.1 j
      by_cases hlt : j.val < n
      · simp [liftFn, hlt]
      · by_cases hmid : j.val = n
        · have hjm : j = (Fin.last n).castSucc := Fin.ext hmid
          subst hjm
          simp only [liftFn, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          exact (hmid_eq c').symm
        · have hjl : j = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
          subst hjl
          have hnot : ¬ (n + 1 < n) := by omega
          have hne : n + 1 ≠ n := by omega
          simp only [liftFn, Fin.val_last, hnot, ↓reduceDIte, hne, ↓reduceIte]
          exact (hlast_eq c').symm }

/-- Reidemeister III relation: `D_L` and `D_R` on `Fin (n + 1)` share the exact same exterior
    crossings on `Fin n` (never touching the interior triangle arc `Fin.last n`) and replace the
    left R3 triangle `[(a, b_in, b_out), (a, c_in, m_L), (b_out, m_L, c_out)]` with the right R3
    triangle `[(a, b_in, b_out), (b_in, c_in, m_R), (a, m_R, c_out)]`. -/
structure IsReidemeister3 {n : ℕ} (D_L D_R : KnotDiagram (n + 1))
    (a b_in b_out c_in c_out : Fin n) where
  extCrossings : List (Crossing n)
  left_eq : D_L.crossings =
    [Crossing.mk a.castSucc b_in.castSucc b_out.castSucc,
     Crossing.mk a.castSucc c_in.castSucc (Fin.last n),
     Crossing.mk b_out.castSucc (Fin.last n) c_out.castSucc] ++
    extCrossings.map (Crossing.map Fin.castSucc)
  right_eq : D_R.crossings =
    [Crossing.mk a.castSucc b_in.castSucc b_out.castSucc,
     Crossing.mk b_in.castSucc c_in.castSucc (Fin.last n),
     Crossing.mk a.castSucc (Fin.last n) c_out.castSucc] ++
    extCrossings.map (Crossing.map Fin.castSucc)

/-- **Reidemeister III `LinearEquiv`**: `foxColoringSpace p D_L ≃ₗ[ZMod p] foxColoringSpace p D_R`
    for EVERY prime `p` (powered directly by `Shelf.self_distrib` on `Quandle.Dihedral p`!). -/
def reidemeister3_linearEquiv (p : ℕ) [Fact p.Prime] {n : ℕ}
    {D_L D_R : KnotDiagram (n + 1)} {a b_in b_out c_in c_out : Fin n}
    (hR3 : IsReidemeister3 D_L D_R a b_in b_out c_in c_out) :
    foxColoringSpace p D_L ≃ₗ[ZMod p] foxColoringSpace p D_R :=
  let fwdFn (c : Fin (n + 1) → ZMod p) (j : Fin (n + 1)) : ZMod p :=
    if h : j.val < n then c ⟨j.val, by omega⟩
    else Quandle.dihedralAct p (c b_in.castSucc) (c c_in.castSucc)
  let bwdFn (c : Fin (n + 1) → ZMod p) (j : Fin (n + 1)) : ZMod p :=
    if h : j.val < n then c ⟨j.val, by omega⟩
    else Quandle.dihedralAct p (c a.castSucc) (c c_in.castSucc)
  have hfwd_cast : ∀ (c : Fin (n + 1) → ZMod p) (i : Fin n), fwdFn c i.castSucc = c i.castSucc := by
    intro c i; simp [fwdFn, i.isLt]
  have hbwd_cast : ∀ (c : Fin (n + 1) → ZMod p) (i : Fin n), bwdFn c i.castSucc = c i.castSucc := by
    intro c i; simp [bwdFn, i.isLt]
  { toFun := fun c => ⟨fwdFn c.1, by
      intro cr hcr
      rw [hR3.right_eq] at hcr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcr
      have hL1 : (2 : ZMod p) * c.1 a.castSucc = c.1 b_in.castSucc + c.1 b_out.castSucc :=
        c.2 ⟨a.castSucc, b_in.castSucc, b_out.castSucc⟩ (by rw [hR3.left_eq]; simp)
      have hL2 : (2 : ZMod p) * c.1 a.castSucc = c.1 c_in.castSucc + c.1 (Fin.last n) :=
        c.2 ⟨a.castSucc, c_in.castSucc, Fin.last n⟩ (by rw [hR3.left_eq]; simp)
      have hL3 : (2 : ZMod p) * c.1 b_out.castSucc = c.1 (Fin.last n) + c.1 c_out.castSucc :=
        c.2 ⟨b_out.castSucc, Fin.last n, c_out.castSucc⟩ (by rw [hR3.left_eq]; simp)
      rcases hcr with (rfl | rfl | rfl) | ⟨cre, hcre, rfl⟩
      · simp only [hfwd_cast]; exact hL1
      · simp only [hfwd_cast]
        have hl : fwdFn c.1 (Fin.last n) = (2 : ZMod p) * c.1 b_in.castSucc - c.1 c_in.castSucc := by
          simp [fwdFn, Fin.val_last, Quandle.dihedralAct]
        rw [hl]; ring
      · simp only [hfwd_cast]
        have hl : fwdFn c.1 (Fin.last n) = (2 : ZMod p) * c.1 b_in.castSucc - c.1 c_in.castSucc := by
          simp [fwdFn, Fin.val_last, Quandle.dihedralAct]
        rw [hl]
        -- Core Reidemeister III identity via `Shelf.self_distrib` on `Quandle.Dihedral p`!
        have hsd : ((toDihedral (c.1 a.castSucc) : Quandle.Dihedral p) ◃
            (toDihedral (c.1 b_in.castSucc) ◃ toDihedral (c.1 c_in.castSucc))) =
            ((toDihedral (c.1 a.castSucc) ◃ toDihedral (c.1 b_in.castSucc)) ◃
             (toDihedral (c.1 a.castSucc) ◃ toDihedral (c.1 c_in.castSucc))) :=
          Shelf.self_distrib
        have hsd' : (2 : ZMod p) * c.1 a.castSucc - ((2 : ZMod p) * c.1 b_in.castSucc - c.1 c_in.castSucc) =
            (2 : ZMod p) * ((2 : ZMod p) * c.1 a.castSucc - c.1 b_in.castSucc) -
            ((2 : ZMod p) * c.1 a.castSucc - c.1 c_in.castSucc) := hsd
        linear_combination hsd' + 2 * hL1 - hL2 + hL3
      · simp only [Crossing.map, hfwd_cast]
        exact c.2 (cre.map Fin.castSucc)
          (by rw [hR3.left_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hcre))⟩
    map_add' := fun c₁ c₂ => by
      ext j; simp only [fwdFn, Submodule.coe_add, Pi.add_apply]
      split_ifs
      · rfl
      · simp only [Quandle.dihedralAct]; ring
    map_smul' := fun r c => by
      ext j; simp only [fwdFn, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs
      · rfl
      · simp only [Quandle.dihedralAct]; ring
    invFun := fun c => ⟨bwdFn c.1, by
      intro cr hcr
      rw [hR3.left_eq] at hcr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcr
      have hR1 : (2 : ZMod p) * c.1 a.castSucc = c.1 b_in.castSucc + c.1 b_out.castSucc :=
        c.2 ⟨a.castSucc, b_in.castSucc, b_out.castSucc⟩ (by rw [hR3.right_eq]; simp)
      have hR2 : (2 : ZMod p) * c.1 b_in.castSucc = c.1 c_in.castSucc + c.1 (Fin.last n) :=
        c.2 ⟨b_in.castSucc, c_in.castSucc, Fin.last n⟩ (by rw [hR3.right_eq]; simp)
      have hR3c : (2 : ZMod p) * c.1 a.castSucc = c.1 (Fin.last n) + c.1 c_out.castSucc :=
        c.2 ⟨a.castSucc, Fin.last n, c_out.castSucc⟩ (by rw [hR3.right_eq]; simp)
      rcases hcr with (rfl | rfl | rfl) | ⟨cre, hcre, rfl⟩
      · simp only [hbwd_cast]; exact hR1
      · simp only [hbwd_cast]
        have hl : bwdFn c.1 (Fin.last n) = (2 : ZMod p) * c.1 a.castSucc - c.1 c_in.castSucc := by
          simp [bwdFn, Fin.val_last, Quandle.dihedralAct]
        rw [hl]; ring
      · simp only [hbwd_cast]
        have hl : bwdFn c.1 (Fin.last n) = (2 : ZMod p) * c.1 a.castSucc - c.1 c_in.castSucc := by
          simp [bwdFn, Fin.val_last, Quandle.dihedralAct]
        rw [hl]
        have hsd : ((toDihedral (c.1 a.castSucc) : Quandle.Dihedral p) ◃
            (toDihedral (c.1 b_in.castSucc) ◃ toDihedral (c.1 c_in.castSucc))) =
            ((toDihedral (c.1 a.castSucc) ◃ toDihedral (c.1 b_in.castSucc)) ◃
             (toDihedral (c.1 a.castSucc) ◃ toDihedral (c.1 c_in.castSucc))) :=
          Shelf.self_distrib
        have hsd' : (2 : ZMod p) * c.1 a.castSucc - ((2 : ZMod p) * c.1 b_in.castSucc - c.1 c_in.castSucc) =
            (2 : ZMod p) * ((2 : ZMod p) * c.1 a.castSucc - c.1 b_in.castSucc) -
            ((2 : ZMod p) * c.1 a.castSucc - c.1 c_in.castSucc) := hsd
        linear_combination -hsd' - 2 * hR1 - hR2 + hR3c
      · simp only [Crossing.map, hbwd_cast]
        exact c.2 (cre.map Fin.castSucc)
          (by rw [hR3.right_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hcre))⟩
    left_inv := fun c => by
      ext j
      change bwdFn (fwdFn c.1) j = c.1 j
      by_cases hlt : j.val < n
      · simp [bwdFn, fwdFn, hlt]
      · have hjl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
        subst hjl
        have hL2 : (2 : ZMod p) * c.1 a.castSucc = c.1 c_in.castSucc + c.1 (Fin.last n) :=
          c.2 ⟨a.castSucc, c_in.castSucc, Fin.last n⟩ (by rw [hR3.left_eq]; simp)
        simp only [bwdFn, Fin.val_last, lt_self_iff_false, ↓reduceDIte, hfwd_cast, Quandle.dihedralAct]
        linear_combination hL2
    right_inv := fun c => by
      ext j
      change fwdFn (bwdFn c.1) j = c.1 j
      by_cases hlt : j.val < n
      · simp [fwdFn, bwdFn, hlt]
      · have hjl : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
        subst hjl
        have hR2 : (2 : ZMod p) * c.1 b_in.castSucc = c.1 c_in.castSucc + c.1 (Fin.last n) :=
          c.2 ⟨b_in.castSucc, c_in.castSucc, Fin.last n⟩ (by rw [hR3.right_eq]; simp)
        simp only [fwdFn, Fin.val_last, lt_self_iff_false, ↓reduceDIte, hbwd_cast, Quandle.dihedralAct]
        linear_combination hR2 }

/-- **THEOREM 2 (`reidemeister_invariance_foxNullity`)** (`M2`):
    `foxNullity p D` (`Module.finrank (ZMod p) (foxColoringSpace p D)`) is invariant
    under abstract diagrammatic Reidemeister I, II, and III moves for EVERY prime `p`. -/
theorem reidemeister_invariance_foxNullity (p : ℕ) [Fact p.Prime] :
    (∀ {n : ℕ} {D : KnotDiagram n} {D' : KnotDiagram (n + 1)} {a : Fin n},
      IsReidemeister1 D D' a → foxNullity p D' = foxNullity p D) ∧
    (∀ {n : ℕ} {D : KnotDiagram n} {D' : KnotDiagram (n + 2)} {a b : Fin n},
      IsReidemeister2 D D' a b → foxNullity p D' = foxNullity p D) ∧
    (∀ {n : ℕ} {D_L D_R : KnotDiagram (n + 1)} {a b_in b_out c_in c_out : Fin n},
      IsReidemeister3 D_L D_R a b_in b_out c_in c_out → foxNullity p D_L = foxNullity p D_R) :=
  ⟨fun h => (reidemeister1_linearEquiv p h).finrank_eq.symm,
   fun h => (reidemeister2_linearEquiv p h).finrank_eq.symm,
   fun h => (reidemeister3_linearEquiv p h).finrank_eq⟩

/-! ============================================================================
    SECTION 3: DIRECTED WIRTINGER & SYMMETRIC 2-OF-3 CLOSURES, BITMASK SOUNDNESS,
               ODD-PRIME THREE-TIER SANDWICH (`M3`) & REDUCED LOWER BOUND (`M4`)
    ============================================================================ -/

/-- One step of directed Wirtinger propagation: from `(over, u1)` force `u2`, and from `(over, u2)` force `u1`. -/
def wirtStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) : Finset (Fin n) :=
  D.crossings.foldl (fun T cr =>
    let T1 := if cr.over ∈ S ∧ cr.u1 ∈ S then insert cr.u2 T else T
    if cr.over ∈ S ∧ cr.u2 ∈ S then insert cr.u1 T1 else T1) S

/-- One step of symmetric 2-of-3 Fox propagation: whenever any 2 of `{over, u1, u2}` lie in `S`,
    insert the third arc (unlocking reverse forcing `(u1, u2) → over` for odd primes). -/
def symStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) : Finset (Fin n) :=
  D.crossings.foldl (fun T cr =>
    let T1 := if cr.over ∈ S ∧ cr.u1 ∈ S then insert cr.u2 T else T
    let T2 := if cr.over ∈ S ∧ cr.u2 ∈ S then insert cr.u1 T1 else T1
    if cr.u1 ∈ S ∧ cr.u2 ∈ S then insert cr.over T2 else T2) S

/-- Fixed-point directed Wirtinger closure on `Finset (Fin n)` (iterated `n` steps). -/
def wirtClosure {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (wirtStep D)^[n] S

/-- Fixed-point symmetric 2-of-3 closure on `Finset (Fin n)` (iterated `n` steps). -/
def symClosure {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) : Finset (Fin n) :=
  (symStep D)^[n] S

theorem mem_insert_if {α : Type*} [DecidableEq α] (P : Prop) [Decidable P]
    (a x : α) (T : Finset α) :
    x ∈ (if P then insert a T else T) ↔ x ∈ T ∨ (P ∧ x = a) := by
  by_cases hP : P
  · simp [hP, or_comm]
  · simp [hP]

/-- Characterization of membership in `wirtStep D S`. -/
theorem mem_wirtStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) (x : Fin n) :
    x ∈ wirtStep D S ↔
      x ∈ S ∨ ∃ cr ∈ D.crossings,
        (cr.over ∈ S ∧ cr.u1 ∈ S ∧ x = cr.u2) ∨
        (cr.over ∈ S ∧ cr.u2 ∈ S ∧ x = cr.u1) := by
  have hgen : ∀ (L : List (Crossing n)) (init : Finset (Fin n)),
      x ∈ L.foldl (fun T cr =>
        let T1 := if cr.over ∈ S ∧ cr.u1 ∈ S then insert cr.u2 T else T
        if cr.over ∈ S ∧ cr.u2 ∈ S then insert cr.u1 T1 else T1) init ↔
      x ∈ init ∨ ∃ cr ∈ L,
        (cr.over ∈ S ∧ cr.u1 ∈ S ∧ x = cr.u2) ∨
        (cr.over ∈ S ∧ cr.u2 ∈ S ∧ x = cr.u1) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons cr rest ih =>
      intro init
      simp only [List.foldl_cons, ih, mem_insert_if, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((((hx | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)) | hrest)
        · exact Or.inl hx
        · exact Or.inr (Or.inl (Or.inl ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inr hrest)
      · rintro (hx | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | hrest)
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inr hrest
  exact hgen D.crossings S

/-- Characterization of membership in `symStep D S`. -/
theorem mem_symStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) (x : Fin n) :
    x ∈ symStep D S ↔
      x ∈ S ∨ ∃ cr ∈ D.crossings,
        (cr.over ∈ S ∧ cr.u1 ∈ S ∧ x = cr.u2) ∨
        (cr.over ∈ S ∧ cr.u2 ∈ S ∧ x = cr.u1) ∨
        (cr.u1 ∈ S ∧ cr.u2 ∈ S ∧ x = cr.over) := by
  have hgen : ∀ (L : List (Crossing n)) (init : Finset (Fin n)),
      x ∈ L.foldl (fun T cr =>
        let T1 := if cr.over ∈ S ∧ cr.u1 ∈ S then insert cr.u2 T else T
        let T2 := if cr.over ∈ S ∧ cr.u2 ∈ S then insert cr.u1 T1 else T1
        if cr.u1 ∈ S ∧ cr.u2 ∈ S then insert cr.over T2 else T2) init ↔
      x ∈ init ∨ ∃ cr ∈ L,
        (cr.over ∈ S ∧ cr.u1 ∈ S ∧ x = cr.u2) ∨
        (cr.over ∈ S ∧ cr.u2 ∈ S ∧ x = cr.u1) ∨
        (cr.u1 ∈ S ∧ cr.u2 ∈ S ∧ x = cr.over) := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons cr rest ih =>
      intro init
      simp only [List.foldl_cons, ih, mem_insert_if, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (((((hx | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)) | hrest)
        · exact Or.inl hx
        · exact Or.inr (Or.inl (Or.inl ⟨h1, h2, h3⟩))
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩)))
        · exact Or.inr (Or.inr hrest)
      · rintro (hx | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | hrest)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
        · exact Or.inr hrest
  exact hgen D.crossings S

theorem subset_wirtStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    S ⊆ wirtStep D S := fun x hx => (mem_wirtStep D S x).mpr (Or.inl hx)

theorem subset_symStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    S ⊆ symStep D S := fun x hx => (mem_symStep D S x).mpr (Or.inl hx)

theorem wirtStep_mono {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    wirtStep D S ⊆ wirtStep D T := by
  intro x hx
  rw [mem_wirtStep] at hx ⊢
  rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨cr, hcr, Or.inl ⟨h h1, h h2, rfl⟩⟩
  · exact Or.inr ⟨cr, hcr, Or.inr ⟨h h1, h h2, rfl⟩⟩

theorem symStep_mono {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    symStep D S ⊆ symStep D T := by
  intro x hx
  rw [mem_symStep] at hx ⊢
  rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨cr, hcr, Or.inl ⟨h h1, h h2, rfl⟩⟩
  · exact Or.inr ⟨cr, hcr, Or.inr (Or.inl ⟨h h1, h h2, rfl⟩)⟩
  · exact Or.inr ⟨cr, hcr, Or.inr (Or.inr ⟨h h1, h h2, rfl⟩)⟩

theorem wirtStep_subset_symStep {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    wirtStep D S ⊆ symStep D S := by
  intro x hx
  rw [mem_wirtStep] at hx
  rw [mem_symStep]
  rcases hx with hx | ⟨cr, hcr, h1 | h2⟩
  · exact Or.inl hx
  · exact Or.inr ⟨cr, hcr, Or.inl h1⟩
  · exact Or.inr ⟨cr, hcr, Or.inr (Or.inl h2)⟩

/-- Generic Moore-closure stabilization lemma for any extensive operator on `Finset (Fin n)`. -/
theorem iterate_finset_fixed {n : ℕ} (F : Finset (Fin n) → Finset (Fin n))
    (hext : ∀ S, S ⊆ F S) (S : Finset (Fin n)) :
    F (F^[n] S) = F^[n] S := by
  by_contra hne
  have hlt : ∀ t ≤ n, (F^[t] S).card < (F^[t + 1] S).card := by
    intro t ht
    have hnot : F (F^[t] S) ≠ F^[t] S := by
      intro hfix
      have hconst : ∀ m, F^[t + m] S = F^[t] S := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
      have hn' := hconst (n - t)
      rw [Nat.add_sub_of_le ht] at hn'
      exact hne (by rw [hn', hfix])
    rw [Function.iterate_succ_apply']
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hext _, hnot.symm⟩)
  have hge : ∀ t ≤ n + 1, t ≤ (F^[t] S).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hlt t (by omega)
      omega
  have hbound : (F^[n + 1] S).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (F^[n + 1] S)
  have hbig := hge (n + 1) (le_refl _)
  omega

theorem subset_wirtClosure {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    S ⊆ wirtClosure D S := by
  have hgen : ∀ k, S ⊆ (wirtStep D)^[k] S := fun k => by
    induction k with
    | zero => exact Finset.Subset.refl S
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_wirtStep D _)
  exact hgen n

theorem subset_symClosure {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    S ⊆ symClosure D S := by
  have hgen : ∀ k, S ⊆ (symStep D)^[k] S := fun k => by
    induction k with
    | zero => exact Finset.Subset.refl S
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_symStep D _)
  exact hgen n

theorem wirtClosure_mono {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    wirtClosure D S ⊆ wirtClosure D T := by
  have hgen : ∀ k, (wirtStep D)^[k] S ⊆ (wirtStep D)^[k] T := fun k => by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact wirtStep_mono D ih
  exact hgen n

theorem symClosure_mono {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    symClosure D S ⊆ symClosure D T := by
  have hgen : ∀ k, (symStep D)^[k] S ⊆ (symStep D)^[k] T := fun k => by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact symStep_mono D ih
  exact hgen n

theorem wirtClosure_fixed {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    wirtStep D (wirtClosure D S) = wirtClosure D S :=
  iterate_finset_fixed (wirtStep D) (subset_wirtStep D) S

theorem symClosure_fixed {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    symStep D (symClosure D S) = symClosure D S :=
  iterate_finset_fixed (symStep D) (subset_symStep D) S

theorem wirtClosure_min {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hclosed : wirtStep D T ⊆ T) : wirtClosure D S ⊆ T := by
  have hgen : ∀ k, (wirtStep D)^[k] S ⊆ T := fun k => by
    induction k with
    | zero => exact hST
    | succ k ih => rw [Function.iterate_succ_apply']; exact (wirtStep_mono D ih).trans hclosed
  exact hgen n

theorem symClosure_min {n : ℕ} (D : KnotDiagram n) {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hclosed : symStep D T ⊆ T) : symClosure D S ⊆ T := by
  have hgen : ∀ k, (symStep D)^[k] S ⊆ T := fun k => by
    induction k with
    | zero => exact hST
    | succ k ih => rw [Function.iterate_succ_apply']; exact (symStep_mono D ih).trans hclosed
  exact hgen n

theorem wirtClosure_subset_symClosure {n : ℕ} (D : KnotDiagram n) (S : Finset (Fin n)) :
    wirtClosure D S ⊆ symClosure D S :=
  wirtClosure_min D (subset_symClosure D S)
    ((wirtStep_subset_symStep D _).trans (symClosure_fixed D S).subset)

/-- Kernel-fast bit test using GMP-primitive `Nat.div`, `Nat.pow`, `Nat.mod`. -/
def bitHas (m i : ℕ) : Bool := (m / 2 ^ i) % 2 == 1

/-- Kernel-fast bit set using GMP-primitive `Nat.add`, `Nat.pow`, `Nat.div`, `Nat.mod`. -/
def setBit (m j : ℕ) : ℕ := if bitHas m j then m else m + 2 ^ j

/-- Pure-`Nat` bitmask Wirtinger step (uses kernel-native GMP arithmetic). -/
def wirtStepMask {n : ℕ} (D : KnotDiagram n) (m : ℕ) : ℕ :=
  D.crossings.foldl (fun acc cr =>
    let a1 := if bitHas m cr.over.val && bitHas m cr.u1.val then setBit acc cr.u2.val else acc
    if bitHas m cr.over.val && bitHas m cr.u2.val then setBit a1 cr.u1.val else a1) m

/-- Decode a `Nat` bitmask to a `Finset (Fin n)`. -/
def maskToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => bitHas m i.val = true)

theorem bitHas_setBit (m j i : ℕ) :
    bitHas (setBit m j) i = (bitHas m i || (i == j)) := by
  by_cases hmj : bitHas m j = true
  · simp only [setBit, hmj, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp [hmj]
    · simp [beq_false_of_ne hij]
  · have hmjF : bitHas m j = false := Bool.eq_false_iff.mpr hmj
    simp only [setBit, hmjF, Bool.false_eq_true, ↓reduceIte]
    have hzero : (m / 2 ^ j) % 2 = 0 := by
      have hne : (m / 2 ^ j) % 2 ≠ 1 := by
        intro h1; exact hmj (by unfold bitHas; simp [h1])
      have hlt : (m / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : (i == j) = false := beq_false_of_ne (by omega)
      rw [hne, Bool.or_false]
      unfold bitHas
      have hpow : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by
        have : j = i + (1 + (j - i - 1)) := by omega
        conv_lhs => rw [this, Nat.pow_add, Nat.pow_add, pow_one]
      have hdiv : (m + 2 ^ j) / 2 ^ i = m / 2 ^ i + 2 * 2 ^ (j - i - 1) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · simp only [beq_self_eq_true, Bool.or_true]
      unfold bitHas
      rw [Nat.add_div_right _ (Nat.two_pow_pos i)]
      have : (m / 2 ^ i + 1) % 2 = 1 := by omega
      simp [this]
    · have hne : (i == j) = false := beq_false_of_ne (by omega)
      rw [hne, Bool.or_false]
      unfold bitHas
      have hpow : 2 ^ i = 2 ^ j * (2 * 2 ^ (i - j - 1)) := by
        have : i = j + (1 + (i - j - 1)) := by omega
        conv_lhs => rw [this, Nat.pow_add, Nat.pow_add, pow_one]
      have hq_even : (m % 2 ^ i / 2 ^ j) % 2 = 0 := by
        have hdm := Nat.div_add_mod m (2 ^ i)
        have hdiv : m / 2 ^ j = 2 * 2 ^ (i - j - 1) * (m / 2 ^ i) + m % 2 ^ i / 2 ^ j := by
          conv_lhs => rw [← hdm, hpow]
          rw [mul_assoc, Nat.mul_add_div (Nat.two_pow_pos j), ← hpow]
        rw [hdiv, mul_assoc, Nat.mul_add_mod] at hzero
        exact hzero
      have hq_lt : m % 2 ^ i / 2 ^ j < 2 * 2 ^ (i - j - 1) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), mul_comm, ← hpow]
        exact Nat.mod_lt _ (Nat.two_pow_pos i)
      have hq_le : m % 2 ^ i / 2 ^ j + 1 < 2 * 2 ^ (i - j - 1) := by omega
      have hrem_lt : m % 2 ^ i + 2 ^ j < 2 ^ i := by
        have hdm2 := Nat.div_add_mod (m % 2 ^ i) (2 ^ j)
        have hmod_lt : m % 2 ^ i % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
        have hmul_le : 2 ^ j * (m % 2 ^ i / 2 ^ j + 1) ≤ 2 ^ j * (2 * 2 ^ (i - j - 1) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hpos1 : 1 ≤ 2 * 2 ^ (i - j - 1) := by
          have := Nat.one_le_two_pow (n := i - j - 1); omega
        have hsub : 2 ^ j * (2 * 2 ^ (i - j - 1) - 1) + 2 ^ j = 2 ^ i := by
          rw [hpow, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos1]
        linarith
      have hdiv_eq : (m + 2 ^ j) / 2 ^ i = m / 2 ^ i := by
        have hdm := Nat.div_add_mod m (2 ^ i)
        conv_lhs => rw [← hdm, add_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hrem_lt, add_zero]
      rw [hdiv_eq]

theorem bitHas_ite_setBit_of_left (b : Bool) (m j i : ℕ) (h : bitHas m i = true) :
    bitHas (if b then setBit m j else m) i = true := by
  cases b
  · simpa using h
  · simp [bitHas_setBit, h]

/-- Soundness of bitmask Wirtinger closure: if `wirtStepMask D m = m` and `a, b ∈ maskToFinset n m`,
    then `wirtClosure D {a, b} ⊆ maskToFinset n m`! -/
theorem wirtClosure_pair_subset_of_mask_fixed {n : ℕ} (D : KnotDiagram n) (m : ℕ)
    (hfix : wirtStepMask D m = m) {a b : Fin n}
    (ha : bitHas m a.val = true) (hb : bitHas m b.val = true) :
    wirtClosure D ({a, b} : Finset (Fin n)) ⊆ maskToFinset n m := by
  have hbit_le : ∀ (L : List (Crossing n)) (init : ℕ) (i : Fin n),
      bitHas init i.val = true →
      bitHas (L.foldl (fun acc cr =>
        let a1 := if bitHas m cr.over.val && bitHas m cr.u1.val then setBit acc cr.u2.val else acc
        if bitHas m cr.over.val && bitHas m cr.u2.val then setBit a1 cr.u1.val else a1) init) i.val = true := by
    intro L
    induction L with
    | nil => intro init i hi; exact hi
    | cons cr rest ih =>
      intro init i hi
      simp only [List.foldl_cons]
      exact ih _ i (bitHas_ite_setBit_of_left _ _ _ _ (bitHas_ite_setBit_of_left _ _ _ _ hi))
  have hcr_in : ∀ (L : List (Crossing n)) (init : ℕ) (cr : Crossing n),
      cr ∈ L →
      (bitHas m cr.over.val = true ∧ bitHas m cr.u1.val = true →
        bitHas (L.foldl (fun acc c =>
          let a1 := if bitHas m c.over.val && bitHas m c.u1.val then setBit acc c.u2.val else acc
          if bitHas m c.over.val && bitHas m c.u2.val then setBit a1 c.u1.val else a1) init) cr.u2.val = true) ∧
      (bitHas m cr.over.val = true ∧ bitHas m cr.u2.val = true →
        bitHas (L.foldl (fun acc c =>
          let a1 := if bitHas m c.over.val && bitHas m c.u1.val then setBit acc c.u2.val else acc
          if bitHas m c.over.val && bitHas m c.u2.val then setBit a1 c.u1.val else a1) init) cr.u1.val = true) := by
    intro L
    induction L with
    | nil => intro init cr h; cases h
    | cons c rest ih =>
      intro init cr h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · constructor
        · rintro ⟨ho, hu1⟩
          apply hbit_le rest
          apply bitHas_ite_setBit_of_left
          simp [ho, hu1, bitHas_setBit]
        · rintro ⟨ho, hu2⟩
          apply hbit_le rest
          simp [ho, hu2, bitHas_setBit]
      · exact ih _ cr hrest
  apply wirtClosure_min D
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [maskToFinset, ha, hb]
  · intro x hx
    rw [mem_wirtStep] at hx
    rcases hx with hx | ⟨cr, hcr, ⟨ho, hu1, rfl⟩ | ⟨ho, hu2, rfl⟩⟩
    · exact hx
    · simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ho hu1 ⊢
      rw [← hfix]
      exact (hcr_in D.crossings m cr hcr).1 ⟨ho, hu1⟩
    · simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ho hu2 ⊢
      rw [← hfix]
      exact (hcr_in D.crossings m cr hcr).2 ⟨ho, hu2⟩

/-- Pure-`Nat` bitmask Wirtinger closure (iterated `n` steps) and fast pair-obstruction criterion. -/
def wirtClosureMask {n : ℕ} (D : KnotDiagram n) (m : ℕ) : ℕ :=
  (wirtStepMask D)^[n] m

theorem wirtClosure_pair_ne_univ_of_mask {n : ℕ} (D : KnotDiagram n) {a b : Fin n}
    (hcheck : wirtStepMask D (wirtClosureMask D (setBit (setBit 0 a.val) b.val)) ==
              wirtClosureMask D (setBit (setBit 0 a.val) b.val) ∧
              wirtClosureMask D (setBit (setBit 0 a.val) b.val) < 2 ^ n - 1) :
    wirtClosure D ({a, b} : Finset (Fin n)) ≠ Finset.univ := by
  let m0 := setBit (setBit 0 a.val) b.val
  let mf := wirtClosureMask D m0
  have hfix : wirtStepMask D mf = mf := beq_iff_eq.mp hcheck.1
  have hlt : mf < 2 ^ n - 1 := hcheck.2
  have hmono : ∀ k i, bitHas m0 i = true → bitHas ((wirtStepMask D)^[k] m0) i = true := by
    intro k
    induction k with
    | zero => intro i hi; exact hi
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      have hprev := ih i hi
      have hfold : ∀ (L : List (Crossing n)) (init : ℕ),
          bitHas init i = true →
          bitHas (L.foldl (fun acc cr =>
            let a1 := if bitHas ((wirtStepMask D)^[k] m0) cr.over.val && bitHas ((wirtStepMask D)^[k] m0) cr.u1.val
              then setBit acc cr.u2.val else acc
            if bitHas ((wirtStepMask D)^[k] m0) cr.over.val && bitHas ((wirtStepMask D)^[k] m0) cr.u2.val
              then setBit a1 cr.u1.val else a1) init) i = true := by
        intro L; induction L with
        | nil => intro init h; exact h
        | cons cr rest ihr =>
          intro init h; simp only [List.foldl_cons]
          exact ihr _ (bitHas_ite_setBit_of_left _ _ _ _ (bitHas_ite_setBit_of_left _ _ _ _ h))
      exact hfold D.crossings _ hprev
  have ha0 : bitHas m0 a.val = true := by
    simp [m0, bitHas_setBit]
  have hb0 : bitHas m0 b.val = true := by
    simp [m0, bitHas_setBit]
  have hsub := wirtClosure_pair_subset_of_mask_fixed D mf hfix (hmono n a.val ha0) (hmono n b.val hb0)
  intro huniv
  rw [huniv] at hsub
  have hall : ∀ i < n, (mf / 2 ^ i) % 2 = 1 := fun i hi => by
    have hmem := hsub (Finset.mem_univ (⟨i, hi⟩ : Fin n))
    have hbit : bitHas mf i = true := (Finset.mem_filter.mp hmem).2
    exact beq_iff_eq.mp hbit
  have hge : 2 ^ n - 1 ≤ mf := by
    have hgen : ∀ k ≤ n, 2 ^ k - 1 ≤ mf % 2 ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hmod := hall k (by omega)
        have hdiv1 := Nat.div_add_mod mf (2 ^ k)
        have hdiv2 := Nat.div_add_mod (mf / 2 ^ k) 2
        have hlt1 : mf % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hq : mf = (2 ^ k * 2) * (mf / 2 ^ k / 2) + (mf % 2 ^ k + 2 ^ k * (mf / 2 ^ k % 2)) := by
          have : 2 ^ k * (mf / 2 ^ k) = 2 ^ k * (2 * (mf / 2 ^ k / 2) + mf / 2 ^ k % 2) := by rw [hdiv2]
          linarith
        have hrem : mf % 2 ^ k + 2 ^ k * (mf / 2 ^ k % 2) < 2 ^ k * 2 := by rw [hmod, mul_one]; omega
        have hsplit : mf % 2 ^ (k + 1) = mf % 2 ^ k + 2 ^ k * (mf / 2 ^ k % 2) := by
          rw [Nat.pow_succ]; conv_lhs => rw [hq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        rw [hsplit, hmod, mul_one, Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    have := hgen n (le_refl n)
    exact this.trans (Nat.mod_le mf (2 ^ n))
  omega

/-- Helper: if `S` reaches `Finset.univ` in `k ≤ n` steps of `symStep`, then `symClosure D S = Finset.univ`. -/
theorem symClosure_eq_univ_of_le {n : ℕ} (D : KnotDiagram n) {S : Finset (Fin n)} {k : ℕ}
    (hk : k ≤ n) (h : (symStep D)^[k] S = Finset.univ) : symClosure D S = Finset.univ := by
  have hmono : ∀ t, (symStep D)^[k] S ⊆ (symStep D)^[k + t] S := fun t => by
    induction t with
    | zero => exact Finset.Subset.refl _
    | succ t ih => rw [← Nat.add_assoc, Function.iterate_succ_apply']; exact ih.trans (subset_symStep D _)
  have hsub := hmono (n - k)
  rw [Nat.add_sub_of_le hk, h] at hsub
  exact Finset.eq_univ_of_forall (fun x => hsub (Finset.mem_univ x))

/-- Helper: if `S` reaches `Finset.univ` in `k ≤ n` steps of `wirtStep`, then `wirtClosure D S = Finset.univ`. -/
theorem wirtClosure_eq_univ_of_le {n : ℕ} (D : KnotDiagram n) {S : Finset (Fin n)} {k : ℕ}
    (hk : k ≤ n) (h : (wirtStep D)^[k] S = Finset.univ) : wirtClosure D S = Finset.univ := by
  have hmono : ∀ t, (wirtStep D)^[k] S ⊆ (wirtStep D)^[k + t] S := fun t => by
    induction t with
    | zero => exact Finset.Subset.refl _
    | succ t ih => rw [← Nat.add_assoc, Function.iterate_succ_apply']; exact ih.trans (subset_wirtStep D _)
  have hsub := hmono (n - k)
  rw [Nat.add_sub_of_le hk, h] at hsub
  exact Finset.eq_univ_of_forall (fun x => hsub (Finset.mem_univ x))

/-- Existence of a trivial full seed `Finset.univ` for symmetric 2-of-3 closure. -/
theorem exists_sym_seed {n : ℕ} (D : KnotDiagram n) :
    ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ symClosure D S = Finset.univ :=
  ⟨n, Finset.univ, by simp, Finset.eq_univ_of_forall (fun x => subset_symClosure D Finset.univ (Finset.mem_univ x))⟩

/-- Existence of a trivial full seed `Finset.univ` for directed Wirtinger closure. -/
theorem exists_wirt_seed {n : ℕ} (D : KnotDiagram n) :
    ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ wirtClosure D S = Finset.univ :=
  ⟨n, Finset.univ, by simp, Finset.eq_univ_of_forall (fun x => subset_wirtClosure D Finset.univ (Finset.mem_univ x))⟩

/-- Symmetric 2-of-3 Fox observability number `Z_Fox^sym(D)`: minimum seed cardinality
    whose symmetric 2-of-3 closure covers all arcs of `D`. -/
noncomputable def symObsNum {n : ℕ} (D : KnotDiagram n) : ℕ :=
  open Classical in Nat.find (exists_sym_seed D)

/-- Directed Wirtinger propagation number `ω_Wirt(D)`: minimum seed cardinality
    whose directed Wirtinger closure covers all arcs of `D`. -/
noncomputable def wirtNum {n : ℕ} (D : KnotDiagram n) : ℕ :=
  open Classical in Nat.find (exists_wirt_seed D)

theorem exists_symObsNum_seed {n : ℕ} (D : KnotDiagram n) :
    ∃ S : Finset (Fin n), S.card = symObsNum D ∧ symClosure D S = Finset.univ := by
  classical exact Nat.find_spec (exists_sym_seed D)

theorem exists_wirtNum_seed {n : ℕ} (D : KnotDiagram n) :
    ∃ S : Finset (Fin n), S.card = wirtNum D ∧ wirtClosure D S = Finset.univ := by
  classical exact Nat.find_spec (exists_wirt_seed D)

theorem symObsNum_le_of_seed {n : ℕ} (D : KnotDiagram n) {S : Finset (Fin n)}
    (hS : symClosure D S = Finset.univ) : symObsNum D ≤ S.card := by
  classical exact Nat.find_min' (exists_sym_seed D) ⟨S, rfl, hS⟩

theorem wirtNum_le_of_seed {n : ℕ} (D : KnotDiagram n) {S : Finset (Fin n)}
    (hS : wirtClosure D S = Finset.univ) : wirtNum D ≤ S.card := by
  classical exact Nat.find_min' (exists_wirt_seed D) ⟨S, rfl, hS⟩

theorem le_symObsNum_of_forall {n : ℕ} (D : KnotDiagram n) {k : ℕ}
    (h : ∀ S : Finset (Fin n), symClosure D S = Finset.univ → k ≤ S.card) :
    k ≤ symObsNum D := by
  rcases exists_symObsNum_seed D with ⟨S, hcard, hcl⟩
  rw [← hcard]; exact h S hcl

theorem le_wirtNum_of_forall {n : ℕ} (D : KnotDiagram n) {k : ℕ}
    (h : ∀ S : Finset (Fin n), wirtClosure D S = Finset.univ → k ≤ S.card) :
    k ≤ wirtNum D := by
  rcases exists_wirtNum_seed D with ⟨S, hcard, hcl⟩
  rw [← hcard]; exact h S hcl

/-- Any nonempty diagram (`n + 1 ≥ 1` arcs) satisfies `1 ≤ symObsNum D` and `1 ≤ wirtNum D`. -/
theorem one_le_symObsNum {n : ℕ} (D : KnotDiagram (n + 1)) : 1 ≤ symObsNum D := by
  apply le_symObsNum_of_forall
  intro S hcl
  by_contra hlt
  have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst h0
  have hstep : symStep D ∅ ⊆ ∅ := by
    intro x hx; rw [mem_symStep] at hx
    rcases hx with hx | ⟨cr, _, ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩
    · exact absurd hx (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
  have hsub := symClosure_min D (Finset.Subset.refl ∅) hstep
  rw [hcl] at hsub
  exact Finset.notMem_empty (0 : Fin (n + 1)) (hsub (Finset.mem_univ 0))

theorem one_le_wirtNum {n : ℕ} (D : KnotDiagram (n + 1)) : 1 ≤ wirtNum D := by
  apply le_wirtNum_of_forall
  intro S hcl
  by_contra hlt
  have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst h0
  have hstep : wirtStep D ∅ ⊆ ∅ := by
    intro x hx; rw [mem_wirtStep] at hx
    rcases hx with hx | ⟨cr, _, ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩
    · exact absurd hx (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
    · exact absurd h1 (Finset.notMem_empty _)
  have hsub := wirtClosure_min D (Finset.Subset.refl ∅) hstep
  rw [hcl] at hsub
  exact Finset.notMem_empty (0 : Fin (n + 1)) (hsub (Finset.mem_univ 0))

/-- `2 ≠ 0` in `ZMod p` for every odd prime `p`. -/
theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have hge := (Fact.out : p.Prime).two_le
  omega

/-- **Odd-Prime Symmetric 2-of-3 Step Soundness (`sym_step_sound_odd`)**:
    For every odd prime `p`, if two Fox `p`-colorings agree on `S`, they agree on `symStep D S`. -/
theorem sym_step_sound_odd (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) {n : ℕ}
    (D : KnotDiagram n) {c₁ c₂ : Fin n → ZMod p}
    (hc₁ : IsFoxColoring p D c₁) (hc₂ : IsFoxColoring p D c₂)
    {S : Finset (Fin n)} (hagree : ∀ x ∈ S, c₁ x = c₂ x) :
    ∀ x ∈ symStep D S, c₁ x = c₂ x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hodd
  intro x hx
  rw [mem_symStep] at hx
  rcases hx with hx | ⟨cr, hcr, ⟨ho, hu1, rfl⟩ | ⟨ho, hu2, rfl⟩ | ⟨hu1, hu2, rfl⟩⟩
  · exact hagree x hx
  · have e1 := hc₁ cr hcr; have e2 := hc₂ cr hcr
    rw [hagree cr.over ho, hagree cr.u1 hu1] at e1
    linear_combination e2 - e1
  · have e1 := hc₁ cr hcr; have e2 := hc₂ cr hcr
    rw [hagree cr.over ho, hagree cr.u2 hu2] at e1
    linear_combination e2 - e1
  · have e1 := hc₁ cr hcr; have e2 := hc₂ cr hcr
    rw [hagree cr.u1 hu1, hagree cr.u2 hu2] at e1
    have hmul : (2 : ZMod p) * (c₁ cr.over - c₂ cr.over) = 0 := by linear_combination e1 - e2
    have hsub : c₁ cr.over - c₂ cr.over = 0 := (mul_eq_zero.mp hmul).resolve_left h2
    exact sub_eq_zero.mp hsub

/-- **Symmetric Closure Restriction Injectivity**:
    If `symClosure D S = Finset.univ` and `p` is an odd prime, then restriction
    `foxColoringSpace p D →ₗ[ZMod p] (S → ZMod p)` is injective! -/
theorem sym_forcing_restriction_injective (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) {n : ℕ}
    (D : KnotDiagram n) {S : Finset (Fin n)} (hS : symClosure D S = Finset.univ) :
    Function.Injective (show foxColoringSpace p D →ₗ[ZMod p] (S → ZMod p) from {
      toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }) := by
  intro c₁ c₂ hEq
  have h0 : ∀ x ∈ S, c₁.1 x = c₂.1 x := fun x hx => congrFun hEq ⟨x, hx⟩
  have hiter : ∀ k, ∀ x ∈ (symStep D)^[k] S, c₁.1 x = c₂.1 x := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sym_step_sound_odd p hodd D c₁.2 c₂.2 ih
  ext x
  have hx : x ∈ (symStep D)^[n] S := by rw [← symClosure, hS]; exact Finset.mem_univ x
  exact hiter n x hx

/-- **THEOREM 3 (`odd_prime_three_tier_observability_sandwich`)** (`M3`):
    For EVERY knot/link diagram `D : KnotDiagram n` and EVERY odd prime `p`,
    `foxNullity p D ≤ symObsNum D ≤ wirtNum D`. -/
theorem odd_prime_three_tier_observability_sandwich (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    {n : ℕ} (D : KnotDiagram n) :
    foxNullity p D ≤ symObsNum D ∧ symObsNum D ≤ wirtNum D := by
  constructor
  · rcases exists_symObsNum_seed D with ⟨S, hcard, hcl⟩
    have hle := LinearMap.finrank_le_finrank_of_injective
      (sym_forcing_restriction_injective p hodd D hcl)
    rw [Module.finrank_pi, Fintype.card_coe, hcard] at hle
    exact hle
  · rcases exists_wirtNum_seed D with ⟨S, hcard, hcl⟩
    have hsym : symClosure D S = Finset.univ :=
      Finset.eq_univ_of_forall (fun x => wirtClosure_subset_symClosure D S (hcl ▸ Finset.mem_univ x))
    exact (symObsNum_le_of_seed D hsym).trans (le_of_eq hcard)

/-- A diagram is reduced (non-degenerate) if every crossing has pairwise distinct arcs `(over, u1, u2)`. -/
def IsReducedDiagram {n : ℕ} (D : KnotDiagram n) : Prop :=
  ∀ cr ∈ D.crossings, cr.over ≠ cr.u1 ∧ cr.over ≠ cr.u2 ∧ cr.u1 ≠ cr.u2

/-- **THEOREM 4 (`reduced_diagram_sym_ge_two`)** (`M4`):
    In any reduced diagram on `n ≥ 2` arcs, no singleton seed can trigger even a single symmetric
    2-of-3 step; hence `2 ≤ symObsNum D`. -/
theorem reduced_diagram_sym_ge_two {n : ℕ} (hn : 2 ≤ n) (D : KnotDiagram n)
    (hred : IsReducedDiagram D) : 2 ≤ symObsNum D := by
  apply le_symObsNum_of_forall
  intro S hcl
  by_contra hlt
  have hle1 : S.card ≤ 1 := by omega
  have hstep : symStep D S ⊆ S := by
    intro x hx
    rw [mem_symStep] at hx
    rcases hx with hx | ⟨cr, hcr, ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩⟩
    · exact hx
    · exfalso; exact (hred cr hcr).1 (Finset.card_le_one.mp hle1 _ ha _ hb)
    · exfalso; exact (hred cr hcr).2.1 (Finset.card_le_one.mp hle1 _ ha _ hb)
    · exfalso; exact (hred cr hcr).2.2 (Finset.card_le_one.mp hle1 _ ha _ hb)
  have hcl_sub : symClosure D S ⊆ S := symClosure_min D (Finset.Subset.refl S) hstep
  rw [hcl] at hcl_sub
  have hcard : n ≤ S.card := by
    simpa [Fintype.card_fin] using Finset.card_le_card hcl_sub
  omega

/-- The crossing hypergraph `H_D` of a diagram `D`: each crossing contributes the finset
    `{cr.over, cr.u1, cr.u2}` of its incident arcs. -/
def crossingHypergraph {n : ℕ} (D : KnotDiagram n) : List (Finset (Fin n)) :=
  D.crossings.map (fun cr => ({cr.over, cr.u1, cr.u2} : Finset (Fin n)))

/-- On every reduced diagram `D`, every hyperedge of `crossingHypergraph D` has cardinality `3`
    (`3`-uniform hypergraph). -/
theorem crossingHypergraph_three_uniform {n : ℕ} (D : KnotDiagram n) (hred : IsReducedDiagram D) :
    ∀ e ∈ crossingHypergraph D, e.card = 3 := by
  intro e he
  simp only [crossingHypergraph, List.mem_map] at he
  rcases he with ⟨cr, hcr, rfl⟩
  rcases hred cr hcr with ⟨h1, h2, h3⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

/-- One synchronous step of lazy hypergraph burning (Bonato et al. 2025): burn any vertex `v`
    belonging to a hyperedge `e ∈ H` whose remaining vertices `e \ {v}` are already in `S`. -/
def lazyBurnStep {n : ℕ} (H : List (Finset (Fin n))) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun v => ∃ e ∈ H, v ∈ e ∧ e \ {v} ⊆ S)

/-- `n`-step lazy hypergraph burning closure on `Fin n`. -/
def lazyBurnClosure {n : ℕ} (H : List (Finset (Fin n))) (S : Finset (Fin n)) : Finset (Fin n) :=
  (lazyBurnStep H)^[n] S

theorem subset_lazyBurnStep {n : ℕ} (H : List (Finset (Fin n))) (S : Finset (Fin n)) :
    S ⊆ lazyBurnStep H S := Finset.subset_union_left

theorem exists_lazyBurn_seed {n : ℕ} (H : List (Finset (Fin n))) :
    ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ lazyBurnClosure H S = Finset.univ := by
  refine ⟨n, Finset.univ, by simp, ?_⟩
  have hiter : ∀ t : ℕ, (lazyBurnStep H)^[t] Finset.univ = Finset.univ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      exact Finset.eq_univ_of_forall (fun x => subset_lazyBurnStep H Finset.univ (Finset.mem_univ x))
  exact hiter n

/-- Lazy hypergraph burning number `b_L(H)` (Bonato et al. 2025): minimum seed size whose
    lazy hypergraph burning closure covers all vertices `Fin n`. -/
noncomputable def lazyBurnNum {n : ℕ} (H : List (Finset (Fin n))) : ℕ :=
  open Classical in Nat.find (exists_lazyBurn_seed H)

/-- On every reduced diagram `D`, one step of `symStep D` coincides identically with one step
    of `lazyBurnStep (crossingHypergraph D)`. -/
theorem symStep_eq_lazyBurnStep_of_reduced {n : ℕ} (D : KnotDiagram n) (hred : IsReducedDiagram D)
    (S : Finset (Fin n)) :
    symStep D S = lazyBurnStep (crossingHypergraph D) S := by
  ext x
  rw [mem_symStep]
  simp only [lazyBurnStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    crossingHypergraph, List.mem_map]
  constructor
  · rintro (hx | ⟨cr, hcr, ⟨ho, hu1, rfl⟩ | ⟨ho, hu2, rfl⟩ | ⟨hu1, hu2, rfl⟩⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨{cr.over, cr.u1, cr.u2}, ⟨cr, hcr, rfl⟩, by simp, ?_⟩
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with ⟨rfl | rfl | rfl, hne⟩
      · exact ho
      · exact hu1
      · exact absurd rfl hne
    · refine Or.inr ⟨{cr.over, cr.u1, cr.u2}, ⟨cr, hcr, rfl⟩, by simp, ?_⟩
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with ⟨rfl | rfl | rfl, hne⟩
      · exact ho
      · exact absurd rfl hne
      · exact hu2
    · refine Or.inr ⟨{cr.over, cr.u1, cr.u2}, ⟨cr, hcr, rfl⟩, by simp, ?_⟩
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact hu1
      · exact hu2
  · rintro (hx | ⟨e, ⟨cr, hcr, rfl⟩, hxe, hsub⟩)
    · exact Or.inl hx
    · rcases hred cr hcr with ⟨h1, h2, h3⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl | rfl
      · refine Or.inr ⟨cr, hcr, Or.inr (Or.inr ⟨?_, ?_, rfl⟩)⟩
        · exact hsub (by simp [h1.symm])
        · exact hsub (by simp [h2.symm])
      · refine Or.inr ⟨cr, hcr, Or.inr (Or.inl ⟨?_, ?_, rfl⟩)⟩
        · exact hsub (by simp [h1])
        · exact hsub (by simp [h3.symm])
      · refine Or.inr ⟨cr, hcr, Or.inl ⟨?_, ?_, rfl⟩⟩
        · exact hsub (by simp [h2])
        · exact hsub (by simp [h3])

/-- **Lazy Hypergraph Burning Bridge (`symObsNum_eq_lazyBurnNum_of_reduced`)**:
    For every reduced diagram `D`, `symObsNum D = lazyBurnNum (crossingHypergraph D)` identically. -/
theorem symObsNum_eq_lazyBurnNum_of_reduced {n : ℕ} (D : KnotDiagram n) (hred : IsReducedDiagram D) :
    symObsNum D = lazyBurnNum (crossingHypergraph D) := by
  have hcl : ∀ S : Finset (Fin n), symClosure D S = lazyBurnClosure (crossingHypergraph D) S := by
    intro S
    unfold symClosure lazyBurnClosure
    have hfn : symStep D = lazyBurnStep (crossingHypergraph D) :=
      funext (symStep_eq_lazyBurnStep_of_reduced D hred)
    rw [hfn]
  unfold symObsNum lazyBurnNum
  classical
  congr 1
  funext k
  exact propext ⟨fun ⟨S, hc, h⟩ => ⟨S, hc, by rwa [← hcl S]⟩,
                 fun ⟨S, hc, h⟩ => ⟨S, hc, by rwa [hcl S]⟩⟩

/-! ============================================================================
    SECTION 4: STRICT THREE-TIER SEPARATION (`1 < 2 < 3`) & CHAR-2 INVERSION ON
               THE 6-ARC BORROMEAN LINK (`M5` & `M6`)
    ============================================================================ -/

/-- The 6-arc, 6-crossing 3-braid diagram (`σ₁ σ₂⁻¹ σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`) of the Borromean link. -/
def borromeanDiagram : KnotDiagram 6 where
  crossings :=
    [⟨0, 1, 3⟩, ⟨2, 0, 4⟩, ⟨3, 2, 5⟩, ⟨4, 3, 1⟩, ⟨5, 4, 0⟩, ⟨1, 5, 2⟩]

/-- Helper: every `S : Finset (Fin n)` of cardinality `≤ 2` is contained in some pair `{a, b}`. -/
theorem finset_card_le_two_subset_pair {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)} (h : S.card ≤ 2) :
    ∃ a b : Fin n, S ⊆ {a, b} := by
  by_cases h0 : S = ∅
  · subst h0; exact ⟨⟨0, hn⟩, ⟨0, hn⟩, Finset.empty_subset _⟩
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp h0
    let S' := S.erase a
    have hcard' : S'.card ≤ 1 := by
      have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem ha
      omega
    by_cases h1 : S' = ∅
    · refine ⟨a, a, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst hxa; simp
      · exfalso
        have : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        rw [h1] at this; exact Finset.notMem_empty x this
    · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp h1
      refine ⟨a, b, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst hxa; simp
      · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        have hxb : x = b := Finset.card_le_one.mp hcard' _ hx' _ hb
        subst hxb; simp

/-- General mask certificate for `3 ≤ wirtNum D`: if every pair `{u, v}` reaches a fixed-point
    bitmask strictly below `2 ^ n - 1`, then no 2-arc seed closes under `wirtClosure`. -/
theorem wirtNum_ge_three_of_mask {n : ℕ} (hn : 0 < n) (D : KnotDiagram n)
    (hmask : ∀ u v : Fin n,
      wirtStepMask D (wirtClosureMask D (setBit (setBit 0 u.val) v.val)) ==
      wirtClosureMask D (setBit (setBit 0 u.val) v.val) ∧
      wirtClosureMask D (setBit (setBit 0 u.val) v.val) < 2 ^ n - 1) :
    3 ≤ wirtNum D := by
  apply le_wirtNum_of_forall
  intro S hcl
  by_contra hlt
  rcases finset_card_le_two_subset_pair hn (by omega : S.card ≤ 2) with ⟨a, b, hsub⟩
  have hmono := wirtClosure_mono D hsub
  rw [hcl] at hmono
  exact wirtClosure_pair_ne_univ_of_mask D (hmask a b) (Finset.univ_subset_iff.mp hmono)

/-- **THEOREM 5 (`borromean_strict_three_tier_separation`)** (`M5`):
    On the 6-arc Borromean link diagram `borromeanDiagram`:
      1. For EVERY odd prime `p`, `foxNullity p borromeanDiagram = 1` (only constant colorings,
         proved via direct `2 ≠ 0` elimination `c 4 = c 0 → c 2 = c 0 → c 5 = c 0 → c 3 = c 0 → c 1 = c 0`);
      2. `symObsNum borromeanDiagram = 2` (witnessed by `{0, 1}`);
      3. `wirtNum borromeanDiagram = 3` (no pair closes under `wirtClosure`, while `{0, 1, 2}` closes);
    achieving simultaneous strict three-tier separation `1 < 2 < 3` across ALL odd primes `p`! -/
theorem borromean_strict_three_tier_separation :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → foxNullity p borromeanDiagram = 1) ∧
    symObsNum borromeanDiagram = 2 ∧
    wirtNum borromeanDiagram = 3 := by
  have hred : IsReducedDiagram borromeanDiagram := by
    intro cr hcr
    simp only [borromeanDiagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
    rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsym : symObsNum borromeanDiagram = 2 := by
    apply le_antisymm
    · have hs1 : symStep borromeanDiagram ({0, 1} : Finset (Fin 6)) = {0, 1, 3} := by decide
      have hs2 : symStep borromeanDiagram ({0, 1, 3} : Finset (Fin 6)) = {0, 1, 3, 4} := by decide
      have hs3 : symStep borromeanDiagram ({0, 1, 3, 4} : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
      have hcl : symClosure borromeanDiagram ({0, 1} : Finset (Fin 6)) = Finset.univ := by
        apply symClosure_eq_univ_of_le borromeanDiagram (k := 3) (by decide)
        change symStep borromeanDiagram (symStep borromeanDiagram (symStep borromeanDiagram {0, 1})) = Finset.univ
        rw [hs1, hs2, hs3]; decide
      exact (symObsNum_le_of_seed borromeanDiagram hcl).trans (by decide)
    · exact reduced_diagram_sym_ge_two (by decide) borromeanDiagram hred
  have hwirt : wirtNum borromeanDiagram = 3 := by
    apply le_antisymm
    · have hw1 : wirtStep borromeanDiagram ({0, 1, 2} : Finset (Fin 6)) = Finset.univ := by decide
      have hcl : wirtClosure borromeanDiagram ({0, 1, 2} : Finset (Fin 6)) = Finset.univ :=
        wirtClosure_eq_univ_of_le borromeanDiagram (k := 1) (by decide) hw1
      exact (wirtNum_le_of_seed borromeanDiagram hcl).trans (by decide)
    · exact wirtNum_ge_three_of_mask (by decide) borromeanDiagram (by decide)
  refine ⟨?_, hsym, hwirt⟩
  intro p _ hodd
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hodd
  have hconst : ∀ c : foxColoringSpace p borromeanDiagram, ∀ i : Fin 6, c.1 i = c.1 0 := by
    intro c
    have e0 : (2 : ZMod p) * c.1 0 = c.1 1 + c.1 3 := c.2 ⟨0, 1, 3⟩ (by simp [borromeanDiagram])
    have e1 : (2 : ZMod p) * c.1 2 = c.1 0 + c.1 4 := c.2 ⟨2, 0, 4⟩ (by simp [borromeanDiagram])
    have e2 : (2 : ZMod p) * c.1 3 = c.1 2 + c.1 5 := c.2 ⟨3, 2, 5⟩ (by simp [borromeanDiagram])
    have e3 : (2 : ZMod p) * c.1 4 = c.1 3 + c.1 1 := c.2 ⟨4, 3, 1⟩ (by simp [borromeanDiagram])
    have e4 : (2 : ZMod p) * c.1 5 = c.1 4 + c.1 0 := c.2 ⟨5, 4, 0⟩ (by simp [borromeanDiagram])
    have hc4 : c.1 4 = c.1 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod p) * (c.1 4 - c.1 0) = 0 by linear_combination e3 - e0)).resolve_left h2)
    have hc2 : c.1 2 = c.1 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod p) * (c.1 2 - c.1 0) = 0 by linear_combination e1 + hc4)).resolve_left h2)
    have hc5 : c.1 5 = c.1 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod p) * (c.1 5 - c.1 0) = 0 by linear_combination e4 + hc4)).resolve_left h2)
    have hc3 : c.1 3 = c.1 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod p) * (c.1 3 - c.1 0) = 0 by linear_combination e2 + hc2 + hc5)).resolve_left h2)
    have hc1 : c.1 1 = c.1 0 := by linear_combination -e0 - hc3
    intro i
    fin_cases i
    · rfl
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  let e : foxColoringSpace p borromeanDiagram ≃ₗ[ZMod p] ZMod p :=
    { toFun := fun c => c.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := constColoring p borromeanDiagram
      left_inv := fun c => by ext i; exact (hconst c i).symm
      right_inv := fun _ => rfl }
  unfold foxNullity
  rw [e.finrank_eq, Module.finrank_self]

/-- **THEOREM 6 (`borromean_char2_inversion`)** (`M6`):
    At characteristic `p = 2`, the Fox equation `2 * c(over) = c(u1) + c(u2)` collapses to
    `c(u1) = c(u2)`, decoupling the 3 link components `{0,4}`, `{1,3}`, `{2,5}` and yielding
    `foxNullity 2 borromeanDiagram = 3 > 2 = symObsNum borromeanDiagram` — a sharp inversion
    of the odd-prime observability upper bound! -/
theorem borromean_char2_inversion :
    foxNullity 2 borromeanDiagram = 3 ∧
    symObsNum borromeanDiagram < foxNullity 2 borromeanDiagram := by
  have h2zero : (2 : ZMod 2) = 0 := rfl
  let fromVecFn (v : Fin 3 → ZMod 2) : Fin 6 → ZMod 2 := fun j =>
    match j.val with
    | 0 => v 0
    | 1 => v 1
    | 2 => v 2
    | 3 => v 1
    | 4 => v 0
    | _ => v 2
  let e : foxColoringSpace 2 borromeanDiagram ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun c i => match i.val with
        | 0 => c.1 0
        | 1 => c.1 1
        | _ => c.1 2
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      invFun := fun v => ⟨fromVecFn v, by
        intro cr hcr
        simp only [borromeanDiagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
        rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only [fromVecFn]; rw [h2zero, zero_mul]; symm; exact CharTwo.add_self_eq_zero _)⟩
      left_inv := fun c => by
        ext j
        have e0 : (0 : ZMod 2) = c.1 1 + c.1 3 := by
          have h := c.2 ⟨0, 1, 3⟩ (by simp [borromeanDiagram]); rw [h2zero, zero_mul] at h; exact h
        have e1 : (0 : ZMod 2) = c.1 0 + c.1 4 := by
          have h := c.2 ⟨2, 0, 4⟩ (by simp [borromeanDiagram]); rw [h2zero, zero_mul] at h; exact h
        have e2 : (0 : ZMod 2) = c.1 2 + c.1 5 := by
          have h := c.2 ⟨3, 2, 5⟩ (by simp [borromeanDiagram]); rw [h2zero, zero_mul] at h; exact h
        have h13 : c.1 1 = c.1 3 := CharTwo.add_eq_zero.mp e0.symm
        have h04 : c.1 0 = c.1 4 := CharTwo.add_eq_zero.mp e1.symm
        have h25 : c.1 2 = c.1 5 := CharTwo.add_eq_zero.mp e2.symm
        fin_cases j
        · rfl
        · rfl
        · rfl
        · exact h13
        · exact h04
        · exact h25
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  have hnull : foxNullity 2 borromeanDiagram = 3 := by
    unfold foxNullity
    rw [e.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hnull, by rw [hnull, borromean_strict_three_tier_separation.2.1]; decide⟩

/-! ============================================================================
    SECTION 5: STRICT SEPARATION BELOW DIRECTED WIRTINGER NUMBER ON `knot85Diagram`
               (AND BONUS WITNESS `knot820Diagram`, `M7`)
    ============================================================================ -/

/-- `7` is prime (used for `ZMod 7` Fox colorings of `8_5`). -/
scoped instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The 8-arc, 8-crossing 3-braid diagram (`σ₁³ σ₂⁻¹ σ₁³ σ₂⁻¹`) of the prime 3-bridge knot `8_5`. -/
def knot85Diagram : KnotDiagram 8 where
  crossings :=
    [⟨0, 1, 3⟩, ⟨3, 0, 4⟩, ⟨4, 3, 5⟩, ⟨2, 4, 1⟩,
     ⟨5, 2, 6⟩, ⟨6, 5, 7⟩, ⟨7, 6, 0⟩, ⟨1, 7, 2⟩]

/-- Bonus 8-arc, 8-crossing 3-braid diagram (`σ₁³ σ₂⁻¹ σ₁⁻³ σ₂⁻¹`) of the prime 3-bridge knot `8_20`. -/
def knot820Diagram : KnotDiagram 8 where
  crossings :=
    [⟨0, 1, 3⟩, ⟨3, 0, 4⟩, ⟨4, 3, 5⟩, ⟨2, 4, 1⟩,
     ⟨2, 5, 6⟩, ⟨6, 2, 0⟩, ⟨0, 6, 7⟩, ⟨1, 7, 2⟩]

/-- Explicit non-constant `ZMod 3` Fox coloring `[0, 1, 1, 2, 1, 0, 2, 1]` of `knot85Diagram`. -/
def knot85F3NonConst : foxColoringSpace 3 knot85Diagram :=
  ⟨fun i => match i.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 0 | 6 => 2 | _ => 1,
   by
    intro cr hcr
    simp only [knot85Diagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
    rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- Explicit non-constant `ZMod 7` Fox coloring `[0, 1, 3, 6, 5, 4, 5, 6]` of `knot85Diagram`. -/
def knot85F7NonConst : foxColoringSpace 7 knot85Diagram :=
  ⟨fun i => match i.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 5 | _ => 6,
   by
    intro cr hcr
    simp only [knot85Diagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
    rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- Helper: any diagram with a non-constant coloring `c` (`c 0 = 0`, `c 1 = 1`) has `2 ≤ foxNullity p D`. -/
theorem two_le_foxNullity_of_nonconst (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    (D : KnotDiagram n) (c : foxColoringSpace p D)
    (hc0 : c.1 ⟨0, by omega⟩ = 0) (hc1 : c.1 ⟨1, by omega⟩ = 1) :
    2 ≤ foxNullity p D := by
  let φ : (Fin 2 → ZMod p) →ₗ[ZMod p] foxColoringSpace p D := {
    toFun := fun v => v 0 • constColoring p D 1 + v 1 • c
    map_add' := fun u v => by
      ext i; change (u 0 + v 0) * 1 + (u 1 + v 1) * c.1 i =
        (u 0 * 1 + u 1 * c.1 i) + (v 0 * 1 + v 1 * c.1 i); ring
    map_smul' := fun r v => by
      ext i; change (r * v 0) * 1 + (r * v 1) * c.1 i =
        r * (v 0 * 1 + v 1 * c.1 i); ring
  }
  have hinj : Function.Injective φ := by
    intro u v hEq
    have h0 : u 0 * 1 + u 1 * c.1 ⟨0, by omega⟩ = v 0 * 1 + v 1 * c.1 ⟨0, by omega⟩ :=
      congrArg (fun f => f.1 ⟨0, by omega⟩) hEq
    have h1 : u 0 * 1 + u 1 * c.1 ⟨1, by omega⟩ = v 0 * 1 + v 1 * c.1 ⟨1, by omega⟩ :=
      congrArg (fun f => f.1 ⟨1, by omega⟩) hEq
    rw [hc0, mul_zero, add_zero, mul_zero, add_zero, mul_one, mul_one] at h0
    rw [hc1, mul_one, mul_one, mul_one, mul_one, h0] at h1
    have hu1 : u 1 = v 1 := add_left_cancel h1
    ext i; fin_cases i
    · exact h0
    · exact hu1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  exact hle

/-- Fast step-by-step witness that `{0, 1}` symmetrically forces all 8 arcs of `knot85Diagram`. -/
theorem knot85_sym_seed_01 :
    symClosure knot85Diagram ({0, 1} : Finset (Fin 8)) = Finset.univ := by
  have hs1 : symStep knot85Diagram ({0, 1} : Finset (Fin 8)) = {0, 1, 3} := by decide
  have hs2 : symStep knot85Diagram ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 4} := by decide
  have hs3 : symStep knot85Diagram ({0, 1, 3, 4} : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5} := by decide
  have hs4 : symStep knot85Diagram ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) = Finset.univ := by decide
  apply symClosure_eq_univ_of_le knot85Diagram (k := 4) (by decide)
  change symStep knot85Diagram (symStep knot85Diagram (symStep knot85Diagram (symStep knot85Diagram {0, 1}))) = Finset.univ
  rw [hs1, hs2, hs3, hs4]

/-- Fast step-by-step witness that `{0, 1, 2}` Wirtinger-forces all 8 arcs of `knot85Diagram`. -/
theorem knot85_wirt_seed_012 :
    wirtClosure knot85Diagram ({0, 1, 2} : Finset (Fin 8)) = Finset.univ := by
  have hw1 : wirtStep knot85Diagram ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 3, 4, 7} := by decide
  have hw2 : wirtStep knot85Diagram ({0, 1, 2, 3, 4, 7} : Finset (Fin 8)) = Finset.univ := by decide
  apply wirtClosure_eq_univ_of_le knot85Diagram (k := 2) (by decide)
  change wirtStep knot85Diagram (wirtStep knot85Diagram {0, 1, 2}) = Finset.univ
  rw [hw1, hw2]

/-- **THEOREM 7 (`knot_8_5_strict_below_bridge`)** (`M7`):
    On the 8-arc, 8-crossing diagram `knot85Diagram` (combinatorial 3-braid diagram representing `8_5`):
      1. Exact parallel symmetric propagation trajectory from `{0, 1}`:
         `{0, 1} → {0, 1, 3} → {0, 1, 3, 4} → {0, 1, 2, 3, 4, 5}` (reverse-forcing over-arc `2`
         from under-arcs `{4, 1}` at crossing `⟨2, 4, 1⟩`) `→ Finset.univ`, proving
         `symObsNum knot85Diagram = 2`;
      2. No 2-element seed closes under `wirtClosure` while `{0, 1, 2}` closes, proving
         `wirtNum knot85Diagram = 3` (strict separation `symObsNum = 2 < 3 = wirtNum`);
      3. `foxNullity 3 knot85Diagram = 2` and `foxNullity 7 knot85Diagram = 2`;
      4. Bonus witness `knot820Diagram` also achieves `symObsNum knot820Diagram = 2 < 3 = wirtNum knot820Diagram`.
    (Note: the identifier name `knot_8_5_strict_below_bridge` is retained for backwards compatibility;
    3D topological bridge number is not formalized in Lean.) -/
theorem knot_8_5_strict_below_bridge :
    (symStep knot85Diagram {0, 1} = {0, 1, 3} ∧
     symStep knot85Diagram {0, 1, 3} = {0, 1, 3, 4} ∧
     symStep knot85Diagram {0, 1, 3, 4} = {0, 1, 2, 3, 4, 5} ∧
     symStep knot85Diagram {0, 1, 2, 3, 4, 5} = Finset.univ) ∧
    symObsNum knot85Diagram = 2 ∧
    wirtNum knot85Diagram = 3 ∧
    foxNullity 3 knot85Diagram = 2 ∧
    foxNullity 7 knot85Diagram = 2 ∧
    symObsNum knot820Diagram = 2 ∧
    wirtNum knot820Diagram = 3 := by
  have hred85 : IsReducedDiagram knot85Diagram := by
    intro cr hcr
    simp only [knot85Diagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
    rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hred820 : IsReducedDiagram knot820Diagram := by
    intro cr hcr
    simp only [knot820Diagram, List.mem_cons, List.not_mem_nil, or_false] at hcr
    rcases hcr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htraj :
      symStep knot85Diagram {0, 1} = {0, 1, 3} ∧
      symStep knot85Diagram {0, 1, 3} = {0, 1, 3, 4} ∧
      symStep knot85Diagram {0, 1, 3, 4} = {0, 1, 2, 3, 4, 5} ∧
      symStep knot85Diagram {0, 1, 2, 3, 4, 5} = Finset.univ :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hsym85 : symObsNum knot85Diagram = 2 := by
    apply le_antisymm
    · exact (symObsNum_le_of_seed knot85Diagram knot85_sym_seed_01).trans (by decide)
    · exact reduced_diagram_sym_ge_two (by decide) knot85Diagram hred85
  have hwirt85 : wirtNum knot85Diagram = 3 := by
    apply le_antisymm
    · exact (wirtNum_le_of_seed knot85Diagram knot85_wirt_seed_012).trans (by decide)
    · exact wirtNum_ge_three_of_mask (by decide) knot85Diagram (by decide)
  have hnull3 : foxNullity 3 knot85Diagram = 2 := by
    apply le_antisymm
    · calc foxNullity 3 knot85Diagram
          ≤ symObsNum knot85Diagram := (odd_prime_three_tier_observability_sandwich 3 (by decide) knot85Diagram).1
        _ = 2 := hsym85
    · exact two_le_foxNullity_of_nonconst 3 (by decide) knot85Diagram knot85F3NonConst rfl rfl
  have hnull7 : foxNullity 7 knot85Diagram = 2 := by
    apply le_antisymm
    · calc foxNullity 7 knot85Diagram
          ≤ symObsNum knot85Diagram := (odd_prime_three_tier_observability_sandwich 7 (by decide) knot85Diagram).1
        _ = 2 := hsym85
    · exact two_le_foxNullity_of_nonconst 7 (by decide) knot85Diagram knot85F7NonConst rfl rfl
  have hsym820 : symObsNum knot820Diagram = 2 := by
    apply le_antisymm
    · have hs1 : symStep knot820Diagram ({0, 1} : Finset (Fin 8)) = {0, 1, 3} := by decide
      have hs2 : symStep knot820Diagram ({0, 1, 3} : Finset (Fin 8)) = {0, 1, 3, 4} := by decide
      have hs3 : symStep knot820Diagram ({0, 1, 3, 4} : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5} := by decide
      have hs4 : symStep knot820Diagram ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) = Finset.univ := by decide
      have hcl : symClosure knot820Diagram ({0, 1} : Finset (Fin 8)) = Finset.univ := by
        apply symClosure_eq_univ_of_le knot820Diagram (k := 4) (by decide)
        change symStep knot820Diagram (symStep knot820Diagram (symStep knot820Diagram (symStep knot820Diagram {0, 1}))) = Finset.univ
        rw [hs1, hs2, hs3, hs4]
      exact (symObsNum_le_of_seed knot820Diagram hcl).trans (by decide)
    · exact reduced_diagram_sym_ge_two (by decide) knot820Diagram hred820
  have hwirt820 : wirtNum knot820Diagram = 3 := by
    apply le_antisymm
    · have hw1 : wirtStep knot820Diagram ({0, 1, 2} : Finset (Fin 8)) = {0, 1, 2, 3, 4, 7} := by decide
      have hw2 : wirtStep knot820Diagram ({0, 1, 2, 3, 4, 7} : Finset (Fin 8)) = Finset.univ := by decide
      have hcl : wirtClosure knot820Diagram ({0, 1, 2} : Finset (Fin 8)) = Finset.univ := by
        apply wirtClosure_eq_univ_of_le knot820Diagram (k := 2) (by decide)
        change wirtStep knot820Diagram (wirtStep knot820Diagram {0, 1, 2}) = Finset.univ
        rw [hw1, hw2]
      exact (wirtNum_le_of_seed knot820Diagram hcl).trans (by decide)
    · exact wirtNum_ge_three_of_mask (by decide) knot820Diagram (by decide)
  exact ⟨htraj, hsym85, hwirt85, hnull3, hnull7, hsym820, hwirt820⟩

/-! ============================================================================
    SECTION 6: GENERAL 1-ARC-IDENTIFIED 1-SUM GLUING (`connectSum`) BOUNDS,
               EXACT ADDITIVITY & INFINITE LINEAR-GAP FAMILY `iterated85` (`M8` & `M9`)
    ============================================================================ -/

/-- Left embedding `Fin (n₁ + 1) → Fin (n₁ + n₂ + 1)` preserving the gluing arc `0`. -/
def glueLeft {n₁ n₂ : ℕ} (i : Fin (n₁ + 1)) : Fin (n₁ + n₂ + 1) :=
  ⟨i.val, by omega⟩

/-- Right embedding `Fin (n₂ + 1) → Fin (n₁ + n₂ + 1)` sending `0 ↦ 0` and `j + 1 ↦ n₁ + 1 + j`. -/
def glueRight {n₁ n₂ : ℕ} (j : Fin (n₂ + 1)) : Fin (n₁ + n₂ + 1) :=
  if _ : j.val = 0 then ⟨0, by omega⟩ else ⟨n₁ + j.val, by omega⟩

theorem glueLeft_inj {n₁ n₂ : ℕ} : Function.Injective (glueLeft (n₁ := n₁) (n₂ := n₂)) := by
  intro a b h
  have hv : a.val = b.val := congrArg (fun x : Fin (n₁ + n₂ + 1) => x.val) h
  exact Fin.ext hv

theorem glueRight_inj {n₁ n₂ : ℕ} : Function.Injective (glueRight (n₁ := n₁) (n₂ := n₂)) := by
  intro a b h
  have hv := congrArg Fin.val h
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact Fin.ext (by omega)
  · simp only [glueRight, ha, hb, ↓reduceDIte] at hv; omega
  · simp only [glueRight, ha, hb, ↓reduceDIte] at hv; omega
  · simp only [glueRight, ha, hb, ↓reduceDIte] at hv; exact Fin.ext (by omega)

theorem glueLeft_zero {n₁ n₂ : ℕ} : glueLeft (n₁ := n₁) (n₂ := n₂) 0 = 0 := rfl

theorem glueRight_zero {n₁ n₂ : ℕ} : glueRight (n₁ := n₁) (n₂ := n₂) 0 = 0 := by
  apply Fin.ext; simp [glueRight]

theorem glueLeft_eq_glueRight_iff {n₁ n₂ : ℕ} (i : Fin (n₁ + 1)) (j : Fin (n₂ + 1)) :
    glueLeft (n₂ := n₂) i = glueRight (n₁ := n₁) j ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    by_cases hj : j.val = 0
    · simp only [glueLeft, glueRight, hj, ↓reduceDIte] at hv
      exact ⟨Fin.ext hv, Fin.ext hj⟩
    · simp only [glueLeft, glueRight, hj, ↓reduceDIte] at hv
      have := i.isLt; omega
  · rintro ⟨rfl, rfl⟩; simp [glueLeft_zero, glueRight_zero]

/-- 1-arc-identified 1-sum gluing `connectSum D₁ D₂` identifying arc `0` of `D₁` and `D₂`:
    `n₁ + n₂ + 1` arcs and `|C₁| + |C₂|` crossings. (This is an abstract hypergraph/diagram
    1-sum gluing along a shared arc `0`, distinct from a planar knot-diagram connected sum
    which splices two arcs and preserves arc under-degree 2.) -/
def connectSum {n₁ n₂ : ℕ} (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1)) :
    KnotDiagram (n₁ + n₂ + 1) where
  crossings :=
    D₁.crossings.map (Crossing.map (glueLeft (n₂ := n₂))) ++
    D₂.crossings.map (Crossing.map (glueRight (n₁ := n₁)))

/-- Every element of `Fin (n₁ + n₂ + 1)` lies in the image of `glueLeft` or `glueRight`. -/
theorem eq_glueLeft_or_glueRight {n₁ n₂ : ℕ} (x : Fin (n₁ + n₂ + 1)) :
    (∃ i : Fin (n₁ + 1), glueLeft (n₂ := n₂) i = x) ∨
    (∃ j : Fin (n₂ + 1), glueRight (n₁ := n₁) j = x) := by
  by_cases h : x.val < n₁ + 1
  · left; exact ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · right
    refine ⟨⟨x.val - n₁, by omega⟩, Fin.ext ?_⟩
    have hne : x.val - n₁ ≠ 0 := by omega
    simp only [glueRight, hne, ↓reduceDIte]; omega

/-- Pullback of a subset `S ⊆ Fin (n₁ + n₂ + 1)` to the left summand `Fin (n₁ + 1)`. -/
def pullLeft {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂ + 1))) : Finset (Fin (n₁ + 1)) :=
  Finset.univ.filter (fun i => glueLeft (n₂ := n₂) i ∈ S)

/-- Pullback of a subset `S ⊆ Fin (n₁ + n₂ + 1)` to the right summand `Fin (n₂ + 1)`. -/
def pullRight {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂ + 1))) : Finset (Fin (n₂ + 1)) :=
  Finset.univ.filter (fun j => glueRight (n₁ := n₁) j ∈ S)

theorem mem_pullLeft {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂ + 1))) (i : Fin (n₁ + 1)) :
    i ∈ pullLeft S ↔ glueLeft (n₂ := n₂) i ∈ S := by
  simp [pullLeft]

theorem mem_pullRight {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂ + 1))) (j : Fin (n₂ + 1)) :
    j ∈ pullRight S ↔ glueRight (n₁ := n₁) j ∈ S := by
  simp [pullRight]

/-- Exact cardinality decomposition of `S ⊆ Fin (n₁ + n₂ + 1)` along the shared gluing arc `0`. -/
theorem card_eq_pullLeft_add_pullRight {n₁ n₂ : ℕ} (S : Finset (Fin (n₁ + n₂ + 1))) :
    S.card = (pullLeft S).card + (pullRight S).card - (if (0 : Fin (n₁ + n₂ + 1)) ∈ S then 1 else 0) := by
  let L := (pullLeft S).image (glueLeft (n₂ := n₂))
  let R := (pullRight S).image (glueRight (n₁ := n₁))
  have hS : S = L ∪ R := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_image, mem_pullLeft, mem_pullRight]
    constructor
    · intro hx
      rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨i, hx, rfl⟩
      · exact Or.inr ⟨j, hx, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
  have hL : L.card = (pullLeft S).card := Finset.card_image_of_injective _ glueLeft_inj
  have hR : R.card = (pullRight S).card := Finset.card_image_of_injective _ glueRight_inj
  have hI : (L ∩ R).card = if (0 : Fin (n₁ + n₂ + 1)) ∈ S then 1 else 0 := by
    by_cases h0 : (0 : Fin (n₁ + n₂ + 1)) ∈ S
    · have heq : L ∩ R = {0} := by
        ext x
        simp only [L, R, Finset.mem_inter, Finset.mem_image, mem_pullLeft, mem_pullRight, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨i, _, rfl⟩, ⟨j, _, hjx⟩⟩
          have h := (glueLeft_eq_glueRight_iff i j).mp hjx.symm
          rw [h.1]; rfl
        · rintro rfl
          exact ⟨⟨0, h0, glueLeft_zero⟩, ⟨0, h0, glueRight_zero⟩⟩
      simp [heq, h0]
    · have heq : L ∩ R = ∅ := by
        ext x
        simp only [L, R, Finset.mem_inter, Finset.mem_image, mem_pullLeft, mem_pullRight, Finset.notMem_empty, iff_false]
        rintro ⟨⟨i, hi, rfl⟩, ⟨j, _, hjx⟩⟩
        have h := (glueLeft_eq_glueRight_iff i j).mp hjx.symm
        rw [h.1, glueLeft_zero] at hi
        exact h0 hi
      simp [heq, h0]
  have hu := Finset.card_union_add_card_inter L R
  rw [← hS, hL, hR, hI] at hu
  omega

/-- Embedding monotonicity of `symClosure` under `glueLeft` and `glueRight`. -/
theorem image_symClosure_subset_connectSum {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    (S₁ : Finset (Fin (n₁ + 1))) (S₂ : Finset (Fin (n₂ + 1))) :
    (symClosure D₁ S₁).image (glueLeft (n₂ := n₂)) ⊆
      symClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight) ∧
    (symClosure D₂ S₂).image (glueRight (n₁ := n₁)) ⊆
      symClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight) := by
  let U := symClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight)
  have hU_fix : symStep (connectSum D₁ D₂) U = U := symClosure_fixed _ _
  have hU_sub : S₁.image glueLeft ∪ S₂.image glueRight ⊆ U := subset_symClosure _ _
  constructor
  · have hcl : symClosure D₁ S₁ ⊆ pullLeft U := by
      apply symClosure_min D₁
      · intro i hi; rw [mem_pullLeft]; exact hU_sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      · intro x hx
        rw [mem_symStep] at hx
        rw [mem_pullLeft]
        rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
        · exact (mem_pullLeft U x).mp hx
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueLeft, List.mem_append_left _ (List.mem_map_of_mem hcr),
            Or.inl ⟨(mem_pullLeft U _).mp h1, (mem_pullLeft U _).mp h2, rfl⟩⟩
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueLeft, List.mem_append_left _ (List.mem_map_of_mem hcr),
            Or.inr (Or.inl ⟨(mem_pullLeft U _).mp h1, (mem_pullLeft U _).mp h2, rfl⟩)⟩
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueLeft, List.mem_append_left _ (List.mem_map_of_mem hcr),
            Or.inr (Or.inr ⟨(mem_pullLeft U _).mp h1, (mem_pullLeft U _).mp h2, rfl⟩)⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (mem_pullLeft U i).mp (hcl hi)
  · have hcl : symClosure D₂ S₂ ⊆ pullRight U := by
      apply symClosure_min D₂
      · intro j hj; rw [mem_pullRight]; exact hU_sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      · intro x hx
        rw [mem_symStep] at hx
        rw [mem_pullRight]
        rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
        · exact (mem_pullRight U x).mp hx
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueRight, List.mem_append_right _ (List.mem_map_of_mem hcr),
            Or.inl ⟨(mem_pullRight U _).mp h1, (mem_pullRight U _).mp h2, rfl⟩⟩
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueRight, List.mem_append_right _ (List.mem_map_of_mem hcr),
            Or.inr (Or.inl ⟨(mem_pullRight U _).mp h1, (mem_pullRight U _).mp h2, rfl⟩)⟩
        · rw [← hU_fix, mem_symStep]
          exact Or.inr ⟨cr.map glueRight, List.mem_append_right _ (List.mem_map_of_mem hcr),
            Or.inr (Or.inr ⟨(mem_pullRight U _).mp h1, (mem_pullRight U _).mp h2, rfl⟩)⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact (mem_pullRight U j).mp (hcl hj)

/-- Embedding monotonicity of `wirtClosure` under `glueLeft` and `glueRight`. -/
theorem image_wirtClosure_subset_connectSum {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    (S₁ : Finset (Fin (n₁ + 1))) (S₂ : Finset (Fin (n₂ + 1))) :
    (wirtClosure D₁ S₁).image (glueLeft (n₂ := n₂)) ⊆
      wirtClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight) ∧
    (wirtClosure D₂ S₂).image (glueRight (n₁ := n₁)) ⊆
      wirtClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight) := by
  let U := wirtClosure (connectSum D₁ D₂) (S₁.image glueLeft ∪ S₂.image glueRight)
  have hU_fix : wirtStep (connectSum D₁ D₂) U = U := wirtClosure_fixed _ _
  have hU_sub : S₁.image glueLeft ∪ S₂.image glueRight ⊆ U := subset_wirtClosure _ _
  constructor
  · have hcl : wirtClosure D₁ S₁ ⊆ pullLeft U := by
      apply wirtClosure_min D₁
      · intro i hi; rw [mem_pullLeft]; exact hU_sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      · intro x hx
        rw [mem_wirtStep] at hx
        rw [mem_pullLeft]
        rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
        · exact (mem_pullLeft U x).mp hx
        · rw [← hU_fix, mem_wirtStep]
          exact Or.inr ⟨cr.map glueLeft, List.mem_append_left _ (List.mem_map_of_mem hcr),
            Or.inl ⟨(mem_pullLeft U _).mp h1, (mem_pullLeft U _).mp h2, rfl⟩⟩
        · rw [← hU_fix, mem_wirtStep]
          exact Or.inr ⟨cr.map glueLeft, List.mem_append_left _ (List.mem_map_of_mem hcr),
            Or.inr ⟨(mem_pullLeft U _).mp h1, (mem_pullLeft U _).mp h2, rfl⟩⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (mem_pullLeft U i).mp (hcl hi)
  · have hcl : wirtClosure D₂ S₂ ⊆ pullRight U := by
      apply wirtClosure_min D₂
      · intro j hj; rw [mem_pullRight]; exact hU_sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      · intro x hx
        rw [mem_wirtStep] at hx
        rw [mem_pullRight]
        rcases hx with hx | ⟨cr, hcr, ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩⟩
        · exact (mem_pullRight U x).mp hx
        · rw [← hU_fix, mem_wirtStep]
          exact Or.inr ⟨cr.map glueRight, List.mem_append_right _ (List.mem_map_of_mem hcr),
            Or.inl ⟨(mem_pullRight U _).mp h1, (mem_pullRight U _).mp h2, rfl⟩⟩
        · rw [← hU_fix, mem_wirtStep]
          exact Or.inr ⟨cr.map glueRight, List.mem_append_right _ (List.mem_map_of_mem hcr),
            Or.inr ⟨(mem_pullRight U _).mp h1, (mem_pullRight U _).mp h2, rfl⟩⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact (mem_pullRight U j).mp (hcl hj)

/-- **Upper-bound subadditivity helper for `symClosure` on `connectSum`**. -/
theorem connectSum_sym_seed_union {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    {S₁ : Finset (Fin (n₁ + 1))} {S₂ : Finset (Fin (n₂ + 1))}
    (h01 : (0 : Fin (n₁ + 1)) ∈ S₁) (h02 : (0 : Fin (n₂ + 1)) ∈ S₂)
    (hc1 : symClosure D₁ S₁ = Finset.univ) (hc2 : symClosure D₂ S₂ = Finset.univ) :
    let S := S₁.image (glueLeft (n₂ := n₂)) ∪ S₂.image (glueRight (n₁ := n₁))
    (0 : Fin (n₁ + n₂ + 1)) ∈ S ∧
    S.card = S₁.card + S₂.card - 1 ∧
    symClosure (connectSum D₁ D₂) S = Finset.univ := by
  intro S
  have h0S : (0 : Fin (n₁ + n₂ + 1)) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, h01, glueLeft_zero⟩)
  have hL : S₁.image (glueLeft (n₂ := n₂)) ∩ S₂.image (glueRight (n₁ := n₁)) = {0} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, ⟨j, _, hjx⟩⟩
      rw [(glueLeft_eq_glueRight_iff i j).mp hjx.symm |>.1]; rfl
    · rintro rfl
      exact ⟨⟨0, h01, glueLeft_zero⟩, ⟨0, h02, glueRight_zero⟩⟩
  have hcard : S.card = S₁.card + S₂.card - 1 := by
    have hu := Finset.card_union_add_card_inter (S₁.image (glueLeft (n₂ := n₂))) (S₂.image (glueRight (n₁ := n₁)))
    rw [hL, Finset.card_singleton, Finset.card_image_of_injective _ glueLeft_inj,
        Finset.card_image_of_injective _ glueRight_inj] at hu
    have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h01⟩
    dsimp only [S]
    omega
  have hcl : symClosure (connectSum D₁ D₂) S = Finset.univ := by
    have ⟨h1, h2⟩ := image_symClosure_subset_connectSum D₁ D₂ S₁ S₂
    rw [hc1] at h1; rw [hc2] at h2
    apply Finset.eq_univ_of_forall; intro x
    rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact h1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact h2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact ⟨h0S, hcard, hcl⟩

/-- **Upper-bound subadditivity helper for `wirtClosure` on `connectSum`**. -/
theorem connectSum_wirt_seed_union {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    {S₁ : Finset (Fin (n₁ + 1))} {S₂ : Finset (Fin (n₂ + 1))}
    (h01 : (0 : Fin (n₁ + 1)) ∈ S₁) (h02 : (0 : Fin (n₂ + 1)) ∈ S₂)
    (hc1 : wirtClosure D₁ S₁ = Finset.univ) (hc2 : wirtClosure D₂ S₂ = Finset.univ) :
    let S := S₁.image (glueLeft (n₂ := n₂)) ∪ S₂.image (glueRight (n₁ := n₁))
    (0 : Fin (n₁ + n₂ + 1)) ∈ S ∧
    S.card = S₁.card + S₂.card - 1 ∧
    wirtClosure (connectSum D₁ D₂) S = Finset.univ := by
  intro S
  have h0S : (0 : Fin (n₁ + n₂ + 1)) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, h01, glueLeft_zero⟩)
  have hL : S₁.image (glueLeft (n₂ := n₂)) ∩ S₂.image (glueRight (n₁ := n₁)) = {0} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, ⟨j, _, hjx⟩⟩
      rw [(glueLeft_eq_glueRight_iff i j).mp hjx.symm |>.1]; rfl
    · rintro rfl
      exact ⟨⟨0, h01, glueLeft_zero⟩, ⟨0, h02, glueRight_zero⟩⟩
  have hcard : S.card = S₁.card + S₂.card - 1 := by
    have hu := Finset.card_union_add_card_inter (S₁.image (glueLeft (n₂ := n₂))) (S₂.image (glueRight (n₁ := n₁)))
    rw [hL, Finset.card_singleton, Finset.card_image_of_injective _ glueLeft_inj,
        Finset.card_image_of_injective _ glueRight_inj] at hu
    have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h01⟩
    dsimp only [S]
    omega
  have hcl : wirtClosure (connectSum D₁ D₂) S = Finset.univ := by
    have ⟨h1, h2⟩ := image_wirtClosure_subset_connectSum D₁ D₂ S₁ S₂
    rw [hc1] at h1; rw [hc2] at h2
    apply Finset.eq_univ_of_forall; intro x
    rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact h1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact h2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact ⟨h0S, hcard, hcl⟩

/-- Unconditional closed-union lemma for `symStep` on `connectSum`. -/
theorem connectSum_sym_closed_union {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    {T₁ : Finset (Fin (n₁ + 1))} {T₂ : Finset (Fin (n₂ + 1))}
    (h1 : symStep D₁ T₁ ⊆ T₁) (h2 : symStep D₂ T₂ ⊆ T₂)
    (h0 : ((0 : Fin (n₁ + 1)) ∈ T₁) ↔ ((0 : Fin (n₂ + 1)) ∈ T₂)) :
    symStep (connectSum D₁ D₂) (T₁.image glueLeft ∪ T₂.image glueRight) ⊆
      T₁.image glueLeft ∪ T₂.image glueRight := by
  let U := T₁.image (glueLeft (n₂ := n₂)) ∪ T₂.image (glueRight (n₁ := n₁))
  have hmemL : ∀ i : Fin (n₁ + 1), glueLeft (n₂ := n₂) i ∈ U ↔ i ∈ T₁ := fun i => by
    simp only [U, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨i', hi', heq⟩ | ⟨j', hj', heq⟩)
      · rw [← glueLeft_inj heq]; exact hi'
      · have hij := (glueLeft_eq_glueRight_iff i j').mp heq.symm
        rw [hij.1]; rw [hij.2] at hj'; exact h0.mpr hj'
    · intro hi; exact Or.inl ⟨i, hi, rfl⟩
  have hmemR : ∀ j : Fin (n₂ + 1), glueRight (n₁ := n₁) j ∈ U ↔ j ∈ T₂ := fun j => by
    simp only [U, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨i', hi', heq⟩ | ⟨j', hj', heq⟩)
      · have hij := (glueLeft_eq_glueRight_iff i' j).mp heq
        rw [hij.2]; rw [hij.1] at hi'; exact h0.mp hi'
      · rw [← glueRight_inj heq]; exact hj'
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  intro x hx
  rw [mem_symStep] at hx
  rcases hx with hx | ⟨cr, hcr, hcase⟩
  · exact hx
  · simp only [connectSum, List.mem_append, List.mem_map] at hcr
    rcases hcr with ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
    · rcases hcase with ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩
      · exact (hmemL _).mpr (h1 ((mem_symStep D₁ T₁ _).mpr
          (Or.inr ⟨c1, hc1, Or.inl ⟨(hmemL _).mp ha, (hmemL _).mp hb, rfl⟩⟩)))
      · exact (hmemL _).mpr (h1 ((mem_symStep D₁ T₁ _).mpr
          (Or.inr ⟨c1, hc1, Or.inr (Or.inl ⟨(hmemL _).mp ha, (hmemL _).mp hb, rfl⟩)⟩)))
      · exact (hmemL _).mpr (h1 ((mem_symStep D₁ T₁ _).mpr
          (Or.inr ⟨c1, hc1, Or.inr (Or.inr ⟨(hmemL _).mp ha, (hmemL _).mp hb, rfl⟩)⟩)))
    · rcases hcase with ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩
      · exact (hmemR _).mpr (h2 ((mem_symStep D₂ T₂ _).mpr
          (Or.inr ⟨c2, hc2, Or.inl ⟨(hmemR _).mp ha, (hmemR _).mp hb, rfl⟩⟩)))
      · exact (hmemR _).mpr (h2 ((mem_symStep D₂ T₂ _).mpr
          (Or.inr ⟨c2, hc2, Or.inr (Or.inl ⟨(hmemR _).mp ha, (hmemR _).mp hb, rfl⟩)⟩)))
      · exact (hmemR _).mpr (h2 ((mem_symStep D₂ T₂ _).mpr
          (Or.inr ⟨c2, hc2, Or.inr (Or.inr ⟨(hmemR _).mp ha, (hmemR _).mp hb, rfl⟩)⟩)))

/-- Unconditional closed-union lemma for `wirtStep` on `connectSum`. -/
theorem connectSum_wirt_closed_union {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1))
    {T₁ : Finset (Fin (n₁ + 1))} {T₂ : Finset (Fin (n₂ + 1))}
    (h1 : wirtStep D₁ T₁ ⊆ T₁) (h2 : wirtStep D₂ T₂ ⊆ T₂)
    (h0 : ((0 : Fin (n₁ + 1)) ∈ T₁) ↔ ((0 : Fin (n₂ + 1)) ∈ T₂)) :
    wirtStep (connectSum D₁ D₂) (T₁.image glueLeft ∪ T₂.image glueRight) ⊆
      T₁.image glueLeft ∪ T₂.image glueRight := by
  let U := T₁.image (glueLeft (n₂ := n₂)) ∪ T₂.image (glueRight (n₁ := n₁))
  have hmemL : ∀ i : Fin (n₁ + 1), glueLeft (n₂ := n₂) i ∈ U ↔ i ∈ T₁ := fun i => by
    simp only [U, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨i', hi', heq⟩ | ⟨j', hj', heq⟩)
      · rw [← glueLeft_inj heq]; exact hi'
      · have hij := (glueLeft_eq_glueRight_iff i j').mp heq.symm
        rw [hij.1]; rw [hij.2] at hj'; exact h0.mpr hj'
    · intro hi; exact Or.inl ⟨i, hi, rfl⟩
  have hmemR : ∀ j : Fin (n₂ + 1), glueRight (n₁ := n₁) j ∈ U ↔ j ∈ T₂ := fun j => by
    simp only [U, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨i', hi', heq⟩ | ⟨j', hj', heq⟩)
      · have hij := (glueLeft_eq_glueRight_iff i' j).mp heq
        rw [hij.2]; rw [hij.1] at hi'; exact h0.mp hi'
      · rw [← glueRight_inj heq]; exact hj'
    · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  intro x hx
  rw [mem_wirtStep] at hx
  rcases hx with hx | ⟨cr, hcr, hcase⟩
  · exact hx
  · simp only [connectSum, List.mem_append, List.mem_map] at hcr
    rcases hcr with ⟨c1, hc1, rfl⟩ | ⟨c2, hc2, rfl⟩
    · rcases hcase with ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩
      · exact (hmemL _).mpr (h1 ((mem_wirtStep D₁ T₁ _).mpr
          (Or.inr ⟨c1, hc1, Or.inl ⟨(hmemL _).mp ha, (hmemL _).mp hb, rfl⟩⟩)))
      · exact (hmemL _).mpr (h1 ((mem_wirtStep D₁ T₁ _).mpr
          (Or.inr ⟨c1, hc1, Or.inr ⟨(hmemL _).mp ha, (hmemL _).mp hb, rfl⟩⟩)))
    · rcases hcase with ⟨ha, hb, rfl⟩ | ⟨ha, hb, rfl⟩
      · exact (hmemR _).mpr (h2 ((mem_wirtStep D₂ T₂ _).mpr
          (Or.inr ⟨c2, hc2, Or.inl ⟨(hmemR _).mp ha, (hmemR _).mp hb, rfl⟩⟩)))
      · exact (hmemR _).mpr (h2 ((mem_wirtStep D₂ T₂ _).mpr
          (Or.inr ⟨c2, hc2, Or.inr ⟨(hmemR _).mp ha, (hmemR _).mp hb, rfl⟩⟩)))

/-- Exact `foxNullity` additivity under `connectSum` for EVERY prime `p`:
    `foxNullity p (connectSum D₁ D₂) = foxNullity p D₁ + foxNullity p D₂ - 1`. -/
theorem connectSum_foxNullity (p : ℕ) [Fact p.Prime] {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1)) :
    foxNullity p (connectSum D₁ D₂) = foxNullity p D₁ + foxNullity p D₂ - 1 := by
  let eval0 : foxColoringSpace p D₂ →ₗ[ZMod p] ZMod p := {
    toFun := fun c => c.1 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hsurj : LinearMap.range eval0 = ⊤ := by
    rw [eq_top_iff]; intro a _
    exact ⟨constColoring p D₂ a, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker eval0
  rw [hsurj, finrank_top, Module.finrank_self] at hrn
  let bwdFn (c₁ : Fin (n₁ + 1) → ZMod p) (c₂ : Fin (n₂ + 1) → ZMod p) :
      Fin (n₁ + n₂ + 1) → ZMod p := fun x =>
    if h : x.val < n₁ + 1 then c₁ ⟨x.val, h⟩ else c₂ ⟨x.val - n₁, by omega⟩ + c₁ 0
  have hbwd_L : ∀ c₁ c₂ (i : Fin (n₁ + 1)), bwdFn c₁ c₂ (glueLeft i) = c₁ i := fun c₁ c₂ i => by
    simp only [bwdFn, glueLeft, i.isLt, ↓reduceDIte]
  have hbwd_R : ∀ c₁ c₂, c₂ 0 = 0 → ∀ (j : Fin (n₂ + 1)), bwdFn c₁ c₂ (glueRight j) = c₂ j + c₁ 0 := by
    intro c₁ c₂ h0 j
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      simp only [glueRight_zero, bwdFn, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, h0, zero_add]
      rfl
    · have hge : ¬ (n₁ + j.val < n₁ + 1) := by omega
      simp only [glueRight, hj, ↓reduceDIte, bwdFn, hge]
      have hsub : (⟨n₁ + j.val - n₁, by omega⟩ : Fin (n₂ + 1)) = j := Fin.ext (by change n₁ + j.val - n₁ = j.val; omega)
      rw [hsub]
  let projL : foxColoringSpace p (connectSum D₁ D₂) →ₗ[ZMod p] foxColoringSpace p D₁ := {
    toFun := fun c => ⟨fun i => c.1 (glueLeft i), fun cr hcr =>
      c.2 (cr.map glueLeft) (List.mem_append_left _ (List.mem_map_of_mem hcr))⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hprojL_surj : LinearMap.range projL = ⊤ := by
    rw [eq_top_iff]; intro c₁ _
    refine ⟨⟨bwdFn c₁.1 (fun _ => 0), ?_⟩, ?_⟩
    · intro cr hcr
      simp only [connectSum, List.mem_append, List.mem_map] at hcr
      rcases hcr with ⟨cr₁, hcr₁, rfl⟩ | ⟨cr₂, hcr₂, rfl⟩
      · simp only [Crossing.map, hbwd_L]; exact c₁.2 cr₁ hcr₁
      · simp only [Crossing.map, hbwd_R c₁.1 (fun _ => 0) rfl]; ring
    · ext i; exact hbwd_L c₁.1 (fun _ => 0) i
  let eker : LinearMap.ker projL ≃ₗ[ZMod p] LinearMap.ker eval0 := {
    toFun := fun c =>
      ⟨⟨fun j => c.1.1 (glueRight j), fun cr hcr =>
          c.1.2 (cr.map glueRight) (List.mem_append_right _ (List.mem_map_of_mem hcr))⟩,
       by
         change c.1.1 (glueRight 0) = 0
         rw [glueRight_zero, ← glueLeft_zero]
         exact congrFun (congrArg Subtype.val c.2) 0⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun c₂ =>
      ⟨⟨bwdFn (fun _ => 0) c₂.1.1, by
        intro cr hcr
        simp only [connectSum, List.mem_append, List.mem_map] at hcr
        rcases hcr with ⟨cr₁, _, rfl⟩ | ⟨cr₂, hcr₂, rfl⟩
        · simp only [Crossing.map, hbwd_L]; ring
        · simp only [Crossing.map, hbwd_R (fun _ => 0) c₂.1.1 c₂.2, add_zero]
          exact c₂.1.2 cr₂ hcr₂⟩,
       by ext i; exact hbwd_L (fun _ => 0) c₂.1.1 i⟩
    left_inv := fun c => by
      apply Subtype.ext; ext x
      by_cases hx : x.val < n₁ + 1
      · change bwdFn (fun _ => 0) (fun j => c.1.1 (glueRight j)) x = c.1.1 x
        simp only [bwdFn, hx, ↓reduceDIte]
        have hgl : glueLeft (n₂ := n₂) ⟨x.val, hx⟩ = x := Fin.ext rfl
        have h0 : c.1.1 (glueLeft (n₂ := n₂) ⟨x.val, hx⟩) = 0 :=
          congrFun (congrArg Subtype.val c.2) ⟨x.val, hx⟩
        rw [← hgl, h0]
      · change bwdFn (fun _ => 0) (fun j => c.1.1 (glueRight j)) x = c.1.1 x
        simp only [bwdFn, hx, ↓reduceDIte, add_zero]
        have hgr : glueRight (n₁ := n₁) ⟨x.val - n₁, by omega⟩ = x := by
          apply Fin.ext
          have hne : x.val - n₁ ≠ 0 := by omega
          simp only [glueRight, hne, ↓reduceDIte]; omega
        rw [hgr]
    right_inv := fun c₂ => by
      apply Subtype.ext; ext j
      change bwdFn (fun _ => 0) c₂.1.1 (glueRight j) = c₂.1.1 j
      rw [hbwd_R (fun _ => 0) c₂.1.1 c₂.2 j, add_zero]
  }
  have hfin := LinearMap.finrank_range_add_finrank_ker projL
  rw [hprojL_surj, finrank_top, eker.finrank_eq] at hfin
  unfold foxNullity
  omega

/-- **THEOREM 8 (`connected_sum_observability_bounds`)** (`M8`):
    For ANY two diagrams `D₁ : KnotDiagram (n₁ + 1)` and `D₂ : KnotDiagram (n₂ + 1)` glued at arc `0`:
      1. **Unconditional lower bounds**:
         `symObsNum D₁ + symObsNum D₂ - 1 ≤ symObsNum (connectSum D₁ D₂)` and
         `wirtNum D₁ + wirtNum D₂ - 1 ≤ wirtNum (connectSum D₁ D₂)`;
      2. **Subadditivity (hence exact additivity)** when optimal seeds contain the gluing arc `0`:
         `symObsNum (connectSum D₁ D₂) = symObsNum D₁ + symObsNum D₂ - 1` and
         `wirtNum (connectSum D₁ D₂) = wirtNum D₁ + wirtNum D₂ - 1`;
      3. **Exact `foxNullity` additivity** for every prime `p`. -/
theorem connected_sum_observability_bounds {n₁ n₂ : ℕ}
    (D₁ : KnotDiagram (n₁ + 1)) (D₂ : KnotDiagram (n₂ + 1)) :
    (symObsNum D₁ + symObsNum D₂ - 1 ≤ symObsNum (connectSum D₁ D₂)) ∧
    (wirtNum D₁ + wirtNum D₂ - 1 ≤ wirtNum (connectSum D₁ D₂)) ∧
    ((∃ S₁ : Finset (Fin (n₁ + 1)), (0 : Fin (n₁ + 1)) ∈ S₁ ∧ S₁.card = symObsNum D₁ ∧ symClosure D₁ S₁ = Finset.univ) →
     (∃ S₂ : Finset (Fin (n₂ + 1)), (0 : Fin (n₂ + 1)) ∈ S₂ ∧ S₂.card = symObsNum D₂ ∧ symClosure D₂ S₂ = Finset.univ) →
     symObsNum (connectSum D₁ D₂) = symObsNum D₁ + symObsNum D₂ - 1) ∧
    ((∃ S₁ : Finset (Fin (n₁ + 1)), (0 : Fin (n₁ + 1)) ∈ S₁ ∧ S₁.card = wirtNum D₁ ∧ wirtClosure D₁ S₁ = Finset.univ) →
     (∃ S₂ : Finset (Fin (n₂ + 1)), (0 : Fin (n₂ + 1)) ∈ S₂ ∧ S₂.card = wirtNum D₂ ∧ wirtClosure D₂ S₂ = Finset.univ) →
     wirtNum (connectSum D₁ D₂) = wirtNum D₁ + wirtNum D₂ - 1) ∧
    (∀ (p : ℕ) [Fact p.Prime], foxNullity p (connectSum D₁ D₂) = foxNullity p D₁ + foxNullity p D₂ - 1) := by
  have hsym_lb : symObsNum D₁ + symObsNum D₂ - 1 ≤ symObsNum (connectSum D₁ D₂) := by
    apply le_symObsNum_of_forall
    intro S hcl
    let S₁ := pullLeft S
    let S₂ := pullRight S
    have h10 : symClosure D₁ (insert 0 S₁) = Finset.univ := by
      let T₁ := symClosure D₁ (insert 0 S₁)
      let T₂ := symClosure D₂ (insert 0 S₂)
      have h01 : (0 : Fin (n₁ + 1)) ∈ T₁ := subset_symClosure D₁ _ (Finset.mem_insert_self 0 S₁)
      have h02 : (0 : Fin (n₂ + 1)) ∈ T₂ := subset_symClosure D₂ _ (Finset.mem_insert_self 0 S₂)
      have hU_cl := connectSum_sym_closed_union D₁ D₂ (symClosure_fixed D₁ _).subset
        (symClosure_fixed D₂ _).subset (iff_of_true h01 h02)
      have hSU : S ⊆ T₁.image glueLeft ∪ T₂.image glueRight := by
        intro x hx
        rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_symClosure D₁ _
            (Finset.mem_insert_of_mem ((mem_pullLeft S i).mpr hx))))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_symClosure D₂ _
            (Finset.mem_insert_of_mem ((mem_pullRight S j).mpr hx))))
      have hall := symClosure_min (connectSum D₁ D₂) hSU hU_cl
      rw [hcl] at hall
      apply Finset.eq_univ_of_forall; intro i
      have hi := hall (Finset.mem_univ (glueLeft (n₂ := n₂) i))
      simp only [Finset.mem_union, Finset.mem_image] at hi
      rcases hi with ⟨i', hi', heq⟩ | ⟨j', _, heq⟩
      · rw [← glueLeft_inj heq]; exact hi'
      · rw [(glueLeft_eq_glueRight_iff i j').mp heq.symm |>.1]; exact h01
    have h20 : symClosure D₂ (insert 0 S₂) = Finset.univ := by
      let T₁ := symClosure D₁ (insert 0 S₁)
      let T₂ := symClosure D₂ (insert 0 S₂)
      have h01 : (0 : Fin (n₁ + 1)) ∈ T₁ := subset_symClosure D₁ _ (Finset.mem_insert_self 0 S₁)
      have h02 : (0 : Fin (n₂ + 1)) ∈ T₂ := subset_symClosure D₂ _ (Finset.mem_insert_self 0 S₂)
      have hU_cl := connectSum_sym_closed_union D₁ D₂ (symClosure_fixed D₁ _).subset
        (symClosure_fixed D₂ _).subset (iff_of_true h01 h02)
      have hSU : S ⊆ T₁.image glueLeft ∪ T₂.image glueRight := by
        intro x hx
        rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_symClosure D₁ _
            (Finset.mem_insert_of_mem ((mem_pullLeft S i).mpr hx))))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_symClosure D₂ _
            (Finset.mem_insert_of_mem ((mem_pullRight S j).mpr hx))))
      have hall := symClosure_min (connectSum D₁ D₂) hSU hU_cl
      rw [hcl] at hall
      apply Finset.eq_univ_of_forall; intro j
      have hj := hall (Finset.mem_univ (glueRight (n₁ := n₁) j))
      simp only [Finset.mem_union, Finset.mem_image] at hj
      rcases hj with ⟨i', _, heq⟩ | ⟨j', hj', heq⟩
      · rw [(glueLeft_eq_glueRight_iff i' j).mp heq |>.2]; exact h02
      · rw [← glueRight_inj heq]; exact hj'
    have hcard : S.card = S₁.card + S₂.card - (if (0 : Fin (n₁ + n₂ + 1)) ∈ S then 1 else 0) :=
      card_eq_pullLeft_add_pullRight S
    have h1pos : 1 ≤ symObsNum D₁ := one_le_symObsNum D₁
    have h2pos : 1 ≤ symObsNum D₂ := one_le_symObsNum D₂
    by_cases h0S : (0 : Fin (n₁ + n₂ + 1)) ∈ S
    · have h01 : (0 : Fin (n₁ + 1)) ∈ S₁ := (mem_pullLeft S 0).mpr h0S
      have h02 : (0 : Fin (n₂ + 1)) ∈ S₂ := (mem_pullRight S 0).mpr h0S
      have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h01⟩
      rw [Finset.insert_eq_of_mem h01] at h10
      rw [Finset.insert_eq_of_mem h02] at h20
      have hb1 := symObsNum_le_of_seed D₁ h10
      have hb2 := symObsNum_le_of_seed D₂ h20
      simp only [h0S, ↓reduceIte] at hcard
      omega
    · have hor : (0 : Fin (n₁ + 1)) ∈ symClosure D₁ S₁ ∨ (0 : Fin (n₂ + 1)) ∈ symClosure D₂ S₂ := by
        by_contra hno
        push Not at hno
        have hU_cl := connectSum_sym_closed_union D₁ D₂ (symClosure_fixed D₁ S₁).subset
          (symClosure_fixed D₂ S₂).subset (iff_of_false hno.1 hno.2)
        have hSU : S ⊆ (symClosure D₁ S₁).image glueLeft ∪ (symClosure D₂ S₂).image glueRight := by
          intro x hx
          rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_symClosure D₁ S₁ ((mem_pullLeft S i).mpr hx)))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_symClosure D₂ S₂ ((mem_pullRight S j).mpr hx)))
        have hall := symClosure_min (connectSum D₁ D₂) hSU hU_cl
        rw [hcl] at hall
        have h0in := hall (Finset.mem_univ (0 : Fin (n₁ + n₂ + 1)))
        simp only [Finset.mem_union, Finset.mem_image] at h0in
        rcases h0in with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
        · have hi0 : i = 0 := glueLeft_inj (heq.trans glueLeft_zero.symm)
          exact hno.1 (hi0 ▸ hi)
        · have hj0 : j = 0 := glueRight_inj (heq.trans glueRight_zero.symm)
          exact hno.2 (hj0 ▸ hj)
      simp only [h0S, ↓reduceIte, Nat.sub_zero] at hcard
      rcases hor with h01 | h02
      · have h1_alone : symClosure D₁ S₁ = Finset.univ := by
          have hsub : insert 0 S₁ ⊆ symClosure D₁ S₁ :=
            Finset.insert_subset h01 (subset_symClosure D₁ S₁)
          have hmin := symClosure_min D₁ hsub (symClosure_fixed D₁ S₁).subset
          rw [h10] at hmin
          exact Finset.eq_univ_of_forall (fun i => hmin (Finset.mem_univ i))
        have hb1 := symObsNum_le_of_seed D₁ h1_alone
        have hb2 : symObsNum D₂ ≤ S₂.card + 1 :=
          (symObsNum_le_of_seed D₂ h20).trans (Finset.card_insert_le 0 S₂)
        omega
      · have h2_alone : symClosure D₂ S₂ = Finset.univ := by
          have hsub : insert 0 S₂ ⊆ symClosure D₂ S₂ :=
            Finset.insert_subset h02 (subset_symClosure D₂ S₂)
          have hmin := symClosure_min D₂ hsub (symClosure_fixed D₂ S₂).subset
          rw [h20] at hmin
          exact Finset.eq_univ_of_forall (fun j => hmin (Finset.mem_univ j))
        have hb1 : symObsNum D₁ ≤ S₁.card + 1 :=
          (symObsNum_le_of_seed D₁ h10).trans (Finset.card_insert_le 0 S₁)
        have hb2 := symObsNum_le_of_seed D₂ h2_alone
        omega
  have hwirt_lb : wirtNum D₁ + wirtNum D₂ - 1 ≤ wirtNum (connectSum D₁ D₂) := by
    apply le_wirtNum_of_forall
    intro S hcl
    let S₁ := pullLeft S
    let S₂ := pullRight S
    have h10 : wirtClosure D₁ (insert 0 S₁) = Finset.univ := by
      let T₁ := wirtClosure D₁ (insert 0 S₁)
      let T₂ := wirtClosure D₂ (insert 0 S₂)
      have h01 : (0 : Fin (n₁ + 1)) ∈ T₁ := subset_wirtClosure D₁ _ (Finset.mem_insert_self 0 S₁)
      have h02 : (0 : Fin (n₂ + 1)) ∈ T₂ := subset_wirtClosure D₂ _ (Finset.mem_insert_self 0 S₂)
      have hU_cl := connectSum_wirt_closed_union D₁ D₂ (wirtClosure_fixed D₁ _).subset
        (wirtClosure_fixed D₂ _).subset (iff_of_true h01 h02)
      have hSU : S ⊆ T₁.image glueLeft ∪ T₂.image glueRight := by
        intro x hx
        rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₁ _
            (Finset.mem_insert_of_mem ((mem_pullLeft S i).mpr hx))))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₂ _
            (Finset.mem_insert_of_mem ((mem_pullRight S j).mpr hx))))
      have hall := wirtClosure_min (connectSum D₁ D₂) hSU hU_cl
      rw [hcl] at hall
      apply Finset.eq_univ_of_forall; intro i
      have hi := hall (Finset.mem_univ (glueLeft (n₂ := n₂) i))
      simp only [Finset.mem_union, Finset.mem_image] at hi
      rcases hi with ⟨i', hi', heq⟩ | ⟨j', _, heq⟩
      · rw [← glueLeft_inj heq]; exact hi'
      · rw [(glueLeft_eq_glueRight_iff i j').mp heq.symm |>.1]; exact h01
    have h20 : wirtClosure D₂ (insert 0 S₂) = Finset.univ := by
      let T₁ := wirtClosure D₁ (insert 0 S₁)
      let T₂ := wirtClosure D₂ (insert 0 S₂)
      have h01 : (0 : Fin (n₁ + 1)) ∈ T₁ := subset_wirtClosure D₁ _ (Finset.mem_insert_self 0 S₁)
      have h02 : (0 : Fin (n₂ + 1)) ∈ T₂ := subset_wirtClosure D₂ _ (Finset.mem_insert_self 0 S₂)
      have hU_cl := connectSum_wirt_closed_union D₁ D₂ (wirtClosure_fixed D₁ _).subset
        (wirtClosure_fixed D₂ _).subset (iff_of_true h01 h02)
      have hSU : S ⊆ T₁.image glueLeft ∪ T₂.image glueRight := by
        intro x hx
        rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₁ _
            (Finset.mem_insert_of_mem ((mem_pullLeft S i).mpr hx))))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₂ _
            (Finset.mem_insert_of_mem ((mem_pullRight S j).mpr hx))))
      have hall := wirtClosure_min (connectSum D₁ D₂) hSU hU_cl
      rw [hcl] at hall
      apply Finset.eq_univ_of_forall; intro j
      have hj := hall (Finset.mem_univ (glueRight (n₁ := n₁) j))
      simp only [Finset.mem_union, Finset.mem_image] at hj
      rcases hj with ⟨i', _, heq⟩ | ⟨j', hj', heq⟩
      · rw [(glueLeft_eq_glueRight_iff i' j).mp heq |>.2]; exact h02
      · rw [← glueRight_inj heq]; exact hj'
    have hcard : S.card = S₁.card + S₂.card - (if (0 : Fin (n₁ + n₂ + 1)) ∈ S then 1 else 0) :=
      card_eq_pullLeft_add_pullRight S
    have h1pos : 1 ≤ wirtNum D₁ := one_le_wirtNum D₁
    have h2pos : 1 ≤ wirtNum D₂ := one_le_wirtNum D₂
    by_cases h0S : (0 : Fin (n₁ + n₂ + 1)) ∈ S
    · have h01 : (0 : Fin (n₁ + 1)) ∈ S₁ := (mem_pullLeft S 0).mpr h0S
      have h02 : (0 : Fin (n₂ + 1)) ∈ S₂ := (mem_pullRight S 0).mpr h0S
      have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h01⟩
      rw [Finset.insert_eq_of_mem h01] at h10
      rw [Finset.insert_eq_of_mem h02] at h20
      have hb1 := wirtNum_le_of_seed D₁ h10
      have hb2 := wirtNum_le_of_seed D₂ h20
      simp only [h0S, ↓reduceIte] at hcard
      omega
    · have hor : (0 : Fin (n₁ + 1)) ∈ wirtClosure D₁ S₁ ∨ (0 : Fin (n₂ + 1)) ∈ wirtClosure D₂ S₂ := by
        by_contra hno
        push Not at hno
        have hU_cl := connectSum_wirt_closed_union D₁ D₂ (wirtClosure_fixed D₁ S₁).subset
          (wirtClosure_fixed D₂ S₂).subset (iff_of_false hno.1 hno.2)
        have hSU : S ⊆ (wirtClosure D₁ S₁).image glueLeft ∪ (wirtClosure D₂ S₂).image glueRight := by
          intro x hx
          rcases eq_glueLeft_or_glueRight x with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₁ S₁ ((mem_pullLeft S i).mpr hx)))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (subset_wirtClosure D₂ S₂ ((mem_pullRight S j).mpr hx)))
        have hall := wirtClosure_min (connectSum D₁ D₂) hSU hU_cl
        rw [hcl] at hall
        have h0in := hall (Finset.mem_univ (0 : Fin (n₁ + n₂ + 1)))
        simp only [Finset.mem_union, Finset.mem_image] at h0in
        rcases h0in with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
        · have hi0 : i = 0 := glueLeft_inj (heq.trans glueLeft_zero.symm)
          exact hno.1 (hi0 ▸ hi)
        · have hj0 : j = 0 := glueRight_inj (heq.trans glueRight_zero.symm)
          exact hno.2 (hj0 ▸ hj)
      simp only [h0S, ↓reduceIte, Nat.sub_zero] at hcard
      rcases hor with h01 | h02
      · have h1_alone : wirtClosure D₁ S₁ = Finset.univ := by
          have hsub : insert 0 S₁ ⊆ wirtClosure D₁ S₁ :=
            Finset.insert_subset h01 (subset_wirtClosure D₁ S₁)
          have hmin := wirtClosure_min D₁ hsub (wirtClosure_fixed D₁ S₁).subset
          rw [h10] at hmin
          exact Finset.eq_univ_of_forall (fun i => hmin (Finset.mem_univ i))
        have hb1 := wirtNum_le_of_seed D₁ h1_alone
        have hb2 : wirtNum D₂ ≤ S₂.card + 1 :=
          (wirtNum_le_of_seed D₂ h20).trans (Finset.card_insert_le 0 S₂)
        omega
      · have h2_alone : wirtClosure D₂ S₂ = Finset.univ := by
          have hsub : insert 0 S₂ ⊆ wirtClosure D₂ S₂ :=
            Finset.insert_subset h02 (subset_wirtClosure D₂ S₂)
          have hmin := wirtClosure_min D₂ hsub (wirtClosure_fixed D₂ S₂).subset
          rw [h20] at hmin
          exact Finset.eq_univ_of_forall (fun j => hmin (Finset.mem_univ j))
        have hb1 : wirtNum D₁ ≤ S₁.card + 1 :=
          (wirtNum_le_of_seed D₁ h10).trans (Finset.card_insert_le 0 S₁)
        have hb2 := wirtNum_le_of_seed D₂ h2_alone
        omega
  refine ⟨hsym_lb, hwirt_lb, ?_, ?_, fun p _ => connectSum_foxNullity p D₁ D₂⟩
  · rintro ⟨S₁, h01, hc1, hcl1⟩ ⟨S₂, h02, hc2, hcl2⟩
    apply le_antisymm
    · have hu := connectSum_sym_seed_union D₁ D₂ h01 h02 hcl1 hcl2
      calc symObsNum (connectSum D₁ D₂)
          ≤ (S₁.image glueLeft ∪ S₂.image glueRight).card := symObsNum_le_of_seed _ hu.2.2
        _ = S₁.card + S₂.card - 1 := hu.2.1
        _ = symObsNum D₁ + symObsNum D₂ - 1 := by rw [hc1, hc2]
    · exact hsym_lb
  · rintro ⟨S₁, h01, hc1, hcl1⟩ ⟨S₂, h02, hc2, hcl2⟩
    apply le_antisymm
    · have hu := connectSum_wirt_seed_union D₁ D₂ h01 h02 hcl1 hcl2
      calc wirtNum (connectSum D₁ D₂)
          ≤ (S₁.image glueLeft ∪ S₂.image glueRight).card := wirtNum_le_of_seed _ hu.2.2
        _ = S₁.card + S₂.card - 1 := hu.2.1
        _ = wirtNum D₁ + wirtNum D₂ - 1 := by rw [hc1, hc2]
    · exact hwirt_lb

/-- Reindex a `KnotDiagram (a + 1)` along an arithmetic equality `a = b`. -/
def castDiagramSucc {a b : ℕ} (h : a = b) (D : KnotDiagram (a + 1)) : KnotDiagram (b + 1) :=
  h ▸ D

/-- Recursive `(k + 1)`-fold 1-arc-identified 1-sum gluing of `knot85Diagram` on
    `7 * (k + 1) + 1` arcs and `8 * (k + 1)` crossings: `iterated85 0 = knot85Diagram`,
    `iterated85 (k + 1) = connectSum (iterated85 k) knot85Diagram`.
    Note: for `k ≥ 1`, arc `0` is shared across all `k + 1` copies (under-degree `2 * (k + 1)`),
    so this models the 1-sum crossing-hypergraph gluing rather than a planar `8(k+1)`-arc knot diagram. -/
def iterated85 : (k : ℕ) → KnotDiagram (7 * (k + 1) + 1)
  | 0 => knot85Diagram
  | k + 1 =>
    castDiagramSucc (by omega : 7 * (k + 1) + 7 = 7 * (k + 2))
      (connectSum (iterated85 k) knot85Diagram)

/-- Exact crossing count of `iterated85 k`: `8 * (k + 1)` crossings for every `k : ℕ`. -/
theorem iterated85_crossings_length (k : ℕ) : (iterated85 k).crossings.length = 8 * (k + 1) := by
  have hcastLen : ∀ {a b : ℕ} (h : a = b) (D : KnotDiagram (a + 1)),
      (castDiagramSucc h D).crossings.length = D.crossings.length := by
    intro a b h D; subst h; rfl
  induction k with
  | zero => decide
  | succ k ih =>
    rw [iterated85, hcastLen]
    simp only [connectSum, List.length_append, List.length_map, ih]
    have h8 : knot85Diagram.crossings.length = 8 := by decide
    omega

/-- **THEOREM 9 (`iterated_8_5_exact_linear_gap`)** (`M9`):
    For EVERY `m ≥ 1` (writing `m = k + 1`, so `iterated85 k` is the `m`-fold 1-arc-identified
    1-sum gluing of `knot85Diagram` with `7m + 1` arcs and `8m` crossings):
      1. `foxNullity 3 (iterated85 k) = m + 1` (exact `ZMod 3` global observability);
      2. `symObsNum (iterated85 k) = m + 1` (exact symmetric 2-of-3 observability);
      3. `wirtNum (iterated85 k) = 2 * m + 1` (exact directed Wirtinger number);
      4. **Unconditional exact linear gap**:
         `wirtNum (iterated85 k) - symObsNum (iterated85 k) = m` for ALL `m ≥ 1`! -/
theorem iterated_8_5_exact_linear_gap (k : ℕ) :
    let m := k + 1
    foxNullity 3 (iterated85 k) = m + 1 ∧
    symObsNum (iterated85 k) = m + 1 ∧
    wirtNum (iterated85 k) = 2 * m + 1 ∧
    wirtNum (iterated85 k) - symObsNum (iterated85 k) = m := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (D : KnotDiagram (a + 1)) (s w : ℕ),
      foxNullity 3 (castDiagramSucc h D) = foxNullity 3 D ∧
      symObsNum (castDiagramSucc h D) = symObsNum D ∧
      wirtNum (castDiagramSucc h D) = wirtNum D ∧
      ((∃ S : Finset (Fin (a + 1)), (0 : Fin (a + 1)) ∈ S ∧ S.card = s ∧ symClosure D S = Finset.univ) →
        ∃ S : Finset (Fin (b + 1)), (0 : Fin (b + 1)) ∈ S ∧ S.card = s ∧ symClosure (castDiagramSucc h D) S = Finset.univ) ∧
      ((∃ W : Finset (Fin (a + 1)), (0 : Fin (a + 1)) ∈ W ∧ W.card = w ∧ wirtClosure D W = Finset.univ) →
        ∃ W : Finset (Fin (b + 1)), (0 : Fin (b + 1)) ∈ W ∧ W.card = w ∧ wirtClosure (castDiagramSucc h D) W = Finset.univ) := by
    intro a b h D s w; subst h; exact ⟨rfl, rfl, rfl, id, id⟩
  have hmain : ∀ t : ℕ,
      foxNullity 3 (iterated85 t) = t + 2 ∧
      symObsNum (iterated85 t) = t + 2 ∧
      wirtNum (iterated85 t) = 2 * (t + 1) + 1 ∧
      (∃ S : Finset (Fin (7 * (t + 1) + 1)),
        (0 : Fin (7 * (t + 1) + 1)) ∈ S ∧ S.card = t + 2 ∧ symClosure (iterated85 t) S = Finset.univ) ∧
      (∃ W : Finset (Fin (7 * (t + 1) + 1)),
        (0 : Fin (7 * (t + 1) + 1)) ∈ W ∧ W.card = 2 * (t + 1) + 1 ∧ wirtClosure (iterated85 t) W = Finset.univ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨knot_8_5_strict_below_bridge.2.2.2.1,
              knot_8_5_strict_below_bridge.2.1,
              knot_8_5_strict_below_bridge.2.2.1,
              ⟨({0, 1} : Finset (Fin 8)), by decide, by decide, knot85_sym_seed_01⟩,
              ⟨({0, 1, 2} : Finset (Fin 8)), by decide, by decide, knot85_wirt_seed_012⟩⟩
    | succ t ih =>
      rcases ih with ⟨hnull_t, hsym_t, hwirt_t, ⟨S_t, hS0, hScard, hScl⟩, ⟨W_t, hW0, hWcard, hWcl⟩⟩
      have h85_sym0 : ∃ S : Finset (Fin 8), (0 : Fin 8) ∈ S ∧ S.card = symObsNum knot85Diagram ∧
          symClosure knot85Diagram S = Finset.univ :=
        ⟨{0, 1}, by decide, by rw [knot_8_5_strict_below_bridge.2.1]; decide, knot85_sym_seed_01⟩
      have h85_wirt0 : ∃ W : Finset (Fin 8), (0 : Fin 8) ∈ W ∧ W.card = wirtNum knot85Diagram ∧
          wirtClosure knot85Diagram W = Finset.univ :=
        ⟨{0, 1, 2}, by decide, by rw [knot_8_5_strict_below_bridge.2.2.1]; decide, knot85_wirt_seed_012⟩
      have hcs := connected_sum_observability_bounds (iterated85 t) knot85Diagram
      have hnull_cs : foxNullity 3 (connectSum (iterated85 t) knot85Diagram) = t + 3 := by
        rw [hcs.2.2.2.2 3, hnull_t, knot_8_5_strict_below_bridge.2.2.2.1]; omega
      have hsym_cs : symObsNum (connectSum (iterated85 t) knot85Diagram) = t + 3 := by
        have h := hcs.2.2.1 ⟨S_t, hS0, by rw [hsym_t]; exact hScard, hScl⟩ h85_sym0
        rw [h, hsym_t, knot_8_5_strict_below_bridge.2.1]; omega
      have hwirt_cs : wirtNum (connectSum (iterated85 t) knot85Diagram) = 2 * (t + 2) + 1 := by
        have h := hcs.2.2.2.1 ⟨W_t, hW0, by rw [hwirt_t]; exact hWcard, hWcl⟩ h85_wirt0
        rw [h, hwirt_t, knot_8_5_strict_below_bridge.2.2.1]; omega
      have hS_cs := connectSum_sym_seed_union (iterated85 t) knot85Diagram hS0
        (by decide : (0 : Fin 8) ∈ ({0, 1} : Finset (Fin 8))) hScl knot85_sym_seed_01
      have hW_cs := connectSum_wirt_seed_union (iterated85 t) knot85Diagram hW0
        (by decide : (0 : Fin 8) ∈ ({0, 1, 2} : Finset (Fin 8))) hWcl knot85_wirt_seed_012
      have hcard2 : ({0, 1} : Finset (Fin 8)).card = 2 := by decide
      have hcard3 : ({0, 1, 2} : Finset (Fin 8)).card = 3 := by decide
      have hc := hcast (by omega : 7 * (t + 1) + 7 = 7 * (t + 2))
        (connectSum (iterated85 t) knot85Diagram) (t + 3) (2 * (t + 2) + 1)
      refine ⟨by rw [iterated85, hc.1, hnull_cs],
              by rw [iterated85, hc.2.1, hsym_cs],
              by rw [iterated85, hc.2.2.1, hwirt_cs],
              ?_, ?_⟩
      · rw [iterated85]
        exact hc.2.2.2.1 ⟨_, hS_cs.1, by rw [hS_cs.2.1, hScard, hcard2]; omega, hS_cs.2.2⟩
      · rw [iterated85]
        exact hc.2.2.2.2 ⟨_, hW_cs.1, by rw [hW_cs.2.1, hWcard, hcard3]; omega, hW_cs.2.2⟩
  rcases hmain k with ⟨h1, h2, h3, _, _⟩
  exact ⟨h1, h2, h3, by omega⟩

end FoxColoringObservability

end
