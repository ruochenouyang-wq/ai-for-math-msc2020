module

public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Case `06-1` (`06A06/06C05 → 91A06/91A10`, v4.0 Formalization):
# Supermodular Game Equilibrium Lattices, 2-Fold Order Dimension, and Asymptotic Ratio Collapse

Lean 4 (`v4.37.0-rc1`) + Mathlib formalization covering all mandatory items (M1–M9):

- **Section 1 (M1)**: Strategy profiles on finite chains, increasing differences, unique best
  responses, Topkis monotonicity (`monotoneBR_of_inc_diff`), and quadratic-payoff equivalence
  (`quadratic_supermodular_game`, `nash_iff_fixed_point`).
- **Section 2 (M2)**: 2-redundancy necessity (`nash_two_redundant`) and `n ≤ 3` chain rigidity
  (`three_players_implies_chain`).
- **Section 3 (M3)**: Finite lattices (`FinLattice`), finite posets (`FinPoset`), linear extensions
  (`PosetLinearExt`), zero-phantom meet-closure realization (`realize_from_two_redundant`), finite
  Szpilrajn (`exists_linear_ext`), `k`-fold realizers (`IsKFoldRealizer`, `one_fold_iff_realizer`,
  `kFoldRealizer_iff_incomp_of_ge`), exact game ↔ 2-fold realizer bridge
  (`supermodular_realizable_iff_two_fold_realizer`), and native Mathlib `[Fintype α] [Nonempty α]
  [Lattice α] [BoundedOrder α]` bridge (`mathlib_supermodular_realizable_iff_two_fold_realizer`).
- **Section 4 (M4)**: Exact Boolean cube player count `n_min(2^d) = 2d`
  (`boolean_cube_lower_bound`, `boolean_cube_exact_players`) and `2^3` impossibility for `n ≤ 5`
  (`cube3_impossible_le_5`).
- **Section 5 (M5)**: Self-contained exact `n = 4 ↔ dim(L) ≤ 2` characterization
  (`four_players_iff_dim_le_two`, `mathlib_four_players_iff_dim_le_two`) via 2-out-of-4
  winning-set invariance, plus Gallai self-reversal obstruction (`gallai_no_self_reversal`,
  `gallai_no_self_reversal_weak`).
- **Section 6 (M6)**: Kernel-verified concrete specimens: non-modular pentagon `N_5` at `n = 4`,
  non-distributive diamond `M_3` at `n = 4`, and 12-element 5-crown lattice `L(C_5)` with exact
  `dim(L(C_5)) = 3` and `n_min(L(C_5)) = 5 < 6 = 2 * dim(L(C_5))`.
- **Section 7 (M7)**: Unconditional linear lower bound `t(k)(P) ≥ dim(P) + k - 1`
  (`kfold_realizer_ge_dim_plus_k_minus_one`) and `n_min(L) ≥ dim(L) + 1`
  (`supermodular_players_ge_dim_plus_one`, `mathlib_supermodular_players_ge_dim_plus_one`).
- **Section 8 (M8)**: Full `k`-fold Dedekind–MacNeille invariance
  (`dm_preserves_kfold_realizer`, `dm_supermodular_iff_poset_two_fold`).
- **Section 9 (M9)**: Elementary double-logarithmic lower bound for `P(K_n)`
  (`complete_graph_poset_dim_lower_bound`), Graham–Sloane distance-4 code + 4-Venn padding
  (`graham_sloane_distance4_code`), bit-flipped lexicographic 2-fold realizer
  (`complete_graph_poset_two_fold_upper_bound`), and asymptotic ratio collapse
  `liminf n_min(L) / dim(L) = 1` (`supermodular_player_dim_ratio_tends_to_one`).
-/

namespace SupermodularOrderDim

/-! ============================================================================
    SECTION 1 (M1): STRATEGY PROFILES, TOPKIS MONOTONICITY & QUADRATIC PAYOFFS
    ============================================================================ -/

/-- A strategy profile for `n` players where player `i` chooses from the finite chain
    `{0, 1, ..., k i}` modeled as `Fin (k i + 1)`. -/
abbrev Profile (n : Nat) (k : Fin n → Nat) := ∀ i : Fin n, Fin (k i + 1)

namespace Profile

/-- Componentwise (product) order on strategy profiles. -/
def le {n : Nat} {k : Fin n → Nat} (x y : Profile n k) : Prop :=
  ∀ i : Fin n, x i ≤ y i

/-- Componentwise order on all opponents' coordinates `j ≠ i`. -/
def leExcept {n : Nat} {k : Fin n → Nat} (i : Fin n) (x y : Profile n k) : Prop :=
  ∀ j : Fin n, j ≠ i → x j ≤ y j

/-- Replace player `i`'s strategy in profile `x` by `a`, written `(a, x_{-i})`. -/
def update {n : Nat} {k : Fin n → Nat} (x : Profile n k) (i : Fin n) (a : Fin (k i + 1)) :
    Profile n k :=
  fun j => if h : j = i then h ▸ a else x j

theorem update_same {n : Nat} {k : Fin n → Nat} (x : Profile n k) (i : Fin n)
    (a : Fin (k i + 1)) : x.update i a i = a := by
  simp [update]

theorem update_ne {n : Nat} {k : Fin n → Nat} (x : Profile n k) {i j : Fin n}
    (h : j ≠ i) (a : Fin (k i + 1)) : x.update i a j = x j := by
  simp [update, h]

theorem update_self {n : Nat} {k : Fin n → Nat} (x : Profile n k) (i : Fin n) :
    x.update i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [update]
  · simp [update, h]

theorem le_refl {n : Nat} {k : Fin n → Nat} (x : Profile n k) : le x x :=
  fun _ => Nat.le_refl _

theorem leExcept_of_le {n : Nat} {k : Fin n → Nat} {i : Fin n} {x y : Profile n k}
    (h : le x y) : leExcept i x y :=
  fun j _ => h j

end Profile

instance decProfileLe {n : Nat} {k : Fin n → Nat} (x y : Profile n k) :
    Decidable (Profile.le x y) := by
  unfold Profile.le; infer_instance

instance decProfileLeExcept {n : Nat} {k : Fin n → Nat} (i : Fin n) (x y : Profile n k) :
    Decidable (Profile.leExcept i x y) := by
  unfold Profile.leExcept; infer_instance

/-- Integer-valued payoff functions `u_i : Profile n k → ℤ` for an `n`-player chain game. -/
abbrev Payoffs (n : Nat) (k : Fin n → Nat) := (i : Fin n) → Profile n k → Int

/-- Candidate best-response map `B_i : Profile n k → Fin (k i + 1)`. -/
abbrev BRMap (n : Nat) (k : Fin n → Nat) := (i : Fin n) → Profile n k → Fin (k i + 1)

/-- Topkis increasing differences (strategic complementarity on 1D chain strategy spaces):
    for `a ≤ b` and `x_{-i} ≤ y_{-i}`, `u_i(b, x_{-i}) - u_i(a, x_{-i}) ≤ u_i(b, y_{-i}) - u_i(a, y_{-i})`. -/
def HasIncreasingDifferences {n : Nat} {k : Fin n → Nat} (u : Payoffs n k) : Prop :=
  ∀ (i : Fin n) (a b : Fin (k i + 1)) (x y : Profile n k),
    a ≤ b → Profile.leExcept i x y →
    u i (x.update i b) - u i (x.update i a) ≤ u i (y.update i b) - u i (y.update i a)

/-- `B` is self-independent and monotonically non-decreasing in opponents' strategies. -/
def IsMonotoneBR {n : Nat} {k : Fin n → Nat} (B : BRMap n k) : Prop :=
  ∀ (i : Fin n) (x y : Profile n k), Profile.leExcept i x y → B i x ≤ B i y

/-- Self-independence (`B_i(x)` depends only on `x_{-i}`) follows directly from `IsMonotoneBR`. -/
theorem IsMonotoneBR.coordFree {n : Nat} {k : Fin n → Nat} {B : BRMap n k}
    (hB : IsMonotoneBR B) (i : Fin n) {x y : Profile n k}
    (h : ∀ j, j ≠ i → x j = y j) : B i x = B i y := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact hB i x y (fun j hj => by rw [h j hj])
  · exact hB i y x (fun j hj => by rw [h j hj])

theorem IsMonotoneBR.update_eq {n : Nat} {k : Fin n → Nat} {B : BRMap n k}
    (hB : IsMonotoneBR B) (i : Fin n) (x : Profile n k) (a : Fin (k i + 1)) :
    B i (x.update i a) = B i x :=
  hB.coordFree i (fun _ hj => Profile.update_ne x hj a)

/-- `B i x` is the strictly unique best response of player `i` against `x_{-i}`. -/
def IsUniqueBR {n : Nat} {k : Fin n → Nat} (u : Payoffs n k) (B : BRMap n k) : Prop :=
  ∀ (i : Fin n) (x : Profile n k) (a : Fin (k i + 1)),
    a ≠ B i x → u i (x.update i a) < u i (x.update i (B i x))

/-- Pure-strategy Nash equilibrium: no player can strictly gain by a unilateral deviation. -/
def IsNashEquilibrium {n : Nat} {k : Fin n → Nat} (u : Payoffs n k) (x : Profile n k) : Prop :=
  ∀ (i : Fin n) (a : Fin (k i + 1)), u i (x.update i a) ≤ u i x

/-- In a game with strictly unique best responses `B`, Nash equilibria coincide with fixed points of `B`. -/
theorem nash_iff_fixed_point {n : Nat} {k : Fin n → Nat} {u : Payoffs n k} {B : BRMap n k}
    (hU : IsUniqueBR u B) (x : Profile n k) :
    IsNashEquilibrium u x ↔ ∀ i : Fin n, B i x = x i := by
  constructor
  · intro hN i
    apply Classical.byContradiction
    intro hne
    have hlt := hU i x (x i) (Ne.symm hne)
    rw [Profile.update_self] at hlt
    have hle := hN i (B i x)
    omega
  · intro hfix i a
    by_cases ha : a = B i x
    · rw [ha, hfix i, Profile.update_self]
    · have hlt := hU i x a ha
      rw [hfix i, Profile.update_self] at hlt
      omega

/-- Quadratic payoff `u_i(x) = -(x_i - B_i(x_{-i}))^2` realizing any monotone best-response map `B`. -/
def quadPayoff {n : Nat} {k : Fin n → Nat} (B : BRMap n k) : Payoffs n k :=
  fun i x => -((((x i).val : Int) - ((B i x).val : Int)) * (((x i).val : Int) - ((B i x).val : Int)))

private theorem quad_inc_diff_int (a b p q : Int) (hab : a ≤ b) (hpq : p ≤ q) :
    -((b - p) * (b - p)) - (-((a - p) * (a - p))) ≤
    -((b - q) * (b - q)) - (-((a - q) * (a - q))) := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ q - p := by omega
  have h3 : 0 ≤ (b - a) * (q - p) := Int.mul_nonneg h1 h2
  linarith

private theorem sq_pos_of_ne_zero (d : Int) (hd : d ≠ 0) : 0 < d * d := by
  by_cases hpos : 0 < d
  · exact Int.mul_pos hpos hpos
  · have hneg : d < 0 := by omega
    have hpos' : 0 < -d := by omega
    have : (-d) * (-d) = d * d := by rw [Int.neg_mul_neg]
    rw [← this]
    exact Int.mul_pos hpos' hpos'

/-- **M1a (`monotoneBR_of_inc_diff` — Topkis Monotonicity Theorem for 1D Unique Best Responses)**:
    Increasing differences plus everywhere strictly unique best responses `B` automatically imply
    that `B` is self-independent and monotonically non-decreasing in opponents' strategies. -/
theorem monotoneBR_of_inc_diff {n : Nat} {k : Fin n → Nat} {u : Payoffs n k} {B : BRMap n k}
    (hInc : HasIncreasingDifferences u) (hU : IsUniqueBR u B) :
    IsMonotoneBR B := by
  intro i x y hxy
  apply Classical.byContradiction
  intro hnot
  have hlt : B i y < B i x := Nat.lt_of_not_le hnot
  have hne : B i y ≠ B i x := fun h => Nat.lt_irrefl _ (h ▸ hlt)
  have h1 : u i (x.update i (B i y)) < u i (x.update i (B i x)) := hU i x (B i y) hne
  have h2 : u i (x.update i (B i x)) - u i (x.update i (B i y)) ≤
            u i (y.update i (B i x)) - u i (y.update i (B i y)) :=
    hInc i (B i y) (B i x) x y (Nat.le_of_lt hlt) hxy
  have h3 : u i (y.update i (B i x)) < u i (y.update i (B i y)) := hU i y (B i x) (Ne.symm hne)
  omega

/-- **M1b (`quadratic_supermodular_game` — Quadratic-Payoff Equivalence)**:
    Every self-independent monotone best-response map `B` is realized by the quadratic payoff
    `u_i(x) = -(x_i - B_i(x_{-i}))^2`, which satisfies increasing differences, has `B` as its
    strictly unique best response, and has Nash equilibrium set exactly `Fix(B)`. -/
theorem quadratic_supermodular_game {n : Nat} {k : Fin n → Nat} {B : BRMap n k}
    (hB : IsMonotoneBR B) :
    HasIncreasingDifferences (quadPayoff B) ∧
    IsUniqueBR (quadPayoff B) B ∧
    (∀ x : Profile n k, IsNashEquilibrium (quadPayoff B) x ↔ ∀ i : Fin n, B i x = x i) := by
  have hInc : HasIncreasingDifferences (quadPayoff B) := by
    intro i a b x y hab hxy
    simp only [quadPayoff, Profile.update_same, hB.update_eq]
    have hab' : (a.val : Int) ≤ (b.val : Int) := Int.ofNat_le.mpr hab
    have hBp : ((B i x).val : Int) ≤ ((B i y).val : Int) := Int.ofNat_le.mpr (hB i x y hxy)
    exact quad_inc_diff_int a.val b.val (B i x).val (B i y).val hab' hBp
  have hU : IsUniqueBR (quadPayoff B) B := by
    intro i x a ha
    simp only [quadPayoff, Profile.update_same, hB.update_eq]
    have hd : ((a.val : Int) - ((B i x).val : Int)) ≠ 0 := by
      intro hzero
      apply ha
      apply Fin.ext
      omega
    have hsq := sq_pos_of_ne_zero ((a.val : Int) - ((B i x).val : Int)) hd
    omega
  exact ⟨hInc, hU, nash_iff_fixed_point hU⟩

/-! ============================================================================
    SECTION 2 (M2): 2-REDUNDANCY NECESSITY & n ≤ 3 CHAIN RIGIDITY
    ============================================================================ -/

/-- **M2a (`nash_two_redundant` — 2-Redundancy Necessary Condition)**:
    If `x, y` are pure-strategy Nash equilibria with `¬ (x ≤ y)` in an `n`-player 1D
    single-valued supermodular game, then `x` strictly exceeds `y` in at least TWO distinct
    coordinates (establishing `n_min(L) ≥ d_2(L)`). -/
theorem nash_two_redundant {n : Nat} {k : Fin n → Nat} {u : Payoffs n k} {B : BRMap n k}
    (hInc : HasIncreasingDifferences u) (hU : IsUniqueBR u B)
    {x y : Profile n k} (hx : IsNashEquilibrium u x) (hy : IsNashEquilibrium u y)
    (hnot : ¬ Profile.le x y) :
    ∃ i j : Fin n, i ≠ j ∧ y i < x i ∧ y j < x j := by
  have hB : IsMonotoneBR B := monotoneBR_of_inc_diff hInc hU
  have hfx := (nash_iff_fixed_point hU x).mp hx
  have hfy := (nash_iff_fixed_point hU y).mp hy
  have hex1 : ∃ i : Fin n, y i < x i := by
    apply Classical.byContradiction
    intro hall
    apply hnot
    intro i
    apply Classical.byContradiction
    intro hgt
    exact hall ⟨i, Nat.lt_of_not_le hgt⟩
  rcases hex1 with ⟨i, hi⟩
  have hex2 : ∃ j : Fin n, j ≠ i ∧ y j < x j := by
    apply Classical.byContradiction
    intro hall
    have hleEx : Profile.leExcept i x y := by
      intro j hj
      apply Classical.byContradiction
      intro hgt
      exact hall ⟨j, hj, Nat.lt_of_not_le hgt⟩
    have hmono := hB i x y hleEx
    rw [hfx i, hfy i] at hmono
    exact Nat.not_le_of_gt hi hmono
  rcases hex2 with ⟨j, hji, hj⟩
  exact ⟨i, j, Ne.symm hji, hi, hj⟩

/-- **M2b (`three_players_implies_chain` — `n ≤ 3` Rigidity Theorem)**:
    In every `n ≤ 3` 1D single-valued supermodular game, the Nash equilibrium set is
    totally ordered (a chain). -/
theorem three_players_implies_chain {n : Nat} {k : Fin n → Nat} {u : Payoffs n k} {B : BRMap n k}
    (hn : n ≤ 3) (hInc : HasIncreasingDifferences u) (hU : IsUniqueBR u B)
    {x y : Profile n k} (hx : IsNashEquilibrium u x) (hy : IsNashEquilibrium u y) :
    Profile.le x y ∨ Profile.le y x := by
  apply Classical.byContradiction
  intro hneither
  have h1 : ¬ Profile.le x y := fun h => hneither (Or.inl h)
  have h2 : ¬ Profile.le y x := fun h => hneither (Or.inr h)
  rcases nash_two_redundant hInc hU hx hy h1 with ⟨i1, i2, hi12, hxi1, hxi2⟩
  rcases nash_two_redundant hInc hU hy hx h2 with ⟨j1, j2, hj12, hyj1, hyj2⟩
  have c11 : i1 ≠ j1 := fun h => by subst h; exact Nat.lt_asymm hxi1 hyj1
  have c12 : i1 ≠ j2 := fun h => by subst h; exact Nat.lt_asymm hxi1 hyj2
  have c21 : i2 ≠ j1 := fun h => by subst h; exact Nat.lt_asymm hxi2 hyj1
  have c22 : i2 ≠ j2 := fun h => by subst h; exact Nat.lt_asymm hxi2 hyj2
  have v1 : i1.val ≠ i2.val := fun h => hi12 (Fin.ext h)
  have v2 : j1.val ≠ j2.val := fun h => hj12 (Fin.ext h)
  have v3 : i1.val ≠ j1.val := fun h => c11 (Fin.ext h)
  have v4 : i1.val ≠ j2.val := fun h => c12 (Fin.ext h)
  have v5 : i2.val ≠ j1.val := fun h => c21 (Fin.ext h)
  have v6 : i2.val ≠ j2.val := fun h => c22 (Fin.ext h)
  omega

/-! ============================================================================
    SECTION 3 (M3): FINITE LATTICES, ZERO-PHANTOM CLOSURE, k-FOLD REALIZERS,
                    EXACT BRIDGE n_min(L) = t(2)(L) & NATIVE MATHLIB BRIDGE
    ============================================================================ -/

/-- A nonempty finite lattice on `Fin (m + 1)` with decidable order. -/
structure FinLattice (m : Nat) where
  le : Fin (m + 1) → Fin (m + 1) → Prop
  decLe : DecidableRel le
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  inf : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le c a → le c b → le c (inf a b)
  sup : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ {a b c}, le a c → le b c → le (sup a b) c
  top : Fin (m + 1)
  le_top : ∀ a, le a top
  bot : Fin (m + 1)
  bot_le : ∀ a, le bot a

attribute [instance] FinLattice.decLe

/-- A finite poset on `Fin N` with decidable order. -/
structure FinPoset (N : Nat) where
  le : Fin N → Fin N → Prop
  decLe : DecidableRel le
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b

attribute [instance] FinPoset.decLe

/-- A linear extension (total order extending `P.le`) on `Fin N`. -/
structure PosetLinearExt {N : Nat} (P : FinPoset N) where
  rel : Fin N → Fin N → Prop
  decRel : DecidableRel rel
  refl : ∀ a, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  antisymm : ∀ {a b}, rel a b → rel b a → a = b
  total : ∀ a b, rel a b ∨ rel b a
  extends_le : ∀ {a b}, P.le a b → rel a b

attribute [instance] PosetLinearExt.decRel

/-- Forgetful map from `FinLattice m` to `FinPoset (m + 1)`. -/
def finLatticeToPoset {m : Nat} (L : FinLattice m) : FinPoset (m + 1) where
  le := L.le
  decLe := L.decLe
  le_refl := L.le_refl
  le_trans := L.le_trans
  le_antisymm := L.le_antisymm

/-- Incomparability relation `a ∥ b` for a binary order `le`. -/
def incomp {α : Type*} (le : α → α → Prop) (a b : α) : Prop :=
  ¬ le a b ∧ ¬ le b a

instance decIncomp {α : Type*} (le : α → α → Prop) [DecidableRel le] (a b : α) :
    Decidable (incomp le a b) := by
  unfold incomp; infer_instance

namespace FinLattice

def meetList {m : Nat} (L : FinLattice m) (xs : List (Fin (m + 1))) : Fin (m + 1) :=
  xs.foldr L.inf L.top

theorem meetList_le {m : Nat} (L : FinLattice m) {a : Fin (m + 1)} :
    ∀ {xs : List (Fin (m + 1))}, a ∈ xs → L.le (L.meetList xs) a
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [meetList, List.foldr_cons]
    cases List.mem_cons.mp h with
    | inl hax =>
      subst hax
      exact L.inf_le_left _ _
    | inr hmem =>
      exact L.le_trans (L.inf_le_right _ _) (L.meetList_le hmem)

theorem le_meetList {m : Nat} (L : FinLattice m) {b : Fin (m + 1)} :
    ∀ {xs : List (Fin (m + 1))}, (∀ a ∈ xs, L.le b a) → L.le b (L.meetList xs)
  | [], _ => L.le_top b
  | x :: xs, h => by
    simp only [meetList, List.foldr_cons]
    apply L.le_inf
    · exact h x (List.mem_cons_self ..)
    · exact L.le_meetList (fun a ha => h a (List.mem_cons_of_mem x ha))

def meetPred {m : Nat} (L : FinLattice m) (P : Fin (m + 1) → Prop) [DecidablePred P] :
    Fin (m + 1) :=
  L.meetList ((List.finRange (m + 1)).filter (fun a => decide (P a)))

theorem meetPred_le {m : Nat} (L : FinLattice m) (P : Fin (m + 1) → Prop) [DecidablePred P]
    {a : Fin (m + 1)} (ha : P a) : L.le (L.meetPred P) a := by
  apply L.meetList_le
  rw [List.mem_filter]
  exact ⟨List.mem_finRange a, decide_eq_true ha⟩

theorem le_meetPred {m : Nat} (L : FinLattice m) (P : Fin (m + 1) → Prop) [DecidablePred P]
    {b : Fin (m + 1)} (h : ∀ a, P a → L.le b a) : L.le b (L.meetPred P) := by
  apply L.le_meetList
  intro a ha
  rw [List.mem_filter] at ha
  exact h a (of_decide_eq_true ha.2)

theorem meetPred_mono {m : Nat} (L : FinLattice m) (P Q : Fin (m + 1) → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, Q a → P a) :
    L.le (L.meetPred P) (L.meetPred Q) :=
  L.le_meetPred Q (fun a ha => L.meetPred_le P (h a ha))

theorem meetPred_congr {m : Nat} (L : FinLattice m) (P Q : Fin (m + 1) → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    L.meetPred P = L.meetPred Q :=
  L.le_antisymm
    (L.meetPred_mono P Q (fun a ha => (h a).mpr ha))
    (L.meetPred_mono Q P (fun a ha => (h a).mp ha))

end FinLattice

/-- A 2-redundant embedding of a finite lattice `L` into `n` finite chains. -/
structure TwoRedundantEmbedding {m : Nat} (L : FinLattice m) (n : Nat) (k : Fin n → Nat) where
  π : Fin (m + 1) → Profile n k
  mono : ∀ {a b}, L.le a b → Profile.le (π a) (π b)
  two_red : ∀ {a b}, ¬ L.le a b → ∃ i j : Fin n, i ≠ j ∧ π b i < π a i ∧ π b j < π a j
  top_max : ∀ (x : Profile n k), Profile.le x (π L.top)

theorem TwoRedundantEmbedding.order_iso {m n : Nat} {L : FinLattice m} {k : Fin n → Nat}
    (E : TwoRedundantEmbedding L n k) (a b : Fin (m + 1)) :
    L.le a b ↔ Profile.le (E.π a) (E.π b) := by
  constructor
  · exact E.mono
  · intro hle
    apply Classical.byContradiction
    intro hnot
    rcases E.two_red hnot with ⟨i, _, _, hlt, _⟩
    exact Nat.not_le_of_gt hlt (hle i)

theorem TwoRedundantEmbedding.order_iso_except {m n : Nat} {L : FinLattice m} {k : Fin n → Nat}
    (E : TwoRedundantEmbedding L n k) (i : Fin n) (a b : Fin (m + 1)) :
    L.le a b ↔ Profile.leExcept i (E.π a) (E.π b) := by
  constructor
  · intro h
    exact Profile.leExcept_of_le (E.mono h)
  · intro hle
    apply Classical.byContradiction
    intro hnot
    rcases E.two_red hnot with ⟨j1, j2, hne, h1, h2⟩
    by_cases hj1 : j1 = i
    · have hj2 : j2 ≠ i := fun h => hne (hj1.trans h.symm)
      exact Nat.not_le_of_gt h2 (hle j2 hj2)
    · exact Nat.not_le_of_gt h1 (hle j1 hj1)

/-- The `c_{-i}` meet-closure operator in `L` and its induced best-response map `B_i`. -/
def closureExcept {m n : Nat} {L : FinLattice m} {k : Fin n → Nat}
    (E : TwoRedundantEmbedding L n k) (i : Fin n) (x : Profile n k) : Fin (m + 1) :=
  L.meetPred (fun u => Profile.leExcept i x (E.π u))

def closureBR {m n : Nat} {L : FinLattice m} {k : Fin n → Nat}
    (E : TwoRedundantEmbedding L n k) : BRMap n k :=
  fun i x => E.π (closureExcept E i x) i

/-- **M3a (`realize_from_two_redundant` — Zero-Phantom `c_{-i}` Closure Realization)**:
    Any 2-redundant embedding of a finite lattice `L` into `n` chains yields an `n`-player 1D
    strictly supermodular game whose Nash equilibrium set is EXACTLY `Set.range E.π`
    (zero spurious fixed points), order-isomorphic to `L`. -/
theorem realize_from_two_redundant {m n : Nat} {L : FinLattice m} {k : Fin n → Nat}
    (E : TwoRedundantEmbedding L n k) :
    let B := closureBR E
    let u := quadPayoff B
    IsMonotoneBR B ∧
    HasIncreasingDifferences u ∧
    IsUniqueBR u B ∧
    (∀ x : Profile n k, IsNashEquilibrium u x ↔ ∃ a : Fin (m + 1), x = E.π a) := by
  have hB : IsMonotoneBR (closureBR E) := by
    intro i x y hxy
    have hcw : L.le (closureExcept E i x) (closureExcept E i y) := by
      apply L.meetPred_mono
      intro u hu j hj
      exact Nat.le_trans (hxy j hj) (hu j hj)
    exact E.mono hcw i
  have hGame := quadratic_supermodular_game hB
  refine ⟨hB, hGame.1, hGame.2.1, ?_⟩
  intro x
  rw [hGame.2.2 x]
  constructor
  · intro hfix
    let wStar : Fin (m + 1) := L.meetPred (fun u => Profile.le x (E.π u))
    have hEqAll : ∀ i : Fin n, closureExcept E i x = wStar := by
      intro i
      apply L.meetPred_congr
      intro u
      constructor
      · intro hEx j
        by_cases hj : j = i
        · subst hj
          have hwle : L.le (closureExcept E j x) u := L.meetPred_le _ hEx
          have hcoord : E.π (closureExcept E j x) j ≤ E.π u j := E.mono hwle j
          have hfxj : E.π (closureExcept E j x) j = x j := hfix j
          rw [hfxj] at hcoord
          exact hcoord
        · exact hEx j hj
      · exact Profile.leExcept_of_le
    refine ⟨wStar, ?_⟩
    funext i
    have hfx := hfix i
    dsimp [closureBR] at hfx
    rw [hEqAll i] at hfx
    exact hfx.symm
  · rintro ⟨a, rfl⟩ i
    dsimp [closureBR]
    have hc : closureExcept E i (E.π a) = a := by
      apply L.le_antisymm
      · exact L.meetPred_le _ (fun j _ => Nat.le_refl _)
      · exact L.le_meetPred _ (fun u hu => (E.order_iso_except i a u).mpr hu)
    rw [hc]

/-- A finite lattice `L` is realizable by an `n`-player 1D single-valued supermodular game. -/
def RealizableBySupermodularGame {m : Nat} (L : FinLattice m) (n : Nat) : Prop :=
  ∃ (k : Fin n → Nat) (u : Payoffs n k) (B : BRMap n k) (π : Fin (m + 1) → Profile n k),
    HasIncreasingDifferences u ∧
    IsUniqueBR u B ∧
    (∀ x : Profile n k, IsNashEquilibrium u x ↔ ∃ a : Fin (m + 1), x = π a) ∧
    (∀ a b : Fin (m + 1), L.le a b ↔ Profile.le (π a) (π b))

/-- A `k`-fold realizer of size `t` of a finite poset `P`: every ordered pair `(a, b)` with
    `¬ P.le a b` is reversed (`¬ (F r).rel a b`) in at least `k` linear extensions `F r`.
    (Note: for `t ≥ k`, this agrees identically with Brightwell–Scheinerman's incomparable-pair
    convention; see `kFoldRealizer_iff_incomp_of_ge` below.) -/
def IsKFoldRealizer {N : Nat} (P : FinPoset N) (k t : Nat) (F : Fin t → PosetLinearExt P) : Prop :=
  ∀ a b : Fin N, ¬ P.le a b →
    k ≤ ((List.finRange t).filter fun r => decide (¬ (F r).rel a b)).length

/-- **M3b (`one_fold_iff_realizer`)**:
    A 1-fold realizer of size `d` is equivalent to a standard Dushnik–Miller realizer whose
    intersection equals `P.le`. -/
theorem one_fold_iff_realizer {N d : Nat} (P : FinPoset N) (F : Fin d → PosetLinearExt P) :
    IsKFoldRealizer P 1 d F ↔ (∀ a b : Fin N, P.le a b ↔ ∀ r : Fin d, (F r).rel a b) := by
  constructor
  · intro hK a b
    constructor
    · intro hle r; exact (F r).extends_le hle
    · intro hall
      apply Classical.byContradiction
      intro hnot
      have hpos := hK a b hnot
      have hne : ((List.finRange d).filter fun r => decide (¬ (F r).rel a b)) ≠ [] := by
        intro hemp; rw [hemp] at hpos; simp at hpos
      cases hfilt : ((List.finRange d).filter fun r => decide (¬ (F r).rel a b)) with
      | nil => exact hne hfilt
      | cons r _ =>
        have hmem : r ∈ (List.finRange d).filter fun r => decide (¬ (F r).rel a b) := by
          rw [hfilt]; exact List.mem_cons_self ..
        rw [List.mem_filter] at hmem
        exact (of_decide_eq_true hmem.2) (hall r)
  · intro hreal a b hnot
    have hex : ∃ r : Fin d, ¬ (F r).rel a b := by
      apply Classical.byContradiction
      intro hall
      apply hnot
      apply (hreal a b).mpr
      intro r
      apply Classical.byContradiction
      intro hnr
      exact hall ⟨r, hnr⟩
    rcases hex with ⟨r, hr⟩
    have hmem : r ∈ (List.finRange d).filter fun r => decide (¬ (F r).rel a b) :=
      List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr⟩
    cases hfilt : ((List.finRange d).filter fun r => decide (¬ (F r).rel a b)) with
    | nil => rw [hfilt] at hmem; cases hmem
    | cons _ _ => simp

/-- Exact reconciliation with Brightwell–Scheinerman (1992): whenever `k ≤ t` (which holds
    automatically for every non-chain poset), requiring `≥ k` reversals on all `¬ P.le a b` is
    equivalent to requiring `≥ k` reversals only on incomparable pairs `a ∥ b`. -/
theorem kFoldRealizer_iff_incomp_of_ge {N k t : Nat} (P : FinPoset N) (hkt : k ≤ t)
    (F : Fin t → PosetLinearExt P) :
    IsKFoldRealizer P k t F ↔
    (∀ a b : Fin N, incomp P.le a b →
      k ≤ ((List.finRange t).filter fun r => decide (¬ (F r).rel a b)).length) := by
  constructor
  · intro hK a b hab
    exact hK a b hab.1
  · intro hInc a b hnot
    by_cases hba : P.le b a
    · have hall : ∀ r : Fin t, decide (¬ (F r).rel a b) = true := by
        intro r
        apply decide_eq_true
        intro hab_r
        have heq := (F r).antisymm hab_r ((F r).extends_le hba)
        exact hnot (heq ▸ P.le_refl a)
      have hfilt : ((List.finRange t).filter fun r => decide (¬ (F r).rel a b)) = List.finRange t := by
        rw [List.filter_eq_self]
        intro r _
        exact hall r
      rw [hfilt, List.length_finRange]
      exact hkt
    · exact hInc a b ⟨hnot, hba⟩

private theorem exists_minimal_in_list {N : Nat} (P : FinPoset N) :
    ∀ (l : List (Fin N)), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, P.le x m → x = m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self .., fun x hx _ => by simp at hx; exact hx⟩
  | a :: b :: t, _ => by
    rcases exists_minimal_in_list P (b :: t) (by simp) with ⟨m, hm, hmin⟩
    by_cases hle : P.le a m
    · refine ⟨a, List.mem_cons_self .., fun x hx hxa => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · rfl
      · have hxm : P.le x m := P.le_trans hxa hle
        have hEq : x = m := hmin x hxt hxm
        subst hEq
        exact P.le_antisymm hxa hle
    · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx hxm => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd hxm hle
      · exact hmin x hxt hxm

/-- **M3c (`exists_linear_ext` — Finite Szpilrajn Extension Theorem)**:
    Every finite poset `P : FinPoset N` admits at least one linear extension (by induction on `N`). -/
theorem exists_linear_ext {N : Nat} (P : FinPoset N) : Nonempty (PosetLinearExt P) := by
  suffices ∀ (k : Nat) (Q : FinPoset k), Nonempty (PosetLinearExt Q) from this N P
  intro k
  induction k with
  | zero =>
    intro Q
    exact ⟨{
      rel := fun a _ => Fin.elim0 a
      decRel := fun a _ => Fin.elim0 a
      refl := fun a => Fin.elim0 a
      trans := fun {a} => Fin.elim0 a
      antisymm := fun {a} => Fin.elim0 a
      total := fun a => Fin.elim0 a
      extends_le := fun {a} => Fin.elim0 a
    }⟩
  | succ n ih =>
    intro Q
    have hne : List.finRange (n + 1) ≠ [] := fun h => by
      have := congrArg List.length h; simp at this
    rcases exists_minimal_in_list Q (List.finRange (n + 1)) hne with ⟨m, _, hmin⟩
    let skip (j : Fin n) : Fin (n + 1) :=
      if h : j.val < m.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hskip_inj : ∀ j1 j2 : Fin n, skip j1 = skip j2 → j1 = j2 := by
      intro j1 j2 heq
      dsimp [skip] at heq
      split at heq <;> split at heq <;> (have hv := congrArg Fin.val heq; dsimp at hv; apply Fin.ext; omega)
    let unskip (x : Fin (n + 1)) (hx : x ≠ m) : Fin n :=
      if h : x.val < m.val then ⟨x.val, by omega⟩ else ⟨x.val - 1, by
        have hne_val : x.val ≠ m.val := fun hv => hx (Fin.ext hv)
        omega⟩
    have hskip_unskip : ∀ (x : Fin (n + 1)) (hx : x ≠ m), skip (unskip x hx) = x := by
      intro x hx
      have hne_val : x.val ≠ m.val := fun hv => hx (Fin.ext hv)
      dsimp [skip, unskip]
      by_cases h : x.val < m.val
      · simp [h]
      · have hnot : ¬ (x.val - 1 < m.val) := by omega
        simp [h, hnot]
        apply Fin.ext; dsimp; omega
    let Q' : FinPoset n := {
      le := fun i j => Q.le (skip i) (skip j)
      decLe := fun i j => Q.decLe (skip i) (skip j)
      le_refl := fun i => Q.le_refl (skip i)
      le_trans := fun h1 h2 => Q.le_trans h1 h2
      le_antisymm := fun h1 h2 => hskip_inj _ _ (Q.le_antisymm h1 h2)
    }
    rcases ih Q' with ⟨R'⟩
    let rel (x y : Fin (n + 1)) : Prop :=
      x = m ∨ ∃ (hx : x ≠ m) (hy : y ≠ m), R'.rel (unskip x hx) (unskip y hy)
    have hdec : DecidableRel rel := by
      intro x y
      by_cases hx : x = m
      · exact isTrue (Or.inl hx)
      · by_cases hy : y = m
        · exact isFalse (fun h => by rcases h with h1 | ⟨_, h2, _⟩; exact hx h1; exact h2 hy)
        · by_cases hr : R'.rel (unskip x hx) (unskip y hy)
          · exact isTrue (Or.inr ⟨hx, hy, hr⟩)
          · exact isFalse (fun h => by rcases h with h1 | ⟨_, _, h2⟩; exact hx h1; exact hr h2)
    refine ⟨{
      rel := rel
      decRel := hdec
      refl := fun x => by
        by_cases hx : x = m
        · exact Or.inl hx
        · exact Or.inr ⟨hx, hx, R'.refl _⟩
      trans := fun {x y z} h1 h2 => by
        rcases h1 with rfl | ⟨hx, hy, hxy⟩
        · exact Or.inl rfl
        · rcases h2 with rfl | ⟨_, hz, hyz⟩
          · exact absurd rfl hy
          · exact Or.inr ⟨hx, hz, R'.trans hxy hyz⟩
      antisymm := fun {x y} h1 h2 => by
        rcases h1 with rfl | ⟨hx, hy, hxy⟩
        · rcases h2 with rfl | ⟨_, hx', _⟩
          · rfl
          · exact absurd rfl hx'
        · rcases h2 with hmy | ⟨_, _, hyx⟩
          · exact absurd hmy hy
          · have hu := R'.antisymm hxy hyx
            rw [← hskip_unskip x hx, ← hskip_unskip y hy, hu]
      total := fun x y => by
        by_cases hx : x = m
        · exact Or.inl (Or.inl hx)
        · by_cases hy : y = m
          · exact Or.inr (Or.inl hy)
          · rcases R'.total (unskip x hx) (unskip y hy) with h | h
            · exact Or.inl (Or.inr ⟨hx, hy, h⟩)
            · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
      extends_le := fun {x y} hxy => by
        by_cases hx : x = m
        · exact Or.inl hx
        · by_cases hy : y = m
          · subst hy
            exact absurd (hmin x (List.mem_finRange x) hxy) hx
          · refine Or.inr ⟨hx, hy, R'.extends_le ?_⟩
            dsimp [Q']
            rw [hskip_unskip x hx, hskip_unskip y hy]
            exact hxy
    }⟩

/-- Rank of `a` in a `PosetLinearExt P`: number of elements strictly below `a`. -/
def posetRank {N : Nat} {P : FinPoset N} (R : PosetLinearExt P) (a : Fin N) : Nat :=
  ((List.finRange N).filter fun x => decide (R.rel x a ∧ x ≠ a)).length

private theorem filter_length_le_of_imp {α : Type*} :
    ∀ (xs : List α) (p q : α → Bool),
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _, _, _ => by simp
  | x :: xs, p, q, h => by
    have h1 := h x (List.mem_cons_self ..)
    have ih := filter_length_le_of_imp xs p q (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp; exact ih
    · simp; omega
    · exfalso; have := h1 hp; rw [hq] at this; cases this
    · simp; omega

private theorem filter_length_lt_of_subset_strict {α : Type*} (l : List α) (f g : α → Bool)
    (hsub : ∀ x ∈ l, f x = true → g x = true)
    (hstrict : ∃ x ∈ l, g x = true ∧ f x = false) :
    (l.filter f).length < (l.filter g).length := by
  induction l with
  | nil => rcases hstrict with ⟨_, h, _⟩; cases h
  | cons a t ih =>
    simp only [List.filter_cons]
    rcases hstrict with ⟨x, hx, hgx, hfx⟩
    have ha : f a = true → g a = true := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ y ∈ t, f y = true → g y = true := fun y hy => hsub y (List.mem_cons_of_mem a hy)
    have hle_t := filter_length_le_of_imp t f g hsub_t
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [hfx, hgx]; simp; omega
    · have hlt := ih hsub_t ⟨x, hxt, hgx, hfx⟩
      cases hfa : f a <;> cases hga : g a
      · simp_all
      · simp_all; omega
      · exfalso; have := ha hfa; rw [hga] at this; cases this
      · simp_all

private theorem posetRank_lt_N {N : Nat} {P : FinPoset N} (R : PosetLinearExt P) (a : Fin N) :
    posetRank R a < N := by
  have h1 : posetRank R a < ((List.finRange N).filter fun _ => true).length := by
    apply filter_length_lt_of_subset_strict
    · intro _ _ _; rfl
    · exact ⟨a, List.mem_finRange a, rfl, decide_eq_false (fun h => h.2 rfl)⟩
  have h2 : ((List.finRange N).filter fun _ => true).length = N := by
    have hft : ∀ l : List (Fin N), l.filter (fun _ => true) = l := by
      intro l; induction l with | nil => rfl | cons x s ih => simp [ih]
    rw [hft, List.length_finRange]
  omega

private theorem posetRank_lt_of_strict {N : Nat} {P : FinPoset N} (R : PosetLinearExt P)
    {a b : Fin N} (hab : R.rel a b) (hne : a ≠ b) : posetRank R a < posetRank R b := by
  apply filter_length_lt_of_subset_strict
  · intro x _ hx
    rcases of_decide_eq_true hx with ⟨hxa, hxne⟩
    refine decide_eq_true ⟨R.trans hxa hab, fun hxb => ?_⟩
    subst hxb
    exact hne (R.antisymm hab hxa)
  · exact ⟨a, List.mem_finRange a, decide_eq_true ⟨hab, hne⟩,
           decide_eq_false (fun h => h.2 rfl)⟩

private theorem posetRank_le_of_rel {N : Nat} {P : FinPoset N} (R : PosetLinearExt P)
    {a b : Fin N} (hab : R.rel a b) : posetRank R a ≤ posetRank R b := by
  by_cases h : a = b
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (posetRank_lt_of_strict R hab h)

private theorem posetRank_top {m : Nat} {L : FinLattice m}
    (R : PosetLinearExt (finLatticeToPoset L)) :
    posetRank R L.top = m := by
  have hlt := posetRank_lt_N R L.top
  have hsub : ((List.finRange (m + 1)).filter fun a => decide (a ≠ L.top)).length ≤
              posetRank R L.top := by
    apply filter_length_le_of_imp
    intro a _ ha
    exact decide_eq_true ⟨R.extends_le (L.le_top a), of_decide_eq_true ha⟩
  have hpart : ∀ (l : List (Fin (m + 1))) (p : Fin (m + 1) → Bool),
      (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
    intro l p
    induction l with
    | nil => simp
    | cons c cs ih =>
      simp only [List.filter_cons]
      cases p c <;> simp <;> omega
  have h1 := hpart (List.finRange (m + 1)) (fun a => decide (a ≠ L.top))
  have h2 : ((List.finRange (m + 1)).filter fun a => !decide (a ≠ L.top)).length = 1 := by
    have heq_f : (fun a : Fin (m + 1) => !decide (a ≠ L.top)) = (fun a => decide (a = L.top)) := by
      funext a; by_cases h : a = L.top <;> simp [h]
    rw [heq_f]
    have hcnt : ∀ (l : List (Fin (m + 1))), l.Pairwise (· ≠ ·) → L.top ∈ l →
        (l.filter fun a => decide (a = L.top)).length = 1 := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons c cs ih =>
        simp only [List.filter_cons]
        rcases List.pairwise_cons.mp hnd with ⟨hnc, hnds⟩
        by_cases hct : c = L.top
        · subst hct
          have hzero : (cs.filter fun a => decide (a = L.top)).length = 0 := by
            have : cs.filter (fun a => decide (a = L.top)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro a ha
              have : L.top ≠ a := hnc a ha
              simp [Ne.symm this]
            rw [this]; rfl
          simp [hzero]
        · rcases List.mem_cons.mp hmem with rfl | hms
          · exact absurd rfl hct
          · simp [hct, ih hnds hms]
    exact hcnt (List.finRange (m + 1)) (List.nodup_finRange (m + 1)) (List.mem_finRange L.top)
  simp only [List.length_finRange] at h1
  omega

private theorem length_filter_ge_two_of_two_distinct {t : Nat} (p : Fin t → Bool)
    (i j : Fin t) (hne : i ≠ j) (hi : p i = true) (hj : p j = true) :
    2 ≤ ((List.finRange t).filter p).length := by
  have hmem_i : i ∈ (List.finRange t).filter p := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
  have hmem_j : j ∈ (List.finRange t).filter p := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
  cases h : ((List.finRange t).filter p) with
  | nil => rw [h] at hmem_i; cases hmem_i
  | cons x xs =>
    cases xs with
    | nil =>
      rw [h] at hmem_i hmem_j
      simp at hmem_i hmem_j
      exact absurd (hmem_i.trans hmem_j.symm) hne
    | cons _ _ => simp

private theorem two_distinct_of_length_filter_ge_two {t : Nat} (p : Fin t → Bool)
    (hge : 2 ≤ ((List.finRange t).filter p).length) :
    ∃ i j : Fin t, i ≠ j ∧ p i = true ∧ p j = true := by
  have hnodup : ((List.finRange t).filter p).Pairwise (· ≠ ·) :=
    List.Pairwise.filter p (List.nodup_finRange t)
  cases h : ((List.finRange t).filter p) with
  | nil => rw [h] at hge; simp at hge
  | cons x xs =>
    cases xs with
    | nil => rw [h] at hge; simp at hge
    | cons y _ =>
      rw [h] at hnodup
      have hxy : x ≠ y := (List.pairwise_cons.mp hnodup).1 y (List.mem_cons_self ..)
      have hmx : x ∈ (List.finRange t).filter p := by rw [h]; exact List.mem_cons_self ..
      have hmy : y ∈ (List.finRange t).filter p := by
        rw [h]; exact List.mem_cons_of_mem x (List.mem_cons_self ..)
      exact ⟨x, y, hxy, (List.mem_filter.mp hmx).2, (List.mem_filter.mp hmy).2⟩

/-- **M3d (`supermodular_realizable_iff_two_fold_realizer` — Exact Bridge `n_min(L) = t(2)(L)`)**:
    For EVERY finite lattice `L : FinLattice m` and EVERY player count `t : Nat`, `L` is
    realizable as the exact pure-strategy Nash equilibrium lattice of a `t`-player 1D
    single-valued supermodular game IF AND ONLY IF `L` admits a 2-fold realizer of size `t`. -/
theorem supermodular_realizable_iff_two_fold_realizer {m t : Nat} (L : FinLattice m) :
    RealizableBySupermodularGame L t ↔
    ∃ F : Fin t → PosetLinearExt (finLatticeToPoset L),
      IsKFoldRealizer (finLatticeToPoset L) 2 t F := by
  constructor
  · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
    rcases exists_linear_ext (finLatticeToPoset L) with ⟨R₀⟩
    let F (r : Fin t) : PosetLinearExt (finLatticeToPoset L) := {
      rel := fun a b => π a r < π b r ∨ (π a r = π b r ∧ R₀.rel a b)
      decRel := fun a b => by infer_instance
      refl := fun a => Or.inr ⟨rfl, R₀.refl a⟩
      trans := fun {a b c} h1 h2 => by
        rcases h1 with h1 | ⟨he1, hr1⟩
        · rcases h2 with h2 | ⟨he2, _⟩
          · exact Or.inl (Nat.lt_trans h1 h2)
          · exact Or.inl (by rw [← he2]; exact h1)
        · rcases h2 with h2 | ⟨he2, hr2⟩
          · exact Or.inl (by rw [he1]; exact h2)
          · exact Or.inr ⟨he1.trans he2, R₀.trans hr1 hr2⟩
      antisymm := fun {a b} h1 h2 => by
        rcases h1 with h1 | ⟨he1, hr1⟩
        · rcases h2 with h2 | ⟨he2, _⟩
          · exact absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)
          · rw [he2] at h1; exact absurd h1 (Nat.lt_irrefl _)
        · rcases h2 with h2 | ⟨_, hr2⟩
          · rw [← he1] at h2; exact absurd h2 (Nat.lt_irrefl _)
          · exact R₀.antisymm hr1 hr2
      total := fun a b => by
        by_cases hlt : π a r < π b r
        · exact Or.inl (Or.inl hlt)
        · by_cases hgt : π b r < π a r
          · exact Or.inr (Or.inl hgt)
          · have heq : π a r = π b r := Fin.ext (by omega)
            rcases R₀.total a b with hr | hr
            · exact Or.inl (Or.inr ⟨heq, hr⟩)
            · exact Or.inr (Or.inr ⟨heq.symm, hr⟩)
      extends_le := fun {a b} hab => by
        have hle := ((hIso a b).mp hab) r
        by_cases hlt : π a r < π b r
        · exact Or.inl hlt
        · exact Or.inr ⟨Fin.ext (by omega), R₀.extends_le hab⟩
    }
    refine ⟨F, fun a b hnot => ?_⟩
    have hnotProf : ¬ Profile.le (π a) (π b) := fun h => hnot ((hIso a b).mpr h)
    have haN : IsNashEquilibrium u (π a) := (hNash (π a)).mpr ⟨a, rfl⟩
    have hbN : IsNashEquilibrium u (π b) := (hNash (π b)).mpr ⟨b, rfl⟩
    rcases nash_two_redundant hInc hU haN hbN hnotProf with ⟨i, j, hij, hi, hj⟩
    have hrev : ∀ r : Fin t, π b r < π a r → ¬ (F r).rel a b := by
      intro r hlt hrel
      rcases hrel with h1 | ⟨h1, _⟩
      · exact Nat.lt_asymm hlt h1
      · rw [h1] at hlt; exact Nat.lt_irrefl _ hlt
    exact length_filter_ge_two_of_two_distinct
      (fun r => decide (¬ (F r).rel a b)) i j hij
      (decide_eq_true (hrev i hi)) (decide_eq_true (hrev j hj))
  · rintro ⟨F, hK⟩
    let k : Fin t → Nat := fun _ => m
    let π (a : Fin (m + 1)) : Profile t k := fun r => ⟨posetRank (F r) a, posetRank_lt_N (F r) a⟩
    let E : TwoRedundantEmbedding L t k := {
      π := π
      mono := fun {a b} hab r => posetRank_le_of_rel (F r) ((F r).extends_le hab)
      two_red := fun {a b} hnot => by
        rcases two_distinct_of_length_filter_ge_two _ (hK a b hnot) with ⟨i, j, hij, hi, hj⟩
        have hlt : ∀ r : Fin t, ¬ (F r).rel a b → π b r < π a r := by
          intro r hnr
          have hba : (F r).rel b a := (F r).total a b |>.resolve_left hnr
          have hne : b ≠ a := fun heq => by subst heq; exact hnr ((F r).refl b)
          exact posetRank_lt_of_strict (F r) hba hne
        exact ⟨i, j, hij, hlt i (of_decide_eq_true hi), hlt j (of_decide_eq_true hj)⟩
      top_max := fun x r => by
        have hxlt := (x r).isLt
        change (x r).val ≤ posetRank (F r) L.top
        rw [posetRank_top (F r)]
        dsimp [k] at hxlt
        omega
    }
    rcases realize_from_two_redundant E with ⟨_, hInc, hU, hNash⟩
    exact ⟨k, quadPayoff (closureBR E), closureBR E, E.π, hInc, hU, hNash, E.order_iso⟩

/-! ### Native Mathlib Finite Bounded Lattice Bridge -/

/-- Native Mathlib linear extension of any `[PartialOrder α]`. -/
structure MathlibLinearExt (α : Type*) [PartialOrder α] where
  rel : α → α → Prop
  refl : ∀ a, rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  antisymm : ∀ {a b}, rel a b → rel b a → a = b
  total : ∀ a b, rel a b ∨ rel b a
  extends_le : ∀ {a b}, a ≤ b → rel a b

open scoped Classical in
/-- Native Mathlib `k`-fold realizer on any `[PartialOrder α]`. -/
noncomputable def IsMathlibKFoldRealizer (α : Type*) [PartialOrder α] (k t : Nat)
    (F : Fin t → MathlibLinearExt α) : Prop :=
  ∀ a b : α, ¬ (a ≤ b) →
    k ≤ ((List.finRange t).filter fun r => decide (¬ (F r).rel a b)).length

/-- Native Mathlib realizability of any `[PartialOrder α]` as the pure-strategy Nash equilibrium
    poset/lattice of a `t`-player 1D single-valued supermodular game. -/
def MathlibRealizableBySupermodularGame (α : Type*) [PartialOrder α] (t : Nat) : Prop :=
  ∃ (k : Fin t → Nat) (u : Payoffs t k) (B : BRMap t k) (π : α → Profile t k),
    HasIncreasingDifferences u ∧
    IsUniqueBR u B ∧
    (∀ x : Profile t k, IsNashEquilibrium u x ↔ ∃ a : α, x = π a) ∧
    (∀ a b : α, a ≤ b ↔ Profile.le (π a) (π b))

/-- Canonical equivalence `α ≃ Fin (Fintype.card α - 1 + 1)` for any nonempty finite type `α`. -/
noncomputable def mathlibEquivFinSucc (α : Type*) [Fintype α] [Nonempty α] :
    α ≃ Fin (Fintype.card α - 1 + 1) :=
  (Fintype.equivFin α).trans (finCongr (by have := Fintype.card_pos (α := α); omega))

open scoped Classical in
/-- Canonical conversion of ANY Mathlib finite nonempty bounded lattice
    `[Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α]` into a `FinLattice`. -/
noncomputable def ofMathlibLattice (α : Type*) [Fintype α] [Nonempty α]
    [Lattice α] [BoundedOrder α] : FinLattice (Fintype.card α - 1) :=
  let e := mathlibEquivFinSucc α
  { le := fun i j => e.symm i ≤ e.symm j
    decLe := fun _ _ => inferInstance
    le_refl := fun i => le_rfl
    le_trans := fun h1 h2 => le_trans h1 h2
    le_antisymm := fun h1 h2 => e.symm.injective (le_antisymm h1 h2)
    inf := fun i j => e (e.symm i ⊓ e.symm j)
    inf_le_left := fun i j => by simp [e]
    inf_le_right := fun i j => by simp [e]
    le_inf := fun h1 h2 => by simpa [e] using le_inf h1 h2
    sup := fun i j => e (e.symm i ⊔ e.symm j)
    le_sup_left := fun i j => by simp [e]
    le_sup_right := fun i j => by simp [e]
    sup_le := fun h1 h2 => by simpa [e] using sup_le h1 h2
    top := e ⊤
    le_top := fun i => by simp [e]
    bot := e ⊥
    bot_le := fun i => by simp [e] }

open scoped Classical in
/-- **M3e (`mathlib_supermodular_realizable_iff_two_fold_realizer`)**:
    Exact bidirectional bridge `n_min(α) = t(2)(α)` for EVERY native Mathlib finite nonempty
    bounded lattice `(α : Type*) [Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α]`. -/
theorem mathlib_supermodular_realizable_iff_two_fold_realizer
    (α : Type*) [Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α] (t : Nat) :
    MathlibRealizableBySupermodularGame α t ↔
    ∃ F : Fin t → MathlibLinearExt α, IsMathlibKFoldRealizer α 2 t F := by
  let e := mathlibEquivFinSucc α
  let L := ofMathlibLattice α
  have hRealEq : MathlibRealizableBySupermodularGame α t ↔ RealizableBySupermodularGame L t := by
    constructor
    · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
      refine ⟨k, u, B, fun i => π (e.symm i), hInc, hU, ?_, fun i j => hIso (e.symm i) (e.symm j)⟩
      intro x
      rw [hNash x]
      exact ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa [e] using ha⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
    · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
      refine ⟨k, u, B, fun a => π (e a), hInc, hU, ?_, ?_⟩
      · intro x
        rw [hNash x]
        exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa [e] using hi⟩, fun ⟨a, ha⟩ => ⟨e a, ha⟩⟩
      · intro a b
        simpa [L, ofMathlibLattice, e] using hIso (e a) (e b)
  have hFoldEq :
      (∃ F : Fin t → PosetLinearExt (finLatticeToPoset L),
        IsKFoldRealizer (finLatticeToPoset L) 2 t F) ↔
      (∃ F : Fin t → MathlibLinearExt α, IsMathlibKFoldRealizer α 2 t F) := by
    constructor
    · rintro ⟨F, hK⟩
      refine ⟨fun r => {
        rel := fun a b => (F r).rel (e a) (e b)
        refl := fun a => (F r).refl (e a)
        trans := fun h1 h2 => (F r).trans h1 h2
        antisymm := fun h1 h2 => e.injective ((F r).antisymm h1 h2)
        total := fun a b => (F r).total (e a) (e b)
        extends_le := fun h => (F r).extends_le (by simpa [finLatticeToPoset, L, ofMathlibLattice, e] using h)
      }, fun a b hnot => ?_⟩
      have hnotL : ¬ (finLatticeToPoset L).le (e a) (e b) := by
        simpa [finLatticeToPoset, L, ofMathlibLattice, e] using hnot
      have hK' := hK (e a) (e b) hnotL
      have hfilt : ((List.finRange t).filter fun r => decide (¬ (F r).rel (e a) (e b))) =
          ((List.finRange t).filter fun r =>
            @decide (¬ (F r).rel (e a) (e b)) (@instDecidableNot _ (Classical.propDecidable _))) := by
        congr 1; funext r; exact decide_eq_decide.mpr Iff.rfl
      rw [hfilt] at hK'
      exact hK'
    · rintro ⟨F, hK⟩
      refine ⟨fun r => {
        rel := fun i j => (F r).rel (e.symm i) (e.symm j)
        decRel := fun _ _ => inferInstance
        refl := fun i => (F r).refl (e.symm i)
        trans := fun h1 h2 => (F r).trans h1 h2
        antisymm := fun h1 h2 => e.symm.injective ((F r).antisymm h1 h2)
        total := fun i j => (F r).total (e.symm i) (e.symm j)
        extends_le := fun h => (F r).extends_le h
      }, fun i j hnot => hK (e.symm i) (e.symm j) hnot⟩
  rw [hRealEq, supermodular_realizable_iff_two_fold_realizer L, hFoldEq]

/-! ============================================================================
    SECTION 4 (M4): BOOLEAN CUBE EXACT PLAYER COUNT n_min(2^d) = 2d & 2^3 IMPOSSIBILITY
    ============================================================================ -/

/-- Componentwise order on the Boolean cube `2^d = (Fin d → Bool)`. -/
def boolLe {d : Nat} (a b : Fin d → Bool) : Prop :=
  ∀ r : Fin d, a r = true → b r = true

instance decBoolLe {d : Nat} (a b : Fin d → Bool) : Decidable (boolLe a b) := by
  unfold boolLe; infer_instance

def boolAtom {d : Nat} (r : Fin d) : Fin d → Bool :=
  fun s => decide (s = r)

def boolCoatom {d : Nat} (r : Fin d) : Fin d → Bool :=
  fun s => decide (s ≠ r)

private theorem atom_not_le_coatom {d : Nat} (r : Fin d) :
    ¬ boolLe (boolAtom r) (boolCoatom r) := by
  intro h
  have h1 := h r (by simp [boolAtom])
  simp [boolCoatom] at h1

private theorem atom_le_coatom_of_ne {d : Nat} {r s : Fin d} (hrs : r ≠ s) :
    boolLe (boolAtom r) (boolCoatom s) := by
  intro t ht
  simp only [boolAtom, decide_eq_true_eq] at ht
  subst ht
  simp [boolCoatom, hrs]

private theorem disjoint_filter_sum {α : Type*} :
    ∀ (U : List α) (Ps : List (α → Bool)),
      (∀ x, (Ps.filter (fun p => p x)).length ≤ 1) →
      (Ps.map (fun p => (U.filter p).length)).sum ≤ U.length
  | [], _, _ => by simp [List.filter_nil]
  | x :: xs, Ps, hdisj => by
    have ih := disjoint_filter_sum xs Ps hdisj
    have hstep :
        (Ps.map (fun p => ((x :: xs).filter p).length)).sum =
        (Ps.filter (fun p => p x)).length + (Ps.map (fun p => (xs.filter p).length)).sum := by
      clear ih hdisj
      induction Ps with
      | nil => simp
      | cons p tl iht =>
        simp only [List.map_cons, List.sum_cons]
        rw [iht]
        simp only [List.filter_cons]
        cases p x <;> simp <;> omega
    have hx1 := hdisj x
    rw [hstep]
    simp only [List.length_cons]
    omega

private theorem sum_ge_two_mul {α : Type*} :
    ∀ (L : List α) (f : α → Nat), (∀ a ∈ L, 2 ≤ f a) → 2 * L.length ≤ (L.map f).sum
  | [], _, _ => by simp
  | a :: as, f, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := sum_ge_two_mul as f (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem at_most_one_filter {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (p : α → Bool), L.Nodup →
      (∀ a b, a ∈ L → b ∈ L → p a = true → p b = true → a = b) →
      (L.filter p).length ≤ 1
  | [], _, _, _ => by simp
  | a :: as, p, hnd, huniq => by
    have hnd_pair := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact at_most_one_filter as p hnd_pair.2
        (fun x y hx hy => huniq x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    · simp only [↓reduceIte, List.length_cons]
      have hzero : as.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hpb
        have hab := huniq a b (List.mem_cons_self ..) (List.mem_cons_of_mem a hb) hpa hpb
        subst hab
        exact hnd_pair.1 hb
      rw [hzero]
      simp

/-- **M4a (`boolean_cube_lower_bound`)**:
    Any 2-redundant embedding of the `d`-dimensional Boolean cube `2^d` into `n` finite chains
    requires `2 * d ≤ n`. -/
theorem boolean_cube_lower_bound {d n : Nat} {k : Fin n → Nat}
    (π : (Fin d → Bool) → Profile n k)
    (hmono : ∀ {a b}, boolLe a b → Profile.le (π a) (π b))
    (h2red : ∀ {a b}, ¬ boolLe a b → ∃ i j : Fin n, i ≠ j ∧ π b i < π a i ∧ π b j < π a j) :
    2 * d ≤ n := by
  let pred : Fin d → (Fin n → Bool) :=
    fun r i => decide (π (boolCoatom r) i < π (boolAtom r) i)
  let Ps : List (Fin n → Bool) := (List.finRange d).map pred
  have hEachGe2 : ∀ p ∈ Ps, 2 ≤ ((List.finRange n).filter p).length := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    rcases h2red (atom_not_le_coatom r) with ⟨i, j, hne, hi, hj⟩
    exact length_filter_ge_two_of_two_distinct (pred r) i j hne (decide_eq_true hi) (decide_eq_true hj)
  have hDisj : ∀ i : Fin n, (Ps.filter (fun p => p i)).length ≤ 1 := by
    intro i
    have hmap : (Ps.filter (fun p => p i)).length =
        ((List.finRange d).filter (fun r => pred r i)).length := by
      dsimp [Ps]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hmap]
    apply at_most_one_filter (List.finRange d) (fun r => pred r i) (List.nodup_finRange d)
    intro r s _ _ hr hs
    by_cases hrs : r = s
    · exact hrs
    · exfalso
      have hlt1 : π (boolCoatom r) i < π (boolAtom r) i := of_decide_eq_true hr
      have hlt2 : π (boolCoatom s) i < π (boolAtom s) i := of_decide_eq_true hs
      have hle1 : π (boolAtom r) i ≤ π (boolCoatom s) i := hmono (atom_le_coatom_of_ne hrs) i
      have hle2 : π (boolAtom s) i ≤ π (boolCoatom r) i :=
        hmono (atom_le_coatom_of_ne (Ne.symm hrs)) i
      omega
  have h1 := sum_ge_two_mul Ps (fun p => ((List.finRange n).filter p).length) hEachGe2
  have h2 := disjoint_filter_sum (List.finRange n) Ps hDisj
  have hlenPs : Ps.length = d := by simp [Ps]
  have hlenU : (List.finRange n).length = n := by simp
  omega

/-- **M4b (`cube3_impossible_le_5`)**:
    The 8-element Boolean cube `2^3` CANNOT be realized by any `n ≤ 5` 1D supermodular game
    (in particular, `n = 4` cannot realize all finite lattices). -/
theorem cube3_impossible_le_5 {n : Nat} (hn : n ≤ 5) {k : Fin n → Nat}
    (π : (Fin 3 → Bool) → Profile n k)
    (hmono : ∀ {a b}, boolLe a b → Profile.le (π a) (π b))
    (h2red : ∀ {a b}, ¬ boolLe a b → ∃ i j : Fin n, i ≠ j ∧ π b i < π a i ∧ π b j < π a j) :
    False := by
  have := boolean_cube_lower_bound π hmono h2red
  omega

/-- Base-2 bijection between `Fin N → Bool` and `Fin (2 ^ N)`. -/
def encBits : (N : Nat) → (Fin N → Bool) → Fin (2 ^ N)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, f =>
    let r := encBits n (fun i => f ⟨i.val + 1, by omega⟩)
    ⟨(if f 0 then 1 else 0) + 2 * r.val, by
      rw [Nat.pow_succ]; have := r.isLt; cases f 0 <;> simp <;> omega⟩

def decBits : (N : Nat) → Fin (2 ^ N) → (Fin N → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, c => fun i =>
    if h : i.val = 0 then (c.val % 2 == 1)
    else decBits n ⟨c.val / 2, by
      have hc : c.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using c.isLt
      omega⟩ ⟨i.val - 1, by omega⟩

theorem decBits_encBits : ∀ (N : Nat) (f : Fin N → Bool), decBits N (encBits N f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | n + 1, f => by
    funext i
    let tail : Fin n → Bool := fun j => f ⟨j.val + 1, by omega⟩
    have hval : (encBits (n + 1) f).val = (if f 0 then 1 else 0) + 2 * (encBits n tail).val := rfl
    dsimp [decBits]
    split
    · rename_i h0
      have hi : i = 0 := Fin.ext h0
      rw [hi, hval]
      cases f 0 <;> simp
    · have hdiv : (encBits (n + 1) f).val / 2 = (encBits n tail).val := by
        rw [hval]
        cases f 0
        · simp
        · simp; omega
      have harg : (⟨(encBits (n + 1) f).val / 2, by
          have hc : (encBits (n + 1) f).val < 2 ^ n * 2 := by
            simpa [Nat.pow_succ] using (encBits (n + 1) f).isLt
          omega⟩ : Fin (2 ^ n)) = encBits n tail := Fin.ext hdiv
      have hrec : decBits n (⟨(encBits (n + 1) f).val / 2, by
          have hc : (encBits (n + 1) f).val < 2 ^ n * 2 := by
            simpa [Nat.pow_succ] using (encBits (n + 1) f).isLt
          omega⟩ : Fin (2 ^ n)) = tail := by
        rw [harg, decBits_encBits n tail]
      have := congrFun hrec ⟨i.val - 1, by omega⟩
      rw [this]; dsimp [tail]
      apply congrArg f; apply Fin.ext; dsimp; omega

theorem encBits_decBits : ∀ (N : Nat) (c : Fin (2 ^ N)), encBits N (decBits N c) = c
  | 0, c => by
    apply Fin.ext; dsimp [encBits]; have := c.isLt; simp at this; omega
  | n + 1, c => by
    apply Fin.ext; dsimp [encBits, decBits]
    have hdiv_lt : c.val / 2 < 2 ^ n := by
      have hc : c.val < 2 ^ n * 2 := by simpa [Nat.pow_succ] using c.isLt
      omega
    have hrec : encBits n (fun i => decBits n ⟨c.val / 2, hdiv_lt⟩ i) = ⟨c.val / 2, hdiv_lt⟩ :=
      encBits_decBits n ⟨c.val / 2, hdiv_lt⟩
    rw [hrec]; dsimp
    have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- The `d`-dimensional Boolean cube `2^d` packaged as a `FinLattice (2 ^ d - 1)`. -/
def boolCubeLattice (d : Nat) : FinLattice (2 ^ d - 1) :=
  let toPow (x : Fin (2 ^ d - 1 + 1)) : Fin (2 ^ d) :=
    ⟨x.val, by have := Nat.two_pow_pos d; have := x.isLt; omega⟩
  let ofPow (x : Fin (2 ^ d)) : Fin (2 ^ d - 1 + 1) :=
    ⟨x.val, by have := Nat.two_pow_pos d; have := x.isLt; omega⟩
  { le := fun a b => boolLe (decBits d (toPow a)) (decBits d (toPow b))
    decLe := fun _ _ => inferInstance
    le_refl := fun _ _ h => h
    le_trans := fun h1 h2 r hr => h2 r (h1 r hr)
    le_antisymm := fun {a b} h1 h2 => by
      have hdec : decBits d (toPow a) = decBits d (toPow b) :=
        funext fun r => Bool.eq_iff_iff.mpr ⟨h1 r, h2 r⟩
      have henc := congrArg (encBits d) hdec
      rw [encBits_decBits, encBits_decBits] at henc
      have hv := congrArg (fun z : Fin (2 ^ d) => z.val) henc
      exact Fin.ext hv
    inf := fun a b => ofPow (encBits d (fun r => decBits d (toPow a) r && decBits d (toPow b) r))
    inf_le_left := fun a b r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits] at hr
      exact (Bool.and_eq_true .. |>.mp hr).1
    inf_le_right := fun a b r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits] at hr
      exact (Bool.and_eq_true .. |>.mp hr).2
    le_inf := fun {a b c} h1 h2 r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s && decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits]
      simp [h1 r hr, h2 r hr]
    sup := fun a b => ofPow (encBits d (fun r => decBits d (toPow a) r || decBits d (toPow b) r))
    le_sup_left := fun a b r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits]; simp [hr]
    le_sup_right := fun a b r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits]; simp [hr]
    sup_le := fun {a b c} h1 h2 r hr => by
      have hto : toPow (ofPow (encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s))) =
          encBits d (fun s => decBits d (toPow a) s || decBits d (toPow b) s) := Fin.ext rfl
      rw [hto, decBits_encBits] at hr
      rcases Bool.or_eq_true .. |>.mp hr with ha | hb
      · exact h1 r ha
      · exact h2 r hb
    top := ofPow (encBits d (fun _ => true))
    le_top := fun a r _ => by
      have hto : toPow (ofPow (encBits d (fun _ => true))) = encBits d (fun _ => true) := Fin.ext rfl
      rw [hto, decBits_encBits]
    bot := ofPow (encBits d (fun _ => false))
    bot_le := fun a r hr => by
      have hto : toPow (ofPow (encBits d (fun _ => false))) = encBits d (fun _ => false) := Fin.ext rfl
      rw [hto, decBits_encBits] at hr; cases hr }

/-- **M4c (`boolean_cube_exact_players`)**:
    Exact player count `n_min(2^d) = 2 * d` for EVERY `d : Nat`:
    1. `boolCubeLattice d` IS realized by a `(2 * d)`-player binary-strategy supermodular game;
    2. EVERY `n`-player 1D single-valued supermodular game realizing `boolCubeLattice d` satisfies
       `2 * d ≤ n`. -/
theorem boolean_cube_exact_players (d : Nat) :
    RealizableBySupermodularGame (boolCubeLattice d) (2 * d) ∧
    (∀ n : Nat, RealizableBySupermodularGame (boolCubeLattice d) n → 2 * d ≤ n) := by
  constructor
  · let k : Fin (2 * d) → Nat := fun _ => 1
    let toPow (x : Fin (2 ^ d - 1 + 1)) : Fin (2 ^ d) :=
      ⟨x.val, by have := Nat.two_pow_pos d; have := x.isLt; omega⟩
    let π (a : Fin (2 ^ d - 1 + 1)) : Profile (2 * d) k := fun i =>
      if decBits d (toPow a) ⟨i.val / 2, by omega⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let E : TwoRedundantEmbedding (boolCubeLattice d) (2 * d) k := {
      π := π
      mono := fun {a b} hab i => by
        dsimp [π]
        cases ha : decBits d (toPow a) ⟨i.val / 2, by omega⟩
        · simp
        · have hb : decBits d (toPow b) ⟨i.val / 2, by omega⟩ = true := hab _ ha
          simp [hb]
      two_red := fun {a b} hnot => by
        have hex : ∃ r : Fin d, decBits d (toPow a) r = true ∧ decBits d (toPow b) r = false := by
          apply Classical.byContradiction
          intro hall
          apply hnot
          intro r hr
          cases hbr : decBits d (toPow b) r
          · exact absurd ⟨r, hr, hbr⟩ hall
          · rfl
        rcases hex with ⟨r, hra, hrb⟩
        let i : Fin (2 * d) := ⟨2 * r.val, by omega⟩
        let j : Fin (2 * d) := ⟨2 * r.val + 1, by omega⟩
        have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
        have hi_idx : (⟨i.val / 2, by omega⟩ : Fin d) = r := Fin.ext (by dsimp [i]; omega)
        have hj_idx : (⟨j.val / 2, by omega⟩ : Fin d) = r := Fin.ext (by dsimp [j]; omega)
        refine ⟨i, j, hij, ?_, ?_⟩
        · dsimp [π]; rw [hi_idx, hra, hrb]; decide
        · dsimp [π]; rw [hj_idx, hra, hrb]; decide
      top_max := fun x i => by
        have htop : decBits d (toPow (boolCubeLattice d).top) ⟨i.val / 2, by omega⟩ = true := by
          have hto : toPow (boolCubeLattice d).top = encBits d (fun _ => true) := Fin.ext rfl
          rw [hto, decBits_encBits]
        dsimp [π]
        rw [htop]
        have hlt := (x i).isLt
        dsimp [k] at hlt
        change (x i).val ≤ 1
        omega
    }
    rcases realize_from_two_redundant E with ⟨_, hInc, hU, hNash⟩
    exact ⟨k, quadPayoff (closureBR E), closureBR E, E.π, hInc, hU, hNash, E.order_iso⟩
  · intro n ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
    let ofPow (x : Fin (2 ^ d)) : Fin (2 ^ d - 1 + 1) :=
      ⟨x.val, by have := Nat.two_pow_pos d; have := x.isLt; omega⟩
    let π' (f : Fin d → Bool) : Profile n k := π (ofPow (encBits d f))
    have hto_of : ∀ f : Fin d → Bool,
        decBits d ⟨(ofPow (encBits d f)).val, by have := Nat.two_pow_pos d; omega⟩ = f := by
      intro f
      have hEq : (⟨(ofPow (encBits d f)).val, by have := Nat.two_pow_pos d; omega⟩ : Fin (2 ^ d)) =
          encBits d f := Fin.ext rfl
      rw [hEq, decBits_encBits]
    apply boolean_cube_lower_bound π'
    · intro a b hab
      exact (hIso _ _).mp (by dsimp [boolCubeLattice]; rw [hto_of a, hto_of b]; exact hab)
    · intro a b hnot
      have hnotL : ¬ (boolCubeLattice d).le (ofPow (encBits d a)) (ofPow (encBits d b)) := by
        dsimp [boolCubeLattice]; rw [hto_of a, hto_of b]; exact hnot
      have hnotP : ¬ Profile.le (π' a) (π' b) := fun h => hnotL ((hIso _ _).mpr h)
      exact nash_two_redundant hInc hU ((hNash _).mpr ⟨_, rfl⟩) ((hNash _).mpr ⟨_, rfl⟩) hnotP

/-! ============================================================================
    SECTION 5 (M5): SELF-CONTAINED EXACT n = 4 ↔ dim(L) ≤ 2 CHARACTERIZATION
    ============================================================================ -/

/-- Dushnik–Miller order dimension `≤ 2`: `L.le` is the intersection of two linear extensions. -/
def HasOrderDimLeTwo {m : Nat} (L : FinLattice m) : Prop :=
  ∃ R₁ R₂ : PosetLinearExt (finLatticeToPoset L),
    ∀ a b : Fin (m + 1), L.le a b ↔ (R₁.rel a b ∧ R₂.rel a b)

/-- Dushnik–Miller order dimension `≤ 3`: `L.le` is the intersection of three linear extensions. -/
def HasOrderDimLeThree {m : Nat} (L : FinLattice m) : Prop :=
  ∃ R₁ R₂ R₃ : PosetLinearExt (finLatticeToPoset L),
    ∀ a b : Fin (m + 1), L.le a b ↔ (R₁.rel a b ∧ R₂.rel a b ∧ R₃.rel a b)

/-- A 4-player linear-extension 2-redundant embedding of a poset `(α, le)`. -/
structure FourLinExtEmbedding (α : Type*) (le : α → α → Prop) where
  R : Fin 4 → α → Nat
  inj : ∀ i a b, R i a = R i b → a = b
  mono : ∀ i {a b}, le a b → R i a ≤ R i b
  two_red : ∀ {a b}, ¬ le a b → ∃ i j : Fin 4, i ≠ j ∧ R i b < R i a ∧ R j b < R j a

/-- Winning set `W(a, b) = { i ∈ Fin 4 | R_i(a) < R_i(b) }`. -/
def winSet {α : Type*} {le : α → α → Prop} (E : FourLinExtEmbedding α le) (a b : α) :
    Fin 4 → Bool :=
  fun i => decide (E.R i a < E.R i b)

private theorem count_bool_fin4 (f : Fin 4 → Bool) :
    ((List.finRange 4).filter f).length =
    (if f 0 then 1 else 0) + (if f 1 then 1 else 0) +
    (if f 2 then 1 else 0) + (if f 3 then 1 else 0) := by
  have h : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [h]
  simp only [List.filter_cons, List.filter_nil]
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> rfl

private theorem fin4_eq_of_subset_eq_count {f g : Fin 4 → Bool}
    (hsub : ∀ i : Fin 4, f i = true → g i = true)
    (hf : ((List.finRange 4).filter f).length = 2)
    (hg : ((List.finRange 4).filter g).length = 2) : f = g := by
  rw [count_bool_fin4] at hf hg
  have hle : ∀ j : Fin 4, (if f j = true then 1 else 0) ≤ (if g j = true then 1 else 0) := by
    intro j
    cases hfj : f j
    · simp
    · simp [hsub j hfj]
  have l0 := hle 0; have l1 := hle 1; have l2 := hle 2; have l3 := hle 3
  have e0 : (if f 0 = true then 1 else 0) = (if g 0 = true then 1 else 0) := by omega
  have e1 : (if f 1 = true then 1 else 0) = (if g 1 = true then 1 else 0) := by omega
  have e2 : (if f 2 = true then 1 else 0) = (if g 2 = true then 1 else 0) := by omega
  have e3 : (if f 3 = true then 1 else 0) = (if g 3 = true then 1 else 0) := by omega
  funext j
  have ej : (if f j = true then 1 else 0) = (if g j = true then 1 else 0) := by
    match j with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact e2
    | ⟨3, _⟩ => exact e3
  cases hfj : f j <;> cases hgj : g j <;> simp_all

private theorem fin4_count_eq_two_of_disjoint {f g : Fin 4 → Bool}
    (hf : 2 ≤ ((List.finRange 4).filter f).length)
    (hg : 2 ≤ ((List.finRange 4).filter g).length)
    (hdisj : ∀ i : Fin 4, ¬ (f i = true ∧ g i = true)) :
    ((List.finRange 4).filter f).length = 2 := by
  rw [count_bool_fin4] at hf hg ⊢
  have hsum : ∀ i : Fin 4, (if f i = true then 1 else 0) + (if g i = true then 1 else 0) ≤ 1 := by
    intro i
    have hd := hdisj i
    cases hfi : f i <;> cases hgi : g i <;> simp_all
  have s0 := hsum 0; have s1 := hsum 1; have s2 := hsum 2; have s3 := hsum 3
  omega

theorem winSet_count_eq_two {α : Type*} {le : α → α → Prop}
    (E : FourLinExtEmbedding α le) {a b : α} (hab : incomp le a b) :
    ((List.finRange 4).filter (winSet E a b)).length = 2 := by
  have hge1 : 2 ≤ ((List.finRange 4).filter (winSet E a b)).length := by
    rcases E.two_red hab.2 with ⟨i, j, hne, hi, hj⟩
    exact length_filter_ge_two_of_two_distinct (winSet E a b) i j hne (decide_eq_true hi) (decide_eq_true hj)
  have hge2 : 2 ≤ ((List.finRange 4).filter (winSet E b a)).length := by
    rcases E.two_red hab.1 with ⟨i, j, hne, hi, hj⟩
    exact length_filter_ge_two_of_two_distinct (winSet E b a) i j hne (decide_eq_true hi) (decide_eq_true hj)
  refine fin4_count_eq_two_of_disjoint hge1 hge2 ?_
  intro i ⟨h1, h2⟩
  have lt1 : E.R i a < E.R i b := of_decide_eq_true h1
  have lt2 : E.R i b < E.R i a := of_decide_eq_true h2
  omega

/-- One-step Gallai forcing relation on oriented edges of the incomparability graph `I(P)`. -/
def GallaiStep {α : Type*} (le : α → α → Prop) (p q : α × α) : Prop :=
  incomp le p.1 p.2 ∧ incomp le q.1 q.2 ∧
  ((p.1 = q.1 ∧ (le p.2 q.2 ∨ le q.2 p.2)) ∨
   (p.2 = q.2 ∧ (le p.1 q.1 ∨ le q.1 p.1)))

instance decGallaiStep {α : Type*} [DecidableEq α] (le : α → α → Prop) [DecidableRel le]
    (p q : α × α) : Decidable (GallaiStep le p q) := by
  unfold GallaiStep; infer_instance

/-- Reflexive-transitive closure of `GallaiStep`. -/
inductive GallaiForcing {α : Type*} (le : α → α → Prop) : α × α → α × α → Prop where
  | refl (p : α × α) : GallaiForcing le p p
  | step {p q r : α × α} : GallaiStep le p q → GallaiForcing le q r → GallaiForcing le p r

theorem winSet_invariant_step {α : Type*} {le : α → α → Prop}
    (E : FourLinExtEmbedding α le) {p q : α × α} (hs : GallaiStep le p q) :
    winSet E p.1 p.2 = winSet E q.1 q.2 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases hs with ⟨hab, hcd, hcases⟩
  have c1 := winSet_count_eq_two E hab
  have c2 := winSet_count_eq_two E hcd
  rcases hcases with ⟨rfl, hbd | hdb⟩ | ⟨rfl, hac | hca⟩
  · apply fin4_eq_of_subset_eq_count _ c1 c2
    intro i hi
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) (E.mono i hbd))
  · exact (fin4_eq_of_subset_eq_count (fun i hi =>
      decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) (E.mono i hdb))) c2 c1).symm
  · exact (fin4_eq_of_subset_eq_count (fun i hi =>
      decide_eq_true (Nat.lt_of_le_of_lt (E.mono i hac) (of_decide_eq_true hi))) c2 c1).symm
  · apply fin4_eq_of_subset_eq_count _ c1 c2
    intro i hi
    exact decide_eq_true (Nat.lt_of_le_of_lt (E.mono i hca) (of_decide_eq_true hi))

theorem winSet_invariant_forcing {α : Type*} {le : α → α → Prop}
    (E : FourLinExtEmbedding α le) {p q : α × α} (hf : GallaiForcing le p q) :
    winSet E p.1 p.2 = winSet E q.1 q.2 := by
  induction hf with
  | refl _ => rfl
  | step hs _ ih => exact (winSet_invariant_step E hs).trans ih

/-- No poset admitting a 4-player linear-extension 2-redundant embedding can contain a Gallai
    self-reversal `(a, b) ~* (b, a)`. -/
theorem gallai_no_self_reversal {α : Type*} {le : α → α → Prop}
    (E : FourLinExtEmbedding α le) {a b : α} (hab : incomp le a b) :
    ¬ GallaiForcing le (a, b) (b, a) := by
  intro hf
  have heq := winSet_invariant_forcing E hf
  rcases E.two_red hab.2 with ⟨i, _, _, hi, _⟩
  have h1 : winSet E a b i = true := decide_eq_true hi
  have h2 : winSet E b a i = true := by rw [← heq]; exact h1
  have hlt2 : E.R i b < E.R i a := of_decide_eq_true h2
  omega

/-- Direct weak-order version (allowing ties in coordinates): any finite poset with a Gallai
    self-reversal admits NO 4-player 2-redundant embedding on any finite chains. -/
theorem gallai_no_self_reversal_weak {m : Nat} {le : Fin (m + 1) → Fin (m + 1) → Prop}
    (k : Fin 4 → Nat) (π : Fin (m + 1) → Profile 4 k)
    (hmono : ∀ {a b}, le a b → Profile.le (π a) (π b))
    (h2red : ∀ {a b}, ¬ le a b → ∃ i j : Fin 4, i ≠ j ∧ π b i < π a i ∧ π b j < π a j)
    {a b : Fin (m + 1)} (hab : incomp le a b) :
    ¬ GallaiForcing le (a, b) (b, a) := by
  let ws : Fin (m + 1) → Fin (m + 1) → Fin 4 → Bool :=
    fun x y i => decide (π x i < π y i)
  have hcnt : ∀ {x y}, incomp le x y → ((List.finRange 4).filter (ws x y)).length = 2 := by
    intro x y hxy
    have hge1 : 2 ≤ ((List.finRange 4).filter (ws x y)).length := by
      rcases h2red hxy.2 with ⟨i, j, hne, hi, hj⟩
      exact length_filter_ge_two_of_two_distinct (ws x y) i j hne (decide_eq_true hi) (decide_eq_true hj)
    have hge2 : 2 ≤ ((List.finRange 4).filter (ws y x)).length := by
      rcases h2red hxy.1 with ⟨i, j, hne, hi, hj⟩
      exact length_filter_ge_two_of_two_distinct (ws y x) i j hne (decide_eq_true hi) (decide_eq_true hj)
    refine fin4_count_eq_two_of_disjoint hge1 hge2 ?_
    intro i ⟨h1, h2⟩
    have lt1 : π x i < π y i := of_decide_eq_true h1
    have lt2 : π y i < π x i := of_decide_eq_true h2
    omega
  have hstep : ∀ {p q : Fin (m + 1) × Fin (m + 1)},
      GallaiStep le p q → ws p.1 p.2 = ws q.1 q.2 := by
    rintro ⟨x, y⟩ ⟨z, w⟩ ⟨hxy, hzw, hcases⟩
    have c1 := hcnt hxy
    have c2 := hcnt hzw
    rcases hcases with ⟨rfl, hyw | hwy⟩ | ⟨rfl, hxz | hzx⟩
    · exact fin4_eq_of_subset_eq_count (fun i hi =>
        decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) (hmono hyw i))) c1 c2
    · exact (fin4_eq_of_subset_eq_count (fun i hi =>
        decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) (hmono hwy i))) c2 c1).symm
    · exact (fin4_eq_of_subset_eq_count (fun i hi =>
        decide_eq_true (Nat.lt_of_le_of_lt (hmono hxz i) (of_decide_eq_true hi))) c2 c1).symm
    · exact fin4_eq_of_subset_eq_count (fun i hi =>
        decide_eq_true (Nat.lt_of_le_of_lt (hmono hzx i) (of_decide_eq_true hi))) c1 c2
  have hinv : ∀ {p q}, GallaiForcing le p q → ws p.1 p.2 = ws q.1 q.2 := by
    intro p q hf
    induction hf with
    | refl _ => rfl
    | step hs _ ih => exact (hstep hs).trans ih
  intro hf
  have heq := hinv hf
  rcases h2red hab.2 with ⟨i, _, _, hi, _⟩
  have h1 : ws a b i = true := decide_eq_true hi
  have h2 : ws b a i = true := by rw [← heq]; exact h1
  have hlt2 : π b i < π a i := of_decide_eq_true h2
  omega

/-- Key direct lemma: ANY 4-coordinate 2-redundant embedding of `L` directly constructs TWO
    linear extensions `R₁, R₂` via coordinate `0` and its reversal on incomparable pairs
    (zero appeal to Gallai's theorem!). -/
theorem dim_le_two_of_four_two_redundant {m : Nat} (L : FinLattice m)
    (k : Fin 4 → Nat) (π : Fin (m + 1) → Profile 4 k)
    (hmono : ∀ {a b}, L.le a b → Profile.le (π a) (π b))
    (h2red : ∀ {a b}, ¬ L.le a b → ∃ i j : Fin 4, i ≠ j ∧ π b i < π a i ∧ π b j < π a j) :
    HasOrderDimLeTwo L := by
  let ws : Fin (m + 1) → Fin (m + 1) → Fin 4 → Bool :=
    fun a b i => decide (π a i < π b i)
  have hcnt : ∀ {a b}, incomp L.le a b → ((List.finRange 4).filter (ws a b)).length = 2 := by
    intro a b hab
    have hge1 : 2 ≤ ((List.finRange 4).filter (ws a b)).length := by
      rcases h2red hab.2 with ⟨i, j, hne, hi, hj⟩
      exact length_filter_ge_two_of_two_distinct (ws a b) i j hne (decide_eq_true hi) (decide_eq_true hj)
    have hge2 : 2 ≤ ((List.finRange 4).filter (ws b a)).length := by
      rcases h2red hab.1 with ⟨i, j, hne, hi, hj⟩
      exact length_filter_ge_two_of_two_distinct (ws b a) i j hne (decide_eq_true hi) (decide_eq_true hj)
    refine fin4_count_eq_two_of_disjoint hge1 hge2 ?_
    intro i ⟨h1, h2⟩
    have lt1 : π a i < π b i := of_decide_eq_true h1
    have lt2 : π b i < π a i := of_decide_eq_true h2
    omega
  have hno_tie : ∀ {a b}, incomp L.le a b → π a 0 < π b 0 ∨ π b 0 < π a 0 := by
    intro a b hab
    have c1 := hcnt hab
    have c2 := hcnt ⟨hab.2, hab.1⟩
    by_cases hlt : π a 0 < π b 0
    · exact Or.inl hlt
    · by_cases hgt : π b 0 < π a 0
      · exact Or.inr hgt
      · exfalso
        have h0a : ws a b 0 = false := decide_eq_false hlt
        have h0b : ws b a 0 = false := decide_eq_false hgt
        have hdisj : ∀ i : Fin 4, ¬ (ws a b i = true ∧ ws b a i = true) := by
          intro i ⟨h1, h2⟩
          have lt1 : π a i < π b i := of_decide_eq_true h1
          have lt2 : π b i < π a i := of_decide_eq_true h2
          omega
        have hsum : ∀ i : Fin 4,
            (if ws a b i = true then 1 else 0) + (if ws b a i = true then 1 else 0) ≤ 1 := by
          intro i
          have hd := hdisj i
          cases h1 : ws a b i <;> cases h2 : ws b a i <;> simp_all
        rw [count_bool_fin4] at c1 c2
        have s1 := hsum 1; have s2 := hsum 2; have s3 := hsum 3
        simp only [h0a, h0b, Bool.false_eq_true, ↓reduceIte] at c1 c2
        omega
  have hinv_left : ∀ {a b c}, L.le a b → incomp L.le a c → incomp L.le b c →
      ws b c = ws a c := by
    intro a b c hab hac hbc
    apply fin4_eq_of_subset_eq_count _ (hcnt hbc) (hcnt hac)
    intro i hi
    exact decide_eq_true (Nat.lt_of_le_of_lt (hmono hab i) (of_decide_eq_true hi))
  have hinv_right : ∀ {a b c}, L.le b c → incomp L.le a b → incomp L.le a c →
      ws c a = ws b a := by
    intro a b c hbc hab hac
    apply fin4_eq_of_subset_eq_count _ (hcnt ⟨hac.2, hac.1⟩) (hcnt ⟨hab.2, hab.1⟩)
    intro i hi
    exact decide_eq_true (Nat.lt_of_le_of_lt (hmono hbc i) (of_decide_eq_true hi))
  let r1 : Fin (m + 1) → Fin (m + 1) → Prop :=
    fun a b => L.le a b ∨ (incomp L.le a b ∧ π a 0 < π b 0)
  let r2 : Fin (m + 1) → Fin (m + 1) → Prop :=
    fun a b => L.le a b ∨ (incomp L.le a b ∧ π b 0 < π a 0)
  let R₁ : PosetLinearExt (finLatticeToPoset L) := {
    rel := r1
    decRel := fun a b => by dsimp [r1]; infer_instance
    refl := fun a => Or.inl (L.le_refl a)
    extends_le := fun h => Or.inl h
    total := fun a b => by
      by_cases hab : L.le a b
      · exact Or.inl (Or.inl hab)
      · by_cases hba : L.le b a
        · exact Or.inr (Or.inl hba)
        · have hinc : incomp L.le a b := ⟨hab, hba⟩
          rcases hno_tie hinc with hlt | hgt
          · exact Or.inl (Or.inr ⟨hinc, hlt⟩)
          · exact Or.inr (Or.inr ⟨⟨hba, hab⟩, hgt⟩)
    antisymm := fun {a b} h1 h2 => by
      rcases h1 with hab | ⟨hab, hlt1⟩
      · rcases h2 with hba | ⟨hba, _⟩
        · exact L.le_antisymm hab hba
        · exact absurd hab hba.2
      · rcases h2 with hba | ⟨_, hlt2⟩
        · exact absurd hba hab.2
        · omega
    trans := fun {a b c} h1 h2 => by
      rcases h1 with hab | ⟨hab, hlt1⟩
      · rcases h2 with hbc | ⟨hbc, hlt2⟩
        · exact Or.inl (L.le_trans hab hbc)
        · have hltac : π a 0 < π c 0 := Nat.lt_of_le_of_lt (hmono hab 0) hlt2
          by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := fun hca => by have := hmono hca 0; omega
            exact Or.inr ⟨⟨hac, hnca⟩, hltac⟩
      · rcases h2 with hbc | ⟨hbc, hlt2⟩
        · have hltac : π a 0 < π c 0 := Nat.lt_of_lt_of_le hlt1 (hmono hbc 0)
          by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := fun hca => by have := hmono hca 0; omega
            exact Or.inr ⟨⟨hac, hnca⟩, hltac⟩
        · have hltac : π a 0 < π c 0 := Nat.lt_trans hlt1 hlt2
          by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := fun hca => by have := hmono hca 0; omega
            exact Or.inr ⟨⟨hac, hnca⟩, hltac⟩
  }
  let R₂ : PosetLinearExt (finLatticeToPoset L) := {
    rel := r2
    decRel := fun a b => by dsimp [r2]; infer_instance
    refl := fun a => Or.inl (L.le_refl a)
    extends_le := fun h => Or.inl h
    total := fun a b => by
      by_cases hab : L.le a b
      · exact Or.inl (Or.inl hab)
      · by_cases hba : L.le b a
        · exact Or.inr (Or.inl hba)
        · have hinc : incomp L.le a b := ⟨hab, hba⟩
          rcases hno_tie hinc with hlt | hgt
          · exact Or.inr (Or.inr ⟨⟨hba, hab⟩, hlt⟩)
          · exact Or.inl (Or.inr ⟨hinc, hgt⟩)
    antisymm := fun {a b} h1 h2 => by
      rcases h1 with hab | ⟨hab, hlt1⟩
      · rcases h2 with hba | ⟨hba, _⟩
        · exact L.le_antisymm hab hba
        · exact absurd hab hba.2
      · rcases h2 with hba | ⟨_, hlt2⟩
        · exact absurd hba hab.2
        · omega
    trans := fun {a b c} h1 h2 => by
      rcases h1 with hab | ⟨hab, hlt1⟩
      · rcases h2 with hbc | ⟨hbc, hlt2⟩
        · exact Or.inl (L.le_trans hab hbc)
        · by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := fun hca => hbc.2 (L.le_trans hca hab)
            have hinc_ac : incomp L.le a c := ⟨hac, hnca⟩
            have heq := hinv_left hab hinc_ac hbc
            have hbc0 : ws b c 0 = false := decide_eq_false (by omega)
            have hac0 : ws a c 0 = false := by rw [← heq]; exact hbc0
            rcases hno_tie hinc_ac with hltac | hgtac
            · exfalso
              have : ws a c 0 = true := decide_eq_true hltac
              rw [hac0] at this; cases this
            · exact Or.inr ⟨hinc_ac, hgtac⟩
      · rcases h2 with hbc | ⟨hbc, hlt2⟩
        · by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := fun hca => hab.2 (L.le_trans hbc hca)
            have hinc_ac : incomp L.le a c := ⟨hac, hnca⟩
            have heq := hinv_right hbc hab hinc_ac
            have hba0 : ws b a 0 = true := decide_eq_true hlt1
            have hca0 : ws c a 0 = true := by rw [heq]; exact hba0
            exact Or.inr ⟨hinc_ac, of_decide_eq_true hca0⟩
        · have hltca : π c 0 < π a 0 := Nat.lt_trans hlt2 hlt1
          by_cases hac : L.le a c
          · exact Or.inl hac
          · have hnca : ¬ L.le c a := by
              intro hca
              have heq2 := hinv_left hca ⟨hbc.2, hbc.1⟩ hab
              have hcb0 : ws c b 0 = true := decide_eq_true hlt2
              have hab0 : ws a b 0 = true := by rw [heq2]; exact hcb0
              have : π a 0 < π b 0 := of_decide_eq_true hab0
              omega
            exact Or.inr ⟨⟨hac, hnca⟩, hltca⟩
  }
  refine ⟨R₁, R₂, fun a b => ?_⟩
  constructor
  · intro h; exact ⟨R₁.extends_le h, R₂.extends_le h⟩
  · rintro ⟨h1, h2⟩
    rcases h1 with hab | ⟨_, hlt1⟩
    · exact hab
    · rcases h2 with hab | ⟨_, hlt2⟩
      · exact hab
      · omega

/-- Converse direction: every finite lattice with `dim(L) ≤ 2` is realized by a 4-player
    1D single-valued supermodular game (by duplicating each of the 2 linear extensions). -/
theorem four_players_of_dim_le_two {m : Nat} (L : FinLattice m) (hdim : HasOrderDimLeTwo L) :
    RealizableBySupermodularGame L 4 := by
  rcases hdim with ⟨R₁, R₂, hreal⟩
  refine (supermodular_realizable_iff_two_fold_realizer L).mpr ?_
  let F : Fin 4 → PosetLinearExt (finLatticeToPoset L) := fun i =>
    match i with
    | ⟨0, _⟩ => R₁
    | ⟨1, _⟩ => R₁
    | ⟨2, _⟩ => R₂
    | ⟨3, _⟩ => R₂
  refine ⟨F, fun a b hnot => ?_⟩
  have hnot_both : ¬ (R₁.rel a b ∧ R₂.rel a b) := fun h => hnot ((hreal a b).mpr h)
  by_cases h1 : R₁.rel a b
  · have hn2 : ¬ R₂.rel a b := fun h2 => hnot_both ⟨h1, h2⟩
    exact length_filter_ge_two_of_two_distinct
      (fun r => decide (¬ (F r).rel a b)) 2 3 (by decide)
      (decide_eq_true hn2) (decide_eq_true hn2)
  · exact length_filter_ge_two_of_two_distinct
      (fun r => decide (¬ (F r).rel a b)) 0 1 (by decide)
      (decide_eq_true h1) (decide_eq_true h1)

/-- **M5 (`four_players_iff_dim_le_two` — Self-Contained Exact `n = 4 ↔ dim(L) ≤ 2`)**:
    A finite lattice `L` is realizable as the exact pure-strategy Nash equilibrium lattice of a
    4-player 1D single-valued supermodular game IF AND ONLY IF its Dushnik–Miller order dimension
    is at most 2 (`HasOrderDimLeTwo L`). -/
theorem four_players_iff_dim_le_two {m : Nat} (L : FinLattice m) :
    RealizableBySupermodularGame L 4 ↔ HasOrderDimLeTwo L := by
  constructor
  · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
    refine dim_le_two_of_four_two_redundant L k π ?_ ?_
    · intro a b hab
      exact (hIso a b).mp hab
    · intro a b hnot
      have hnot_prof : ¬ Profile.le (π a) (π b) := fun h => hnot ((hIso a b).mpr h)
      have ha : IsNashEquilibrium u (π a) := (hNash (π a)).mpr ⟨a, rfl⟩
      have hb : IsNashEquilibrium u (π b) := (hNash (π b)).mpr ⟨b, rfl⟩
      exact nash_two_redundant hInc hU ha hb hnot_prof
  · exact four_players_of_dim_le_two L

open scoped Classical in
/-- Native Mathlib corollary: `n = 4 ↔ dim(α) ≤ 2` for ANY Mathlib finite nonempty bounded lattice. -/
theorem mathlib_four_players_iff_dim_le_two
    (α : Type*) [Fintype α] [Nonempty α] [Lattice α] [BoundedOrder α] :
    MathlibRealizableBySupermodularGame α 4 ↔
    ∃ R₁ R₂ : MathlibLinearExt α, ∀ a b : α, a ≤ b ↔ (R₁.rel a b ∧ R₂.rel a b) := by
  let e := mathlibEquivFinSucc α
  let L := ofMathlibLattice α
  have h1 : MathlibRealizableBySupermodularGame α 4 ↔ RealizableBySupermodularGame L 4 := by
    constructor
    · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
      refine ⟨k, u, B, fun i => π (e.symm i), hInc, hU, ?_, fun i j => hIso (e.symm i) (e.symm j)⟩
      intro x; rw [hNash x]
      exact ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa [e] using ha⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
    · rintro ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
      refine ⟨k, u, B, fun a => π (e a), hInc, hU, ?_, ?_⟩
      · intro x; rw [hNash x]
        exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa [e] using hi⟩, fun ⟨a, ha⟩ => ⟨e a, ha⟩⟩
      · intro a b; simpa [L, ofMathlibLattice, e] using hIso (e a) (e b)
  rw [h1, four_players_iff_dim_le_two L]
  constructor
  · rintro ⟨R₁, R₂, hreal⟩
    refine ⟨{
      rel := fun a b => R₁.rel (e a) (e b)
      refl := fun a => R₁.refl (e a)
      trans := fun h1 h2 => R₁.trans h1 h2
      antisymm := fun h1 h2 => e.injective (R₁.antisymm h1 h2)
      total := fun a b => R₁.total (e a) (e b)
      extends_le := fun h => R₁.extends_le (by simpa [finLatticeToPoset, L, ofMathlibLattice, e] using h)
    }, {
      rel := fun a b => R₂.rel (e a) (e b)
      refl := fun a => R₂.refl (e a)
      trans := fun h1 h2 => R₂.trans h1 h2
      antisymm := fun h1 h2 => e.injective (R₂.antisymm h1 h2)
      total := fun a b => R₂.total (e a) (e b)
      extends_le := fun h => R₂.extends_le (by simpa [finLatticeToPoset, L, ofMathlibLattice, e] using h)
    }, fun a b => by simpa [L, ofMathlibLattice, e] using hreal (e a) (e b)⟩
  · rintro ⟨R₁, R₂, hreal⟩
    refine ⟨{
      rel := fun i j => R₁.rel (e.symm i) (e.symm j)
      decRel := fun _ _ => inferInstance
      refl := fun i => R₁.refl (e.symm i)
      trans := fun h1 h2 => R₁.trans h1 h2
      antisymm := fun h1 h2 => e.symm.injective (R₁.antisymm h1 h2)
      total := fun i j => R₁.total (e.symm i) (e.symm j)
      extends_le := fun h => R₁.extends_le h
    }, {
      rel := fun i j => R₂.rel (e.symm i) (e.symm j)
      decRel := fun _ _ => inferInstance
      refl := fun i => R₂.refl (e.symm i)
      trans := fun h1 h2 => R₂.trans h1 h2
      antisymm := fun h1 h2 => e.symm.injective (R₂.antisymm h1 h2)
      total := fun i j => R₂.total (e.symm i) (e.symm j)
      extends_le := fun h => R₂.extends_le h
    }, fun i j => hreal (e.symm i) (e.symm j)⟩

/-! ============================================================================
    SECTION 6 (M6): CONCRETE SPECIMENS — N_5 (n=4), M_3 (n=4), AND L(C_5) (n=5!)
    ============================================================================ -/

/-! ### Specimen 1: The Non-Modular Pentagon `N_5` at `n = 4` -/

-- Elements: 0 = bot, 1 = a, 2 = b (a < b), 3 = c (c ∥ a, b), 4 = top
def n5Le (x y : Fin 5) : Bool :=
  x == 0 || y == 4 || x == y || (x == 1 && y == 2)

def n5Inf (x y : Fin 5) : Fin 5 :=
  if n5Le x y then x else if n5Le y x then y else 0

def n5Sup (x y : Fin 5) : Fin 5 :=
  if n5Le x y then y else if n5Le y x then x else 4

def N5Lattice : FinLattice 4 where
  le x y := n5Le x y = true
  decLe _ _ := inferInstance
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := n5Inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup := n5Sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  top := 4
  le_top := by decide
  bot := 0
  bot_le := by decide

/-- Kernel verification that `N_5` violates modularity: `a ≤ b` yet `a ⊔ (c ⊓ b) = a ≠ b = (a ⊔ c) ⊓ b`. -/
theorem N5_nonmodular :
    N5Lattice.le 1 2 ∧
    N5Lattice.sup 1 (N5Lattice.inf 3 2) ≠ N5Lattice.inf (N5Lattice.sup 1 3) 2 := by
  decide

def kN5 : Fin 4 → Nat
  | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1

def piN5 : Fin 5 → Profile 4 kN5
  | 0 => fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 1 => fun | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0
  | 2 => fun | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0
  | 3 => fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
  | 4 => fun | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 1

def embedN5 : TwoRedundantEmbedding N5Lattice 4 kN5 where
  π := piN5
  mono := by decide
  two_red := by decide
  top_max := fun x i => by
    have hlt := (x i).isLt
    match i with
    | ⟨0, _⟩ => dsimp [piN5, N5Lattice, kN5] at hlt ⊢; omega
    | ⟨1, _⟩ => dsimp [piN5, N5Lattice, kN5] at hlt ⊢; omega
    | ⟨2, _⟩ => dsimp [piN5, N5Lattice, kN5] at hlt ⊢; omega
    | ⟨3, _⟩ => dsimp [piN5, N5Lattice, kN5] at hlt ⊢; omega

/-- **M6a (`N5_realized_at_4`)**: `N_5` is realized as the exact Nash equilibrium lattice of a
    4-player 1D strictly supermodular game on `{0,1,2}^2 × {0,1}^2`. -/
theorem N5_realized_at_4 :
    let B := closureBR embedN5
    let u := quadPayoff B
    IsMonotoneBR B ∧ HasIncreasingDifferences u ∧ IsUniqueBR u B ∧
    (∀ x, IsNashEquilibrium u x ↔ ∃ a : Fin 5, x = piN5 a) ∧
    (∀ a b : Fin 5, N5Lattice.le a b ↔ Profile.le (piN5 a) (piN5 b)) :=
  let h := realize_from_two_redundant embedN5
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, embedN5.order_iso⟩

/-! ### Specimen 2: The Non-Distributive Diamond `M_3` at `n = 4` -/

-- Elements: 0 = bot, 1 = a, 2 = b, 3 = c (pairwise incomparable), 4 = top
def m3Le (x y : Fin 5) : Bool :=
  x == 0 || y == 4 || x == y

def m3Inf (x y : Fin 5) : Fin 5 :=
  if m3Le x y then x else if m3Le y x then y else 0

def m3Sup (x y : Fin 5) : Fin 5 :=
  if m3Le x y then y else if m3Le y x then x else 4

def M3Lattice : FinLattice 4 where
  le x y := m3Le x y = true
  decLe _ _ := inferInstance
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := m3Inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup := m3Sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  top := 4
  le_top := by decide
  bot := 0
  bot_le := by decide

/-- Kernel verification that `M_3` violates distributivity: `a ⊓ (b ⊔ c) = a ≠ ⊥ = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem M3_nondistributive :
    M3Lattice.inf 1 (M3Lattice.sup 2 3) ≠
    M3Lattice.sup (M3Lattice.inf 1 2) (M3Lattice.inf 1 3) := by
  decide

def kM3 : Fin 4 → Nat := fun _ => 2

def piM3 : Fin 5 → Profile 4 kM3
  | 0 => fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 1 => fun | 0 => 2 | 1 => 0 | 2 => 2 | 3 => 0
  | 2 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1
  | 3 => fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => fun | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 2

def embedM3 : TwoRedundantEmbedding M3Lattice 4 kM3 where
  π := piM3
  mono := by decide
  two_red := by decide
  top_max := fun x i => by
    have hlt := (x i).isLt
    match i with
    | ⟨0, _⟩ => dsimp [piM3, M3Lattice, kM3] at hlt ⊢; omega
    | ⟨1, _⟩ => dsimp [piM3, M3Lattice, kM3] at hlt ⊢; omega
    | ⟨2, _⟩ => dsimp [piM3, M3Lattice, kM3] at hlt ⊢; omega
    | ⟨3, _⟩ => dsimp [piM3, M3Lattice, kM3] at hlt ⊢; omega

/-- **M6b (`M3_realized_at_4`)**: `M_3` is realized as the exact Nash equilibrium lattice of a
    4-player 1D strictly supermodular game on `{0,1,2}^4`. -/
theorem M3_realized_at_4 :
    let B := closureBR embedM3
    let u := quadPayoff B
    IsMonotoneBR B ∧ HasIncreasingDifferences u ∧ IsUniqueBR u B ∧
    (∀ x, IsNashEquilibrium u x ↔ ∃ a : Fin 5, x = piM3 a) ∧
    (∀ a b : Fin 5, M3Lattice.le a b ↔ Profile.le (piM3 a) (piM3 b)) :=
  let h := realize_from_two_redundant embedM3
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, embedM3.order_iso⟩

/-! ### Specimen 3: The 12-Element 5-Crown Lattice `L(C_5)` — `dim = 3`, `n_min = 5 < 6`! -/

-- Elements: 0 = bot; 1..5 = atoms a_0..a_4; 6..10 = coatoms b_0..b_4; 11 = top
def c5Le (x y : Fin 12) : Bool :=
  x == 0 || y == 11 || x == y ||
  (1 ≤ x.val && x.val ≤ 5 && 6 ≤ y.val && y.val ≤ 10 &&
    (y.val - 6 == x.val - 1 || y.val - 6 == x.val % 5))

def c5Inf (x y : Fin 12) : Fin 12 :=
  if c5Le x y then x
  else if c5Le y x then y
  else
    match (List.finRange 12).find? (fun a => a.val ≥ 1 && a.val ≤ 5 && c5Le a x && c5Le a y) with
    | some a => a
    | none => 0

def c5Sup (x y : Fin 12) : Fin 12 :=
  if c5Le x y then y
  else if c5Le y x then x
  else
    match (List.finRange 12).find? (fun b => b.val ≥ 6 && b.val ≤ 10 && c5Le x b && c5Le y b) with
    | some b => b
    | none => 11

def C5CrownLattice : FinLattice 11 where
  le x y := c5Le x y = true
  decLe _ _ := inferInstance
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := c5Inf
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup := c5Sup
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  top := 11
  le_top := by decide
  bot := 0
  bot_le := by decide

/-- Explicit 12-step Gallai self-reversal `(a_0, b_2) ~* (b_2, a_0)` in `L(C_5)`. -/
theorem C5Crown_gallai_self_reversal :
    GallaiForcing C5CrownLattice.le (1, 8) (8, 1) := by
  refine GallaiForcing.step (q := (6, 8)) (by decide) ?_
  refine GallaiForcing.step (q := (6, 3)) (by decide) ?_
  refine GallaiForcing.step (q := (5, 3)) (by decide) ?_
  refine GallaiForcing.step (q := (5, 8)) (by decide) ?_
  refine GallaiForcing.step (q := (10, 8)) (by decide) ?_
  refine GallaiForcing.step (q := (10, 2)) (by decide) ?_
  refine GallaiForcing.step (q := (4, 2)) (by decide) ?_
  refine GallaiForcing.step (q := (4, 7)) (by decide) ?_
  refine GallaiForcing.step (q := (9, 7)) (by decide) ?_
  refine GallaiForcing.step (q := (9, 1)) (by decide) ?_
  refine GallaiForcing.step (q := (3, 1)) (by decide) ?_
  refine GallaiForcing.step (q := (8, 1)) (by decide) ?_
  exact GallaiForcing.refl _

/-- `L(C_5)` cannot be realized by any 4-player 1D single-valued supermodular game. -/
theorem C5Crown_impossible_at_4 {k : Fin 4 → Nat}
    (π : Fin 12 → Profile 4 k)
    (hmono : ∀ {a b}, C5CrownLattice.le a b → Profile.le (π a) (π b))
    (h2red : ∀ {a b}, ¬ C5CrownLattice.le a b →
      ∃ i j : Fin 4, i ≠ j ∧ π b i < π a i ∧ π b j < π a j) : False :=
  gallai_no_self_reversal_weak k π hmono h2red (by decide : incomp C5CrownLattice.le 1 8)
    C5Crown_gallai_self_reversal

theorem C5Crown_dim_gt_two : ¬ HasOrderDimLeTwo C5CrownLattice := by
  intro hdim
  rcases (four_players_iff_dim_le_two C5CrownLattice).mpr hdim with ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
  exact C5Crown_impossible_at_4 π
    (fun hab => (hIso _ _).mp hab)
    (fun {a b} hnot =>
      nash_two_redundant hInc hU ((hNash _).mpr ⟨a, rfl⟩) ((hNash _).mpr ⟨b, rfl⟩)
        (fun h => hnot ((hIso a b).mpr h)))

def kC5 : Fin 5 → Nat := fun _ => 11

def piC5 : Fin 12 → Profile 5 kC5
  | 0  => fun | 0 => 0  | 1 => 0  | 2 => 0  | 3 => 0  | 4 => 0
  | 1  => fun | 0 => 8  | 1 => 6  | 2 => 4  | 3 => 1  | 4 => 1
  | 2  => fun | 0 => 6  | 1 => 1  | 2 => 8  | 3 => 4  | 4 => 2
  | 3  => fun | 0 => 1  | 1 => 2  | 2 => 6  | 3 => 8  | 4 => 4
  | 4  => fun | 0 => 2  | 1 => 4  | 2 => 1  | 3 => 6  | 4 => 8
  | 5  => fun | 0 => 4  | 1 => 8  | 2 => 2  | 3 => 2  | 4 => 6
  | 6  => fun | 0 => 9  | 1 => 9  | 2 => 5  | 3 => 3  | 4 => 7
  | 7  => fun | 0 => 10 | 1 => 7  | 2 => 9  | 3 => 5  | 4 => 3
  | 8  => fun | 0 => 7  | 1 => 3  | 2 => 10 | 3 => 9  | 4 => 5
  | 9  => fun | 0 => 3  | 1 => 5  | 2 => 7  | 3 => 10 | 4 => 9
  | 10 => fun | 0 => 5  | 1 => 10 | 2 => 3  | 3 => 7  | 4 => 10
  | 11 => fun | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 11 | 4 => 11

def embedC5 : TwoRedundantEmbedding C5CrownLattice 5 kC5 where
  π := piC5
  mono := by decide
  two_red := by decide
  top_max := fun x i => by
    have hlt := (x i).isLt
    match i with
    | ⟨0, _⟩ => dsimp [piC5, C5CrownLattice, kC5] at hlt ⊢; omega
    | ⟨1, _⟩ => dsimp [piC5, C5CrownLattice, kC5] at hlt ⊢; omega
    | ⟨2, _⟩ => dsimp [piC5, C5CrownLattice, kC5] at hlt ⊢; omega
    | ⟨3, _⟩ => dsimp [piC5, C5CrownLattice, kC5] at hlt ⊢; omega
    | ⟨4, _⟩ => dsimp [piC5, C5CrownLattice, kC5] at hlt ⊢; omega

/-- `L(C_5)` is realized at `n = 5` players (exact Nash set, order-isomorphic to `L(C_5)`). -/
theorem C5Crown_realized_at_5 :
    let B := closureBR embedC5
    let u := quadPayoff B
    IsMonotoneBR B ∧ HasIncreasingDifferences u ∧ IsUniqueBR u B ∧
    (∀ x, IsNashEquilibrium u x ↔ ∃ a : Fin 12, x = piC5 a) ∧
    (∀ a b : Fin 12, C5CrownLattice.le a b ↔ Profile.le (piC5 a) (piC5 b)) :=
  let h := realize_from_two_redundant embedC5
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, embedC5.order_iso⟩

private def c5Rank1 : Fin 12 → Nat
  | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 4  | 4 => 6  | 5 => 8
  | 6 => 10 | 7 => 3  | 8 => 5  | 9 => 7  | 10 => 9 | 11 => 11

private def c5Rank2 : Fin 12 → Nat
  | 0 => 0  | 1 => 8  | 2 => 6  | 3 => 4  | 4 => 1  | 5 => 2
  | 6 => 10 | 7 => 9  | 8 => 7  | 9 => 5  | 10 => 3 | 11 => 11

private def c5Rank3 : Fin 12 → Nat
  | 0 => 0  | 1 => 2  | 2 => 8  | 3 => 6  | 4 => 4  | 5 => 1
  | 6 => 3  | 7 => 10 | 8 => 9  | 9 => 7  | 10 => 5 | 11 => 11

private def c5LinExt (rk : Fin 12 → Nat)
    (hinj : ∀ a b : Fin 12, rk a = rk b → a = b)
    (hext : ∀ a b : Fin 12, C5CrownLattice.le a b → rk a ≤ rk b) :
    PosetLinearExt (finLatticeToPoset C5CrownLattice) where
  rel a b := rk a ≤ rk b
  decRel _ _ := inferInstance
  refl a := Nat.le_refl (rk a)
  trans hab hbc := Nat.le_trans hab hbc
  antisymm hab hba := hinj _ _ (Nat.le_antisymm hab hba)
  total a b := Nat.le_total (rk a) (rk b)
  extends_le h := hext _ _ h

/-- **M6c (`C5Crown_dim_eq_three`)**: Exact Dushnik–Miller order dimension `dim(L(C_5)) = 3`. -/
theorem C5Crown_dim_eq_three :
    HasOrderDimLeThree C5CrownLattice ∧ ¬ HasOrderDimLeTwo C5CrownLattice := by
  refine ⟨?_, C5Crown_dim_gt_two⟩
  refine ⟨c5LinExt c5Rank1 (by decide) (by decide),
          c5LinExt c5Rank2 (by decide) (by decide),
          c5LinExt c5Rank3 (by decide) (by decide), ?_⟩
  decide

/-- **M6d (`C5Crown_realizable_at_5_strict`)**: Exact `n_min(L(C_5)) = 5 < 6 = 2 * dim(L(C_5))`,
    exhibiting the strict player-saving effect at `n = 5` (and ruling out `n ≤ 4`). -/
theorem C5Crown_realizable_at_5_strict :
    RealizableBySupermodularGame C5CrownLattice 5 ∧
    ¬ RealizableBySupermodularGame C5CrownLattice 4 := by
  constructor
  · have h := C5Crown_realized_at_5
    exact ⟨kC5, quadPayoff (closureBR embedC5), closureBR embedC5, piC5,
           h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro h4
    exact C5Crown_dim_gt_two ((four_players_iff_dim_le_two C5CrownLattice).mp h4)

/-! ============================================================================
    SECTION 7 (M7): UNCONDITIONAL LINEAR LOWER BOUND
                    t(k)(P) ≥ dim(P) + k - 1 & n_min(L) ≥ dim(L) + 1
    ============================================================================ -/

private theorem filter_take_ge_sub {t r : Nat} (hr : r ≤ t) (p : Fin t → Bool) :
    ((List.finRange t).filter p).length - (t - r) ≤
    ((List.finRange r).filter fun i => p ⟨i.val, by omega⟩).length := by
  suffices ∀ (d : Nat) (s : Nat) (hs : s + d = t) (q : Fin t → Bool),
      ((List.finRange t).filter q).length - d ≤
      ((List.finRange s).filter fun i => q ⟨i.val, by omega⟩).length from
    this (t - r) r (by omega) p
  intro d
  induction d with
  | zero =>
    intro s hs q
    have hst : s = t := by omega
    subst hst
    simp
  | succ d' ih =>
    intro s hs q
    have hstep : ((List.finRange (s + 1)).filter fun i => q ⟨i.val, by omega⟩).length ≤
                 ((List.finRange s).filter fun i => q ⟨i.val, by omega⟩).length + 1 := by
      have hfin : List.finRange (s + 1) =
          (List.finRange s).map (fun i : Fin s => (⟨i.val, by omega⟩ : Fin (s + 1))) ++
          [⟨s, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp only [List.getElem_finRange]
          by_cases hlt : idx < s
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · have heq : idx = s := by simp at h1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
      rw [hfin, List.filter_append, List.length_append, List.filter_map]
      simp only [List.length_map, List.filter_cons, List.filter_nil, Function.comp_def]
      cases q ⟨s, by omega⟩ <;> simp
    have hih := ih (s + 1) (by omega) q
    omega

/-- **M7a (`kfold_realizer_ge_dim_plus_k_minus_one`)**:
    For EVERY finite poset `P : FinPoset N`, EVERY `k ≥ 1`, and EVERY `t ≥ k`:
    deleting the last `k - 1` linear extensions from any `k`-fold realizer of size `t` leaves a
    valid 1-fold realizer of size `t - (k - 1)`, proving `t(k)(P) ≥ dim(P) + k - 1` unconditionally. -/
theorem kfold_realizer_ge_dim_plus_k_minus_one {N k t : Nat} (P : FinPoset N)
    (hk : 1 ≤ k) (hkt : k ≤ t) (F : Fin t → PosetLinearExt P)
    (hK : IsKFoldRealizer P k t F) :
    ∃ G : Fin (t - (k - 1)) → PosetLinearExt P,
      IsKFoldRealizer P 1 (t - (k - 1)) G := by
  let r : Nat := t - (k - 1)
  have hr_le : r ≤ t := by dsimp [r]; omega
  refine ⟨fun i => F ⟨i.val, by dsimp [r] at *; omega⟩, fun a b hnot => ?_⟩
  have h1 := hK a b hnot
  have h2 := filter_take_ge_sub hr_le (fun j : Fin t => decide (¬ (F j).rel a b))
  have hsub : t - r = k - 1 := by dsimp [r]; omega
  rw [hsub] at h2
  dsimp [r] at h2 ⊢
  omega

/-- **M7b (`supermodular_players_ge_dim_plus_one`)**:
    For EVERY non-trivial finite lattice `L : FinLattice m` (`1 ≤ m`, i.e., `|L| ≥ 2`) realized by
    a `t`-player 1D single-valued supermodular game: `2 ≤ t` and `L` admits a standard Dushnik–Miller
    realizer of size `t - 1` (proving `n_min(L) ≥ dim(L) + 1`, refuting bounded players as `dim → ∞`). -/
theorem supermodular_players_ge_dim_plus_one {m t : Nat} (hm : 1 ≤ m) (L : FinLattice m)
    (hReal : RealizableBySupermodularGame L t) :
    2 ≤ t ∧ ∃ G : Fin (t - 1) → PosetLinearExt (finLatticeToPoset L),
      ∀ a b : Fin (m + 1), L.le a b ↔ ∀ r : Fin (t - 1), (G r).rel a b := by
  rcases (supermodular_realizable_iff_two_fold_realizer L).mp hReal with ⟨F, hK⟩
  have hnot_tb : ¬ L.le L.top L.bot := by
    intro hle
    have hEq : L.top = L.bot := L.le_antisymm hle (L.bot_le L.top)
    have h01 : (⟨0, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := by
      have h0 : L.le ⟨0, by omega⟩ L.bot := by rw [← hEq]; exact L.le_top _
      have h1 : L.le ⟨1, by omega⟩ L.bot := by rw [← hEq]; exact L.le_top _
      exact (L.le_antisymm h0 (L.bot_le _)).trans (L.le_antisymm h1 (L.bot_le _)).symm
    have := congrArg Fin.val h01; dsimp at this; omega
  have ht2 : 2 ≤ t := by
    have hcnt := hK L.top L.bot hnot_tb
    have hlen : ((List.finRange t).filter fun r => decide (¬ (F r).rel L.top L.bot)).length ≤ t := by
      calc _ ≤ (List.finRange t).length := List.length_filter_le ..
           _ = t := List.length_finRange
    omega
  rcases kfold_realizer_ge_dim_plus_k_minus_one (finLatticeToPoset L) (by omega) ht2 F hK with ⟨G, hG⟩
  exact ⟨ht2, G, (one_fold_iff_realizer (finLatticeToPoset L) G).mp hG⟩

/-- Native Mathlib corollary: for EVERY nontrivial Mathlib finite bounded lattice
    `[Fintype α] [Nontrivial α] [Lattice α] [BoundedOrder α]`, any `t`-player 1D supermodular
    realization satisfies `2 ≤ t` and yields a standard Dushnik–Miller realizer of size `t - 1`. -/
theorem mathlib_supermodular_players_ge_dim_plus_one
    (α : Type*) [Fintype α] [Nontrivial α] [Lattice α] [BoundedOrder α] {t : Nat}
    (hReal : MathlibRealizableBySupermodularGame α t) :
    2 ≤ t ∧ ∃ G : Fin (t - 1) → MathlibLinearExt α,
      ∀ a b : α, a ≤ b ↔ ∀ r : Fin (t - 1), (G r).rel a b := by
  have : Nonempty α := inferInstance
  let e := mathlibEquivFinSucc α
  let L := ofMathlibLattice α
  have hm : 1 ≤ Fintype.card α - 1 := by
    have h2 : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr (exists_pair_ne α)
    omega
  have hRealL : RealizableBySupermodularGame L t := by
    rcases hReal with ⟨k, u, B, π, hInc, hU, hNash, hIso⟩
    refine ⟨k, u, B, fun i => π (e.symm i), hInc, hU, ?_, fun i j => hIso (e.symm i) (e.symm j)⟩
    intro x; rw [hNash x]
    exact ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa [e] using ha⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩
  rcases supermodular_players_ge_dim_plus_one hm L hRealL with ⟨ht2, G, hG⟩
  refine ⟨ht2, fun r => {
    rel := fun a b => (G r).rel (e a) (e b)
    refl := fun a => (G r).refl (e a)
    trans := fun h1 h2 => (G r).trans h1 h2
    antisymm := fun h1 h2 => e.injective ((G r).antisymm h1 h2)
    total := fun a b => (G r).total (e a) (e b)
    extends_le := fun h => (G r).extends_le (by simpa [finLatticeToPoset, L, ofMathlibLattice, e] using h)
  }, fun a b => by simpa [L, ofMathlibLattice, e] using hG (e a) (e b)⟩

/-! ============================================================================
    SECTION 8 (M8): FULL k-FOLD DEDEKIND–MACNEILLE INVARIANCE
    ============================================================================ -/

/-- Upper-bound predicate `y ∈ C^u` for a subset `C : Fin N → Bool` of `P`. -/
def dmUpper {N : Nat} (P : FinPoset N) (C : Fin N → Bool) (y : Fin N) : Prop :=
  ∀ x : Fin N, C x = true → P.le x y

instance decDmUpper {N : Nat} (P : FinPoset N) (C : Fin N → Bool) (y : Fin N) :
    Decidable (dmUpper P C y) := by
  unfold dmUpper; infer_instance

/-- Dedekind–MacNeille closure `C^{ul}` on `Fin N → Bool`. -/
def dmClose {N : Nat} (P : FinPoset N) (C : Fin N → Bool) : Fin N → Bool :=
  fun x => decide (∀ y : Fin N, dmUpper P C y → P.le x y)

private theorem dmClose_extensive {N : Nat} (P : FinPoset N) (C : Fin N → Bool) (x : Fin N)
    (hx : C x = true) : dmClose P C x = true :=
  decide_eq_true (fun _ hy => hy x hx)

private theorem dmClose_mono {N : Nat} (P : FinPoset N) {C D : Fin N → Bool}
    (hsub : ∀ x, C x = true → D x = true) (x : Fin N)
    (hx : dmClose P C x = true) : dmClose P D x = true :=
  decide_eq_true (fun y hy => (of_decide_eq_true hx) y (fun z hz => hy z (hsub z hz)))

theorem dmClose_idem {N : Nat} (P : FinPoset N) (C : Fin N → Bool) :
    dmClose P (dmClose P C) = dmClose P C := by
  funext x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    refine decide_eq_true (fun y hy => (of_decide_eq_true h) y ?_)
    intro z hz
    exact (of_decide_eq_true hz) y hy
  · intro h
    exact dmClose_extensive P (dmClose P C) x h

theorem dmClose_inter_closed {N : Nat} (P : FinPoset N) {C D : Fin N → Bool}
    (hC : dmClose P C = C) (hD : dmClose P D = D) :
    dmClose P (fun x => C x && D x) = (fun x => C x && D x) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have h1 : C x = true := by
      rw [← hC]; exact dmClose_mono P (fun z hz => (Bool.and_eq_true .. |>.mp hz).1) x h
    have h2 : D x = true := by
      rw [← hD]; exact dmClose_mono P (fun z hz => (Bool.and_eq_true .. |>.mp hz).2) x h
    simp [h1, h2]
  · intro h
    exact dmClose_extensive P _ x h

/-- Principal downset `↓a` in `P`. -/
def principalCut {N : Nat} (P : FinPoset N) (a : Fin N) : Fin N → Bool :=
  fun x => decide (P.le x a)

private theorem principalCut_closed {N : Nat} (P : FinPoset N) (a : Fin N) :
    dmClose P (principalCut P a) = principalCut P a := by
  funext x
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have ha_up : dmUpper P (principalCut P a) a := fun _ hz => of_decide_eq_true hz
    exact decide_eq_true ((of_decide_eq_true h) a ha_up)
  · intro h
    exact dmClose_extensive P (principalCut P a) x h

open scoped Classical in
/-- All normal cuts of `P`, listed without duplicates (always nonempty because `∅^{ul}` is closed). -/
noncomputable def dmCutList {N : Nat} (P : FinPoset N) : List (Fin (2 ^ N)) :=
  (List.finRange (2 ^ N)).filter fun c => decide (dmClose P (decBits N c) = decBits N c)

theorem dmCutList_mem_iff {N : Nat} (P : FinPoset N) (c : Fin (2 ^ N)) :
    c ∈ dmCutList P ↔ dmClose P (decBits N c) = decBits N c := by
  simp [dmCutList]

theorem dmCutList_pos {N : Nat} (P : FinPoset N) : 0 < (dmCutList P).length := by
  have hmem : encBits N (dmClose P (fun _ => false)) ∈ dmCutList P := by
    rw [dmCutList_mem_iff, decBits_encBits]
    exact dmClose_idem P (fun _ => false)
  cases h : dmCutList P with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => simp

private theorem dmCutList_nodup {N : Nat} (P : FinPoset N) : (dmCutList P).Pairwise (· ≠ ·) :=
  List.Pairwise.filter _ (List.nodup_finRange (2 ^ N))

theorem list_indexOf_mem {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ l → ∃ i : Fin l.length, l[i.val] = x
  | [], _, h => by cases h
  | a :: t, x, h => by
    by_cases hax : a = x
    · subst hax; exact ⟨⟨0, by simp⟩, rfl⟩
    · rcases List.mem_cons.mp h with rfl | ht
      · exact absurd rfl hax
      · rcases list_indexOf_mem t x ht with ⟨i, hi⟩
        exact ⟨⟨i.val + 1, by simp⟩, hi⟩

private theorem list_getElem_inj {α : Type*} :
    ∀ (l : List α), l.Pairwise (· ≠ ·) →
      ∀ (i j : Fin l.length), l[i.val] = l[j.val] → i = j
  | [], _, i, _, _ => absurd i.isLt (Nat.not_lt_zero _)
  | a :: t, hnd, i, j, hij => by
    rcases List.pairwise_cons.mp hnd with ⟨hna, hndt⟩
    cases i with | mk iv hiv =>
    cases j with | mk jv hjv =>
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ j' =>
        simp at hij
        have hmem : t[j']'(by simp at hjv; omega) ∈ t := List.getElem_mem _
        exact absurd hij (hna _ hmem)
    | succ i' =>
      cases jv with
      | zero =>
        simp at hij
        have hmem : t[i']'(by simp at hiv; omega) ∈ t := List.getElem_mem _
        exact absurd hij.symm (hna _ hmem)
      | succ j' =>
        simp at hij
        have heq := list_getElem_inj t hndt ⟨i', by simp at hiv; omega⟩ ⟨j', by simp at hjv; omega⟩ hij
        have hv : i' = j' := congrArg Fin.val heq
        exact Fin.ext (by dsimp; omega)

/-- Number of elements of `DM(P)` minus 1. -/
noncomputable def dmCard {N : Nat} (P : FinPoset N) : Nat :=
  (dmCutList P).length - 1

/-- Decode an index in `Fin (dmCard P + 1)` to its normal cut `Fin N → Bool`. -/
noncomputable def dmCutAt {N : Nat} (P : FinPoset N) (i : Fin (dmCard P + 1)) : Fin N → Bool :=
  have hlen : dmCard P + 1 = (dmCutList P).length := by
    dsimp [dmCard]; have := dmCutList_pos P; omega
  decBits N ((dmCutList P)[i.val]'(by omega))

theorem dmCutAt_closed {N : Nat} (P : FinPoset N) (i : Fin (dmCard P + 1)) :
    dmClose P (dmCutAt P i) = dmCutAt P i := by
  dsimp [dmCutAt]
  have hmem : (dmCutList P)[i.val]'(by dsimp [dmCard] at *; have := dmCutList_pos P; omega) ∈ dmCutList P :=
    List.getElem_mem _
  exact (dmCutList_mem_iff P _).mp hmem

private theorem dmCutAt_inj {N : Nat} (P : FinPoset N) {i j : Fin (dmCard P + 1)}
    (h : dmCutAt P i = dmCutAt P j) : i = j := by
  dsimp [dmCutAt] at h
  have hlen : dmCard P + 1 = (dmCutList P).length := by
    dsimp [dmCard]; have := dmCutList_pos P; omega
  have henc : (dmCutList P)[i.val]'(by omega) = (dmCutList P)[j.val]'(by omega) := by
    have h1 := congrArg (encBits N) h
    rwa [encBits_decBits, encBits_decBits] at h1
  have hidx := list_getElem_inj (dmCutList P) (dmCutList_nodup P)
    ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ henc
  have hv := congrArg (fun z : Fin (dmCutList P).length => z.val) hidx
  exact Fin.ext hv

/-- Index of a closed cut `C` in `Fin (dmCard P + 1)`. -/
noncomputable def dmIndexOf {N : Nat} (P : FinPoset N) (C : Fin N → Bool)
    (hC : dmClose P C = C) : Fin (dmCard P + 1) :=
  have hmem : encBits N C ∈ dmCutList P := by
    rw [dmCutList_mem_iff, decBits_encBits]; exact hC
  let idx := Classical.choose (list_indexOf_mem (dmCutList P) (encBits N C) hmem)
  ⟨idx.val, by dsimp [dmCard]; have := dmCutList_pos P; have := idx.isLt; omega⟩

private theorem dmCutAt_dmIndexOf {N : Nat} (P : FinPoset N) (C : Fin N → Bool)
    (hC : dmClose P C = C) : dmCutAt P (dmIndexOf P C hC) = C := by
  dsimp [dmCutAt, dmIndexOf]
  have hmem : encBits N C ∈ dmCutList P := by
    rw [dmCutList_mem_iff, decBits_encBits]; exact hC
  have hspec := Classical.choose_spec (list_indexOf_mem (dmCutList P) (encBits N C) hmem)
  rw [hspec, decBits_encBits]

open scoped Classical in
/-- The Dedekind–MacNeille completion of ANY finite poset `P : FinPoset N` as a `FinLattice`. -/
noncomputable def dmLattice {N : Nat} (P : FinPoset N) : FinLattice (dmCard P) where
  le := fun i j => ∀ x : Fin N, dmCutAt P i x = true → dmCutAt P j x = true
  decLe := fun _ _ => inferInstance
  le_refl := fun _ _ hx => hx
  le_trans := fun h1 h2 x hx => h2 x (h1 x hx)
  le_antisymm := fun {i j} h1 h2 => by
    apply dmCutAt_inj P
    funext x
    apply Bool.eq_iff_iff.mpr
    exact ⟨h1 x, h2 x⟩
  inf := fun i j => dmIndexOf P (fun x => dmCutAt P i x && dmCutAt P j x)
    (dmClose_inter_closed P (dmCutAt_closed P i) (dmCutAt_closed P j))
  inf_le_left := fun i j x hx => by
    rw [dmCutAt_dmIndexOf] at hx; exact (Bool.and_eq_true .. |>.mp hx).1
  inf_le_right := fun i j x hx => by
    rw [dmCutAt_dmIndexOf] at hx; exact (Bool.and_eq_true .. |>.mp hx).2
  le_inf := fun {_ _ _} h1 h2 x hx => by
    rw [dmCutAt_dmIndexOf]; simp [h1 x hx, h2 x hx]
  sup := fun i j => dmIndexOf P (dmClose P (fun x => dmCutAt P i x || dmCutAt P j x))
    (dmClose_idem P _)
  le_sup_left := fun _ _ x hx => by
    rw [dmCutAt_dmIndexOf]; exact dmClose_extensive P _ x (by simp [hx])
  le_sup_right := fun _ _ x hx => by
    rw [dmCutAt_dmIndexOf]; exact dmClose_extensive P _ x (by simp [hx])
  sup_le := fun {_ _ c} h1 h2 x hx => by
    rw [dmCutAt_dmIndexOf] at hx
    rw [← dmCutAt_closed P c]
    apply dmClose_mono P _ x hx
    intro z hz
    rcases Bool.or_eq_true .. |>.mp hz with h | h
    · exact h1 z h
    · exact h2 z h
  top := dmIndexOf P (fun _ => true) (by
    funext x; apply Bool.eq_iff_iff.mpr; constructor
    · intro _; rfl
    · intro h; exact dmClose_extensive P _ x h)
  le_top := fun _ _ _ => by rw [dmCutAt_dmIndexOf]
  bot := dmIndexOf P (dmClose P (fun _ => false)) (dmClose_idem P _)
  bot_le := fun a x hx => by
    rw [dmCutAt_dmIndexOf] at hx
    rw [← dmCutAt_closed P a]
    exact dmClose_mono P (fun _ h => by cases h) x hx

private def dmColexRel {N : Nat} {P : FinPoset N} (R : PosetLinearExt P)
    (i j : Fin (dmCard P + 1)) : Prop :=
  i = j ∨ ∃ x : Fin N, dmCutAt P i x = false ∧ dmCutAt P j x = true ∧
    ∀ z : Fin N, dmCutAt P i z ≠ dmCutAt P j z → R.rel z x

private theorem exists_R_max_in_diff {N : Nat} {P : FinPoset N} (R : PosetLinearExt P)
    {C D : Fin N → Bool} (hne : C ≠ D) :
    ∃ x : Fin N, C x ≠ D x ∧ ∀ z : Fin N, C z ≠ D z → R.rel z x := by
  have hex : ∃ z : Fin N, C z ≠ D z := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext z
    apply Classical.byContradiction
    intro hcd
    exact hall ⟨z, hcd⟩
  let diff := (List.finRange N).filter fun z => decide (C z ≠ D z)
  have hne_diff : diff ≠ [] := by
    rcases hex with ⟨z, hz⟩
    have hmem : z ∈ diff := List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true hz⟩
    intro hemp; rw [hemp] at hmem; cases hmem
  have hmax : ∀ (l : List (Fin N)), l ≠ [] → ∃ x ∈ l, ∀ z ∈ l, R.rel z x := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun z hz => by
          have hza : z = a := by simpa using hz
          rw [hza]; exact R.refl a⟩
      | cons b s =>
        rcases ih (by simp) with ⟨m, hm, hrel⟩
        rcases R.total a m with ham | hma
        · refine ⟨m, List.mem_cons_of_mem a hm, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · rw [hza]; exact ham
          · exact hrel z hzt
        · refine ⟨a, List.mem_cons_self .., fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · rw [hza]; exact R.refl a
          · exact R.trans (hrel z hzt) hma
  rcases hmax diff hne_diff with ⟨x, hxmem, hxmax⟩
  have hxne : C x ≠ D x := of_decide_eq_true (List.mem_filter.mp hxmem).2
  exact ⟨x, hxne, fun z hz => hxmax z (List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true hz⟩)⟩

open scoped Classical in
private noncomputable def dmLiftLinearExt {N : Nat} {P : FinPoset N} (R : PosetLinearExt P) :
    PosetLinearExt (finLatticeToPoset (dmLattice P)) where
  rel := dmColexRel R
  decRel := fun _ _ => inferInstance
  refl := fun _ => Or.inl rfl
  antisymm := fun {i j} h1 h2 => by
    rcases h1 with rfl | ⟨x, hix, hjx, hxmax⟩
    · rfl
    · rcases h2 with rfl | ⟨y, hjy, hiy, hymax⟩
      · rfl
      · have hxy : R.rel x y := hymax x (by rw [hix, hjx]; decide)
        have hyx : R.rel y x := hxmax y (by rw [hjy, hiy]; decide)
        have heq : x = y := R.antisymm hxy hyx
        subst heq; rw [hix] at hiy; cases hiy
  total := fun i j => by
    by_cases hij : i = j
    · exact Or.inl (Or.inl hij)
    · have hne : dmCutAt P i ≠ dmCutAt P j := fun h => hij (dmCutAt_inj P h)
      rcases exists_R_max_in_diff R hne with ⟨x, hxne, hxmax⟩
      cases hix : dmCutAt P i x <;> cases hjx : dmCutAt P j x
      · rw [hix, hjx] at hxne; exact absurd rfl hxne
      · exact Or.inl (Or.inr ⟨x, hix, hjx, hxmax⟩)
      · exact Or.inr (Or.inr ⟨x, hjx, hix, fun z hz => hxmax z (Ne.symm hz)⟩)
      · rw [hix, hjx] at hxne; exact absurd rfl hxne
  trans := fun {i j k} h1 h2 => by
    rcases h1 with rfl | ⟨x, hix, hjx, hxmax⟩
    · exact h2
    · rcases h2 with rfl | ⟨y, hjy, hky, hymax⟩
      · exact Or.inr ⟨x, hix, hjx, hxmax⟩
      · rcases R.total x y with hxy | hyx
        · by_cases heq : x = y
          · subst heq; rw [hjx] at hjy; cases hjy
          · have hiy : dmCutAt P i y = false := by
              by_cases h : dmCutAt P i y = dmCutAt P j y
              · rw [h, hjy]
              · exact absurd (R.antisymm hxy (hxmax y h)) heq
            refine Or.inr ⟨y, hiy, hky, fun z hzik => ?_⟩
            by_cases hzj : dmCutAt P j z = dmCutAt P k z
            · have hzij : dmCutAt P i z ≠ dmCutAt P j z := by rw [hzj]; exact hzik
              exact R.trans (hxmax z hzij) hxy
            · exact hymax z hzj
        · by_cases heq : x = y
          · subst heq; rw [hjx] at hjy; cases hjy
          · have hkx : dmCutAt P k x = true := by
              by_cases h : dmCutAt P j x = dmCutAt P k x
              · rw [← h, hjx]
              · exact absurd (R.antisymm hyx (hymax x h)) (Ne.symm heq)
            refine Or.inr ⟨x, hix, hkx, fun z hzik => ?_⟩
            by_cases hzij : dmCutAt P i z = dmCutAt P j z
            · have hzjk : dmCutAt P j z ≠ dmCutAt P k z := by rw [← hzij]; exact hzik
              exact R.trans (hymax z hzjk) hyx
            · exact hxmax z hzij
  extends_le := fun {i j} hij => by
    by_cases heq : i = j
    · exact Or.inl heq
    · have hne : dmCutAt P i ≠ dmCutAt P j := fun h => heq (dmCutAt_inj P h)
      rcases exists_R_max_in_diff R hne with ⟨x, hxne, hxmax⟩
      cases hix : dmCutAt P i x
      · cases hjx : dmCutAt P j x
        · rw [hix, hjx] at hxne; exact absurd rfl hxne
        · exact Or.inr ⟨x, hix, hjx, hxmax⟩
      · have hjx : dmCutAt P j x = true := hij x hix
        rw [hix, hjx] at hxne; exact absurd rfl hxne

/-- **M8a (`dm_preserves_kfold_realizer`)**:
    For EVERY finite poset `P : FinPoset N`, EVERY `k : Nat`, and EVERY `t : Nat`, `P` admits a
    `k`-fold realizer of size `t` IF AND ONLY IF its Dedekind–MacNeille completion lattice
    `dmLattice P` admits a `k`-fold realizer of size `t` (`t(k)(DM(P)) = t(k)(P)`). -/
theorem dm_preserves_kfold_realizer {N k t : Nat} (P : FinPoset N) :
    (∃ F : Fin t → PosetLinearExt P, IsKFoldRealizer P k t F) ↔
    (∃ G : Fin t → PosetLinearExt (finLatticeToPoset (dmLattice P)),
      IsKFoldRealizer (finLatticeToPoset (dmLattice P)) k t G) := by
  constructor
  · rintro ⟨F, hK⟩
    refine ⟨fun r => dmLiftLinearExt (F r), fun i j hnot => ?_⟩
    have hex_x : ∃ x : Fin N, dmCutAt P i x = true ∧ dmCutAt P j x = false := by
      apply Classical.byContradiction
      intro hall
      apply hnot
      intro x hx
      cases hjx : dmCutAt P j x
      · exact absurd ⟨x, hx, hjx⟩ hall
      · rfl
    rcases hex_x with ⟨x, hix, hjx⟩
    have hex_y : ∃ y : Fin N, dmUpper P (dmCutAt P j) y ∧ ¬ P.le x y := by
      apply Classical.byContradiction
      intro hall
      have hcl : dmClose P (dmCutAt P j) x = true := by
        refine decide_eq_true (fun y hy => ?_)
        apply Classical.byContradiction
        intro hnotle
        exact hall ⟨y, hy, hnotle⟩
      rw [dmCutAt_closed P j] at hcl
      rw [hjx] at hcl; cases hcl
    rcases hex_y with ⟨y, hyup, hnot_xy⟩
    have himp : ∀ r : Fin t, decide (¬ (F r).rel x y) = true →
        decide (¬ (dmLiftLinearExt (F r)).rel i j) = true := by
      intro r hr
      have hnr : ¬ (F r).rel x y := of_decide_eq_true hr
      refine decide_eq_true fun hrel => ?_
      rcases hrel with rfl | ⟨w, _, hjw, hwmax⟩
      · rw [hix] at hjx; cases hjx
      · have hwy : (F r).rel w y := (F r).extends_le (hyup w hjw)
        have hxw : (F r).rel x w := hwmax x (by rw [hix, hjx]; decide)
        exact hnr ((F r).trans hxw hwy)
    have hle := filter_length_le_of_imp (List.finRange t)
      (fun r => decide (¬ (F r).rel x y))
      (fun r => decide (¬ (dmLiftLinearExt (F r)).rel i j))
      (fun r _ hr => himp r hr)
    have hcnt := hK x y hnot_xy
    dsimp; omega
  · rintro ⟨G, hK⟩
    let emb (a : Fin N) : Fin (dmCard P + 1) :=
      dmIndexOf P (principalCut P a) (principalCut_closed P a)
    have hemb_le : ∀ a b : Fin N, P.le a b ↔ (dmLattice P).le (emb a) (emb b) := by
      intro a b
      constructor
      · intro hab x hx
        dsimp [emb] at hx ⊢
        rw [dmCutAt_dmIndexOf] at hx ⊢
        exact decide_eq_true (P.le_trans (of_decide_eq_true hx) hab)
      · intro hle
        have h := hle a (by dsimp [emb]; rw [dmCutAt_dmIndexOf]; exact decide_eq_true (P.le_refl a))
        dsimp [emb] at h; rw [dmCutAt_dmIndexOf] at h
        exact of_decide_eq_true h
    let F (r : Fin t) : PosetLinearExt P := {
      rel := fun a b => (G r).rel (emb a) (emb b)
      decRel := fun a b => (G r).decRel (emb a) (emb b)
      refl := fun a => (G r).refl (emb a)
      trans := fun h1 h2 => (G r).trans h1 h2
      antisymm := fun {a b} h1 h2 => by
        have heq : emb a = emb b := (G r).antisymm h1 h2
        apply P.le_antisymm
        · exact (hemb_le a b).mpr (by rw [heq]; exact (dmLattice P).le_refl _)
        · exact (hemb_le b a).mpr (by rw [heq]; exact (dmLattice P).le_refl _)
      total := fun a b => (G r).total (emb a) (emb b)
      extends_le := fun {a b} hab => (G r).extends_le ((hemb_le a b).mp hab)
    }
    refine ⟨F, fun a b hnot => ?_⟩
    have hnot_dm : ¬ (dmLattice P).le (emb a) (emb b) := fun h => hnot ((hemb_le a b).mpr h)
    exact hK (emb a) (emb b) hnot_dm

/-- **M8b (`dm_supermodular_iff_poset_two_fold`)**:
    For EVERY finite poset `P`, its Dedekind–MacNeille completion lattice `dmLattice P` is
    realizable by a `t`-player 1D single-valued supermodular game IF AND ONLY IF `P` admits a
    2-fold realizer of size `t`. -/
theorem dm_supermodular_iff_poset_two_fold {N t : Nat} (P : FinPoset N) :
    RealizableBySupermodularGame (dmLattice P) t ↔
    ∃ F : Fin t → PosetLinearExt P, IsKFoldRealizer P 2 t F := by
  rw [supermodular_realizable_iff_two_fold_realizer, ← dm_preserves_kfold_realizer]

/-! ============================================================================
    SECTION 9 (M9): ASYMPTOTIC OVERHEAD RATIO COLLAPSE liminf n_min(L) / dim(L) = 1
    ============================================================================ -/

/-- Triangular number `tri n = n * (n - 1) / 2 = C(n, 2)`. -/
def tri (n : Nat) : Nat := n * (n - 1) / 2

private theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n := by
  dsimp [tri]
  cases n with
  | zero => decide
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by linarith
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

private def encEdge {n : Nat} (u v : Fin n) (huv : u.val < v.val) : Fin (tri n) :=
  ⟨tri v.val + u.val, by
    have h1 : tri (v.val + 1) ≤ tri n := tri_mono (by omega)
    rw [tri_succ] at h1
    omega⟩

/-- Decode an index `r < tri n` back to `(u, v)` with `u.val < v.val < n`. -/
def decEdge : (n : Nat) → (r : Nat) → r < tri n → { p : Fin n × Fin n // p.1.val < p.2.val }
  | 0, _, hr => absurd hr (by dsimp [tri]; omega)
  | n + 1, r, hr =>
    if hlt : r < tri n then
      let res := decEdge n r hlt
      ⟨(⟨res.val.1.val, by omega⟩, ⟨res.val.2.val, by omega⟩), res.property⟩
    else
      ⟨(⟨r - tri n, by rw [tri_succ] at hr; omega⟩, ⟨n, by omega⟩), by dsimp; rw [tri_succ] at hr; omega⟩

private theorem decEdge_encEdge :
    ∀ (n : Nat) (u v : Fin n) (huv : u.val < v.val),
      (decEdge n (encEdge u v huv).val (encEdge u v huv).isLt).val = (u, v)
  | 0, u, _, _ => Fin.elim0 u
  | n + 1, u, v, huv => by
    dsimp [decEdge, encEdge]
    by_cases hv : v.val < n
    · have hlt : tri v.val + u.val < tri n := by
        have h1 : tri (v.val + 1) ≤ tri n := tri_mono (by omega)
        rw [tri_succ] at h1; omega
      simp only [hlt, ↓reduceDIte]
      have ih := decEdge_encEdge n ⟨u.val, by omega⟩ ⟨v.val, hv⟩ huv
      dsimp [encEdge] at ih
      have h1 : (decEdge n (tri v.val + u.val) hlt).val.1.val = u.val :=
        congrArg (fun p : Fin n × Fin n => p.1.val) ih
      have h2 : (decEdge n (tri v.val + u.val) hlt).val.2.val = v.val :=
        congrArg (fun p : Fin n × Fin n => p.2.val) ih
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · have hveq : v.val = n := by omega
      have hnot : ¬ (tri v.val + u.val < tri n) := by rw [hveq]; omega
      simp only [hnot, ↓reduceDIte]
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [hveq]; omega
      · apply Fin.ext; dsimp; rw [hveq]

/-- The height-2 incidence poset `P(K_n)` of the complete graph `K_n` on `Fin (n + tri n)`. -/
def completeGraphPoset (n : Nat) : FinPoset (n + tri n) where
  le := fun a b =>
    a = b ∨
    ∃ (ha : a.val < n) (hb : n ≤ b.val),
      let e := (decEdge n (b.val - n) (by omega)).val
      a.val = e.1.val ∨ a.val = e.2.val
  decLe := fun _ _ => inferInstance
  le_refl := fun _ => Or.inl rfl
  le_trans := fun {a b c} hab hbc => by
    rcases hab with rfl | ⟨ha, hb, h1⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hb2, _, _⟩
      · exact Or.inr ⟨ha, hb, h1⟩
      · omega
  le_antisymm := fun {a b} hab hba => by
    rcases hab with rfl | ⟨ha, hb, _⟩
    · rfl
    · rcases hba with rfl | ⟨hb2, _, _⟩
      · rfl
      · omega

private theorem fin_inj_le : ∀ {A B : Nat} (f : Fin A → Fin B), (∀ x y, f x = f y → x = y) → A ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f 0)
  | a + 1, b + 1, f, hinj => by
    let last : Fin (b + 1) := f ⟨a, by omega⟩
    let skipInv (y : Fin (b + 1)) (hy : y ≠ last) : Fin b :=
      if h : y.val < last.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by have : y.val ≠ last.val := fun hv => hy (Fin.ext hv); omega⟩
    let g (i : Fin a) : Fin b :=
      skipInv (f ⟨i.val, by omega⟩) (fun heq => by
        have := hinj ⟨i.val, by omega⟩ ⟨a, by omega⟩ heq
        have hv := congrArg Fin.val this; dsimp at hv; omega)
    have hginj : ∀ i j : Fin a, g i = g j → i = j := by
      intro i j hij
      dsimp [g, skipInv] at hij
      have hne_i : (f ⟨i.val, by omega⟩).val ≠ last.val := fun hv => by
        have := hinj ⟨i.val, by omega⟩ ⟨a, by omega⟩ (Fin.ext hv)
        have hvv := congrArg Fin.val this; dsimp at hvv; omega
      have hne_j : (f ⟨j.val, by omega⟩).val ≠ last.val := fun hv => by
        have := hinj ⟨j.val, by omega⟩ ⟨a, by omega⟩ (Fin.ext hv)
        have hvv := congrArg Fin.val this; dsimp at hvv; omega
      have hfeq : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := by
        split at hij <;> split at hij <;>
          (have hv := congrArg Fin.val hij; dsimp at hv; apply Fin.ext; omega)
      have := hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hfeq
      have hv := congrArg (fun z : Fin (a + 1) => z.val) this
      exact Fin.ext hv
    have hle := fin_inj_le g hginj
    omega

/-- **M9a (`complete_graph_poset_dim_lower_bound`)**:
    Elementary double-logarithmic lower bound: if `completeGraphPoset n` admits a 1-fold realizer
    of size `d`, then `n ≤ 2 ^ (2 ^ d)` (zero Ramsey theory; pure injective map
    `v ↦ { sig(u, v) : u ≠ v } ⊆ 2^{[d]}`). -/
theorem complete_graph_poset_dim_lower_bound {n d : Nat}
    (F : Fin d → PosetLinearExt (completeGraphPoset n))
    (h1 : IsKFoldRealizer (completeGraphPoset n) 1 d F) :
    n ≤ 2 ^ (2 ^ d) := by
  have hreal := (one_fold_iff_realizer (completeGraphPoset n) F).mp h1
  cases d with
  | zero =>
    by_cases hn : n ≤ 1
    · simp; omega
    · exfalso
      have hle : (completeGraphPoset n).le ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        (hreal ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (fun r => Fin.elim0 r)
      rcases hle with heq | ⟨_, hb, _⟩
      · have := congrArg Fin.val heq; dsimp at this; omega
      · dsimp at hb; omega
  | succ d' =>
    let vtx (u : Fin n) : Fin (n + tri n) := ⟨u.val, by omega⟩
    let sig (u v : Fin n) : Fin (d' + 1) → Bool := fun r => decide ((F r).rel (vtx u) (vtx v))
    let fam (v : Fin n) : Fin (2 ^ (d' + 1)) → Bool :=
      fun c => decide (∃ u : Fin n, u ≠ v ∧ encBits (d' + 1) (sig u v) = c)
    let code (v : Fin n) : Fin (2 ^ (2 ^ (d' + 1))) := encBits (2 ^ (d' + 1)) (fam v)
    apply fin_inj_le code
    intro v w hvw
    apply Classical.byContradiction
    intro hne_vw
    have hfam : fam v = fam w := by
      have := congrArg (decBits (2 ^ (d' + 1))) hvw
      rwa [decBits_encBits, decBits_encBits] at this
    have hmem_w : fam w (encBits (d' + 1) (sig v w)) = true :=
      decide_eq_true ⟨v, hne_vw, rfl⟩
    rw [← hfam] at hmem_w
    rcases of_decide_eq_true hmem_w with ⟨u, hne_uv, hsig_enc⟩
    have hsig_eq : sig u v = sig v w := by
      have := congrArg (decBits (d' + 1)) hsig_enc
      rwa [decBits_encBits, decBits_encBits] at this
    have hne_uw : u ≠ w := by
      intro huw; subst huw
      have h0 := congrFun hsig_eq 0
      dsimp [sig] at h0
      rcases (F 0).total (vtx v) (vtx u) with hvu | huv
      · have hnot : ¬ (F 0).rel (vtx u) (vtx v) := fun h => by
          have := (F 0).antisymm hvu h
          have hv := congrArg Fin.val this; dsimp [vtx] at hv
          exact hne_vw (Fin.ext hv)
        simp [hvu, hnot] at h0
      · have hnot : ¬ (F 0).rel (vtx v) (vtx u) := fun h => by
          have := (F 0).antisymm h huv
          have hv := congrArg Fin.val this; dsimp [vtx] at hv
          exact hne_vw (Fin.ext hv)
        simp [huv, hnot] at h0
    let e_fin : Fin (tri n) :=
      if h : u.val < w.val then encEdge u w h
      else encEdge w u (by have : u.val ≠ w.val := fun hv => hne_uw (Fin.ext hv); omega)
    let e_node : Fin (n + tri n) := ⟨n + e_fin.val, by omega⟩
    have hu_le_e : (completeGraphPoset n).le (vtx u) e_node := by
      right; refine ⟨u.isLt, by dsimp [e_node]; omega, ?_⟩
      by_cases hlt : u.val < w.val
      · have hd := decEdge_encEdge n u w hlt
        have heq_idx : e_node.val - n = (encEdge u w hlt).val := by dsimp [e_node, e_fin]; simp [hlt]
        have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (u, w) := by
          have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge u w hlt).val (encEdge u w hlt).isLt := by
            congr 1
          rw [this, hd]
        rw [hd2]; exact Or.inl rfl
      · have hlt' : w.val < u.val := by have : u.val ≠ w.val := fun hv => hne_uw (Fin.ext hv); omega
        have hd := decEdge_encEdge n w u hlt'
        have heq_idx : e_node.val - n = (encEdge w u hlt').val := by dsimp [e_node, e_fin]; simp [hlt]
        have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (w, u) := by
          have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge w u hlt').val (encEdge w u hlt').isLt := by
            congr 1
          rw [this, hd]
        rw [hd2]; exact Or.inr rfl
    have hw_le_e : (completeGraphPoset n).le (vtx w) e_node := by
      right; refine ⟨w.isLt, by dsimp [e_node]; omega, ?_⟩
      by_cases hlt : u.val < w.val
      · have hd := decEdge_encEdge n u w hlt
        have heq_idx : e_node.val - n = (encEdge u w hlt).val := by dsimp [e_node, e_fin]; simp [hlt]
        have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (u, w) := by
          have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge u w hlt).val (encEdge u w hlt).isLt := by
            congr 1
          rw [this, hd]
        rw [hd2]; exact Or.inr rfl
      · have hlt' : w.val < u.val := by have : u.val ≠ w.val := fun hv => hne_uw (Fin.ext hv); omega
        have hd := decEdge_encEdge n w u hlt'
        have heq_idx : e_node.val - n = (encEdge w u hlt').val := by dsimp [e_node, e_fin]; simp [hlt]
        have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (w, u) := by
          have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge w u hlt').val (encEdge w u hlt').isLt := by
            congr 1
          rw [this, hd]
        rw [hd2]; exact Or.inl rfl
    have hv_not_le_e : ¬ (completeGraphPoset n).le (vtx v) e_node := by
      intro hle
      rcases hle with heq | ⟨_, _, hmem⟩
      · have := congrArg Fin.val heq; dsimp [vtx, e_node] at this; omega
      · by_cases hlt : u.val < w.val
        · have hd := decEdge_encEdge n u w hlt
          have heq_idx : e_node.val - n = (encEdge u w hlt).val := by dsimp [e_node, e_fin]; simp [hlt]
          have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (u, w) := by
            have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge u w hlt).val (encEdge u w hlt).isLt := by
              congr 1
            rw [this, hd]
          rw [hd2] at hmem
          rcases hmem with h1 | h2
          · exact hne_uv (Fin.ext h1.symm)
          · exact hne_vw (Fin.ext h2)
        · have hlt' : w.val < u.val := by have : u.val ≠ w.val := fun hv => hne_uw (Fin.ext hv); omega
          have hd := decEdge_encEdge n w u hlt'
          have heq_idx : e_node.val - n = (encEdge w u hlt').val := by dsimp [e_node, e_fin]; simp [hlt]
          have hd2 : (decEdge n (e_node.val - n) (by omega)).val = (w, u) := by
            have : decEdge n (e_node.val - n) (by omega) = decEdge n (encEdge w u hlt').val (encEdge w u hlt').isLt := by
              congr 1
            rw [this, hd]
          rw [hd2] at hmem
          rcases hmem with h1 | h2
          · exact hne_vw (Fin.ext h1)
          · exact hne_uv (Fin.ext h2.symm)
    have hex_r : ∃ r : Fin (d' + 1), ¬ (F r).rel (vtx v) e_node := by
      apply Classical.byContradiction
      intro hall
      apply hv_not_le_e
      apply (hreal (vtx v) e_node).mpr
      intro r
      apply Classical.byContradiction
      intro hnr
      exact hall ⟨r, hnr⟩
    rcases hex_r with ⟨r, hr⟩
    have hev : (F r).rel e_node (vtx v) := (F r).total (vtx v) e_node |>.resolve_left hr
    have huv_r : (F r).rel (vtx u) (vtx v) := (F r).trans ((F r).extends_le hu_le_e) hev
    have hwv_r : (F r).rel (vtx w) (vtx v) := (F r).trans ((F r).extends_le hw_le_e) hev
    have hnot_vw_r : ¬ (F r).rel (vtx v) (vtx w) := fun hvw_r => by
      have := (F r).antisymm hvw_r hwv_r
      have hv := congrArg Fin.val this; dsimp [vtx] at hv
      exact hne_vw (Fin.ext hv)
    have hEq_r := congrFun hsig_eq r
    dsimp [sig] at hEq_r
    simp [huv_r, hnot_vw_r] at hEq_r

private theorem choose_sum_pow2 :
    ∀ n : Nat, ((List.range (n + 1)).foldl (fun acc k => acc + Nat.choose n k) 0) = 2 ^ n := by
  have hshift : ∀ (f : Nat → Nat) (l : List Nat) (init : Nat),
      l.foldl (fun acc k => acc + f k) init = init + l.foldl (fun acc k => acc + f k) 0 := by
    intro f l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl]; rw [ih (init + f a), ih (0 + f a)]; omega
  have hrange_cons : ∀ m : Nat, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      have h1 : List.range (k + 2) = List.range (k + 1) ++ [k + 1] := List.range_succ
      have h2 : List.range (k + 1) = List.range k ++ [k] := List.range_succ
      calc List.range (k + 2)
        _ = List.range (k + 1) ++ [k + 1] := h1
        _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
        _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := List.cons_append ..
        _ = 0 :: ((List.range k ++ [k]).map (· + 1)) := by simp
        _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← h2]
  intro n
  induction n with
  | zero => decide
  | succ m ih =>
    rw [hrange_cons (m + 1)]
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hshift _ _ (Nat.choose (m + 1) 0)]
    have hmap_fold : ∀ (l : List Nat),
        (l.map (· + 1)).foldl (fun acc k => acc + Nat.choose (m + 1) k) 0 =
        l.foldl (fun acc k => acc + Nat.choose m k) 0 +
        l.foldl (fun acc k => acc + Nat.choose m (k + 1)) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [hshift _ (t.map (· + 1)) (Nat.choose (m + 1) (a + 1)),
            hshift _ t (Nat.choose m a), hshift _ t (Nat.choose m (a + 1)), iht,
            Nat.choose_succ_succ, Nat.succ_eq_add_one]
        omega
    rw [hmap_fold (List.range (m + 1)), ih]
    have hshift_range : (List.range (m + 1)).foldl (fun acc k => acc + Nat.choose m (k + 1)) 0 + Nat.choose m 0 =
        (List.range (m + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 + Nat.choose m (m + 1) := by
      have hl : (List.range (m + 1)).foldl (fun acc k => acc + Nat.choose m (k + 1)) 0 =
          ((List.range (m + 1)).map (· + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 := by
        clear hmap_fold ih
        suffices ∀ l : List Nat, l.foldl (fun acc k => acc + Nat.choose m (k + 1)) 0 =
            (l.map (· + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 from this (List.range (m + 1))
        intro l
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [hshift _ t (Nat.choose m (a + 1)), hshift _ (t.map (· + 1)) (Nat.choose m (a + 1)), iht]
      rw [hl]
      have hrr : List.range (m + 1) ++ [m + 1] = 0 :: (List.range (m + 1)).map (· + 1) := by
        rw [← List.range_succ, hrange_cons (m + 1)]
      have hfold_eq : (List.range (m + 1) ++ [m + 1]).foldl (fun acc k => acc + Nat.choose m k) 0 =
          (0 :: (List.range (m + 1)).map (· + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 := by
        rw [hrr]
      rw [List.foldl_append] at hfold_eq
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add] at hfold_eq
      rw [hshift _ ((List.range (m + 1)).map (· + 1)) (Nat.choose m 0)] at hfold_eq
      omega
    have hzero : Nat.choose m (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [ih, hzero, Nat.choose_zero_right] at hshift_range
    rw [Nat.choose_zero_right, Nat.pow_succ]; omega

private theorem choose_absorption (n k : Nat) :
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
  have h := Nat.add_one_mul_choose_eq n k
  have h2 : Nat.choose n k * (n - k) = (n - k) * Nat.choose n k := Nat.mul_comm _ _
  have h3 : Nat.choose n (k + 1) * (k + 1) = (k + 1) * Nat.choose n (k + 1) := Nat.mul_comm _ _
  by_cases hkn : k ≤ n
  · have hsucc := Nat.choose_succ_right_eq n k
    omega
  · have h1 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h0]; simp

private theorem choose_le_central (s k : Nat) : Nat.choose (2 * s) k ≤ Nat.choose (2 * s) s := by
  by_cases hks : k ≤ s
  · have hinc : ∀ d, k + d ≤ s → Nat.choose (2 * s) k ≤ Nat.choose (2 * s) (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ r ih =>
        intro hle
        have hstep : Nat.choose (2 * s) (k + r) ≤ Nat.choose (2 * s) (k + r + 1) := by
          have habs := choose_absorption (2 * s) (k + r)
          have hcoeff : k + r + 1 ≤ 2 * s - (k + r) := by omega
          have hmul : (k + r + 1) * Nat.choose (2 * s) (k + r) ≤
              (2 * s - (k + r)) * Nat.choose (2 * s) (k + r) :=
            Nat.mul_le_mul_right _ hcoeff
          rw [← habs] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        exact Nat.le_trans (ih (by omega)) hstep
    have h := hinc (s - k) (by omega)
    have heq : k + (s - k) = s := by omega
    rwa [heq] at h
  · have hdec : ∀ d, Nat.choose (2 * s) (s + d) ≤ Nat.choose (2 * s) s := by
      intro d
      induction d with
      | zero => exact Nat.le_refl _
      | succ r ih =>
        have hstep : Nat.choose (2 * s) (s + r + 1) ≤ Nat.choose (2 * s) (s + r) := by
          have habs := choose_absorption (2 * s) (s + r)
          have hcoeff : 2 * s - (s + r) ≤ s + r + 1 := by omega
          have hmul : (2 * s - (s + r)) * Nat.choose (2 * s) (s + r) ≤
              (s + r + 1) * Nat.choose (2 * s) (s + r) :=
            Nat.mul_le_mul_right _ hcoeff
          rw [← habs] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        exact Nat.le_trans hstep ih
    have h := hdec (k - s)
    have heq : s + (k - s) = k := by omega
    rwa [heq] at h

private theorem central_choose_lower_bound (s : Nat) :
    4 ^ s ≤ (2 * s + 1) * Nat.choose (2 * s) s := by
  have hpow : 4 ^ s = 2 ^ (2 * s) := by
    induction s with
    | zero => decide
    | succ r ih =>
      have h1 : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h1, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]; linarith
  rw [hpow, ← choose_sum_pow2 (2 * s)]
  suffices ∀ (l : List Nat) (B : Nat), (∀ k ∈ l, Nat.choose (2 * s) k ≤ B) →
      l.foldl (fun acc k => acc + Nat.choose (2 * s) k) 0 ≤ l.length * B by
    have h := this (List.range (2 * s + 1)) (Nat.choose (2 * s) s) (fun k _ => choose_le_central s k)
    simpa [List.length_range] using h
  intro l B hB
  have hshift : ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun acc k => acc + Nat.choose (2 * s) k) init =
      init + xs.foldl (fun acc k => acc + Nat.choose (2 * s) k) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl]; rw [ih (init + _), ih (0 + _)]; omega
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [hshift t (Nat.choose (2 * s) a)]
    have ha := hB a (List.mem_cons_self ..)
    have ht := ih (fun k hk => hB k (List.mem_cons_of_mem a hk))
    have hmul : (t.length + 1) * B = t.length * B + B := Nat.add_one_mul _ _
    omega

private def consBool {n : Nat} (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else f ⟨i.val - 1, by omega⟩

private theorem consBool_inj {n : Nat} {b1 b2 : Bool} {f1 f2 : Fin n → Bool}
    (h : consBool b1 f1 = consBool b2 f2) : b1 = b2 ∧ f1 = f2 := by
  have h0 : b1 = b2 := by
    have := congrFun h 0; simpa [consBool] using this
  refine ⟨h0, funext fun i => ?_⟩
  have := congrFun h ⟨i.val + 1, by omega⟩
  simpa [consBool] using this

private def hammingWeight {n : Nat} (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter f).length

private theorem hammingWeight_consBool {n : Nat} (b : Bool) (f : Fin n → Bool) :
    hammingWeight (consBool b f) = (if b then 1 else 0) + hammingWeight f := by
  dsimp [hammingWeight]
  have hfin : List.finRange (n + 1) =
      0 :: (List.finRange n).map (fun i : Fin n => (⟨i.val + 1, by omega⟩ : Fin (n + 1))) := by
    apply List.ext_getElem
    · simp
    · intro idx _ _
      simp only [List.getElem_finRange]
      cases idx with
      | zero => rfl
      | succ _ => simp
  rw [hfin, List.filter_cons, List.filter_map]
  have hcomp : (consBool b f ∘ fun i : Fin n => (⟨i.val + 1, by omega⟩ : Fin (n + 1))) = f := by
    funext i; simp [Function.comp, consBool]
  rw [hcomp]
  have h0 : consBool b f 0 = b := by simp [consBool]
  rw [h0]
  cases b
  · simp [List.length_map]
  · simp [List.length_map]; omega

private def weightSubsets : (n k : Nat) → List (Fin n → Bool)
  | _, 0 => [fun _ => false]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    (weightSubsets n (k + 1)).map (consBool false) ++ (weightSubsets n k).map (consBool true)

private theorem weightSubsets_length : ∀ (n k : Nat), (weightSubsets n k).length = Nat.choose n k
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    dsimp [weightSubsets]
    rw [List.length_append, List.length_map, List.length_map,
        weightSubsets_length n (k + 1), weightSubsets_length n k, Nat.choose_succ_succ,
        Nat.succ_eq_add_one]
    omega

private theorem weightSubsets_weight :
    ∀ (n k : Nat) (f : Fin n → Bool), f ∈ weightSubsets n k → hammingWeight f = k
  | 0, 0, _, _ => rfl
  | n + 1, 0, f, hf => by
    dsimp [weightSubsets] at hf; simp at hf; subst hf
    dsimp [hammingWeight]
    have : (List.finRange (n + 1)).filter (fun _ => false) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ _; simp
    rw [this]; rfl
  | 0, _ + 1, _, hf => by cases hf
  | n + 1, k + 1, f, hf => by
    dsimp [weightSubsets] at hf
    rcases List.mem_append.mp hf with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨g, hg, rfl⟩
      rw [hammingWeight_consBool, weightSubsets_weight n (k + 1) g hg]; simp
    · rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
      rw [hammingWeight_consBool, weightSubsets_weight n k g hg]; simp; omega

private theorem pairwise_map_inj {α β : Type*} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (l : List α) (hl : l.Pairwise (· ≠ ·)) : (l.map f).Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rcases List.pairwise_cons.mp hl with ⟨ha, ht⟩
    refine List.pairwise_cons.mpr ⟨fun y hy heq => ?_, ih ht⟩
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact ha x hx (hf a x heq)

private theorem pairwise_append {α : Type*} {l1 l2 : List α}
    (h1 : l1.Pairwise (· ≠ ·)) (h2 : l2.Pairwise (· ≠ ·))
    (hdisj : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) : (l1 ++ l2).Pairwise (· ≠ ·) := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
    rcases List.pairwise_cons.mp h1 with ⟨ha, ht⟩
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih ht (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact ha y hy1
    · exact hdisj a (List.mem_cons_self ..) y hy2

private theorem weightSubsets_nodup : ∀ (n k : Nat), (weightSubsets n k).Pairwise (· ≠ ·)
  | 0, 0 => List.pairwise_singleton ..
  | _ + 1, 0 => List.pairwise_singleton ..
  | 0, _ + 1 => List.Pairwise.nil
  | n + 1, k + 1 => by
    dsimp [weightSubsets]
    apply pairwise_append
    · exact pairwise_map_inj (consBool false) (fun _ _ h => (consBool_inj h).2) _ (weightSubsets_nodup n (k + 1))
    · exact pairwise_map_inj (consBool true) (fun _ _ h => (consBool_inj h).2) _ (weightSubsets_nodup n k)
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨g, _, rfl⟩
      have h0 := (consBool_inj heq).1
      cases h0

private def rawSum {n : Nat} (f : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + if f i then i.val else 0) 0

private theorem list_pigeonhole_bucket {α : Type*} {B : Nat} (hB : 0 < B)
    (l : List α) (key : α → Fin B) :
    ∃ r : Fin B, l.length ≤ B * (l.filter fun x => decide (key x = r)).length := by
  have hsum : ∀ (xs : List α),
      (List.finRange B).foldl (fun acc r => acc + (xs.filter fun x => decide (key x = r)).length) 0 = xs.length := by
    have hshift : ∀ (f : Fin B → Nat) (rs : List (Fin B)) (init : Nat),
        rs.foldl (fun acc r => acc + f r) init = init + rs.foldl (fun acc r => acc + f r) 0 := by
      intro f rs
      induction rs with
      | nil => intro init; simp
      | cons a t ih => intro init; simp only [List.foldl]; rw [ih (init + f a), ih (0 + f a)]; omega
    intro xs
    induction xs with
    | nil =>
      suffices ∀ rs : List (Fin B), rs.foldl (fun acc (_ : Fin B) => acc + 0) 0 = 0 from this _
      intro rs
      induction rs with
      | nil => rfl
      | cons _ _ ih => simp only [List.foldl_cons, Nat.zero_add]; exact ih
    | cons x t ih =>
      have hstep : ∀ (rs : List (Fin B)), rs.Pairwise (· ≠ ·) →
          rs.foldl (fun acc r => acc + ((x :: t).filter fun y => decide (key y = r)).length) 0 =
          rs.foldl (fun acc r => acc + (t.filter fun y => decide (key y = r)).length) 0 +
          if key x ∈ rs then 1 else 0 := by
        intro rs hnd
        induction rs with
        | nil => simp
        | cons r s ihr =>
          rcases List.pairwise_cons.mp hnd with ⟨hr, hs⟩
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hshift (fun r => ((x :: t).filter fun y => decide (key y = r)).length) s _,
              hshift (fun r => (t.filter fun y => decide (key y = r)).length) s _, ihr hs]
          simp only [List.filter_cons]
          by_cases hkx : key x = r
          · have hnot : key x ∉ s := fun hm => hr (key x) hm hkx.symm
            rw [← hkx]
            simp [hnot]; omega
          · have hmem : (key x ∈ r :: s) ↔ (key x ∈ s) := by simp [hkx]
            simp [hkx, hmem]; omega
      rw [hstep (List.finRange B) (List.nodup_finRange B), ih]
      simp [List.mem_finRange]
  apply Classical.byContradiction
  intro hall
  have hlt_all : ∀ r : Fin B, B * (l.filter fun x => decide (key x = r)).length < l.length := by
    intro r
    apply Nat.lt_of_not_le
    intro hge
    exact hall ⟨r, hge⟩
  have hsum_bound : ∀ (rs : List (Fin B)),
      B * rs.foldl (fun acc r => acc + (l.filter fun x => decide (key x = r)).length) 0 + rs.length ≤
      rs.length * l.length := by
    have hshift : ∀ (f : Fin B → Nat) (rs : List (Fin B)) (init : Nat),
        rs.foldl (fun acc r => acc + f r) init = init + rs.foldl (fun acc r => acc + f r) 0 := by
      intro f rs
      induction rs with
      | nil => intro init; simp
      | cons a t ih => intro init; simp only [List.foldl]; rw [ih (init + f a), ih (0 + f a)]; omega
    intro rs
    induction rs with
    | nil => simp
    | cons r s ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [hshift _ s _]
      have hr := hlt_all r
      have hmul1 : B * ((l.filter fun x => decide (key x = r)).length +
          s.foldl (fun acc r => acc + (l.filter fun x => decide (key x = r)).length) 0) =
          B * (l.filter fun x => decide (key x = r)).length +
          B * s.foldl (fun acc r => acc + (l.filter fun x => decide (key x = r)).length) 0 :=
        Nat.mul_add ..
      have hmul2 : (s.length + 1) * l.length = s.length * l.length + l.length :=
        Nat.add_one_mul ..
      omega
  have hb := hsum_bound (List.finRange B)
  rw [hsum l, List.length_finRange] at hb
  omega

private theorem diff_count_ge_two_of_same_weight_modSum {n : Nat}
    {A B : Fin n → Bool} (hne : A ≠ B)
    (hw : hammingWeight A = hammingWeight B)
    (hmod : rawSum A % n = rawSum B % n) :
    2 ≤ ((List.finRange n).filter fun i => A i && !B i).length ∧
    2 ≤ ((List.finRange n).filter fun i => !A i && B i).length := by
  have hbal : ∀ (l : List (Fin n)),
      (l.filter A).length + (l.filter fun i => !A i && B i).length =
      (l.filter B).length + (l.filter fun i => A i && !B i).length := by
    intro l
    induction l with
    | nil => simp
    | cons x _ ih =>
      simp only [List.filter_cons]
      cases A x <;> cases B x <;> simp <;> omega
  have hdiff_eq : ((List.finRange n).filter fun i => A i && !B i).length =
                  ((List.finRange n).filter fun i => !A i && B i).length := by
    have h := hbal (List.finRange n)
    dsimp [hammingWeight] at hw
    omega
  have hdiff_pos : 1 ≤ ((List.finRange n).filter fun i => A i && !B i).length := by
    apply Classical.byContradiction
    intro h0
    have hz1 : ((List.finRange n).filter fun i => A i && !B i).length = 0 := by omega
    have hz2 : ((List.finRange n).filter fun i => !A i && B i).length = 0 := by omega
    have hnil1 : (List.finRange n).filter (fun i => A i && !B i) = [] := List.eq_nil_of_length_eq_zero hz1
    have hnil2 : (List.finRange n).filter (fun i => !A i && B i) = [] := List.eq_nil_of_length_eq_zero hz2
    apply hne; funext i
    cases hAi : A i <;> cases hBi : B i
    · rfl
    · have hmem : i ∈ (List.finRange n).filter (fun j => !A j && B j) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hAi, hBi]⟩
      rw [hnil2] at hmem; cases hmem
    · have hmem : i ∈ (List.finRange n).filter (fun j => A j && !B j) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hAi, hBi]⟩
      rw [hnil1] at hmem; cases hmem
    · rfl
  have hnot_one : ((List.finRange n).filter fun i => A i && !B i).length ≠ 1 := by
    intro hone
    have hone2 : ((List.finRange n).filter fun i => !A i && B i).length = 1 := by omega
    cases hl1 : (List.finRange n).filter (fun i => A i && !B i) with
    | nil => rw [hl1] at hone; simp at hone
    | cons a ta =>
      cases ta with
      | cons _ _ => rw [hl1] at hone; simp at hone
      | nil =>
        cases hl2 : (List.finRange n).filter (fun i => !A i && B i) with
        | nil => rw [hl2] at hone2; simp at hone2
        | cons b tb =>
          cases tb with
          | cons _ _ => rw [hl2] at hone2; simp at hone2
          | nil =>
            have ha_mem : a ∈ (List.finRange n).filter (fun i => A i && !B i) := by
              rw [hl1]; exact List.mem_cons_self ..
            have hb_mem : b ∈ (List.finRange n).filter (fun i => !A i && B i) := by
              rw [hl2]; exact List.mem_cons_self ..
            have ha_ab := (List.mem_filter.mp ha_mem).2
            have hb_ab := (List.mem_filter.mp hb_mem).2
            have hne_ab : a ≠ b := by
              intro hab; subst hab
              cases hAa : A a <;> cases hBa : B a <;> simp [hAa, hBa] at ha_ab hb_ab
            have hsum_bal : ∀ (l : List (Fin n)),
                l.foldl (fun acc i => acc + if A i then i.val else 0) 0 +
                (l.filter fun i => !A i && B i).foldl (fun acc i => acc + i.val) 0 =
                l.foldl (fun acc i => acc + if B i then i.val else 0) 0 +
                (l.filter fun i => A i && !B i).foldl (fun acc i => acc + i.val) 0 := by
              have hsh : ∀ (f : Fin n → Nat) (xs : List (Fin n)) (init : Nat),
                  xs.foldl (fun acc i => acc + f i) init = init + xs.foldl (fun acc i => acc + f i) 0 := by
                intro f xs
                induction xs with
                | nil => intro init; simp
                | cons x t ih => intro init; simp only [List.foldl]; rw [ih (init + f x), ih (0 + f x)]; omega
              intro l
              induction l with
              | nil => simp
              | cons x t ih =>
                simp only [List.foldl_cons, List.filter_cons, Nat.zero_add]
                cases hAx : A x <;> cases hBx : B x
                · simp
                  rw [hsh (fun i => if A i then i.val else 0) t 0,
                      hsh (fun i => if B i then i.val else 0) t 0]
                  omega
                · simp
                  rw [hsh (fun i => if A i then i.val else 0) t 0,
                      hsh (fun i => if B i then i.val else 0) t x.val,
                      hsh (fun i => i.val) (t.filter fun i => !A i && B i) x.val]
                  omega
                · simp
                  rw [hsh (fun i => if A i then i.val else 0) t x.val,
                      hsh (fun i => if B i then i.val else 0) t 0,
                      hsh (fun i => i.val) (t.filter fun i => A i && !B i) x.val]
                  omega
                · simp
                  rw [hsh (fun i => if A i then i.val else 0) t x.val,
                      hsh (fun i => if B i then i.val else 0) t x.val]
                  omega
            have hsb := hsum_bal (List.finRange n)
            rw [hl1, hl2] at hsb
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add] at hsb
            have hmod_eq : (rawSum A + b.val) % n = (rawSum B + a.val) % n := congrArg (· % n) hsb
            rw [Nat.add_mod, hmod, ← Nat.add_mod] at hmod_eq
            have ha_lt := a.isLt
            have hb_lt := b.isLt
            have hba_eq : b.val = a.val := by
              have h1 := Nat.div_add_mod (rawSum B + b.val) n
              have h2 := Nat.div_add_mod (rawSum B + a.val) n
              by_cases hle : a.val ≤ b.val
              · have hdvd : n ∣ (b.val - a.val) := by
                  have hsub : b.val - a.val = (rawSum B + b.val) - (rawSum B + a.val) := by omega
                  rw [hsub]
                  refine ⟨(rawSum B + b.val) / n - (rawSum B + a.val) / n, ?_⟩
                  have hmul : n * ((rawSum B + b.val) / n - (rawSum B + a.val) / n) =
                      n * ((rawSum B + b.val) / n) - n * ((rawSum B + a.val) / n) := Nat.mul_sub_left_distrib ..
                  omega
                rcases hdvd with ⟨q, hq⟩
                cases q with
                | zero => omega
                | succ q' =>
                  have : n ≤ n * (q' + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                  omega
              · have hdvd : n ∣ (a.val - b.val) := by
                  have hsub : a.val - b.val = (rawSum B + a.val) - (rawSum B + b.val) := by omega
                  rw [hsub]
                  refine ⟨(rawSum B + a.val) / n - (rawSum B + b.val) / n, ?_⟩
                  have hmul : n * ((rawSum B + a.val) / n - (rawSum B + b.val) / n) =
                      n * ((rawSum B + a.val) / n) - n * ((rawSum B + b.val) / n) := Nat.mul_sub_left_distrib ..
                  omega
                rcases hdvd with ⟨q, hq⟩
                cases q with
                | zero => omega
                | succ q' =>
                  have : n ≤ n * (q' + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                  omega
            exact hne_ab (Fin.ext hba_eq.symm)
  omega

/-- **M9b (`graham_sloane_distance4_code`)**:
    Graham–Sloane constant-weight distance-4 binary code + 4-Venn padding:
    for every `s ≥ 1`, there exist `M` and `C : Fin M → Fin (2 * s + 4) → Bool` with
    `4 ^ s ≤ 2 * s * (2 * s + 1) * M` such that every codeword has `≥ 2` `true` and `≥ 2` `false`
    bits, and every distinct pair has all 4 Venn regions of size `≥ 2`. -/
theorem graham_sloane_distance4_code (s : Nat) (hs : 1 ≤ s) :
    ∃ (M : Nat) (C : Fin M → Fin (2 * s + 4) → Bool),
      4 ^ s ≤ 2 * s * (2 * s + 1) * M ∧
      (∀ m : Fin M,
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => C m r).length ∧
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => !C m r).length) ∧
      (∀ m1 m2 : Fin M, m1 ≠ m2 →
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => C m1 r && C m2 r).length ∧
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => C m1 r && !C m2 r).length ∧
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => !C m1 r && C m2 r).length ∧
        2 ≤ ((List.finRange (2 * s + 4)).filter fun r => !C m1 r && !C m2 r).length) := by
  have h2s_pos : 0 < 2 * s := by omega
  let ws := weightSubsets (2 * s) s
  let key (f : Fin (2 * s) → Bool) : Fin (2 * s) := ⟨rawSum f % (2 * s), Nat.mod_lt _ h2s_pos⟩
  rcases list_pigeonhole_bucket h2s_pos ws key with ⟨r0, hr0⟩
  let bucket := ws.filter fun f => decide (key f = r0)
  have hM_bound : 4 ^ s ≤ 2 * s * (2 * s + 1) * bucket.length := by
    have hc := central_choose_lower_bound s
    have hlen : ws.length = Nat.choose (2 * s) s := weightSubsets_length (2 * s) s
    rw [hlen] at hr0
    have hmul : (2 * s + 1) * Nat.choose (2 * s) s ≤ (2 * s + 1) * (2 * s * bucket.length) :=
      Nat.mul_le_mul_left (2 * s + 1) hr0
    have hcomm : (2 * s + 1) * (2 * s * bucket.length) = 2 * s * (2 * s + 1) * bucket.length := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * s + 1) (2 * s)]
    omega
  have hnd : bucket.Pairwise (· ≠ ·) := List.Pairwise.filter _ (weightSubsets_nodup (2 * s) s)
  let pad (f : Fin (2 * s) → Bool) : Fin (2 * s + 4) → Bool := fun r =>
    if h : r.val < 2 * s then f ⟨r.val, h⟩
    else if r.val < 2 * s + 2 then true
    else false
  let C (m : Fin bucket.length) : Fin (2 * s + 4) → Bool := pad (bucket[m.val]'m.isLt)
  have hpad_sub : ∀ (p0 : Fin (2 * s) → Bool) (p : Fin (2 * s + 4) → Bool),
      (∀ i : Fin (2 * s), p0 i = true → p ⟨i.val, by omega⟩ = true) →
      ((List.finRange (2 * s)).filter p0).length ≤ ((List.finRange (2 * s + 4)).filter p).length := by
    intro p0 p himp
    have hsplit : List.finRange (2 * s + 4) =
        (List.finRange (2 * s)).map (fun i : Fin (2 * s) => (⟨i.val, by omega⟩ : Fin (2 * s + 4))) ++
        [⟨2 * s, by omega⟩, ⟨2 * s + 1, by omega⟩, ⟨2 * s + 2, by omega⟩, ⟨2 * s + 3, by omega⟩] := by
      apply List.ext_getElem
      · simp
      · intro idx h1 _
        simp only [List.getElem_finRange]
        by_cases hlt : idx < 2 * s
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange]
          have hrem : idx = 2 * s ∨ idx = 2 * s + 1 ∨ idx = 2 * s + 2 ∨ idx = 2 * s + 3 := by
            simp at h1; omega
          rcases hrem with rfl | rfl | rfl | rfl <;> (apply Fin.ext; dsimp; simp)
    rw [hsplit, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have hle := filter_length_le_of_imp (List.finRange (2 * s)) p0
      (p ∘ fun i : Fin (2 * s) => (⟨i.val, by omega⟩ : Fin (2 * s + 4)))
      (fun i _ hi => himp i hi)
    omega
  refine ⟨bucket.length, C, hM_bound, ?_, ?_⟩
  · intro m
    constructor
    · exact length_filter_ge_two_of_two_distinct (fun r => C m r)
        ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp [C, pad]; split; omega; split; rfl; omega)
        (by dsimp [C, pad]; split; omega; split; rfl; omega)
    · exact length_filter_ge_two_of_two_distinct (fun r => !C m r)
        ⟨2 * s + 2, by omega⟩ ⟨2 * s + 3, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp [C, pad]; split; omega; split; omega; rfl)
        (by dsimp [C, pad]; split; omega; split; omega; rfl)
  · intro m1 m2 hne
    let A := bucket[m1.val]'m1.isLt
    let B := bucket[m2.val]'m2.isLt
    have hAB_ne : A ≠ B := fun h => hne (list_getElem_inj bucket hnd m1 m2 h)
    have hA_mem : A ∈ bucket := List.getElem_mem _
    have hB_mem : B ∈ bucket := List.getElem_mem _
    have hA_ws : A ∈ ws := (List.mem_filter.mp hA_mem).1
    have hB_ws : B ∈ ws := (List.mem_filter.mp hB_mem).1
    have hw : hammingWeight A = hammingWeight B := by
      rw [weightSubsets_weight (2 * s) s A hA_ws, weightSubsets_weight (2 * s) s B hB_ws]
    have hmod : rawSum A % (2 * s) = rawSum B % (2 * s) := by
      have hk1 : key A = r0 := of_decide_eq_true (List.mem_filter.mp hA_mem).2
      have hk2 : key B = r0 := of_decide_eq_true (List.mem_filter.mp hB_mem).2
      exact congrArg Fin.val (hk1.trans hk2.symm)
    have hdiff := diff_count_ge_two_of_same_weight_modSum hAB_ne hw hmod
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact length_filter_ge_two_of_two_distinct (fun r => C m1 r && C m2 r)
        ⟨2 * s, by omega⟩ ⟨2 * s + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp [C, pad]; split; omega; split; rfl; omega)
        (by dsimp [C, pad]; split; omega; split; rfl; omega)
    · have hle := hpad_sub (fun i => A i && !B i) (fun r => C m1 r && !C m2 r) (fun i hi => by
        dsimp [C, pad, A, B] at hi ⊢; simp [i.isLt, hi])
      omega
    · have hle := hpad_sub (fun i => !A i && B i) (fun r => !C m1 r && C m2 r) (fun i hi => by
        dsimp [C, pad, A, B] at hi ⊢; simp [i.isLt, hi])
      omega
    · exact length_filter_ge_two_of_two_distinct (fun r => !C m1 r && !C m2 r)
        ⟨2 * s + 2, by omega⟩ ⟨2 * s + 3, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by dsimp [C, pad]; split; omega; split; omega; rfl)
        (by dsimp [C, pad]; split; omega; split; omega; rfl)

private def lexFlipLt {M : Nat} (mask : Fin M → Bool) (x y : Fin (2 ^ M)) : Prop :=
  ∃ m : Fin M,
    (∀ j : Fin M, j.val < m.val → decBits M x j = decBits M y j) ∧
    (decBits M x m != mask m) = false ∧ (decBits M y m != mask m) = true

private theorem first_diff_bit {M : Nat} {x y : Fin (2 ^ M)} (hne : x ≠ y) :
    ∃ m : Fin M,
      (∀ j : Fin M, j.val < m.val → decBits M x j = decBits M y j) ∧
      decBits M x m ≠ decBits M y m := by
  have hex : ∃ m : Fin M, decBits M x m ≠ decBits M y m := by
    apply Classical.byContradiction
    intro hall
    apply hne
    have hfun : decBits M x = decBits M y := funext fun m =>
      Classical.byContradiction fun h => hall ⟨m, h⟩
    have := congrArg (encBits M) hfun
    rwa [encBits_decBits, encBits_decBits] at this
  suffices ∀ k (hk : k < M), decBits M x ⟨k, hk⟩ ≠ decBits M y ⟨k, hk⟩ →
      ∃ m : Fin M, (∀ j : Fin M, j.val < m.val → decBits M x j = decBits M y j) ∧
        decBits M x m ≠ decBits M y m by
    rcases hex with ⟨m, hm⟩
    exact this m.val m.isLt hm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hdiff
    by_cases hearlier : ∃ j : Fin M, j.val < k ∧ decBits M x j ≠ decBits M y j
    · rcases hearlier with ⟨j, hjk, hjdiff⟩
      exact ih j.val hjk j.isLt hjdiff
    · refine ⟨⟨k, hk⟩, fun j hj => ?_, hdiff⟩
      exact Classical.byContradiction fun hne_j => hearlier ⟨j, hj, hne_j⟩

private theorem lexFlipLt_irrefl {M : Nat} (mask : Fin M → Bool) (x : Fin (2 ^ M)) :
    ¬ lexFlipLt mask x x := by
  rintro ⟨m, _, h1, h2⟩
  rw [h1] at h2; cases h2

private theorem lexFlipLt_trans {M : Nat} (mask : Fin M → Bool) {x y z : Fin (2 ^ M)}
    (h1 : lexFlipLt mask x y) (h2 : lexFlipLt mask y z) : lexFlipLt mask x z := by
  rcases h1 with ⟨m1, heq1, hx1, hy1⟩
  rcases h2 with ⟨m2, heq2, hy2, hz2⟩
  by_cases hlt : m1.val < m2.val
  · refine ⟨m1, fun j hj => (heq1 j hj).trans (heq2 j (by omega)), hx1, ?_⟩
    rw [← heq2 m1 hlt]; exact hy1
  · by_cases hgt : m2.val < m1.val
    · refine ⟨m2, fun j hj => (heq1 j (by omega)).trans (heq2 j hj), ?_, hz2⟩
      rw [heq1 m2 hgt]; exact hy2
    · have heqm : m1 = m2 := Fin.ext (by omega)
      subst heqm
      rw [hy1] at hy2; cases hy2

private theorem lexFlipLt_trichotomy {M : Nat} (mask : Fin M → Bool) (x y : Fin (2 ^ M)) :
    x = y ∨ lexFlipLt mask x y ∨ lexFlipLt mask y x := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · rcases first_diff_bit hxy with ⟨m, heq, hdiff⟩
    cases hxm : (decBits M x m != mask m) <;> cases hym : (decBits M y m != mask m)
    · exfalso; apply hdiff
      cases hx : decBits M x m <;> cases hy : decBits M y m <;> cases hm : mask m <;>
        simp [hx, hy, hm] at hxm hym ⊢
    · exact Or.inr (Or.inl ⟨m, heq, hxm, hym⟩)
    · exact Or.inr (Or.inr ⟨m, fun j hj => (heq j hj).symm, hym, hxm⟩)
    · exfalso; apply hdiff
      cases hx : decBits M x m <;> cases hy : decBits M y m <;> cases hm : mask m <;>
        simp [hx, hy, hm] at hxm hym ⊢

open scoped Classical in
private noncomputable def kgExtRel {M : Nat} (mask : Fin M → Bool)
    (x y : Fin (2 ^ M + tri (2 ^ M))) : Prop :=
  let vMax (z : Fin (2 ^ M + tri (2 ^ M))) : Fin (2 ^ M) :=
    if h : z.val < 2 ^ M then ⟨z.val, h⟩
    else
      let e := (decEdge (2 ^ M) (z.val - 2 ^ M) (by omega)).val
      if lexFlipLt mask e.1 e.2 then e.2 else e.1
  let vMin (z : Fin (2 ^ M + tri (2 ^ M))) : Fin (2 ^ M) :=
    if h : z.val < 2 ^ M then ⟨z.val, h⟩
    else
      let e := (decEdge (2 ^ M) (z.val - 2 ^ M) (by omega)).val
      if lexFlipLt mask e.1 e.2 then e.1 else e.2
  let isEdge (z : Fin (2 ^ M + tri (2 ^ M))) : Bool := decide (2 ^ M ≤ z.val)
  lexFlipLt mask (vMax x) (vMax y) ∨
  (vMax x = vMax y ∧
    ((isEdge x = false ∧ isEdge y = true) ∨
     (isEdge x = isEdge y ∧ (lexFlipLt mask (vMin x) (vMin y) ∨ vMin x = vMin y))))

private theorem decEdge_eq_of_unordered {n : Nat} {x y : Fin (n + tri n)}
    (hx : n ≤ x.val) (hy : n ≤ y.val)
    (he : (decEdge n (x.val - n) (by omega)).val = (decEdge n (y.val - n) (by omega)).val) :
    x = y := by
  have henc_dec : ∀ (k r : Nat) (hr : r < tri k),
      (encEdge (decEdge k r hr).val.1 (decEdge k r hr).val.2 (decEdge k r hr).property).val = r := by
    intro k
    induction k with
    | zero => intro r hr; dsimp [tri] at hr; omega
    | succ m ih =>
      intro r hr
      dsimp [decEdge]
      split
      · rename_i hlt; exact ih r hlt
      · dsimp [encEdge]; omega
  have h1 := henc_dec n (x.val - n) (by omega)
  have h2 := henc_dec n (y.val - n) (by omega)
  have hval : (encEdge (decEdge n (x.val - n) (by omega)).val.1 (decEdge n (x.val - n) (by omega)).val.2
      (decEdge n (x.val - n) (by omega)).property).val =
      (encEdge (decEdge n (y.val - n) (by omega)).val.1 (decEdge n (y.val - n) (by omega)).val.2
      (decEdge n (y.val - n) (by omega)).property).val := by
    dsimp [encEdge]; rw [he]
  apply Fin.ext; omega

open scoped Classical in
private noncomputable def kgLinearExt {M : Nat} (mask : Fin M → Bool) :
    PosetLinearExt (completeGraphPoset (2 ^ M)) where
  rel := kgExtRel mask
  decRel := fun _ _ => inferInstance
  refl := fun _ => Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  trans := fun {x y z} h1 h2 => by
    dsimp [kgExtRel] at h1 h2 ⊢
    rcases h1 with hlt1 | ⟨hm1, he1⟩
    · rcases h2 with hlt2 | ⟨hm2, _⟩
      · exact Or.inl (lexFlipLt_trans mask hlt1 hlt2)
      · rw [← hm2]; exact Or.inl hlt1
    · rcases h2 with hlt2 | ⟨hm2, he2⟩
      · rw [hm1]; exact Or.inl hlt2
      · refine Or.inr ⟨hm1.trans hm2, ?_⟩
        rcases he1 with ⟨hx, hy⟩ | ⟨hxy, hmin1⟩
        · rcases he2 with ⟨hy', _⟩ | ⟨hyz, _⟩
          · rw [hy] at hy'; cases hy'
          · exact Or.inl ⟨hx, hyz.symm.trans hy⟩
        · rcases he2 with ⟨hy, hz⟩ | ⟨hyz, hmin2⟩
          · exact Or.inl ⟨hxy.trans hy, hz⟩
          · refine Or.inr ⟨hxy.trans hyz, ?_⟩
            rcases hmin1 with hlt1 | eq1
            · rcases hmin2 with hlt2 | eq2
              · exact Or.inl (lexFlipLt_trans mask hlt1 hlt2)
              · rw [← eq2]; exact Or.inl hlt1
            · rcases hmin2 with hlt2 | eq2
              · rw [eq1]; exact Or.inl hlt2
              · exact Or.inr (eq1.trans eq2)
  antisymm := fun {x y} h1 h2 => by
    dsimp [kgExtRel] at h1 h2
    rcases h1 with hlt1 | ⟨hm1, he1⟩
    · rcases h2 with hlt2 | ⟨hm2, _⟩
      · exact absurd (lexFlipLt_trans mask hlt1 hlt2) (lexFlipLt_irrefl mask _)
      · rw [hm2] at hlt1; exact absurd hlt1 (lexFlipLt_irrefl mask _)
    · rcases h2 with hlt2 | ⟨hm2, he2⟩
      · rw [hm1] at hlt2; exact absurd hlt2 (lexFlipLt_irrefl mask _)
      · rcases he1 with ⟨hx, hy⟩ | ⟨hxy, hmin1⟩
        · rcases he2 with ⟨hy', _⟩ | ⟨hyx, _⟩
          · rw [hy] at hy'; cases hy'
          · rw [hy, hx] at hyx; cases hyx
        · rcases he2 with ⟨hy, hx⟩ | ⟨_, hmin2⟩
          · rw [hy, hx] at hxy; cases hxy
          · have hmin_eq :
                (if h : x.val < 2 ^ M then ⟨x.val, h⟩
                 else if lexFlipLt mask (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.1
                                       (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.2
                      then (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.1
                      else (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.2) =
                (if h : y.val < 2 ^ M then ⟨y.val, h⟩
                 else if lexFlipLt mask (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.1
                                       (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.2
                      then (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.1
                      else (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.2) := by
              rcases hmin1 with hlt1 | eq1
              · rcases hmin2 with hlt2 | eq2
                · exact absurd (lexFlipLt_trans mask hlt1 hlt2) (lexFlipLt_irrefl mask _)
                · rw [eq2] at hlt1; exact absurd hlt1 (lexFlipLt_irrefl mask _)
              · exact eq1
            by_cases hx : x.val < 2 ^ M
            · have hy : y.val < 2 ^ M := by
                have hdec : decide (2 ^ M ≤ x.val) = false := decide_eq_false (by omega)
                rw [hdec] at hxy
                have : ¬ (2 ^ M ≤ y.val) := of_decide_eq_false hxy.symm
                omega
              simp only [hx, hy, ↓reduceDIte] at hm1
              have hv := congrArg (fun z : Fin (2 ^ M) => z.val) hm1
              exact Fin.ext hv
            · have hy : ¬ (y.val < 2 ^ M) := by
                have hdec : decide (2 ^ M ≤ x.val) = true := decide_eq_true (by omega)
                rw [hdec] at hxy
                have : 2 ^ M ≤ y.val := of_decide_eq_true hxy.symm
                omega
              simp only [hx, hy, ↓reduceDIte] at hm1 hmin_eq
              let ex := decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)
              let ey := decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)
              have hex_lt : ex.val.1.val < ex.val.2.val := ex.property
              have hey_lt : ey.val.1.val < ey.val.2.val := ey.property
              have he_eq : ex.val = ey.val := by
                by_cases h1 : lexFlipLt mask ex.val.1 ex.val.2
                · by_cases h2 : lexFlipLt mask ey.val.1 ey.val.2
                  · simp only [ex, ey, h1, h2, ↓reduceIte] at hm1 hmin_eq
                    exact Prod.ext hmin_eq hm1
                  · simp only [ex, ey, h1, h2, ↓reduceIte] at hm1 hmin_eq
                    dsimp [ex, ey] at hex_lt hey_lt
                    have e1 := congrArg Fin.val hm1
                    have e2 := congrArg Fin.val hmin_eq
                    omega
                · by_cases h2 : lexFlipLt mask ey.val.1 ey.val.2
                  · simp only [ex, ey, h1, h2, ↓reduceIte] at hm1 hmin_eq
                    dsimp [ex, ey] at hex_lt hey_lt
                    have e1 := congrArg Fin.val hm1
                    have e2 := congrArg Fin.val hmin_eq
                    omega
                  · simp only [ex, ey, h1, h2, ↓reduceIte] at hm1 hmin_eq
                    exact Prod.ext hm1 hmin_eq
              exact decEdge_eq_of_unordered (by omega) (by omega) he_eq
  total := fun x y => by
    dsimp [kgExtRel]
    let mx := if h : x.val < 2 ^ M then ⟨x.val, h⟩
      else if lexFlipLt mask (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.1
                            (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.2
           then (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.2
           else (decEdge (2 ^ M) (x.val - 2 ^ M) (by omega)).val.1
    let my := if h : y.val < 2 ^ M then ⟨y.val, h⟩
      else if lexFlipLt mask (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.1
                            (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.2
           then (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.2
           else (decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)).val.1
    rcases lexFlipLt_trichotomy mask mx my with heqm | hlt | hgt
    · cases hix : decide (2 ^ M ≤ x.val) <;> cases hiy : decide (2 ^ M ≤ y.val)
      · rcases lexFlipLt_trichotomy mask _ _ with heqn | hltn | hgtn
        · exact Or.inl (Or.inr ⟨heqm, Or.inr ⟨rfl, Or.inr heqn⟩⟩)
        · exact Or.inl (Or.inr ⟨heqm, Or.inr ⟨rfl, Or.inl hltn⟩⟩)
        · exact Or.inr (Or.inr ⟨heqm.symm, Or.inr ⟨rfl, Or.inl hgtn⟩⟩)
      · exact Or.inl (Or.inr ⟨heqm, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨heqm.symm, Or.inl ⟨rfl, rfl⟩⟩)
      · rcases lexFlipLt_trichotomy mask _ _ with heqn | hltn | hgtn
        · exact Or.inl (Or.inr ⟨heqm, Or.inr ⟨rfl, Or.inr heqn⟩⟩)
        · exact Or.inl (Or.inr ⟨heqm, Or.inr ⟨rfl, Or.inl hltn⟩⟩)
        · exact Or.inr (Or.inr ⟨heqm.symm, Or.inr ⟨rfl, Or.inl hgtn⟩⟩)
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr (Or.inl hgt)
  extends_le := fun {x y} hxy => by
    rcases hxy with rfl | ⟨hx, hy, hmem⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · dsimp [kgExtRel]
      have hnoty : ¬ (y.val < 2 ^ M) := by omega
      simp only [hx, hnoty, ↓reduceDIte]
      let e := decEdge (2 ^ M) (y.val - 2 ^ M) (by omega)
      have he_ne : e.val.1 ≠ e.val.2 := fun h => by
        have := congrArg Fin.val h; have := e.property; omega
      have hix : decide (2 ^ M ≤ x.val) = false := decide_eq_false (by omega)
      have hiy : decide (2 ^ M ≤ y.val) = true := decide_eq_true hy
      rcases hmem with h1 | h2
      · have hx1 : (⟨x.val, hx⟩ : Fin (2 ^ M)) = e.val.1 := Fin.ext h1
        rw [hx1]
        by_cases hlt : lexFlipLt mask e.val.1 e.val.2
        · dsimp only [e] at hlt ⊢; simp only [hlt, ↓reduceIte, true_or]
        · dsimp only [e] at hlt ⊢; simp only [hlt, ↓reduceIte, hix, hiy, true_and, true_or, or_true]
      · have hx2 : (⟨x.val, hx⟩ : Fin (2 ^ M)) = e.val.2 := Fin.ext h2
        rw [hx2]
        by_cases hlt : lexFlipLt mask e.val.1 e.val.2
        · dsimp only [e] at hlt ⊢; simp only [hlt, ↓reduceIte, hix, hiy, true_and, true_or, or_true]
        · have hgt : lexFlipLt mask e.val.2 e.val.1 := by
            rcases lexFlipLt_trichotomy mask e.val.1 e.val.2 with h | h | h
            · exact absurd h he_ne
            · exact absurd h hlt
            · exact h
          dsimp only [e] at hlt hgt ⊢; simp only [hlt, ↓reduceIte]; exact Or.inl hgt

open scoped Classical in
/-- **M9c (`complete_graph_poset_two_fold_upper_bound`)**:
    Given any 4-Venn binary code `C : Fin M → Fin t → Bool`, the bit-flipped lexicographic linear
    extensions yield a 2-fold realizer of size `t` of `completeGraphPoset (2 ^ M)`. -/
theorem complete_graph_poset_two_fold_upper_bound {M t : Nat} (C : Fin M → Fin t → Bool)
    (hsingle : ∀ m : Fin M,
      2 ≤ ((List.finRange t).filter fun r => C m r).length ∧
      2 ≤ ((List.finRange t).filter fun r => !C m r).length)
    (hvenn : ∀ m1 m2 : Fin M, m1 ≠ m2 →
      2 ≤ ((List.finRange t).filter fun r => C m1 r && C m2 r).length ∧
      2 ≤ ((List.finRange t).filter fun r => C m1 r && !C m2 r).length ∧
      2 ≤ ((List.finRange t).filter fun r => !C m1 r && C m2 r).length ∧
      2 ≤ ((List.finRange t).filter fun r => !C m1 r && !C m2 r).length) :
    ∃ F : Fin t → PosetLinearExt (completeGraphPoset (2 ^ M)),
      IsKFoldRealizer (completeGraphPoset (2 ^ M)) 2 t F := by
  let mask (r : Fin t) : Fin M → Bool := fun m => C m r
  let F (r : Fin t) : PosetLinearExt (completeGraphPoset (2 ^ M)) := kgLinearExt (mask r)
  have hpair_ge2 : ∀ u v : Fin (2 ^ M), u ≠ v →
      2 ≤ ((List.finRange t).filter fun r => decide (lexFlipLt (mask r) u v)).length := by
    intro u v hne
    rcases first_diff_bit hne with ⟨m, heq, hdiff⟩
    cases hu : decBits M u m <;> cases hv : decBits M v m
    · rw [hu, hv] at hdiff; exact absurd rfl hdiff
    · have h1 := (hsingle m).2
      have hle := filter_length_le_of_imp (List.finRange t) (fun r => !C m r)
        (fun r => decide (lexFlipLt (mask r) u v)) (fun r _ hr => by
          have hcr : C m r = false := by simpa using hr
          exact decide_eq_true ⟨m, heq, by simp [mask, hu, hcr], by simp [mask, hv, hcr]⟩)
      omega
    · have h1 := (hsingle m).1
      have hle := filter_length_le_of_imp (List.finRange t) (fun r => C m r)
        (fun r => decide (lexFlipLt (mask r) u v)) (fun r _ hr =>
          decide_eq_true ⟨m, heq, by simp [mask, hu, hr], by simp [mask, hv, hr]⟩)
      omega
    · rw [hu, hv] at hdiff; exact absurd rfl hdiff
  have htriple_ge2 : ∀ u v w : Fin (2 ^ M), u ≠ v → u ≠ w → v ≠ w →
      2 ≤ ((List.finRange t).filter fun r =>
        decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)).length := by
    intro u v w huv huw hvw
    rcases first_diff_bit huw with ⟨mu, hequ, hdu⟩
    rcases first_diff_bit hvw with ⟨mv, heqv, hdv⟩
    by_cases hmuv : mu = mv
    · subst hmuv
      have hbit_uv : decBits M u mu = decBits M v mu := by
        cases hu : decBits M u mu <;> cases hv : decBits M v mu <;> cases hw : decBits M w mu <;>
          simp_all
      cases hwu : decBits M w mu
      · have hu1 : decBits M u mu = true := by cases h : decBits M u mu; rw [h, hwu] at hdu; exact absurd rfl hdu; rfl
        have hv1 : decBits M v mu = true := hbit_uv.symm.trans hu1
        have h1 := (hsingle mu).1
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => C mu r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr =>
            decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu1, hr], by simp [mask, hwu, hr]⟩,
                            ⟨mu, heqv, by simp [mask, hv1, hr], by simp [mask, hwu, hr]⟩⟩)
        omega
      · have hu0 : decBits M u mu = false := by cases h : decBits M u mu; rfl; rw [h, hwu] at hdu; exact absurd rfl hdu
        have hv0 : decBits M v mu = false := hbit_uv.symm.trans hu0
        have h1 := (hsingle mu).2
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => !C mu r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr => by
            have hcr : C mu r = false := by simpa using hr
            exact decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu0, hcr], by simp [mask, hwu, hcr]⟩,
                                  ⟨mu, heqv, by simp [mask, hv0, hcr], by simp [mask, hwu, hcr]⟩⟩)
        omega
    · have hv := hvenn mu mv hmuv
      cases hwu : decBits M w mu <;> cases hwv : decBits M w mv
      · have hu1 : decBits M u mu = true := by cases h : decBits M u mu; rw [h, hwu] at hdu; exact absurd rfl hdu; rfl
        have hv1 : decBits M v mv = true := by cases h : decBits M v mv; rw [h, hwv] at hdv; exact absurd rfl hdv; rfl
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => C mu r && C mv r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr => by
            rcases Bool.and_eq_true .. |>.mp hr with ⟨h1, h2⟩
            exact decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu1, h1], by simp [mask, hwu, h1]⟩,
                                  ⟨mv, heqv, by simp [mask, hv1, h2], by simp [mask, hwv, h2]⟩⟩)
        have := hv.1; omega
      · have hu1 : decBits M u mu = true := by cases h : decBits M u mu; rw [h, hwu] at hdu; exact absurd rfl hdu; rfl
        have hv0 : decBits M v mv = false := by cases h : decBits M v mv; rfl; rw [h, hwv] at hdv; exact absurd rfl hdv
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => C mu r && !C mv r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr => by
            rcases Bool.and_eq_true .. |>.mp hr with ⟨h1, h2⟩
            have h2' : C mv r = false := by simpa using h2
            exact decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu1, h1], by simp [mask, hwu, h1]⟩,
                                  ⟨mv, heqv, by simp [mask, hv0, h2'], by simp [mask, hwv, h2']⟩⟩)
        have := hv.2.1; omega
      · have hu0 : decBits M u mu = false := by cases h : decBits M u mu; rfl; rw [h, hwu] at hdu; exact absurd rfl hdu
        have hv1 : decBits M v mv = true := by cases h : decBits M v mv; rw [h, hwv] at hdv; exact absurd rfl hdv; rfl
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => !C mu r && C mv r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr => by
            rcases Bool.and_eq_true .. |>.mp hr with ⟨h1, h2⟩
            have h1' : C mu r = false := by simpa using h1
            exact decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu0, h1'], by simp [mask, hwu, h1']⟩,
                                  ⟨mv, heqv, by simp [mask, hv1, h2], by simp [mask, hwv, h2]⟩⟩)
        have := hv.2.2.1; omega
      · have hu0 : decBits M u mu = false := by cases h : decBits M u mu; rfl; rw [h, hwu] at hdu; exact absurd rfl hdu
        have hv0 : decBits M v mv = false := by cases h : decBits M v mv; rfl; rw [h, hwv] at hdv; exact absurd rfl hdv
        have hle := filter_length_le_of_imp (List.finRange t) (fun r => !C mu r && !C mv r)
          (fun r => decide (lexFlipLt (mask r) u w ∧ lexFlipLt (mask r) v w)) (fun r _ hr => by
            rcases Bool.and_eq_true .. |>.mp hr with ⟨h1, h2⟩
            have h1' : C mu r = false := by simpa using h1
            have h2' : C mv r = false := by simpa using h2
            exact decide_eq_true ⟨⟨mu, hequ, by simp [mask, hu0, h1'], by simp [mask, hwu, h1']⟩,
                                  ⟨mv, heqv, by simp [mask, hv0, h2'], by simp [mask, hwv, h2']⟩⟩)
        have := hv.2.2.2; omega
  refine ⟨F, fun a b hnot => ?_⟩
  have hne_ab : a ≠ b := fun h => hnot (Or.inl h)
  by_cases ha : a.val < 2 ^ M
  · by_cases hb : b.val < 2 ^ M
    · have hne_v : (⟨a.val, ha⟩ : Fin (2 ^ M)) ≠ ⟨b.val, hb⟩ := fun h => by
        have hv := congrArg (fun z : Fin (2 ^ M) => z.val) h
        exact hne_ab (Fin.ext hv)
      have hge := hpair_ge2 ⟨b.val, hb⟩ ⟨a.val, ha⟩ (Ne.symm hne_v)
      have hle := filter_length_le_of_imp (List.finRange t)
        (fun r => decide (lexFlipLt (mask r) ⟨b.val, hb⟩ ⟨a.val, ha⟩))
        (fun r => decide (¬ (F r).rel a b)) (fun r _ hr => by
          refine decide_eq_true fun hrel => ?_
          have hlt := of_decide_eq_true hr
          dsimp [F, kgLinearExt, kgExtRel] at hrel
          simp only [ha, hb, ↓reduceDIte] at hrel
          rcases hrel with h1 | ⟨heq, _⟩
          · exact lexFlipLt_irrefl (mask r) _ (lexFlipLt_trans (mask r) hlt h1)
          · exact hne_v heq)
      omega
    · let e := decEdge (2 ^ M) (b.val - 2 ^ M) (by omega)
      have huw : e.val.1 ≠ e.val.2 := fun h => by have := congrArg Fin.val h; have := e.property; omega
      have hau : e.val.1 ≠ ⟨a.val, ha⟩ := fun h => hnot (Or.inr ⟨ha, by omega, Or.inl (congrArg Fin.val h).symm⟩)
      have haw : e.val.2 ≠ ⟨a.val, ha⟩ := fun h => hnot (Or.inr ⟨ha, by omega, Or.inr (congrArg Fin.val h).symm⟩)
      have hge := htriple_ge2 e.val.1 e.val.2 ⟨a.val, ha⟩ huw hau haw
      have hle := filter_length_le_of_imp (List.finRange t)
        (fun r => decide (lexFlipLt (mask r) e.val.1 ⟨a.val, ha⟩ ∧ lexFlipLt (mask r) e.val.2 ⟨a.val, ha⟩))
        (fun r => decide (¬ (F r).rel a b)) (fun r _ hr => by
          refine decide_eq_true fun hrel => ?_
          rcases of_decide_eq_true hr with ⟨h1, h2⟩
          dsimp [F, kgLinearExt, kgExtRel] at hrel
          simp only [ha, hb, ↓reduceDIte] at hrel
          have hmax_lt : lexFlipLt (mask r) (if lexFlipLt (mask r) e.val.1 e.val.2 then e.val.2 else e.val.1)
              ⟨a.val, ha⟩ := by split <;> assumption
          rcases hrel with hgt | ⟨heq, _⟩
          · exact lexFlipLt_irrefl (mask r) _ (lexFlipLt_trans (mask r) hmax_lt hgt)
          · rw [← heq] at hmax_lt; exact lexFlipLt_irrefl (mask r) _ hmax_lt)
      omega
  · by_cases hb : b.val < 2 ^ M
    · let e := decEdge (2 ^ M) (a.val - 2 ^ M) (by omega)
      have huw : e.val.1 ≠ e.val.2 := fun h => by have := congrArg Fin.val h; have := e.property; omega
      by_cases hbu : ⟨b.val, hb⟩ = e.val.1
      · have hba_le : (completeGraphPoset (2 ^ M)).le b a :=
          Or.inr ⟨hb, by omega, Or.inl (congrArg Fin.val hbu)⟩
        have hnot_all : ∀ r : Fin t, ¬ (F r).rel a b := fun r hrel =>
          hne_ab ((F r).antisymm hrel ((F r).extends_le hba_le))
        have hge := hpair_ge2 e.val.1 e.val.2 huw
        have hle := filter_length_le_of_imp (List.finRange t)
          (fun r => decide (lexFlipLt (mask r) e.val.1 e.val.2))
          (fun r => decide (¬ (F r).rel a b)) (fun r _ _ => decide_eq_true (hnot_all r))
        omega
      · have hge := hpair_ge2 ⟨b.val, hb⟩ e.val.1 hbu
        have hle := filter_length_le_of_imp (List.finRange t)
          (fun r => decide (lexFlipLt (mask r) ⟨b.val, hb⟩ e.val.1))
          (fun r => decide (¬ (F r).rel a b)) (fun r _ hr => by
            refine decide_eq_true fun hrel => ?_
            have hlt := of_decide_eq_true hr
            dsimp [F, kgLinearExt, kgExtRel] at hrel
            simp only [ha, hb, ↓reduceDIte] at hrel
            have hb_lt_max : lexFlipLt (mask r) ⟨b.val, hb⟩
                (if lexFlipLt (mask r) e.val.1 e.val.2 then e.val.2 else e.val.1) := by
              split
              · rename_i h12; exact lexFlipLt_trans (mask r) hlt h12
              · exact hlt
            rcases hrel with hgt | ⟨heq, _⟩
            · exact lexFlipLt_irrefl (mask r) _ (lexFlipLt_trans (mask r) hb_lt_max hgt)
            · rw [heq] at hb_lt_max; exact lexFlipLt_irrefl (mask r) _ hb_lt_max)
        omega
    · let ea := decEdge (2 ^ M) (a.val - 2 ^ M) (by omega)
      let eb := decEdge (2 ^ M) (b.val - 2 ^ M) (by omega)
      have hea_ne_eb : ea.val ≠ eb.val := fun h => hne_ab (decEdge_eq_of_unordered (by omega) (by omega) h)
      have hbw : eb.val.1 ≠ eb.val.2 := fun h => by have := congrArg Fin.val h; have := eb.property; omega
      have hex_out : ∃ v : Fin (2 ^ M), (v = ea.val.1 ∨ v = ea.val.2) ∧ v ≠ eb.val.1 ∧ v ≠ eb.val.2 := by
        by_cases h1 : ea.val.1 ≠ eb.val.1 ∧ ea.val.1 ≠ eb.val.2
        · exact ⟨ea.val.1, Or.inl rfl, h1.1, h1.2⟩
        · refine ⟨ea.val.2, Or.inr rfl, ?_, ?_⟩
          · intro h21
            have ha_lt := ea.property
            have hb_lt := eb.property
            by_cases h11 : ea.val.1 = eb.val.1
            · rw [h11, h21] at ha_lt; omega
            · have h12 : ea.val.1 = eb.val.2 := Classical.byContradiction fun hn => h1 ⟨h11, hn⟩
              rw [h12, h21] at ha_lt; omega
          · intro h22
            have ha_lt := ea.property
            have hb_lt := eb.property
            by_cases h11 : ea.val.1 = eb.val.1
            · exact hea_ne_eb (Prod.ext h11 h22)
            · have h12 : ea.val.1 = eb.val.2 := Classical.byContradiction fun hn => h1 ⟨h11, hn⟩
              rw [h12, h22] at ha_lt; omega
      rcases hex_out with ⟨v, hv_in, hv1, hv2⟩
      have hge := htriple_ge2 eb.val.1 eb.val.2 v hbw (Ne.symm hv1) (Ne.symm hv2)
      have hle := filter_length_le_of_imp (List.finRange t)
        (fun r => decide (lexFlipLt (mask r) eb.val.1 v ∧ lexFlipLt (mask r) eb.val.2 v))
        (fun r => decide (¬ (F r).rel a b)) (fun r _ hr => by
          refine decide_eq_true fun hrel => ?_
          rcases of_decide_eq_true hr with ⟨h1, h2⟩
          dsimp [F, kgLinearExt, kgExtRel] at hrel
          simp only [ha, hb, ↓reduceDIte] at hrel
          have hmaxb_lt_v : lexFlipLt (mask r)
              (if lexFlipLt (mask r) eb.val.1 eb.val.2 then eb.val.2 else eb.val.1) v := by
            split <;> assumption
          have hv_le_maxa : v = (if lexFlipLt (mask r) ea.val.1 ea.val.2 then ea.val.2 else ea.val.1) ∨
              lexFlipLt (mask r) v (if lexFlipLt (mask r) ea.val.1 ea.val.2 then ea.val.2 else ea.val.1) := by
            rcases hv_in with rfl | rfl
            · by_cases h12 : lexFlipLt (mask r) ea.val.1 ea.val.2 <;> simp [h12]
            · by_cases h12 : lexFlipLt (mask r) ea.val.1 ea.val.2
              · simp [h12]
              · have hne_ea : ea.val.1 ≠ ea.val.2 := fun h => by
                  have := congrArg Fin.val h; have := ea.property; omega
                have h21 : lexFlipLt (mask r) ea.val.2 ea.val.1 := by
                  rcases lexFlipLt_trichotomy (mask r) ea.val.1 ea.val.2 with h | h | h
                  · exact absurd h hne_ea
                  · exact absurd h h12
                  · exact h
                simp [h12, h21]
          have hmaxb_lt_maxa : lexFlipLt (mask r)
              (if lexFlipLt (mask r) eb.val.1 eb.val.2 then eb.val.2 else eb.val.1)
              (if lexFlipLt (mask r) ea.val.1 ea.val.2 then ea.val.2 else ea.val.1) := by
            rcases hv_le_maxa with rfl | hltv
            · exact hmaxb_lt_v
            · exact lexFlipLt_trans (mask r) hmaxb_lt_v hltv
          rcases hrel with hgt | ⟨heq, _⟩
          · exact lexFlipLt_irrefl (mask r) _ (lexFlipLt_trans (mask r) hmaxb_lt_maxa hgt)
          · rw [heq] at hmaxb_lt_maxa; exact lexFlipLt_irrefl (mask r) _ hmaxb_lt_maxa)
      omega

private theorem pow2_beats_quad (q : Nat) :
    2 * q * q + 20 * q + 14 < 2 ^ (q + 7) := by
  induction q with
  | zero => decide
  | succ r ih =>
    cases r with
    | zero => decide
    | succ k =>
      have hpow : 2 ^ (k + 1 + 1 + 7) = 2 * 2 ^ (k + 1 + 7) := by
        have : k + 1 + 1 + 7 = (k + 1 + 7) + 1 := by omega
        rw [this, Nat.pow_succ]; linarith
      rw [hpow]
      have hstep : 2 * (k + 1 + 1) * (k + 1 + 1) + 20 * (k + 1 + 1) + 14 ≤
          2 * (2 * (k + 1) * (k + 1) + 20 * (k + 1) + 14) := by
        nlinarith
      omega

private theorem pow2_lt_inj {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  apply Classical.byContradiction
  intro hnot
  have hle : b ≤ a := by omega
  have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hle
  omega

/-- **M9d (`supermodular_player_dim_ratio_tends_to_one`)**:
    Asymptotic collapse `liminf_{dim(L) → ∞} n_min(L) / dim(L) = 1`:
    For EVERY `q : Nat`, there exist a non-trivial finite lattice `L : FinLattice m` (`1 ≤ m`)
    and player count `t : Nat` such that:
    1. `RealizableBySupermodularGame L t` (`n_min(L) ≤ t`);
    2. `2 ≤ t` and `L` admits a standard Dushnik–Miller realizer of size `t - 1` (`dim(L) ≤ t - 1`);
    3. For EVERY `d`-element standard realizer of `L`, `q < d` and `q * t < (q + 1) * d`
       (so `1 < n_min(L) / dim(L) ≤ t / dim(L) < 1 + 1 / q` for every `q ≥ 1`). -/
theorem supermodular_player_dim_ratio_tends_to_one (q : Nat) :
    ∃ (m t : Nat) (L : FinLattice m),
      1 ≤ m ∧
      RealizableBySupermodularGame L t ∧
      (2 ≤ t ∧ ∃ G1 : Fin (t - 1) → PosetLinearExt (finLatticeToPoset L),
        ∀ a b : Fin (m + 1), L.le a b ↔ ∀ r : Fin (t - 1), (G1 r).rel a b) ∧
      (∀ (d : Nat) (G : Fin d → PosetLinearExt (finLatticeToPoset L)),
        (∀ a b : Fin (m + 1), L.le a b ↔ ∀ r : Fin d, (G r).rel a b) →
        q < d ∧ q * t < (q + 1) * d) := by
  let m0 : Nat := q + 6
  let s : Nat := 2 ^ m0
  have hs_ge1 : 1 ≤ s := Nat.two_pow_pos m0
  rcases graham_sloane_distance4_code s hs_ge1 with ⟨M, C, hM_bound, hsingle, hvenn⟩
  let P := completeGraphPoset (2 ^ M)
  let L := dmLattice P
  let t : Nat := 2 * s + 4
  have h2fold : ∃ F : Fin t → PosetLinearExt P, IsKFoldRealizer P 2 t F :=
    complete_graph_poset_two_fold_upper_bound C hsingle hvenn
  have hReal : RealizableBySupermodularGame L t :=
    (dm_supermodular_iff_poset_two_fold P).mpr h2fold
  have hM_pos : 1 ≤ M := by
    apply Classical.byContradiction
    intro h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hM_bound
    have h4pos : 0 < 4 ^ s := Nat.pow_pos (by omega)
    omega
  have hm_ge1 : 1 ≤ dmCard P := by
    have h2M_ge2 : 2 ≤ 2 ^ M := by
      have h := Nat.pow_le_pow_right (by omega : 0 < 2) hM_pos
      simpa using h
    let v0 : Fin (2 ^ M + tri (2 ^ M)) := ⟨0, by omega⟩
    let v1 : Fin (2 ^ M + tri (2 ^ M)) := ⟨1, by omega⟩
    let c0 := encBits (2 ^ M + tri (2 ^ M)) (principalCut P v0)
    let c1 := encBits (2 ^ M + tri (2 ^ M)) (principalCut P v1)
    have hc0_mem : c0 ∈ dmCutList P := by
      rw [dmCutList_mem_iff, decBits_encBits]; exact principalCut_closed P v0
    have hc1_mem : c1 ∈ dmCutList P := by
      rw [dmCutList_mem_iff, decBits_encBits]; exact principalCut_closed P v1
    have hc01_ne : c0 ≠ c1 := by
      intro heq
      have hcut : principalCut P v0 = principalCut P v1 := by
        have := congrArg (decBits (2 ^ M + tri (2 ^ M))) heq
        rwa [decBits_encBits, decBits_encBits] at this
      have h0 := congrFun hcut v0
      dsimp [principalCut] at h0
      have hrefl : P.le v0 v0 := P.le_refl v0
      have hle01 : P.le v0 v1 := of_decide_eq_true (by rw [← h0]; exact decide_eq_true hrefl)
      rcases hle01 with heq' | ⟨_, hb, _⟩
      · have := congrArg Fin.val heq'; dsimp [v0, v1] at this; omega
      · dsimp [v1] at hb; omega
    have hlen2 : 2 ≤ (dmCutList P).length := by
      cases hl : dmCutList P with
      | nil => rw [hl] at hc0_mem; cases hc0_mem
      | cons _ xs =>
        cases xs with
        | nil =>
          rw [hl] at hc0_mem hc1_mem
          simp at hc0_mem hc1_mem
          exact absurd (hc0_mem.trans hc1_mem.symm) hc01_ne
        | cons _ _ => simp
    dsimp [dmCard]; omega
  have hdrop := supermodular_players_ge_dim_plus_one hm_ge1 L hReal
  refine ⟨dmCard P, t, L, hm_ge1, hReal, hdrop, fun d G hG => ?_⟩
  have h1_dm : IsKFoldRealizer (finLatticeToPoset L) 1 d G :=
    (one_fold_iff_realizer (finLatticeToPoset L) G).mpr hG
  rcases (dm_preserves_kfold_realizer P).mpr ⟨G, h1_dm⟩ with ⟨G0, hG0⟩
  have hn_le : 2 ^ M ≤ 2 ^ (2 ^ d) := complete_graph_poset_dim_lower_bound G0 hG0
  have hM_le : M ≤ 2 ^ d := by
    apply Classical.byContradiction
    intro hnot
    have hlt : 2 ^ d < M := by omega
    have hpow : 2 ^ (2 ^ d) < 2 ^ M := Nat.pow_lt_pow_right (by omega) hlt
    omega
  have h4s : 4 ^ s = 2 ^ (2 * s) := by
    clear hM_bound hReal h2fold hsingle hvenn hM_le hn_le h1_dm hG0 G0 G hG L P C M hM_pos hm_ge1 hdrop
    induction s with
    | zero => decide
    | succ r ih =>
      have : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]; linarith
  have hcoeff_lt : 2 * s * (2 * s + 1) < 2 ^ (2 * m0 + 3) := by
    have h2s : 2 * s = 2 ^ (m0 + 1) := (Nat.mul_comm 2 (2 ^ m0)).trans (Nat.pow_succ 2 m0).symm
    have h2s1_lt : 2 * s + 1 < 2 ^ (m0 + 2) := by
      have : 2 ^ (m0 + 2) = 2 * 2 ^ (m0 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 2 ≤ 2 ^ (m0 + 1) := by
        have h := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ m0 + 1 by omega)
        simpa using h
      omega
    have h2s1_lt' : 2 ^ (m0 + 1) + 1 < 2 ^ (m0 + 2) := by rw [← h2s]; exact h2s1_lt
    have hmul : 2 * s * (2 * s + 1) < 2 ^ (m0 + 1) * 2 ^ (m0 + 2) := by
      rw [h2s]; exact Nat.mul_lt_mul_of_pos_left h2s1_lt' (Nat.two_pow_pos (m0 + 1))
    have hadd : 2 ^ (m0 + 1) * 2 ^ (m0 + 2) = 2 ^ (2 * m0 + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hpow_lt : 2 ^ (2 * s) < 2 ^ (2 * m0 + 3 + d) := by
    have h1 : 2 ^ (2 * s) ≤ 2 * s * (2 * s + 1) * 2 ^ d := by
      calc 2 ^ (2 * s) = 4 ^ s := h4s.symm
           _ ≤ 2 * s * (2 * s + 1) * M := hM_bound
           _ ≤ 2 * s * (2 * s + 1) * 2 ^ d := Nat.mul_le_mul_left _ hM_le
    have h2 : 2 * s * (2 * s + 1) * 2 ^ d < 2 ^ (2 * m0 + 3) * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.two_pow_pos d)
    rw [← Nat.pow_add] at h2
    omega
  have hd_lb : 2 * s < 2 * m0 + 3 + d := pow2_lt_inj hpow_lt
  have h2s_big : 2 * q * q + 20 * q + 14 < 2 * s := by
    have h2s : 2 * s = 2 ^ (q + 7) := (Nat.mul_comm 2 (2 ^ (q + 6))).trans (Nat.pow_succ 2 (q + 6)).symm
    rw [h2s]; exact pow2_beats_quad q
  have hq_lt_d : q < d := by dsimp [m0] at *; omega
  have hratio : q * t < (q + 1) * d := by
    have hd_ge : 2 * s - (2 * q + 14) ≤ d := by dsimp [m0] at hd_lb; omega
    have h2s_ge : 2 * q + 14 ≤ 2 * s := by omega
    have hmul_le : (q + 1) * (2 * s - (2 * q + 14)) ≤ (q + 1) * d :=
      Nat.mul_le_mul_left (q + 1) hd_ge
    have hexpand : q * (2 * s + 4) < (q + 1) * (2 * s - (2 * q + 14)) := by
      have h1 : (q + 1) * (2 * s - (2 * q + 14)) + (q + 1) * (2 * q + 14) = (q + 1) * (2 * s) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel h2s_ge]
      have h2 : (q + 1) * (2 * s) = q * (2 * s) + 2 * s := by linarith
      have h3 : q * (2 * s + 4) = q * (2 * s) + 4 * q := by linarith
      have h4 : (q + 1) * (2 * q + 14) = 2 * q * q + 16 * q + 14 := by linarith
      omega
    dsimp [t]
    omega
  exact ⟨hq_lt_d, hratio⟩

end SupermodularOrderDim
