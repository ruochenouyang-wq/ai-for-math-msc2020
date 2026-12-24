module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic

/-!
# Bracket-Tree Aggregation of Real Means (`P4-06 / 26-1`)

MSC2020 Cross-Domain Route:
`26E60` (Means) + `26D15` (Inequalities for real functions)
  `⟶` `91B14` (Sequential agenda-controlled compromise aggregation)
    + `05C05` (Rooted full binary trees / tournament brackets).

## Main Results (`M1–M9`)
1. **`quasiArith_tree_eval` & `quasiArith_caterpillar_extremal`** (`M1`):
   Rooted full binary trees `BinTree α`, Kraft identity `∑ 2^{-d_i} = 1`, exact linearization
   of quasi-arithmetic means `M_φ(T; x) = φ⁻¹(∑ 2^{-d_i} φ(x_i))`, balanced-seeding invariance,
   and global caterpillar optimality `C_min(x) ≤ M_φ(T; x) ≤ C_max(x)` for all `n ≥ 1`.
2. **`homogeneous_geom_proportion_adj_eq_int`** (`M2`):
   Universal homogeneity identity `x₁ * x₄ = x₂ * x₃ → bAdj M x = bInt M x`.
3. **`bisymmetry_curvature_fourth_order_expansion` & `bisymmetry_curvature_sixth_order_expansion`** (`M3`):
   Order-`ε^{1,2,3}` cancellation and exact leading order-`ε^4` bisymmetry curvature
   `B(M) = 8 c₂³ + 3 c₄` for both `ln B_adj - ln B_int` and `ln B_int - ln B_pol`.
4. **`bisymmetry_curvature_closed_forms`** (`M4`):
   Exact `O(t^6)` log-profile expansions and closed-form curvature evaluations for power means
   (`B(M_p) = 0`), Heronian means (`ω(ω-2)/(64(2+ω)³)`), arithmetic–harmonic blends
   (`θ(1-θ)(5-4θ)/32`), and the exact opposite-sign dual pair `B(L) = -1/2160`, `B(I) = +1/2160`.
5. **`heronian_global_trichotomy_and_rigidity`** (`M5`):
   Exact `(ω² - 4)` polynomial factorizations and complete global ordered-bisymmetry trichotomy
   at `ω = 2` with geometric-proportion iff rigidity.
6. **`arithHarmonic_global_polarized_dominance`** (`M6`):
   Exact Bernstein rational factorization proving `bAdj ≤ bInt < bPol` (with `bAdj = bInt ↔ x₁ x₄ = x₂ x₃`)
   for ALL `θ ∈ (0, 1)` and ALL `0 < x₁ < x₂ < x₃ < x₄`.
7. **`arithHarmonic_caterpillar_breakdown_and_limit_two`** (`M7`):
   Strictly positive witness `bPol > C_max` at `θ = 1/20` and exact `Filter.Tendsto` limit `2`
   as `θ → 0⁺` along `(0, √(θ/6), √(θ/6), 1)`.
8. **`concave_mean_unbounded_ratio`** (`M8`):
   Genuinely concave (`ConcaveOn ℝ Set.univ`), symmetric, strictly increasing, degree-1 homogeneous
   family `concaveMean k` (`k ≥ 4`) with exact closed-form `bPol / C_max → +∞` on both
   `(0, k⁻², k⁻², 1)` (`k(k+1)/(2(2k+1))`) and strictly positive `(k⁻⁷, k⁻², k⁻², 1)`
   (`(k⁴ + k³ + 1)/(4 k² (k + 1))`), plus exact counterexample to concavity of the draft variant.
9. **`eight_leaf_heronian_greedy_breakdown`** (`M9`):
   Strict 8-leaf counterexamples under `H₁` (both `(1,1,100,100,400,400,1600,1600)` and strictly
   distinct `(1,2,100,101,400,401,1600,1601)`) where a middle-pair swap beats greedy assortative seeding.
-/

@[expose] public section

noncomputable section

namespace BracketMeanAggregation

open scoped Topology
open Filter Asymptotics Real

/-! ============================================================================
    SECTION 1: ROOTED FULL BINARY TREES, KRAFT IDENTITY, QUASI-ARITHMETIC
               LINEARIZATION & UNIVERSAL CATERPILLAR OPTIMALITY (`M1`)
    ============================================================================ -/

/-- A rooted full binary tree with leaf labels in `α`. -/
inductive BinTree (α : Type*) where
  | leaf (a : α) : BinTree α
  | node (left right : BinTree α) : BinTree α
  deriving Repr, DecidableEq

namespace BinTree

/-- List of `(label, depth)` pairs of all leaves of a rooted full binary tree. -/
def leafDepths {α : Type*} : BinTree α → List (α × ℕ)
  | .leaf a => [(a, 0)]
  | .node l r =>
    (leafDepths l).map (fun p => (p.1, p.2 + 1)) ++
    (leafDepths r).map (fun p => (p.1, p.2 + 1))

/-- List of leaf labels from left to right. -/
def leaves {α : Type*} : BinTree α → List α
  | .leaf a => [a]
  | .node l r => leaves l ++ leaves r

/-- Evaluate a rooted full binary tree using a binary aggregation rule `M`. -/
def evalTree (M : ℝ → ℝ → ℝ) : BinTree ℝ → ℝ
  | .leaf x => x
  | .node l r => M (evalTree M l) (evalTree M r)

/-- Kraft sum `∑ 2^{-d_i}` over all leaves of `t`. -/
def kraftSum {α : Type*} (t : BinTree α) : ℝ :=
  ((leafDepths t).map (fun p => (2 : ℝ)⁻¹ ^ p.2)).sum

/-- Dyadic weighted sum `∑ 2^{-d_i} f(x_i)` over all leaves of `t`. -/
def dyadicSum {α : Type*} (f : α → ℝ) (t : BinTree α) : ℝ :=
  ((leafDepths t).map (fun p => (2 : ℝ)⁻¹ ^ p.2 * f p.1)).sum

/-- Predicate asserting that every leaf of `t` has exact depth `k` (complete balanced binary tree). -/
def IsBalanced {α : Type*} : ℕ → BinTree α → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | k + 1, .node l r => IsBalanced k l ∧ IsBalanced k r

/-- Every leaf label of `t` satisfies predicate `P`. -/
def AllLeaves {α : Type*} (P : α → Prop) : BinTree α → Prop
  | .leaf a => P a
  | .node l r => AllLeaves P l ∧ AllLeaves P r

theorem leaves_nonempty {α : Type*} (t : BinTree α) : t.leaves ≠ [] := by
  induction t with
  | leaf a => simp [leaves]
  | node l r ihl _ => simp [leaves, ihl]

theorem dyadicSum_leaf {α : Type*} (f : α → ℝ) (a : α) :
    dyadicSum f (.leaf a) = f a := by
  simp [dyadicSum, leafDepths]

theorem dyadicSum_node {α : Type*} (f : α → ℝ) (l r : BinTree α) :
    dyadicSum f (.node l r) = (dyadicSum f l + dyadicSum f r) / 2 := by
  have hhalf : ∀ (L : List (α × ℕ)),
      ((L.map (fun p => (p.1, p.2 + 1))).map (fun p => (2 : ℝ)⁻¹ ^ p.2 * f p.1)).sum =
      ((L.map (fun p => (2 : ℝ)⁻¹ ^ p.2 * f p.1)).sum) / 2 := by
    intro L
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, pow_succ]
      ring
  simp only [dyadicSum, leafDepths, List.map_append, List.sum_append, hhalf]
  ring

/-- **Kraft Identity (`kraft_sum_eq_one`)**: For every rooted full binary tree `t`,
    `∑_{v leaf} 2^{-depth(v)} = 1`. -/
theorem kraft_sum_eq_one {α : Type*} (t : BinTree α) : kraftSum t = 1 := by
  have h1 : ∀ u : BinTree α, dyadicSum (fun _ => (1 : ℝ)) u = 1 := by
    intro u
    induction u with
    | leaf a => exact dyadicSum_leaf _ a
    | node l r ihl ihr => rw [dyadicSum_node, ihl, ihr]; norm_num
  have hEq : kraftSum t = dyadicSum (fun _ => (1 : ℝ)) t := by
    simp [kraftSum, dyadicSum]
  rw [hEq, h1 t]

/-- On a balanced tree of depth `k`, every leaf receives uniform weight `2^{-k}`. -/
theorem dyadicSum_of_isBalanced {α : Type*} (f : α → ℝ) {k : ℕ} {t : BinTree α}
    (hb : IsBalanced k t) :
    dyadicSum f t = (2 : ℝ)⁻¹ ^ k * ((leaves t).map f).sum := by
  induction k generalizing t with
  | zero =>
    cases t with
    | leaf a => simp [dyadicSum, leafDepths, leaves]
    | node _ _ => cases hb
  | succ k ih =>
    cases t with
    | leaf _ => cases hb
    | node l r =>
      rcases hb with ⟨hbl, hbr⟩
      rw [dyadicSum_node, ih hbl, ih hbr]
      simp only [leaves, List.map_append, List.sum_append, pow_succ]
      ring

end BinTree

/-- Quasi-arithmetic binary mean generated by `(φ, φInv)`. -/
def quasiArithMean (φ φInv : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φInv ((φ x + φ y) / 2)

/-- Midpoint-closed image condition for a quasi-arithmetic generator `(φ, φInv)` on domain `I`. -/
structure QuasiArithSpec (I J : Set ℝ) (φ φInv : ℝ → ℝ) : Prop where
  mapsTo : ∀ x ∈ I, φ x ∈ J
  mapsBack : ∀ y ∈ J, φInv y ∈ I
  left_inv : ∀ x ∈ I, φInv (φ x) = x
  right_inv : ∀ y ∈ J, φ (φInv y) = y
  mid_closed : ∀ y₁ ∈ J, ∀ y₂ ∈ J, (y₁ + y₂) / 2 ∈ J

/-- Helper: `dyadicSum φ t` lies in `J` whenever all leaves lie in `I`. -/
theorem dyadicSum_mem_J {I J : Set ℝ} {φ φInv : ℝ → ℝ} (hspec : QuasiArithSpec I J φ φInv)
    {t : BinTree ℝ} (ht : t.AllLeaves (· ∈ I)) :
    t.dyadicSum φ ∈ J := by
  induction t with
  | leaf x =>
    rw [BinTree.dyadicSum_leaf]; exact hspec.mapsTo x ht
  | node l r ihl ihr =>
    rw [BinTree.dyadicSum_node]
    exact hspec.mid_closed _ (ihl ht.1) _ (ihr ht.2)

/-- **THEOREM 1A (`quasiArith_tree_eval`)** (`M1`):
    Evaluating any rooted full binary tree `t` with a quasi-arithmetic mean `M_φ` equals
    `φ⁻¹(∑_{v leaf} 2^{-depth(v)} φ(x_v))`. -/
theorem quasiArith_tree_eval {I J : Set ℝ} {φ φInv : ℝ → ℝ} (hspec : QuasiArithSpec I J φ φInv)
    {t : BinTree ℝ} (ht : t.AllLeaves (· ∈ I)) :
    t.evalTree (quasiArithMean φ φInv) = φInv (t.dyadicSum φ) := by
  induction t with
  | leaf x =>
    rw [BinTree.evalTree, BinTree.dyadicSum_leaf]
    exact (hspec.left_inv x ht).symm
  | node l r ihl ihr =>
    rw [BinTree.evalTree, ihl ht.1, ihr ht.2, quasiArithMean,
        hspec.right_inv _ (dyadicSum_mem_J hspec ht.1),
        hspec.right_inv _ (dyadicSum_mem_J hspec ht.2), BinTree.dyadicSum_node]

/-- **Balanced-Seeding Invariance (`quasiArith_balanced_invariant`)** (`M1`):
    Any two depth-`k` balanced binary trees whose leaves are permutations of one another
    produce the exact same quasi-arithmetic aggregate. -/
theorem quasiArith_balanced_invariant {I J : Set ℝ} {φ φInv : ℝ → ℝ}
    (hspec : QuasiArithSpec I J φ φInv) {k : ℕ} {t₁ t₂ : BinTree ℝ}
    (hb₁ : t₁.IsBalanced k) (hb₂ : t₂.IsBalanced k)
    (ht₁ : t₁.AllLeaves (· ∈ I)) (ht₂ : t₂.AllLeaves (· ∈ I))
    (hperm : t₁.leaves.Perm t₂.leaves) :
    t₁.evalTree (quasiArithMean φ φInv) = t₂.evalTree (quasiArithMean φ φInv) := by
  rw [quasiArith_tree_eval hspec ht₁, quasiArith_tree_eval hspec ht₂,
      BinTree.dyadicSum_of_isBalanced φ hb₁, BinTree.dyadicSum_of_isBalanced φ hb₂,
      (hperm.map φ).sum_eq]

/-- Linear maximal caterpillar functional on a nonempty list (largest tail element closest to root):
    `catMaxLin [y] = y`, `catMaxLin (xs ++ [z]) = (catMaxLin xs + z) / 2`. -/
def catMaxLin : List ℝ → ℝ
  | [] => 0
  | x :: xs => xs.foldl (fun acc y => (acc + y) / 2) x

/-- Linear minimal caterpillar functional on a nonempty list (smallest head element closest to root). -/
def catMinLin : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: y :: rest => (x + catMinLin (y :: rest)) / 2

/-- Maximal caterpillar tree built from a nonempty list `x :: xs` (last element closest to root). -/
def catMaxTree : (x : ℝ) → List ℝ → BinTree ℝ
  | x, [] => .leaf x
  | x, y :: rest => rest.foldl (fun t z => .node t (.leaf z)) (.node (.leaf x) (.leaf y))

/-- Minimal caterpillar tree built from a nonempty list `x :: xs` (first element closest to root). -/
def catMinTree : (x : ℝ) → List ℝ → BinTree ℝ
  | x, [] => .leaf x
  | x, y :: rest => .node (.leaf x) (catMinTree y rest)

theorem exists_append_singleton_of_ne_nil {α : Type*} {L : List α} (hL : L ≠ []) :
    ∃ L' : List α, ∃ z : α, L = L' ++ [z] := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨L', z, h⟩ := ih (by simp)
      exact ⟨a :: L', z, by simp [h]⟩

theorem catMaxLin_append_singleton (xs : List ℝ) (hxs : xs ≠ []) (z : ℝ) :
    catMaxLin (xs ++ [z]) = (catMaxLin xs + z) / 2 := by
  cases xs with
  | nil => contradiction
  | cons a as => simp [catMaxLin, List.foldl_append]

theorem catMaxLin_le_of_forall_le {xs : List ℝ} (hxs : xs ≠ []) {M : ℝ}
    (hM : ∀ y ∈ xs, y ≤ M) : catMaxLin xs ≤ M := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    have hfold : ∀ (L : List ℝ) (acc : ℝ), acc ≤ M → (∀ y ∈ L, y ≤ M) →
        L.foldl (fun u v => (u + v) / 2) acc ≤ M := by
      intro L
      induction L with
      | nil => intro acc h _; exact h
      | cons y ys ih =>
        intro acc hacc hL
        simp only [List.foldl_cons]
        apply ih
        · have hy : y ≤ M := hL y (by simp)
          linarith
        · intro z hz; exact hL z (by simp [hz])
    exact hfold as a (hM a (by simp)) (fun y hy => hM y (by simp [hy]))

theorem catMaxLin_dyadicSum (f : ℝ → ℝ) (x : ℝ) (xs : List ℝ) :
    (catMaxTree x xs).dyadicSum f = catMaxLin ((x :: xs).map f) := by
  cases xs with
  | nil => simp [catMaxTree, catMaxLin, BinTree.dyadicSum_leaf]
  | cons y rest =>
    have hgen : ∀ (L : List ℝ) (t : BinTree ℝ),
        (L.foldl (fun acc z => BinTree.node acc (.leaf z)) t).dyadicSum f =
        (L.map f).foldl (fun acc w => (acc + w) / 2) (t.dyadicSum f) := by
      intro L
      induction L with
      | nil => intro t; rfl
      | cons z zs ih =>
        intro t
        simp only [List.foldl_cons, List.map_cons, ih, BinTree.dyadicSum_node, BinTree.dyadicSum_leaf]
    simp only [catMaxTree, catMaxLin, List.map_cons, List.foldl_cons]
    rw [hgen rest (.node (.leaf x) (.leaf y)), BinTree.dyadicSum_node,
        BinTree.dyadicSum_leaf, BinTree.dyadicSum_leaf]

theorem catMinLin_dyadicSum (f : ℝ → ℝ) (x : ℝ) (xs : List ℝ) :
    (catMinTree x xs).dyadicSum f = catMinLin ((x :: xs).map f) := by
  induction xs generalizing x with
  | nil => simp [catMinTree, catMinLin, BinTree.dyadicSum_leaf]
  | cons y rest ih =>
    simp only [catMinTree, catMinLin, List.map_cons, BinTree.dyadicSum_node, BinTree.dyadicSum_leaf, ih]

theorem catMaxLin_neg_reverse (ys : List ℝ) :
    catMaxLin (ys.reverse.map (fun u => -u)) = -catMinLin ys := by
  induction ys with
  | nil => simp [catMaxLin, catMinLin]
  | cons a rest ih =>
    cases rest with
    | nil => simp [catMaxLin, catMinLin]
    | cons b bs =>
      have hne : ((b :: bs).reverse.map (fun u => -u)) ≠ [] := by simp
      have hrev : (a :: b :: bs).reverse.map (fun u => -u) =
          ((b :: bs).reverse.map (fun u => -u)) ++ [-a] := by
        simp [List.reverse_cons]
      rw [hrev, catMaxLin_append_singleton _ hne (-a), ih]
      simp only [catMinLin]
      ring

/-- Core structural merge lemma: splitting a sorted ascending list `ys` into two nonempty
    sorted ascending sublists `yl, yr` (whose concatenation is a permutation of `ys`)
    satisfies `(catMaxLin yl + catMaxLin yr) / 2 ≤ catMaxLin ys`. -/
theorem catMaxLin_split_le : ∀ (n : ℕ) (ys yl yr : List ℝ),
    ys.length = n →
    yl ≠ [] → yr ≠ [] →
    ys.Pairwise (· ≤ ·) → yl.Pairwise (· ≤ ·) → yr.Pairwise (· ≤ ·) →
    (yl ++ yr).Perm ys →
    (catMaxLin yl + catMaxLin yr) / 2 ≤ catMaxLin ys := by
  intro n
  induction n with
  | zero =>
    intro ys yl yr hlen hyl _ _ _ _ hperm
    have : (yl ++ yr).length = 0 := hperm.length_eq.trans hlen
    simp at this
    exact absurd this.1 hyl
  | succ n ih =>
    intro ys yl yr hlen hyl hyr hys hyls hyrs hperm
    have hys_ne : ys ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨ys', z, rfl⟩ := exists_append_singleton_of_ne_nil hys_ne
    have hlen' : ys'.length = n := by simp at hlen; omega
    have hz_mem : z ∈ yl ++ yr := hperm.mem_iff.mpr (by simp)
    have hys'_sorted : ys'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hys).1
    have hys'_le_z : ∀ u ∈ ys', u ≤ z := fun u hu => (List.pairwise_append.mp hys).2.2 u hu z (by simp)
    have hall_le_z : ∀ u ∈ ys' ++ [z], u ≤ z := by
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hys'_le_z u hu
      · exact le_refl _
    have hright : ∀ (a b : List ℝ), a ≠ [] → b ≠ [] →
        a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
        (a ++ b).Perm (ys' ++ [z]) → z ∈ b →
        (catMaxLin a + catMaxLin b) / 2 ≤ catMaxLin (ys' ++ [z]) := by
      intro a b ha hb has hbs hp hzb
      obtain ⟨b', w, rfl⟩ := exists_append_singleton_of_ne_nil hb
      have hw_ge : ∀ u ∈ b', u ≤ w := fun u hu => (List.pairwise_append.mp hbs).2.2 u hu w (by simp)
      have hw_le_z : w ≤ z := hall_le_z w (hp.mem_iff.mp (by simp))
      have hz_le_w : z ≤ w := by
        simp only [List.mem_append, List.mem_singleton] at hzb
        rcases hzb with hzb | rfl
        · exact hw_ge z hzb
        · exact le_refl _
      have hwz : w = z := le_antisymm hw_le_z hz_le_w
      rw [hwz] at hbs hp ⊢
      have hp' : (a ++ b').Perm ys' := by
        have h1 : ((a ++ b') ++ [z]).Perm (ys' ++ [z]) := by simpa [List.append_assoc] using hp
        exact (List.perm_append_right_iff [z]).mp h1
      have hys'_ne : ys' ≠ [] := by
        intro h0; rw [h0] at hp'
        have : (a ++ b').length = 0 := hp'.length_eq
        simp at this; exact ha this.1
      rw [catMaxLin_append_singleton ys' hys'_ne z]
      by_cases hb' : b' = []
      · subst hb'
        have ha_eq : a = ys' := List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          has hys'_sorted (by simpa using hp')
        subst ha_eq
        simp [catMaxLin]
      · have hb's : b'.Pairwise (· ≤ ·) := (List.pairwise_append.mp hbs).1
        have hrec := ih ys' a b' hlen' ha hb' hys'_sorted has hb's hp'
        have ha_le : catMaxLin a ≤ z :=
          catMaxLin_le_of_forall_le ha (fun u hu => hall_le_z u (hp.mem_iff.mp (by simp [hu])))
        rw [catMaxLin_append_singleton b' hb' z]
        linarith
    rcases List.mem_append.mp hz_mem with hzl | hzr
    · have hp_swap : (yr ++ yl).Perm (ys' ++ [z]) := (List.perm_append_comm).trans hperm
      have h := hright yr yl hyr hyl hyrs hyls hp_swap hzl
      linarith
    · exact hright yl yr hyl hyr hyls hyrs hperm hzr

/-- Any rooted full binary tree `t` satisfies `dyadicSum id t ≤ catMaxLin ys` where `ys` is
    the ascending sort of `t.leaves`. -/
theorem dyadicSum_le_catMaxLin (t : BinTree ℝ) (ys : List ℝ)
    (hys : ys.Pairwise (· ≤ ·)) (hperm : t.leaves.Perm ys) :
    t.dyadicSum id ≤ catMaxLin ys := by
  induction t generalizing ys with
  | leaf x =>
    have heq : ys = [x] := List.Perm.eq_singleton hperm.symm
    subst heq
    simp [BinTree.dyadicSum_leaf, catMaxLin]
  | node l r ihl ihr =>
    let yl := l.leaves.insertionSort (· ≤ ·)
    let yr := r.leaves.insertionSort (· ≤ ·)
    have hpl : l.leaves.Perm yl := (List.perm_insertionSort (· ≤ ·) l.leaves).symm
    have hpr : r.leaves.Perm yr := (List.perm_insertionSort (· ≤ ·) r.leaves).symm
    have hsl : yl.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) l.leaves
    have hsr : yr.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) r.leaves
    have hne_l : yl ≠ [] := fun h => l.leaves_nonempty (List.Perm.nil_eq (h ▸ hpl.symm) |>.symm)
    have hne_r : yr ≠ [] := fun h => r.leaves_nonempty (List.Perm.nil_eq (h ▸ hpr.symm) |>.symm)
    have hmerge : (yl ++ yr).Perm ys := (hpl.symm.append hpr.symm).trans hperm
    rw [BinTree.dyadicSum_node]
    have h1 := ihl yl hsl hpl
    have h2 := ihr yr hsr hpr
    have h3 := catMaxLin_split_le ys.length ys yl yr rfl hne_l hne_r hys hsl hsr hmerge
    linarith

/-- Dual lower bound: `catMinLin ys ≤ t.dyadicSum id` for sorted `ys` permuting `t.leaves`. -/
theorem catMinLin_le_dyadicSum (t : BinTree ℝ) (ys : List ℝ)
    (hys : ys.Pairwise (· ≤ ·)) (hperm : t.leaves.Perm ys) :
    catMinLin ys ≤ t.dyadicSum id := by
  let negTree : BinTree ℝ → BinTree ℝ := fun u =>
    BinTree.rec (fun x => .leaf (-x)) (fun _ _ il ir => .node il ir) u
  have hleaves : ∀ u : BinTree ℝ, (negTree u).leaves = u.leaves.map (fun x => -x) := by
    intro u; induction u with
    | leaf x => rfl
    | node l r ihl ihr => simp [negTree, BinTree.leaves, ihl, ihr]
  have hsum : ∀ u : BinTree ℝ, (negTree u).dyadicSum id = -(u.dyadicSum id) := by
    intro u; induction u with
    | leaf x => simp [negTree, BinTree.dyadicSum_leaf]
    | node l r ihl ihr => simp [negTree, BinTree.dyadicSum_node, ihl, ihr]; ring
  have hrev_sorted : (ys.reverse.map (fun u => -u)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hys.imp (fun h => neg_le_neg h)
  have hrev_perm : (negTree t).leaves.Perm (ys.reverse.map (fun u => -u)) := by
    rw [hleaves]
    exact (hperm.trans (List.reverse_perm ys).symm).map (fun u => -u)
  have hup := dyadicSum_le_catMaxLin (negTree t) (ys.reverse.map (fun u => -u)) hrev_sorted hrev_perm
  rw [hsum, catMaxLin_neg_reverse] at hup
  linarith

/-- **THEOREM 1B (`quasiArith_caterpillar_extremal`)** (`M1`):
    For any strictly increasing quasi-arithmetic mean `M_φ`, any sorted ascending list `x :: xs`
    in `I`, and ANY rooted full binary tree `t` whose leaves permute `x :: xs`,
    the minimal and maximal caterpillars bound `t` globally:
    `evalTree M_φ (catMinTree x xs) ≤ evalTree M_φ t ≤ evalTree M_φ (catMaxTree x xs)`. -/
theorem quasiArith_caterpillar_extremal {I J : Set ℝ} {φ φInv : ℝ → ℝ}
    (hspec : QuasiArithSpec I J φ φInv)
    (hφ_mono : MonotoneOn φ I) (hφInv_mono : MonotoneOn φInv J)
    {x : ℝ} {xs : List ℝ} (hsorted : (x :: xs).Pairwise (· ≤ ·))
    (hI : ∀ a ∈ x :: xs, a ∈ I)
    {t : BinTree ℝ} (hperm : t.leaves.Perm (x :: xs)) :
    (catMinTree x xs).evalTree (quasiArithMean φ φInv) ≤ t.evalTree (quasiArithMean φ φInv) ∧
    t.evalTree (quasiArithMean φ φInv) ≤ (catMaxTree x xs).evalTree (quasiArithMean φ φInv) := by
  have hall_of_leaves : ∀ u : BinTree ℝ, (∀ a ∈ u.leaves, a ∈ I) → u.AllLeaves (· ∈ I) := by
    intro u
    induction u with
    | leaf a => intro h; exact h a (by simp [BinTree.leaves])
    | node l r ihl ihr =>
      intro h
      exact ⟨ihl (fun a ha => h a (by simp [BinTree.leaves, ha])),
             ihr (fun a ha => h a (by simp [BinTree.leaves, ha]))⟩
  have hmin_leaves : ∀ a xs', (catMinTree a xs').leaves = a :: xs' := by
    intro a xs'; induction xs' generalizing a with
    | nil => rfl
    | cons b bs ih => simp [catMinTree, BinTree.leaves, ih]
  have hmax_leaves : ∀ a xs', (catMaxTree a xs').leaves = a :: xs' := by
    intro a xs'
    cases xs' with
    | nil => rfl
    | cons b bs =>
      have hgen : ∀ (L : List ℝ) (u : BinTree ℝ),
          (L.foldl (fun acc z => BinTree.node acc (.leaf z)) u).leaves = u.leaves ++ L := by
        intro L; induction L with
        | nil => intro u; simp
        | cons z zs ih => intro u; simp [List.foldl_cons, ih, BinTree.leaves]
      simp [catMaxTree, hgen, BinTree.leaves]
  have htI : t.AllLeaves (· ∈ I) := hall_of_leaves t (fun a ha => hI a (hperm.mem_iff.mp ha))
  have hminI : (catMinTree x xs).AllLeaves (· ∈ I) :=
    hall_of_leaves _ (fun a ha => hI a (by rwa [hmin_leaves] at ha))
  have hmaxI : (catMaxTree x xs).AllLeaves (· ∈ I) :=
    hall_of_leaves _ (fun a ha => hI a (by rwa [hmax_leaves] at ha))
  let mapTree : BinTree ℝ → BinTree ℝ := fun u =>
    BinTree.rec (fun a => .leaf (φ a)) (fun _ _ il ir => .node il ir) u
  have hmap_leaves : ∀ u : BinTree ℝ, (mapTree u).leaves = u.leaves.map φ := by
    intro u; induction u with
    | leaf a => rfl
    | node l r ihl ihr => simp [mapTree, BinTree.leaves, ihl, ihr]
  have hmap_sum : ∀ u : BinTree ℝ, (mapTree u).dyadicSum id = u.dyadicSum φ := by
    intro u; induction u with
    | leaf a => simp [mapTree, BinTree.dyadicSum_leaf]
    | node l r ihl ihr => simp [mapTree, BinTree.dyadicSum_node, ihl, ihr]
  have hφ_sorted : ((x :: xs).map φ).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => hφ_mono (hI a ha) (hI b hb) hab) hsorted
  have hmap_perm : (mapTree t).leaves.Perm ((x :: xs).map φ) := by
    rw [hmap_leaves]; exact hperm.map φ
  have hlo : catMinLin ((x :: xs).map φ) ≤ t.dyadicSum φ := by
    rw [← hmap_sum]; exact catMinLin_le_dyadicSum (mapTree t) _ hφ_sorted hmap_perm
  have hhi : t.dyadicSum φ ≤ catMaxLin ((x :: xs).map φ) := by
    rw [← hmap_sum]; exact dyadicSum_le_catMaxLin (mapTree t) _ hφ_sorted hmap_perm
  rw [quasiArith_tree_eval hspec hminI, quasiArith_tree_eval hspec htI,
      quasiArith_tree_eval hspec hmaxI]
  constructor
  · apply hφInv_mono (dyadicSum_mem_J hspec hminI) (dyadicSum_mem_J hspec htI)
    rwa [catMinLin_dyadicSum]
  · apply hφInv_mono (dyadicSum_mem_J hspec htI) (dyadicSum_mem_J hspec hmaxI)
    rwa [catMaxLin_dyadicSum]

/-! ============================================================================
    SECTION 2: FOUR-LEAF BRACKET PAIRINGS & UNIVERSAL HOMOGENEITY LAW (`M2`)
    ============================================================================ -/

/-- Assortative (adjacent) 4-leaf balanced bracket: `M(M(x₁, x₂), M(x₃, x₄))`. -/
def bAdj (M : ℝ → ℝ → ℝ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ := M (M x₁ x₂) (M x₃ x₄)

/-- Interleaved 4-leaf balanced bracket: `M(M(x₁, x₃), M(x₂, x₄))`. -/
def bInt (M : ℝ → ℝ → ℝ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ := M (M x₁ x₃) (M x₂ x₄)

/-- Polarized (high-low) 4-leaf balanced bracket: `M(M(x₁, x₄), M(x₂, x₃))`. -/
def bPol (M : ℝ → ℝ → ℝ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ := M (M x₁ x₄) (M x₂ x₃)

/-- Maximal 4-leaf monotone caterpillar: `M(M(M(x₁, x₂), x₃), x₄)`. -/
def catMax4 (M : ℝ → ℝ → ℝ) (x₁ x₂ x₃ x₄ : ℝ) : ℝ := M (M (M x₁ x₂) x₃) x₄

/-- **THEOREM 2 (`homogeneous_geom_proportion_adj_eq_int`)** (`M2`):
    For EVERY positive-homogeneous degree-1 binary mean `M` on `(0, ∞)` (even without symmetry!),
    whenever `x₁ * x₄ = x₂ * x₃` with `x₁, x₂, x₃, x₄ > 0`, we have `bAdj M x = bInt M x`. -/
theorem homogeneous_geom_proportion_adj_eq_int (M : ℝ → ℝ → ℝ)
    (hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < M x y)
    (hhom : ∀ {t x y : ℝ}, 0 < t → 0 < x → 0 < y → M (t * x) (t * y) = t * M x y)
    {x₁ x₂ x₃ x₄ : ℝ} (h1 : 0 < x₁) (h2 : 0 < x₂) (h3 : 0 < x₃) (_h4 : 0 < x₄)
    (hgp : x₁ * x₄ = x₂ * x₃) :
    bAdj M x₁ x₂ x₃ x₄ = bInt M x₁ x₂ x₃ x₄ := by
  set s := x₂ / x₁
  set t := x₃ / x₁
  have hs : 0 < s := div_pos h2 h1
  have ht : 0 < t := div_pos h3 h1
  have hx2 : x₂ = s * x₁ := by simp [s, div_mul_cancel₀ _ h1.ne']
  have hx3 : x₃ = t * x₁ := by simp [t, div_mul_cancel₀ _ h1.ne']
  have hx4_1 : x₄ = t * x₂ := by
    have : t * x₂ = (x₃ * x₂) / x₁ := by simp [t, div_mul_eq_mul_div]
    rw [this, mul_comm x₃ x₂, ← hgp, mul_div_cancel_left₀ _ h1.ne']
  have hx4_2 : x₄ = s * x₃ := by
    have : s * x₃ = (x₂ * x₃) / x₁ := by simp [s, div_mul_eq_mul_div]
    rw [this, ← hgp, mul_div_cancel_left₀ _ h1.ne']
  have h12 : M x₁ x₂ = x₁ * M 1 s := by
    have h := hhom h1 one_pos hs
    rw [mul_one, show x₁ * s = x₂ by rw [hx2]; ring] at h
    exact h
  have h13 : M x₁ x₃ = x₁ * M 1 t := by
    have h := hhom h1 one_pos ht
    rw [mul_one, show x₁ * t = x₃ by rw [hx3]; ring] at h
    exact h
  have h34 : M x₃ x₄ = t * M x₁ x₂ := by
    rw [hx3, hx4_1]; exact hhom ht h1 h2
  have h24 : M x₂ x₄ = s * M x₁ x₃ := by
    rw [hx2, hx4_2]; exact hhom hs h1 h3
  unfold bAdj bInt
  rw [h34, h24]
  have hL : M (M x₁ x₂) (t * M x₁ x₂) = M x₁ x₂ * M 1 t := by
    have h := hhom (hpos h1 h2) one_pos ht
    simpa [mul_comm t] using h
  have hR : M (M x₁ x₃) (s * M x₁ x₃) = M x₁ x₃ * M 1 s := by
    have h := hhom (hpos h1 h3) one_pos hs
    simpa [mul_comm s] using h
  rw [hL, hR, h12, h13]
  ring

/-! ============================================================================
    SECTION 3: FOURTH-ORDER BISYMMETRY CURVATURE `B(M) = 8 c₂³ + 3 c₄` (`M3`)
    ============================================================================ -/

/-- Shared asymptotic helper: `ε^(m+k) = O(ε^m)` near `0`. -/
theorem isBigO_pow_add (m k : ℕ) : (fun ε : ℝ => ε ^ (m + k)) =O[𝓝 0] (fun ε => ε ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  simp only [Real.norm_eq_abs, one_mul, pow_add, abs_mul, abs_pow]
  have hk : |ε| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hε.le
  nlinarith [pow_nonneg (abs_nonneg ε) m]

/-- Shared asymptotic helper: `ε^(m+1+k) = o(ε^m)` near `0`. -/
theorem isLittleO_pow_succ_add (m k : ℕ) :
    (fun ε : ℝ => ε ^ (m + 1 + k)) =o[𝓝 0] (fun ε => ε ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hlt1 : |ε| < 1 := lt_of_lt_of_le hε (min_le_left _ _)
  have hltc : |ε| < c := lt_of_lt_of_le hε (min_le_right _ _)
  simp only [Real.norm_eq_abs, pow_add, pow_one, abs_mul, abs_pow]
  have hk : |ε| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hlt1.le
  have hm : 0 ≤ |ε| ^ m := pow_nonneg (abs_nonneg ε) m
  have h1 : |ε| ^ m * |ε| * |ε| ^ k ≤ |ε| ^ m * |ε| :=
    mul_le_of_le_one_right (mul_nonneg hm (abs_nonneg ε)) hk
  have h2 : |ε| ^ m * |ε| ≤ c * |ε| ^ m := by nlinarith
  linarith

/-- Right-scaling helper for `IsBigO` on `ℝ`: if `f =O g`, then `(fun x => f x * c) =O g`. -/
theorem isBigO_mul_const {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =O[l] g) (c : ℝ) :
    (fun x => f x * c) =O[l] g := by
  simpa only [mul_comm] using h.const_mul_left c

/-- Right-scaling helper for `IsLittleO` on `ℝ`: if `f =o g`, then `(fun x => f x * c) =o g`. -/
theorem isLittleO_mul_const {f g : ℝ → ℝ} {l : Filter ℝ} (h : f =o[l] g) (c : ℝ) :
    (fun x => f x * c) =o[l] g := by
  simpa only [mul_comm] using h.const_mul_left c

/-- The fourth-order bisymmetry curvature invariant `B(M) = 8 c₂³ + 3 c₄`. -/
def bisymCurvature (c₂ c₄ : ℝ) : ℝ := 8 * c₂ ^ 3 + 3 * c₄

/-- Log-domain representation of a symmetric degree-1 homogeneous mean with profile `h`:
    `logMeanFromProfile h a b = (a + b) / 2 + h (a - b)`. -/
def logMeanFromProfile (h : ℝ → ℝ) (a b : ℝ) : ℝ := (a + b) / 2 + h (a - b)

/-- Degree-`≤ 5` core polynomial of `bAdj m (ε u₁) (ε u₂) (ε u₃) (ε u₄)` for `p(t) = c₂ t² + c₄ t⁴`. -/
def bracketCorePoly (c₂ c₄ u₁ u₂ u₃ u₄ ε : ℝ) : ℝ :=
  let s := (u₁ + u₂ - u₃ - u₄) / 2
  let p := c₂ * ((u₁ - u₂) ^ 2 - (u₃ - u₄) ^ 2)
  let q := c₄ * ((u₁ - u₂) ^ 4 - (u₃ - u₄) ^ 4)
  (u₁ + u₂ + u₃ + u₄) / 4 * ε +
  ((c₂ * ((u₁ - u₂) ^ 2 + (u₃ - u₄) ^ 2)) / 2 + c₂ * s ^ 2) * ε ^ 2 +
  (2 * c₂ * s * p) * ε ^ 3 +
  ((c₄ * ((u₁ - u₂) ^ 4 + (u₃ - u₄) ^ 4)) / 2 + c₂ * p ^ 2 + c₄ * s ^ 4) * ε ^ 4 +
  (2 * c₂ * s * q + 4 * c₄ * s ^ 3 * p) * ε ^ 5

/-- **Exact Algebraic Order-`1,2,3,5` Cancellation & Order-`4` Bisymmetry Curvature Identity**:
    Both `adj - int` and `int - pol` cancel identically through orders `ε¹, ε², ε³, ε⁵`,
    leaving the exact order-`ε⁴` coefficient `-(1/2) * B(M) * (...)`! -/
theorem bracketCorePoly_exact_diffs (c₂ c₄ u₁ u₂ u₃ u₄ ε : ℝ) :
    (bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε - bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε =
      -(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₁) * (u₃ - u₂) * (u₁ + u₄ - u₂ - u₃) ^ 2 * ε ^ 4) ∧
    (bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε - bracketCorePoly c₂ c₄ u₁ u₄ u₂ u₃ ε =
      -(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₃) * (u₂ - u₁) * (u₃ + u₄ - u₁ - u₂) ^ 2 * ε ^ 4) := by
  constructor <;> (unfold bracketCorePoly bisymCurvature; ring)

/-- Remainder estimate (`o(ε⁴)`) for `bAdj (logMeanFromProfile h) - bracketCorePoly`. -/
theorem logMean_bracket_sub_core_isLittleO {h : ℝ → ℝ} {c₂ c₄ : ℝ}
    (hr : (fun t => h t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =o[𝓝 0] (fun t => t ^ 4))
    (u₁ u₂ u₃ u₄ : ℝ) :
    (fun ε =>
      bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) =o[𝓝 0] (fun ε => ε ^ 4) := by
  let r : ℝ → ℝ := fun t => h t - (c₂ * t ^ 2 + c₄ * t ^ 4)
  have hr_eq : ∀ t, h t = c₂ * t ^ 2 + c₄ * t ^ 4 + r t := fun t => by simp [r]
  have hr_scale : ∀ a : ℝ, (fun ε : ℝ => r (ε * a)) =o[𝓝 0] (fun ε => ε ^ 4) := by
    intro a
    have htend : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * a) := by fun_prop
      simpa using hc.tendsto 0
    have hcomp : (fun ε : ℝ => r (ε * a)) =o[𝓝 0] (fun ε => (ε * a) ^ 4) := hr.comp_tendsto htend
    have hpow : (fun ε : ℝ => (ε * a) ^ 4) =O[𝓝 0] (fun ε => ε ^ 4) := by
      have hEq : (fun ε : ℝ => (ε * a) ^ 4) = fun ε => ε ^ 4 * a ^ 4 := by ext ε; ring
      rw [hEq]; exact isBigO_mul_const (Asymptotics.isBigO_refl _ _) _
    exact hcomp.trans_isBigO hpow
  have hr12 := hr_scale (u₁ - u₂)
  have hr34 := hr_scale (u₃ - u₄)
  let s := (u₁ + u₂ - u₃ - u₄) / 2
  let p := c₂ * ((u₁ - u₂) ^ 2 - (u₃ - u₄) ^ 2)
  let q := c₄ * ((u₁ - u₂) ^ 4 - (u₃ - u₄) ^ 4)
  let Δ₀ : ℝ → ℝ := fun ε => ε * s + ε ^ 2 * p
  let ρ : ℝ → ℝ := fun ε => ε ^ 4 * q + (r (ε * (u₁ - u₂)) - r (ε * (u₃ - u₄)))
  let Δ : ℝ → ℝ := fun ε => Δ₀ ε + ρ ε
  have h1_2 : (fun ε : ℝ => ε ^ 2) =O[𝓝 0] (fun ε => ε) := by simpa using isBigO_pow_add 1 1
  have h1_4 : (fun ε : ℝ => ε ^ 4) =O[𝓝 0] (fun ε => ε) := by simpa using isBigO_pow_add 1 3
  have hΔ₀_O : Δ₀ =O[𝓝 0] (fun ε => ε) :=
    (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε) _) s).add (isBigO_mul_const h1_2 p)
  have hρ_O4 : ρ =O[𝓝 0] (fun ε => ε ^ 4) :=
    (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε ^ 4) _) q).add (hr12.sub hr34).isBigO
  have hΔ_O : Δ =O[𝓝 0] (fun ε => ε) := hΔ₀_O.add (hρ_O4.trans h1_4)
  have hΔ_tend : Tendsto Δ (𝓝 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
    exact hΔ_O.trans_tendsto hid
  have hrΔ : (fun ε => r (Δ ε)) =o[𝓝 0] (fun ε => ε ^ 4) :=
    (hr.comp_tendsto hΔ_tend).trans_isBigO (hΔ_O.pow 4)
  have ho4 : ∀ k : ℕ, (fun ε : ℝ => ε ^ (5 + k)) =o[𝓝 0] (fun ε => ε ^ 4) := fun k =>
    isLittleO_pow_succ_add 4 k
  have hρ_prod : (fun ε => Δ₀ ε * ρ ε) =o[𝓝 0] (fun ε => ε ^ 4) := by
    have hO5 : (fun ε => Δ₀ ε * ρ ε) =O[𝓝 0] (fun ε => ε ^ 5) := by
      convert hΔ₀_O.mul hρ_O4 using 1; ext ε; ring
    exact hO5.trans_isLittleO (by simpa using ho4 0)
  have hρ_sq : (fun ε => (ρ ε) ^ 2) =o[𝓝 0] (fun ε => ε ^ 4) := by
    have hO8 : (fun ε => (ρ ε) ^ 2) =O[𝓝 0] (fun ε => ε ^ 8) := by
      convert hρ_O4.pow 2 using 1; ext ε; ring
    exact hO8.trans_isLittleO (by simpa using ho4 3)
  have hΔ4_diff : (fun ε => (Δ ε) ^ 4 - (Δ₀ ε) ^ 4) =o[𝓝 0] (fun ε => ε ^ 4) := by
    have hEq : (fun ε => (Δ ε) ^ 4 - (Δ₀ ε) ^ 4) =
        fun ε => 4 * (Δ₀ ε ^ 3 * ρ ε) + 6 * (Δ₀ ε ^ 2 * ρ ε ^ 2) +
                 4 * (Δ₀ ε * ρ ε ^ 3) + ρ ε ^ 4 := by
      ext ε; simp only [Δ]; ring
    rw [hEq]
    have t1 : (fun ε => Δ₀ ε ^ 3 * ρ ε) =o[𝓝 0] (fun ε => ε ^ 4) := by
      have hO : (fun ε => Δ₀ ε ^ 3 * ρ ε) =O[𝓝 0] (fun ε => ε ^ 7) := by
        convert (hΔ₀_O.pow 3).mul hρ_O4 using 1; ext ε; ring
      exact hO.trans_isLittleO (by simpa using ho4 2)
    have t2 : (fun ε => Δ₀ ε ^ 2 * ρ ε ^ 2) =o[𝓝 0] (fun ε => ε ^ 4) := by
      have hO : (fun ε => Δ₀ ε ^ 2 * ρ ε ^ 2) =O[𝓝 0] (fun ε => ε ^ 10) := by
        convert (hΔ₀_O.pow 2).mul (hρ_O4.pow 2) using 1; ext ε; ring
      exact hO.trans_isLittleO (by simpa using ho4 5)
    have t3 : (fun ε => Δ₀ ε * ρ ε ^ 3) =o[𝓝 0] (fun ε => ε ^ 4) := by
      have hO : (fun ε => Δ₀ ε * ρ ε ^ 3) =O[𝓝 0] (fun ε => ε ^ 13) := by
        convert hΔ₀_O.mul (hρ_O4.pow 3) using 1; ext ε; ring
      exact hO.trans_isLittleO (by simpa using ho4 8)
    have t4 : (fun ε => ρ ε ^ 4) =o[𝓝 0] (fun ε => ε ^ 4) := by
      have hO : (fun ε => ρ ε ^ 4) =O[𝓝 0] (fun ε => ε ^ 16) := by
        convert hρ_O4.pow 4 using 1; ext ε; ring
      exact hO.trans_isLittleO (by simpa using ho4 11)
    exact (((t1.const_mul_left 4).add (t2.const_mul_left 6)).add (t3.const_mul_left 4)).add t4
  have hdecomp : ∀ ε,
      bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε =
      (r (ε * (u₁ - u₂)) + r (ε * (u₃ - u₄))) / 2 +
      r (Δ ε) +
      c₂ * (2 * (Δ₀ ε * ρ ε) + (ρ ε) ^ 2) +
      c₄ * ((Δ ε) ^ 4 - (Δ₀ ε) ^ 4) +
      (-2 * c₂ * s * q) * ε ^ 5 +
      (6 * c₄ * s ^ 2 * p ^ 2) * ε ^ 6 +
      (4 * c₄ * s * p ^ 3) * ε ^ 7 +
      (c₄ * p ^ 4) * ε ^ 8 := by
    intro ε
    have harg1 : ε * u₁ - ε * u₂ = ε * (u₁ - u₂) := by ring
    have harg2 : ε * u₃ - ε * u₄ = ε * (u₃ - u₄) := by ring
    have h3' : ((ε * u₁ + ε * u₂) / 2 + h (ε * (u₁ - u₂))) -
               ((ε * u₃ + ε * u₄) / 2 + h (ε * (u₃ - u₄))) = Δ ε := by
      rw [hr_eq (ε * (u₁ - u₂)), hr_eq (ε * (u₃ - u₄))]
      simp only [Δ, Δ₀, ρ, s, p, q]; ring
    simp only [bAdj, logMeanFromProfile]
    rw [harg1, harg2, h3', hr_eq (ε * (u₁ - u₂)), hr_eq (ε * (u₃ - u₄)), hr_eq (Δ ε)]
    have hΔsq : (Δ ε) ^ 2 = (Δ₀ ε) ^ 2 + 2 * (Δ₀ ε * ρ ε) + (ρ ε) ^ 2 := by simp only [Δ]; ring
    rw [hΔsq]
    simp only [bracketCorePoly, Δ₀, s, p, q]
    ring
  rw [show (fun ε => bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) = _ from funext hdecomp]
  have ha1 : (fun ε => (r (ε * (u₁ - u₂)) + r (ε * (u₃ - u₄))) / 2) =o[𝓝 0] (fun ε => ε ^ 4) := by
    simpa [div_eq_mul_inv] using isLittleO_mul_const (hr12.add hr34) (2 : ℝ)⁻¹
  have ha2 : (fun ε => c₂ * (2 * (Δ₀ ε * ρ ε) + (ρ ε) ^ 2)) =o[𝓝 0] (fun ε => ε ^ 4) :=
    ((hρ_prod.const_mul_left 2).add hρ_sq).const_mul_left c₂
  have ha3 : (fun ε => c₄ * ((Δ ε) ^ 4 - (Δ₀ ε) ^ 4)) =o[𝓝 0] (fun ε => ε ^ 4) :=
    hΔ4_diff.const_mul_left c₄
  have ho5 : (fun ε : ℝ => ε ^ 5) =o[𝓝 0] (fun ε => ε ^ 4) := by simpa using ho4 0
  have ho6 : (fun ε : ℝ => ε ^ 6) =o[𝓝 0] (fun ε => ε ^ 4) := by simpa using ho4 1
  have ho7 : (fun ε : ℝ => ε ^ 7) =o[𝓝 0] (fun ε => ε ^ 4) := by simpa using ho4 2
  have ho8 : (fun ε : ℝ => ε ^ 8) =o[𝓝 0] (fun ε => ε ^ 4) := by simpa using ho4 3
  exact ((((((ha1.add hrΔ).add ha2).add ha3).add
    (ho5.const_mul_left _)).add
    (ho6.const_mul_left _)).add
    (ho7.const_mul_left _)).add
    (ho8.const_mul_left _)

/-- Sharp `O(ε⁶)` remainder estimate when `h(t) = c₂ t² + c₄ t⁴ + O(t⁶)`. -/
theorem logMean_bracket_sub_core_isBigO6 {h : ℝ → ℝ} {c₂ c₄ : ℝ}
    (hr : (fun t => h t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6))
    (u₁ u₂ u₃ u₄ : ℝ) :
    (fun ε =>
      bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) =O[𝓝 0] (fun ε => ε ^ 6) := by
  let r : ℝ → ℝ := fun t => h t - (c₂ * t ^ 2 + c₄ * t ^ 4)
  have hr_eq : ∀ t, h t = c₂ * t ^ 2 + c₄ * t ^ 4 + r t := fun t => by simp [r]
  have hr_scale : ∀ a : ℝ, (fun ε : ℝ => r (ε * a)) =O[𝓝 0] (fun ε => ε ^ 6) := by
    intro a
    have htend : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * a) := by fun_prop
      simpa using hc.tendsto 0
    have hcomp : (fun ε : ℝ => r (ε * a)) =O[𝓝 0] (fun ε => (ε * a) ^ 6) := hr.comp_tendsto htend
    have hpow : (fun ε : ℝ => (ε * a) ^ 6) =O[𝓝 0] (fun ε => ε ^ 6) := by
      have hEq : (fun ε : ℝ => (ε * a) ^ 6) = fun ε => ε ^ 6 * a ^ 6 := by ext ε; ring
      rw [hEq]; exact isBigO_mul_const (Asymptotics.isBigO_refl _ _) _
    exact hcomp.trans hpow
  have hr12 := hr_scale (u₁ - u₂)
  have hr34 := hr_scale (u₃ - u₄)
  let s := (u₁ + u₂ - u₃ - u₄) / 2
  let p := c₂ * ((u₁ - u₂) ^ 2 - (u₃ - u₄) ^ 2)
  let q := c₄ * ((u₁ - u₂) ^ 4 - (u₃ - u₄) ^ 4)
  let Δ₀ : ℝ → ℝ := fun ε => ε * s + ε ^ 2 * p
  let ρ_rem : ℝ → ℝ := fun ε => r (ε * (u₁ - u₂)) - r (ε * (u₃ - u₄))
  let ρ : ℝ → ℝ := fun ε => ε ^ 4 * q + ρ_rem ε
  let Δ : ℝ → ℝ := fun ε => Δ₀ ε + ρ ε
  have h1_2 : (fun ε : ℝ => ε ^ 2) =O[𝓝 0] (fun ε => ε) := by simpa using isBigO_pow_add 1 1
  have h1_4 : (fun ε : ℝ => ε ^ 4) =O[𝓝 0] (fun ε => ε) := by simpa using isBigO_pow_add 1 3
  have h4_6 : (fun ε : ℝ => ε ^ 6) =O[𝓝 0] (fun ε => ε ^ 4) := by simpa using isBigO_pow_add 4 2
  have h6_7 : (fun ε : ℝ => ε ^ 7) =O[𝓝 0] (fun ε => ε ^ 6) := by simpa using isBigO_pow_add 6 1
  have h6_8 : (fun ε : ℝ => ε ^ 8) =O[𝓝 0] (fun ε => ε ^ 6) := by simpa using isBigO_pow_add 6 2
  have hΔ₀_O : Δ₀ =O[𝓝 0] (fun ε => ε) :=
    (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε) _) s).add (isBigO_mul_const h1_2 p)
  have hρ_rem_O6 : ρ_rem =O[𝓝 0] (fun ε => ε ^ 6) := hr12.sub hr34
  have hρ_O4 : ρ =O[𝓝 0] (fun ε => ε ^ 4) :=
    (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε ^ 4) _) q).add (hρ_rem_O6.trans h4_6)
  have hΔ_O : Δ =O[𝓝 0] (fun ε => ε) := hΔ₀_O.add (hρ_O4.trans h1_4)
  have hΔ_tend : Tendsto Δ (𝓝 0) (𝓝 0) := hΔ_O.trans_tendsto tendsto_id
  have hrΔ : (fun ε => r (Δ ε)) =O[𝓝 0] (fun ε => ε ^ 6) :=
    (hr.comp_tendsto hΔ_tend).trans (hΔ_O.pow 6)
  have hdecomp : ∀ ε,
      bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε =
      (r (ε * (u₁ - u₂)) + r (ε * (u₃ - u₄))) / 2 +
      r (Δ ε) +
      c₂ * (2 * (ε * s * ρ_rem ε) + 2 * (ε ^ 2 * p * ρ ε) + (ρ ε) ^ 2) +
      c₄ * (4 * (Δ₀ ε ^ 3 * ρ ε) + 6 * (Δ₀ ε ^ 2 * ρ ε ^ 2) + 4 * (Δ₀ ε * ρ ε ^ 3) + ρ ε ^ 4) +
      (6 * c₄ * s ^ 2 * p ^ 2) * ε ^ 6 +
      (4 * c₄ * s * p ^ 3) * ε ^ 7 +
      (c₄ * p ^ 4) * ε ^ 8 := by
    intro ε
    have harg1 : ε * u₁ - ε * u₂ = ε * (u₁ - u₂) := by ring
    have harg2 : ε * u₃ - ε * u₄ = ε * (u₃ - u₄) := by ring
    have h3' : ((ε * u₁ + ε * u₂) / 2 + h (ε * (u₁ - u₂))) -
               ((ε * u₃ + ε * u₄) / 2 + h (ε * (u₃ - u₄))) = Δ ε := by
      rw [hr_eq (ε * (u₁ - u₂)), hr_eq (ε * (u₃ - u₄))]
      simp only [Δ, Δ₀, ρ, ρ_rem, s, p, q]; ring
    simp only [bAdj, logMeanFromProfile]
    rw [harg1, harg2, h3', hr_eq (ε * (u₁ - u₂)), hr_eq (ε * (u₃ - u₄)), hr_eq (Δ ε)]
    simp only [bracketCorePoly, Δ, Δ₀, ρ, ρ_rem, s, p, q]
    ring
  rw [show (fun ε => bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
      bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) = _ from funext hdecomp]
  have ha1 : (fun ε => (r (ε * (u₁ - u₂)) + r (ε * (u₃ - u₄))) / 2) =O[𝓝 0] (fun ε => ε ^ 6) := by
    simpa [div_eq_mul_inv] using isBigO_mul_const (hr12.add hr34) (2 : ℝ)⁻¹
  have hb1 : (fun ε => ε * s * ρ_rem ε) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO7 : (fun ε => ε * s * ρ_rem ε) =O[𝓝 0] (fun ε => ε ^ 7) := by
      convert (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε) _) s).mul hρ_rem_O6 using 1
      ext ε; ring
    exact hO7.trans h6_7
  have hb2 : (fun ε => ε ^ 2 * p * ρ ε) =O[𝓝 0] (fun ε => ε ^ 6) := by
    convert (isBigO_mul_const (Asymptotics.isBigO_refl (fun ε : ℝ => ε ^ 2) _) p).mul hρ_O4 using 1
    ext ε; ring
  have hb3 : (fun ε => (ρ ε) ^ 2) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO8 : (fun ε => (ρ ε) ^ 2) =O[𝓝 0] (fun ε => ε ^ 8) := by
      convert hρ_O4.pow 2 using 1; ext ε; ring
    exact hO8.trans h6_8
  have hc1 : (fun ε => Δ₀ ε ^ 3 * ρ ε) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO7 : (fun ε => Δ₀ ε ^ 3 * ρ ε) =O[𝓝 0] (fun ε => ε ^ 7) := by
      convert (hΔ₀_O.pow 3).mul hρ_O4 using 1; ext ε; ring
    exact hO7.trans h6_7
  have hc2 : (fun ε => Δ₀ ε ^ 2 * ρ ε ^ 2) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO10 : (fun ε => Δ₀ ε ^ 2 * ρ ε ^ 2) =O[𝓝 0] (fun ε => ε ^ 10) := by
      convert (hΔ₀_O.pow 2).mul (hρ_O4.pow 2) using 1; ext ε; ring
    exact hO10.trans (by simpa using isBigO_pow_add 6 4)
  have hc3 : (fun ε => Δ₀ ε * ρ ε ^ 3) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO13 : (fun ε => Δ₀ ε * ρ ε ^ 3) =O[𝓝 0] (fun ε => ε ^ 13) := by
      convert hΔ₀_O.mul (hρ_O4.pow 3) using 1; ext ε; ring
    exact hO13.trans (by simpa using isBigO_pow_add 6 7)
  have hc4 : (fun ε => ρ ε ^ 4) =O[𝓝 0] (fun ε => ε ^ 6) := by
    have hO16 : (fun ε => ρ ε ^ 4) =O[𝓝 0] (fun ε => ε ^ 16) := by
      convert hρ_O4.pow 4 using 1; ext ε; ring
    exact hO16.trans (by simpa using isBigO_pow_add 6 10)
  have hB : (fun ε => c₂ * (2 * (ε * s * ρ_rem ε) + 2 * (ε ^ 2 * p * ρ ε) + (ρ ε) ^ 2))
      =O[𝓝 0] (fun ε => ε ^ 6) :=
    (((hb1.const_mul_left 2).add (hb2.const_mul_left 2)).add hb3).const_mul_left c₂
  have hC : (fun ε => c₄ * (4 * (Δ₀ ε ^ 3 * ρ ε) + 6 * (Δ₀ ε ^ 2 * ρ ε ^ 2) +
      4 * (Δ₀ ε * ρ ε ^ 3) + ρ ε ^ 4)) =O[𝓝 0] (fun ε => ε ^ 6) :=
    ((((hc1.const_mul_left 4).add (hc2.const_mul_left 6)).add (hc3.const_mul_left 4)).add hc4).const_mul_left c₄
  exact (((((ha1.add hrΔ).add hB).add hC).add
    ((Asymptotics.isBigO_refl (fun ε : ℝ => ε ^ 6) _).const_mul_left _)).add
    (h6_7.const_mul_left _)).add (h6_8.const_mul_left _)

/-- Bridge from Mathlib `ContDiff ℝ 4 h` (with `h` even and `h 0 = 0`) to the `IsLittleO`
    expansion `h(t) = c₂ t² + c₄ t⁴ + o(t⁴)` with `c₂ = h''(0)/2`, `c₄ = h⁽⁴⁾(0)/24`. -/
theorem even_contDiff_four_isLittleO {h : ℝ → ℝ} (hC4 : ContDiff ℝ 4 h)
    (heven : ∀ t, h (-t) = h t) (h0 : h 0 = 0) :
    (fun t => h t - (iteratedDeriv 2 h 0 / 2 * t ^ 2 + iteratedDeriv 4 h 0 / 24 * t ^ 4))
      =o[𝓝 0] (fun t => t ^ 4) := by
  have hiter_neg : ∀ k : ℕ, ∀ t : ℝ,
      iteratedDeriv k (fun x => h (-x)) t = (-1 : ℝ) ^ k * iteratedDeriv k h (-t) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun x => h (-x)) = fun x => (-1 : ℝ) ^ k * iteratedDeriv k h (-x) :=
        funext ih
      rw [hfun]
      have hcomp : deriv (fun x => (-1 : ℝ) ^ k * iteratedDeriv k h (-x)) t =
          (-1 : ℝ) ^ k * deriv (fun x => iteratedDeriv k h (-x)) t := deriv_const_mul_field _
      rw [hcomp, deriv_comp_neg]
      ring
  have hodd : ∀ k : ℕ, Odd k → iteratedDeriv k h 0 = 0 := by
    intro k ⟨m, hm⟩
    have h1 := hiter_neg k 0
    have h2 : (fun x => h (-x)) = h := funext heven
    rw [h2, neg_zero] at h1
    have hneg : (-1 : ℝ) ^ k = -1 := by rw [hm, pow_add, pow_mul]; norm_num
    rw [hneg] at h1
    linarith
  have hd1 : iteratedDeriv 1 h 0 = 0 := hodd 1 ⟨0, rfl⟩
  have hd3 : iteratedDeriv 3 h 0 = 0 := hodd 3 ⟨1, rfl⟩
  have htay := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hC4
  have heval : ∀ t : ℝ, taylorWithinEval h 4 Set.univ 0 t =
      iteratedDeriv 2 h 0 / 2 * t ^ 2 + iteratedDeriv 4 h 0 / 24 * t ^ 4 := by
    intro t
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sub_zero,
      iteratedDerivWithin_univ, iteratedDeriv_zero, h0, hd1, hd3, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  simpa only [heval, sub_zero] using htay

/-- **THEOREM 3A (`bisymmetry_curvature_fourth_order_expansion`)** (`M3` — `C⁴` version):
    For any `C⁴` even profile `h` with `h 0 = 0`, `c₂ = h''(0)/2`, `c₄ = h⁽⁴⁾(0)/24`,
    and `M(x, y) = exp(logMeanFromProfile h (log x) (log y))`, both balanced-bracket gaps
    `ln B_adj - ln B_int` and `ln B_int - ln B_pol` on `x_i = exp(ε u_i)` vanish through
    order `ε³` and have exact leading order-`ε⁴` coefficient `-(1/2) * B(M) * (...)`. -/
theorem bisymmetry_curvature_fourth_order_expansion {h : ℝ → ℝ} (hC4 : ContDiff ℝ 4 h)
    (heven : ∀ t, h (-t) = h t) (h0 : h 0 = 0) (u₁ u₂ u₃ u₄ : ℝ) :
    let c₂ := iteratedDeriv 2 h 0 / 2
    let c₄ := iteratedDeriv 4 h 0 / 24
    let M := fun x y => Real.exp (logMeanFromProfile h (Real.log x) (Real.log y))
    (fun ε => Real.log (bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₁) * (u₃ - u₂) * (u₁ + u₄ - u₂ - u₃) ^ 2 * ε ^ 4))
      =o[𝓝 0] (fun ε => ε ^ 4) ∧
    (fun ε => Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              Real.log (bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₃) * (u₂ - u₁) * (u₃ + u₄ - u₁ - u₂) ^ 2 * ε ^ 4))
      =o[𝓝 0] (fun ε => ε ^ 4) := by
  intro c₂ c₄ M
  have hr := even_contDiff_four_isLittleO hC4 heven h0
  have h1 := logMean_bracket_sub_core_isLittleO hr u₁ u₂ u₃ u₄
  have h2 := logMean_bracket_sub_core_isLittleO hr u₁ u₃ u₂ u₄
  have h3 := logMean_bracket_sub_core_isLittleO hr u₁ u₄ u₂ u₃
  have hlog : ∀ a b c d : ℝ,
      Real.log (bAdj M (Real.exp a) (Real.exp b) (Real.exp c) (Real.exp d)) =
      bAdj (logMeanFromProfile h) a b c d := fun a b c d => by
    simp [bAdj, M, Real.log_exp]
  constructor
  · have hEq : (fun ε =>
        Real.log (bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₁) * (u₃ - u₂) * (u₁ + u₄ - u₂ - u₃) ^ 2 * ε ^ 4)) =
        (fun ε =>
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) -
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₃) (ε * u₂) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε)) := by
      ext ε
      have hbi : bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₃)) (Real.exp (ε * u₂)) (Real.exp (ε * u₄)) := rfl
      rw [hbi, hlog, hlog, ← (bracketCorePoly_exact_diffs c₂ c₄ u₁ u₂ u₃ u₄ ε).1]
      ring
    rw [hEq]
    exact h1.sub h2
  · have hEq : (fun ε =>
        Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        Real.log (bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₃) * (u₂ - u₁) * (u₃ + u₄ - u₁ - u₂) ^ 2 * ε ^ 4)) =
        (fun ε =>
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₃) (ε * u₂) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε) -
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₄) (ε * u₂) (ε * u₃) -
            bracketCorePoly c₂ c₄ u₁ u₄ u₂ u₃ ε)) := by
      ext ε
      have hbi : bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₃)) (Real.exp (ε * u₂)) (Real.exp (ε * u₄)) := rfl
      have hbp : bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₄)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) := rfl
      rw [hbi, hbp, hlog, hlog, ← (bracketCorePoly_exact_diffs c₂ c₄ u₁ u₂ u₃ u₄ ε).2]
      ring
    rw [hEq]
    exact h2.sub h3

/-- **THEOREM 3B (`bisymmetry_curvature_sixth_order_expansion`)** (`M3` — `O(ε⁶)` version):
    Whenever `h(t) = c₂ t² + c₄ t⁴ + O(t⁶)` as `t → 0`, both balanced-bracket log-differences
    satisfy the sharp `O(ε⁶)` asymptotic expansion! -/
theorem bisymmetry_curvature_sixth_order_expansion {h : ℝ → ℝ} {c₂ c₄ : ℝ}
    (hr : (fun t => h t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6))
    (u₁ u₂ u₃ u₄ : ℝ) :
    let M := fun x y => Real.exp (logMeanFromProfile h (Real.log x) (Real.log y))
    (fun ε => Real.log (bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₁) * (u₃ - u₂) * (u₁ + u₄ - u₂ - u₃) ^ 2 * ε ^ 4))
      =O[𝓝 0] (fun ε => ε ^ 6) ∧
    (fun ε => Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              Real.log (bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
              (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₃) * (u₂ - u₁) * (u₃ + u₄ - u₁ - u₂) ^ 2 * ε ^ 4))
      =O[𝓝 0] (fun ε => ε ^ 6) := by
  intro M
  have h1 := logMean_bracket_sub_core_isBigO6 hr u₁ u₂ u₃ u₄
  have h2 := logMean_bracket_sub_core_isBigO6 hr u₁ u₃ u₂ u₄
  have h3 := logMean_bracket_sub_core_isBigO6 hr u₁ u₄ u₂ u₃
  have hlog : ∀ a b c d : ℝ,
      Real.log (bAdj M (Real.exp a) (Real.exp b) (Real.exp c) (Real.exp d)) =
      bAdj (logMeanFromProfile h) a b c d := fun a b c d => by
    simp [bAdj, M, Real.log_exp]
  constructor
  · have hEq : (fun ε =>
        Real.log (bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₁) * (u₃ - u₂) * (u₁ + u₄ - u₂ - u₃) ^ 2 * ε ^ 4)) =
        (fun ε =>
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₂) (ε * u₃) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₂ u₃ u₄ ε) -
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₃) (ε * u₂) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε)) := by
      ext ε
      have hbi : bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₃)) (Real.exp (ε * u₂)) (Real.exp (ε * u₄)) := rfl
      rw [hbi, hlog, hlog, ← (bracketCorePoly_exact_diffs c₂ c₄ u₁ u₂ u₃ u₄ ε).1]
      ring
    rw [hEq]
    exact h1.sub h2
  · have hEq : (fun ε =>
        Real.log (bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        Real.log (bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄))) -
        (-(1 / 2) * bisymCurvature c₂ c₄ * (u₄ - u₃) * (u₂ - u₁) * (u₃ + u₄ - u₁ - u₂) ^ 2 * ε ^ 4)) =
        (fun ε =>
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₃) (ε * u₂) (ε * u₄) -
            bracketCorePoly c₂ c₄ u₁ u₃ u₂ u₄ ε) -
          (bAdj (logMeanFromProfile h) (ε * u₁) (ε * u₄) (ε * u₂) (ε * u₃) -
            bracketCorePoly c₂ c₄ u₁ u₄ u₂ u₃ ε)) := by
      ext ε
      have hbi : bInt M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₃)) (Real.exp (ε * u₂)) (Real.exp (ε * u₄)) := rfl
      have hbp : bPol M (Real.exp (ε * u₁)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) (Real.exp (ε * u₄)) =
          bAdj M (Real.exp (ε * u₁)) (Real.exp (ε * u₄)) (Real.exp (ε * u₂)) (Real.exp (ε * u₃)) := rfl
      rw [hbi, hbp, hlog, hlog, ← (bracketCorePoly_exact_diffs c₂ c₄ u₁ u₂ u₃ u₄ ε).2]
      ring
    rw [hEq]
    exact h2.sub h3

/-! ============================================================================
    SECTION 4: EXACT LOG-PROFILE EXPANSIONS & CLOSED-FORM CURVATURES (`M4`)
    ============================================================================ -/

/-- Power mean `M_p(x, y)` (`p ≠ 0`: `((x^p + y^p)/2)^{1/p}`; `p = 0`: geometric mean `√(xy)`). -/
def powerMean (p x y : ℝ) : ℝ :=
  if p = 0 then Real.sqrt (x * y) else ((x ^ p + y ^ p) / 2) ^ (1 / p)

/-- Generalized Heronian mean `H_ω(x, y) = (x + ω √(xy) + y) / (2 + ω)`. -/
def heronianMean (ω x y : ℝ) : ℝ :=
  (x + ω * Real.sqrt (x * y) + y) / (2 + ω)

/-- Arithmetic–harmonic blend `M_θ(x, y) = θ (x + y)/2 + (1 - θ) 2xy/(x + y)` (with `M_θ(0,0)=0`). -/
def arithHarmonicMean (θ x y : ℝ) : ℝ :=
  if x + y = 0 then 0 else θ * ((x + y) / 2) + (1 - θ) * (2 * x * y / (x + y))

/-- Logarithmic mean `L(x, y) = (x - y) / (ln x - ln y)` (`L(x, x) = x`). -/
def logMean (x y : ℝ) : ℝ :=
  if x = y then x else (x - y) / (Real.log x - Real.log y)

/-- Identric mean `I(x, y) = exp(-1 + (x ln x - y ln y)/(x - y))` (`I(x, x) = x`). -/
def identricMean (x y : ℝ) : ℝ :=
  if x = y then x else Real.exp (-1 + (x * Real.log x - y * Real.log y) / (x - y))

/-- Exact log-profile `h_M(t) = ln M(e^{t/2}, e^{-t/2})`. -/
def logProfile (M : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (M (Real.exp (t / 2)) (Real.exp (-(t / 2))))

/-- `cosh(t/2) = 1 + t²/8 + t⁴/384 + O(t⁶)` via Mathlib `Real.exp_bound`. -/
theorem cosh_half_isBigO6 :
    (fun t : ℝ => (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - (1 + t ^ 2 / 8 + t ^ 4 / 384))
      =O[𝓝 0] (fun t => t ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have h1 : |t / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have h2 : |-(t / 2)| ≤ 1 := by rwa [abs_neg]
  have hb1 := Real.exp_bound h1 (n := 6) (by decide)
  have hb2 := Real.exp_bound h2 (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one] at hb1 hb2
  norm_num at hb1 hb2
  have hEq : ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) - (1 + t ^ 2 / 8 + t ^ 4 / 384) =
      ((Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120)) +
       (Real.exp (-(t / 2)) - (1 + -(t / 2) + (t / 2) ^ 2 / 2 + (-(t / 2)) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (-(t / 2)) ^ 5 / 120))) / 2 := by
    ring
  have htri : |((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) - (1 + t ^ 2 / 8 + t ^ 4 / 384)| ≤
      (|Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120)| +
       |Real.exp (-(t / 2)) - (1 + -(t / 2) + (t / 2) ^ 2 / 2 + (-(t / 2)) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (-(t / 2)) ^ 5 / 120)|) / 2 := by
    rw [hEq, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have h1' : |Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120)| ≤
      |t / 2| ^ 6 * (7 / 4320) := by
    have heq1 : Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120) =
        Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120) := rfl
    linarith
  have h2' : |Real.exp (-(t / 2)) - (1 + -(t / 2) + (t / 2) ^ 2 / 2 + (-(t / 2)) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (-(t / 2)) ^ 5 / 120)| ≤
      |t / 2| ^ 6 * (7 / 4320) := by linarith
  have hhalf : |t / 2| ^ 6 = |t| ^ 6 / 64 := by
    rw [abs_div, abs_two, div_pow]; norm_num
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  nlinarith [pow_nonneg (abs_nonneg t) 6]

/-- `(e^{t/2} - e^{-t/2})/t = 1 + t²/24 + t⁴/1920 + O(t⁶)` (with value `1` at `t = 0`). -/
theorem sinh_half_div_isBigO6 :
    (fun t : ℝ => (if t = 0 then (1 : ℝ) else (Real.exp (t / 2) - Real.exp (-(t / 2))) / t) -
      (1 + t ^ 2 / 24 + t ^ 4 / 1920)) =O[𝓝 0] (fun t => t ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  by_cases ht0 : t = 0
  · subst ht0; simp
  · simp only [ht0, ↓reduceIte, Real.norm_eq_abs, one_mul, abs_pow]
    have h1 : |t / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
    have h2 : |-(t / 2)| ≤ 1 := by rwa [abs_neg]
    have hb1 := Real.exp_bound h1 (n := 7) (by decide)
    have hb2 := Real.exp_bound h2 (n := 7) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one] at hb1 hb2
    norm_num at hb1 hb2
    have hEq : (Real.exp (t / 2) - Real.exp (-(t / 2))) / t - (1 + t ^ 2 / 24 + t ^ 4 / 1920) =
        ((Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120 + (t / 2) ^ 6 / 720)) -
         (Real.exp (-(t / 2)) - (1 + -(t / 2) + (t / 2) ^ 2 / 2 + (-(t / 2)) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (-(t / 2)) ^ 5 / 120 + (t / 2) ^ 6 / 720))) / t := by
      field_simp [ht0]; ring
    rw [hEq, abs_div]
    have htri := abs_sub_le
      (Real.exp (t / 2) - (1 + t / 2 + (t / 2) ^ 2 / 2 + (t / 2) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (t / 2) ^ 5 / 120 + (t / 2) ^ 6 / 720))
      0
      (Real.exp (-(t / 2)) - (1 + -(t / 2) + (t / 2) ^ 2 / 2 + (-(t / 2)) ^ 3 / 6 + (t / 2) ^ 4 / 24 + (-(t / 2)) ^ 5 / 120 + (t / 2) ^ 6 / 720))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have hhalf7 : |t / 2| ^ 7 = |t| ^ 7 / 128 := by
      rw [abs_div, abs_two, div_pow]; norm_num
    have htpos : 0 < |t| := abs_pos.mpr ht0
    rw [div_le_iff₀ htpos]
    have hmul : |t| ^ 6 * |t| = |t| ^ 7 := by ring
    rw [hmul]
    nlinarith [pow_nonneg (abs_nonneg t) 7]

/-- `log(1 + u) = u - u²/2 + O(u³)` via Mathlib `Real.abs_log_sub_add_sum_range_le`. -/
theorem log_one_add_isBigO3 :
    (fun u : ℝ => Real.log (1 + u) - (u - u ^ 2 / 2)) =O[𝓝 0] (fun u => u ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  have hlt1 : |-u| < 1 := by rw [abs_neg]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le hlt1 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, sub_neg_eq_add,
    abs_neg] at hb
  norm_num at hb
  have hEq : Real.log (1 + u) - (u - u ^ 2 / 2) = -u + u ^ 2 / 2 + Real.log (1 + u) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hEq]
  have hdiv : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - |u|)]
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  exact hb.trans hdiv

/-- Composition rule: if `u(t) = α t² + β t⁴ + O(t⁶)`, then
    `log(1 + u(t)) = α t² + (β - α²/2) t⁴ + O(t⁶)`. -/
theorem log_one_add_even_isBigO6 {u : ℝ → ℝ} {α β : ℝ}
    (hu : (fun t => u t - (α * t ^ 2 + β * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6)) :
    (fun t => Real.log (1 + u t) - (α * t ^ 2 + (β - α ^ 2 / 2) * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
  let r : ℝ → ℝ := fun t => u t - (α * t ^ 2 + β * t ^ 4)
  have h2_4 : (fun t : ℝ => t ^ 4) =O[𝓝 0] (fun t => t ^ 2) := by simpa using isBigO_pow_add 2 2
  have h2_6 : (fun t : ℝ => t ^ 6) =O[𝓝 0] (fun t => t ^ 2) := by simpa using isBigO_pow_add 2 4
  have h6_8 : (fun t : ℝ => t ^ 8) =O[𝓝 0] (fun t => t ^ 6) := by simpa using isBigO_pow_add 6 2
  have h6_12 : (fun t : ℝ => t ^ 12) =O[𝓝 0] (fun t => t ^ 6) := by simpa using isBigO_pow_add 6 6
  have hu_O2 : u =O[𝓝 0] (fun t => t ^ 2) := by
    have hEq : u = fun t => α * t ^ 2 + β * t ^ 4 + r t := funext (fun t => by simp [r])
    rw [hEq]
    exact (((Asymptotics.isBigO_refl (fun t : ℝ => t ^ 2) _).const_mul_left α).add
      (h2_4.const_mul_left β)).add (hu.trans h2_6)
  have hu_tend : Tendsto u (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
    have h2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact hu_O2.trans_tendsto h2
  have hlog_u : (fun t => Real.log (1 + u t) - (u t - (u t) ^ 2 / 2)) =O[𝓝 0] (fun t => t ^ 6) := by
    have h1 := log_one_add_isBigO3.comp_tendsto hu_tend
    have h2 : (fun t => (u t) ^ 3) =O[𝓝 0] (fun t => t ^ 6) := by
      convert hu_O2.pow 3 using 1; ext t; ring
    exact h1.trans h2
  have hpoly : (fun t => (u t - (u t) ^ 2 / 2) - (α * t ^ 2 + (β - α ^ 2 / 2) * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
    have hEq : (fun t => (u t - (u t) ^ 2 / 2) - (α * t ^ 2 + (β - α ^ 2 / 2) * t ^ 4)) =
        fun t => r t - (α * β) * t ^ 6 - (β ^ 2 / 2) * t ^ 8 -
          (α * t ^ 2 + β * t ^ 4) * r t - (r t) ^ 2 / 2 := by
      ext t; simp only [r]; ring
    rw [hEq]
    have t1 : (fun t => (α * t ^ 2 + β * t ^ 4) * r t) =O[𝓝 0] (fun t => t ^ 6) := by
      have hA : (fun t : ℝ => α * t ^ 2 + β * t ^ 4) =O[𝓝 0] (fun t => t ^ 2) :=
        ((Asymptotics.isBigO_refl (fun t : ℝ => t ^ 2) _).const_mul_left α).add (h2_4.const_mul_left β)
      have hO8 : (fun t => (α * t ^ 2 + β * t ^ 4) * r t) =O[𝓝 0] (fun t => t ^ 8) := by
        convert hA.mul hu using 1; ext t; ring
      exact hO8.trans h6_8
    have t2 : (fun t => (r t) ^ 2 / 2) =O[𝓝 0] (fun t => t ^ 6) := by
      have hO12 : (fun t => (r t) ^ 2) =O[𝓝 0] (fun t => t ^ 12) := by
        convert hu.pow 2 using 1; ext t; ring
      simpa [div_eq_mul_inv] using isBigO_mul_const (hO12.trans h6_12) (2 : ℝ)⁻¹
    exact (((hu.sub ((Asymptotics.isBigO_refl (fun t : ℝ => t ^ 6) _).const_mul_left _)).sub
      (h6_8.const_mul_left _)).sub t1).sub t2
  have hsum := hlog_u.add hpoly
  convert hsum using 1
  ext t; ring

theorem powerMean_logProfile_isBigO6 (p : ℝ) :
    (fun t => logProfile (powerMean p) t - (p / 8 * t ^ 2 + -(p ^ 3) / 192 * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
  by_cases hp : p = 0
  · subst hp
    have hEq : (fun t : ℝ => logProfile (powerMean 0) t - (0 / 8 * t ^ 2 + -0 ^ 3 / 192 * t ^ 4)) = 0 := by
      ext t
      simp only [logProfile, powerMean, ↓reduceIte, Pi.zero_apply]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.sqrt_one, Real.log_one]
      ring
    rw [hEq]; exact Asymptotics.isBigO_zero _ _
  · have htend : Tendsto (fun t : ℝ => p * t) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => p * t) := by fun_prop
      simpa using hc.tendsto 0
    have hc : (fun t : ℝ => ((Real.exp (p * t / 2) + Real.exp (-(p * t / 2))) / 2 - 1) -
        (p ^ 2 / 8 * t ^ 2 + p ^ 4 / 384 * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
      have hcomp := cosh_half_isBigO6.comp_tendsto htend
      have hscale : (fun t : ℝ => (p * t) ^ 6) =O[𝓝 0] (fun t => t ^ 6) := by
        have hEq : (fun t : ℝ => (p * t) ^ 6) = fun t => p ^ 6 * t ^ 6 := by ext t; ring
        rw [hEq]; exact (Asymptotics.isBigO_refl _ _).const_mul_left _
      have h1 := hcomp.trans hscale
      convert h1 using 1
      ext t; simp only [Function.comp_apply]; ring
    have hlog := log_one_add_even_isBigO6 hc
    have hprof : ∀ t : ℝ, logProfile (powerMean p) t =
        (1 / p) * Real.log (1 + ((Real.exp (p * t / 2) + Real.exp (-(p * t / 2))) / 2 - 1)) := by
      intro t
      simp only [logProfile, powerMean, hp, ↓reduceIte, add_sub_cancel]
      rw [← Real.exp_mul, ← Real.exp_mul]
      have hpos : 0 < (Real.exp (t / 2 * p) + Real.exp (-(t / 2) * p)) / 2 := by positivity
      rw [Real.log_rpow hpos]
      have he1 : t / 2 * p = p * t / 2 := by ring
      have he2 : -(t / 2) * p = -(p * t / 2) := by ring
      rw [he1, he2]
    have hEq : (fun t : ℝ => logProfile (powerMean p) t - (p / 8 * t ^ 2 + -(p ^ 3) / 192 * t ^ 4)) =
        fun t => (1 / p) * (Real.log (1 + ((Real.exp (p * t / 2) + Real.exp (-(p * t / 2))) / 2 - 1)) -
          (p ^ 2 / 8 * t ^ 2 + (p ^ 4 / 384 - (p ^ 2 / 8) ^ 2 / 2) * t ^ 4)) := by
      ext t; rw [hprof t]; field_simp [hp]; ring
    rw [hEq]
    exact hlog.const_mul_left (1 / p)

theorem heronianMean_logProfile_isBigO6 {ω : ℝ} (hω : -2 < ω) :
    (fun t => logProfile (heronianMean ω) t -
      (1 / (4 * (2 + ω)) * t ^ 2 + (ω - 4) / (192 * (2 + ω) ^ 2) * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
  have h2ω : 2 + ω ≠ 0 := by linarith
  let u : ℝ → ℝ := fun t => (2 / (2 + ω)) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - 1)
  have hu : (fun t => u t - (1 / (4 * (2 + ω)) * t ^ 2 + 1 / (192 * (2 + ω)) * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
    have h1 := cosh_half_isBigO6.const_mul_left (2 / (2 + ω))
    convert h1 using 1
    ext t; simp only [u]; field_simp [h2ω]; ring
  have hlog := log_one_add_even_isBigO6 hu
  have hprof : ∀ t : ℝ, logProfile (heronianMean ω) t = Real.log (1 + u t) := by
    intro t
    simp only [logProfile, heronianMean, u]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.sqrt_one, mul_one]
    congr 1; field_simp [h2ω]; ring
  convert hlog using 1
  ext t; rw [hprof t]; field_simp [h2ω]; ring

theorem arithHarmonicMean_logProfile_isBigO6 (θ : ℝ) :
    (fun t => logProfile (arithHarmonicMean θ) t -
      ((2 * θ - 1) / 8 * t ^ 2 +
       ((2 * θ - 1) / 384 + (1 - θ) / 64 - (2 * θ - 1) ^ 2 / 128) * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
  let w : ℝ → ℝ := fun t => (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - 1
  have hw : (fun t => w t - (t ^ 2 / 8 + t ^ 4 / 384)) =O[𝓝 0] (fun t => t ^ 6) := by
    convert cosh_half_isBigO6 using 1
    ext t; simp only [w]; ring
  have h2_4 : (fun t : ℝ => t ^ 4) =O[𝓝 0] (fun t => t ^ 2) := by simpa using isBigO_pow_add 2 2
  have h2_6 : (fun t : ℝ => t ^ 6) =O[𝓝 0] (fun t => t ^ 2) := by simpa using isBigO_pow_add 2 4
  have h6_8 : (fun t : ℝ => t ^ 8) =O[𝓝 0] (fun t => t ^ 6) := by simpa using isBigO_pow_add 6 2
  have hw_O2 : w =O[𝓝 0] (fun t => t ^ 2) := by
    have hEq : w = fun t => (w t - (t ^ 2 / 8 + t ^ 4 / 384)) + t ^ 2 / 8 + t ^ 4 / 384 :=
      funext (fun t => by ring)
    rw [hEq]
    have ht2 : (fun t : ℝ => t ^ 2 / 8) =O[𝓝 0] (fun t => t ^ 2) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const (Asymptotics.isBigO_refl (fun t : ℝ => t ^ 2) _) (8 : ℝ)⁻¹
    have ht4 : (fun t : ℝ => t ^ 4 / 384) =O[𝓝 0] (fun t => t ^ 2) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const h2_4 (384 : ℝ)⁻¹
    exact ((hw.trans h2_6).add ht2).add ht4
  let u : ℝ → ℝ := fun t => (2 * θ - 1) * w t + (1 - θ) * (w t) ^ 2 / (1 + w t)
  have hinv_rem : (fun t => (w t) ^ 2 / (1 + w t) - (w t) ^ 2) =O[𝓝 0] (fun t => t ^ 6) := by
    have hw_O3 : (fun t => (w t) ^ 3) =O[𝓝 0] (fun t => t ^ 6) := by
      convert hw_O2.pow 3 using 1; ext t; ring
    rcases Asymptotics.isBigO_iff.mp hw_O3 with ⟨C, hC⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hC] with t ht
    have hge1 : 1 ≤ 1 + w t := by
      have hgm : (2 : ℝ) ≤ Real.exp (t / 2) + Real.exp (-(t / 2)) := by
        have hsq : 0 ≤ (Real.exp (t / 4) - Real.exp (-(t / 4))) ^ 2 := sq_nonneg _
        have h1 : Real.exp (t / 4) ^ 2 = Real.exp (t / 2) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        have h2 : Real.exp (-(t / 4)) ^ 2 = Real.exp (-(t / 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        have h3 : Real.exp (t / 4) * Real.exp (-(t / 4)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      simp only [w]; linarith
    have hpos : 0 < 1 + w t := by linarith
    have hEq : (w t) ^ 2 / (1 + w t) - (w t) ^ 2 = -((w t) ^ 3) / (1 + w t) := by
      field_simp [hpos.ne']; ring
    rw [Real.norm_eq_abs, hEq, abs_div, abs_neg, abs_of_pos hpos]
    have hle : |(w t) ^ 3| / (1 + w t) ≤ |(w t) ^ 3| := div_le_self (abs_nonneg _) hge1
    simpa [Real.norm_eq_abs] using hle.trans ht
  have hwsq : (fun t => (w t) ^ 2 - t ^ 4 / 64) =O[𝓝 0] (fun t => t ^ 6) := by
    have hEq : (fun t => (w t) ^ 2 - t ^ 4 / 64) =
        fun t => (w t - (t ^ 2 / 8 + t ^ 4 / 384)) * (w t + (t ^ 2 / 8 + t ^ 4 / 384)) +
          t ^ 6 / 1536 + t ^ 8 / 147456 := by ext t; ring
    rw [hEq]
    have ht2 : (fun t : ℝ => t ^ 2 / 8) =O[𝓝 0] (fun t => t ^ 2) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const (Asymptotics.isBigO_refl (fun t : ℝ => t ^ 2) _) (8 : ℝ)⁻¹
    have ht4 : (fun t : ℝ => t ^ 4 / 384) =O[𝓝 0] (fun t => t ^ 2) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const h2_4 (384 : ℝ)⁻¹
    have hsum_O2 : (fun t => w t + (t ^ 2 / 8 + t ^ 4 / 384)) =O[𝓝 0] (fun t => t ^ 2) :=
      hw_O2.add (ht2.add ht4)
    have hp1 : (fun t => (w t - (t ^ 2 / 8 + t ^ 4 / 384)) * (w t + (t ^ 2 / 8 + t ^ 4 / 384)))
        =O[𝓝 0] (fun t => t ^ 6) := by
      have hO8 : (fun t => (w t - (t ^ 2 / 8 + t ^ 4 / 384)) * (w t + (t ^ 2 / 8 + t ^ 4 / 384)))
          =O[𝓝 0] (fun t => t ^ 8) := by
        convert hw.mul hsum_O2 using 1; ext t; ring
      exact hO8.trans h6_8
    have ht6 : (fun t : ℝ => t ^ 6 / 1536) =O[𝓝 0] (fun t => t ^ 6) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const (Asymptotics.isBigO_refl (fun t : ℝ => t ^ 6) _) (1536 : ℝ)⁻¹
    have ht8 : (fun t : ℝ => t ^ 8 / 147456) =O[𝓝 0] (fun t => t ^ 6) := by
      simpa [div_eq_mul_inv] using isBigO_mul_const h6_8 (147456 : ℝ)⁻¹
    exact (hp1.add ht6).add ht8
  have hu : (fun t => u t - ((2 * θ - 1) / 8 * t ^ 2 +
      ((2 * θ - 1) / 384 + (1 - θ) / 64) * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
    have hEq : (fun t => u t - ((2 * θ - 1) / 8 * t ^ 2 + ((2 * θ - 1) / 384 + (1 - θ) / 64) * t ^ 4)) =
        fun t => (2 * θ - 1) * (w t - (t ^ 2 / 8 + t ^ 4 / 384)) +
          (1 - θ) * ((w t) ^ 2 / (1 + w t) - (w t) ^ 2) +
          (1 - θ) * ((w t) ^ 2 - t ^ 4 / 64) := by
      ext t; simp only [u]; ring
    rw [hEq]
    exact ((hw.const_mul_left _).add (hinv_rem.const_mul_left _)).add (hwsq.const_mul_left _)
  have hlog := log_one_add_even_isBigO6 hu
  have hprof : ∀ t : ℝ, logProfile (arithHarmonicMean θ) t = Real.log (1 + u t) := by
    intro t
    have hsum_pos : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by positivity
    simp only [logProfile, arithHarmonicMean, hsum_pos.ne', ↓reduceIte, u, w]
    have hprod : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_assoc 2, hprod, mul_one]
    congr 1
    have h1w : 1 + ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 - 1) =
        (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 := by ring
    rw [h1w]
    field_simp [hsum_pos.ne']
    ring
  convert hlog using 1
  ext t; rw [hprof t]; ring

theorem logMean_logProfile_isBigO6 :
    (fun t => logProfile logMean t - ((1 : ℝ) / 24 * t ^ 2 + -(1 : ℝ) / 2880 * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
  let u : ℝ → ℝ := fun t =>
    (if t = 0 then (1 : ℝ) else (Real.exp (t / 2) - Real.exp (-(t / 2))) / t) - 1
  have hu : (fun t => u t - ((1 : ℝ) / 24 * t ^ 2 + (1 : ℝ) / 1920 * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) := by
    convert sinh_half_div_isBigO6 using 1
    ext t; simp only [u]; ring
  have hlog := log_one_add_even_isBigO6 hu
  have hprof : ∀ t : ℝ, logProfile logMean t = Real.log (1 + u t) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [logProfile, logMean, u]
    · have hne : Real.exp (t / 2) ≠ Real.exp (-(t / 2)) := by
        intro h; have h' := Real.exp_injective h; exact ht (by linarith)
      simp only [logProfile, logMean, hne, ↓reduceIte, ht, u, add_sub_cancel, Real.log_exp]
      congr 1; ring_nf
  convert hlog using 1
  ext t; rw [hprof t]; ring

theorem identricMean_logProfile_isBigO6 :
    (fun t => logProfile identricMean t - ((1 : ℝ) / 12 * t ^ 2 + -(1 : ℝ) / 720 * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
  let c : ℝ → ℝ := fun t => (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2
  let s : ℝ → ℝ := fun t => if t = 0 then (1 : ℝ) else (Real.exp (t / 2) - Real.exp (-(t / 2))) / t
  have hprof : ∀ t : ℝ, logProfile identricMean t = c t / s t - 1 := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [logProfile, identricMean, c, s]
    · have hne : Real.exp (t / 2) ≠ Real.exp (-(t / 2)) := by
        intro h; have h' := Real.exp_injective h; exact ht (by linarith)
      simp only [logProfile, identricMean, hne, ↓reduceIte, Real.log_exp, c, s, ht]
      have hsub : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub, ht]; ring
  have hnum : (fun t => c t - s t * (1 + t ^ 2 / 12 - t ^ 4 / 720)) =O[𝓝 0] (fun t => t ^ 6) := by
    let rc : ℝ → ℝ := fun t => c t - (1 + t ^ 2 / 8 + t ^ 4 / 384)
    let rs : ℝ → ℝ := fun t => s t - (1 + t ^ 2 / 24 + t ^ 4 / 1920)
    have hrc : rc =O[𝓝 0] (fun t => t ^ 6) := cosh_half_isBigO6
    have hrs : rs =O[𝓝 0] (fun t => t ^ 6) := sinh_half_div_isBigO6
    have hEq : (fun t => c t - s t * (1 + t ^ 2 / 12 - t ^ 4 / 720)) =
        fun t => rc t - rs t * (1 + t ^ 2 / 12 - t ^ 4 / 720) +
          (1 / 69120) * t ^ 6 + (1 / 1382400) * t ^ 8 := by
      ext t; simp only [rc, rs]; ring
    rw [hEq]
    have hbd : (fun t : ℝ => 1 + t ^ 2 / 12 - t ^ 4 / 720) =O[𝓝 0] (fun _ => (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have h2 : t ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ht]
      have h4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
      constructor <;> nlinarith [sq_nonneg t]
    have hmul : (fun t => rs t * (1 + t ^ 2 / 12 - t ^ 4 / 720)) =O[𝓝 0] (fun t => t ^ 6) := by
      simpa using hrs.mul hbd
    have h6_8 : (fun t : ℝ => t ^ 8) =O[𝓝 0] (fun t => t ^ 6) := by simpa using isBigO_pow_add 6 2
    exact ((hrc.sub hmul).add ((Asymptotics.isBigO_refl (fun t : ℝ => t ^ 6) _).const_mul_left _)).add
      (h6_8.const_mul_left _)
  have hs_ge : ∀ᶠ t in 𝓝 (0 : ℝ), (1 : ℝ) / 2 ≤ s t := by
    have hs_tend : Tendsto s (𝓝 0) (𝓝 1) := by
      have hp6 : Continuous (fun t : ℝ => t ^ 6) := by fun_prop
      have h1 : Tendsto (fun t : ℝ => s t - (1 + t ^ 2 / 24 + t ^ 4 / 1920)) (𝓝 0) (𝓝 0) :=
        sinh_half_div_isBigO6.trans_tendsto (by simpa using hp6.tendsto 0)
      have hc2 : Continuous (fun t : ℝ => (1 : ℝ) + t ^ 2 / 24 + t ^ 4 / 1920) := by fun_prop
      have h2 : Tendsto (fun t : ℝ => (1 : ℝ) + t ^ 2 / 24 + t ^ 4 / 1920) (𝓝 0) (𝓝 1) := by
        simpa using hc2.tendsto 0
      simpa using h1.add h2
    exact hs_tend.eventually (Ici_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  rcases Asymptotics.isBigO_iff.mp hnum with ⟨C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hs_ge] with t ht hs
  have hspos : 0 < s t := by linarith
  have hEq : logProfile identricMean t - (1 / 12 * t ^ 2 + -(1 : ℝ) / 720 * t ^ 4) =
      (c t - s t * (1 + t ^ 2 / 12 - t ^ 4 / 720)) / s t := by
    rw [hprof t]; field_simp [hspos.ne']; ring
  rw [Real.norm_eq_abs, hEq, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
  have hCn : 0 ≤ C * ‖t ^ 6‖ := le_trans (norm_nonneg _) ht
  have ht' : |c t - s t * (1 + t ^ 2 / 12 - t ^ 4 / 720)| ≤ C * ‖t ^ 6‖ := by
    simpa [Real.norm_eq_abs] using ht
  nlinarith

/-- **THEOREM 4 (`bisymmetry_curvature_closed_forms`)** (`M4`):
    Exact `O(t⁶)` log-profile expansions AND exact closed-form fourth-order bisymmetry curvatures
    `B(M) = 8 c₂³ + 3 c₄` for all five canonical mean families:
      1. Power means `M_p` (`p ∈ ℝ`): `B(M_p) = 0`;
      2. Heronian means `H_ω` (`ω > -2`): `B(H_ω) = ω(ω - 2) / (64(2 + ω)³)`;
      3. Arithmetic–harmonic blends `M_θ`: `B(M_θ) = θ(1 - θ)(5 - 4θ) / 32`;
      4. Logarithmic mean `L`: `B(L) = -1 / 2160`;
      5. Identric mean `I`: `B(I) = +1 / 2160` (exact opposite-sign dual pair with `L`!). -/
theorem bisymmetry_curvature_closed_forms :
    (∀ p : ℝ,
      let c₂ := p / 8
      let c₄ := -(p ^ 3) / 192
      (fun t => logProfile (powerMean p) t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) ∧
      bisymCurvature c₂ c₄ = 0) ∧
    (∀ ω : ℝ, -2 < ω →
      let c₂ := 1 / (4 * (2 + ω))
      let c₄ := (ω - 4) / (192 * (2 + ω) ^ 2)
      (fun t => logProfile (heronianMean ω) t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) ∧
      bisymCurvature c₂ c₄ = ω * (ω - 2) / (64 * (2 + ω) ^ 3)) ∧
    (∀ θ : ℝ,
      let c₂ := (2 * θ - 1) / 8
      let c₄ := (2 * θ - 1) / 384 + (1 - θ) / 64 - (2 * θ - 1) ^ 2 / 128
      (fun t => logProfile (arithHarmonicMean θ) t - (c₂ * t ^ 2 + c₄ * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) ∧
      bisymCurvature c₂ c₄ = θ * (1 - θ) * (5 - 4 * θ) / 32) ∧
    ((fun t => logProfile logMean t - ((1 : ℝ) / 24 * t ^ 2 + -(1 : ℝ) / 2880 * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) ∧
     bisymCurvature ((1 : ℝ) / 24) (-(1 : ℝ) / 2880) = -(1 : ℝ) / 2160) ∧
    ((fun t => logProfile identricMean t - ((1 : ℝ) / 12 * t ^ 2 + -(1 : ℝ) / 720 * t ^ 4)) =O[𝓝 0] (fun t => t ^ 6) ∧
     bisymCurvature ((1 : ℝ) / 12) (-(1 : ℝ) / 720) = (1 : ℝ) / 2160) :=
  ⟨fun p => ⟨powerMean_logProfile_isBigO6 p, by unfold bisymCurvature; ring⟩,
   fun ω hω => ⟨heronianMean_logProfile_isBigO6 hω, by
     have h2ω : 2 + ω ≠ 0 := by linarith
     unfold bisymCurvature; field_simp [h2ω]; ring⟩,
   fun θ => ⟨arithHarmonicMean_logProfile_isBigO6 θ, by unfold bisymCurvature; ring⟩,
   ⟨logMean_logProfile_isBigO6, by unfold bisymCurvature; norm_num⟩,
   ⟨identricMean_logProfile_isBigO6, by unfold bisymCurvature; norm_num⟩⟩

/-! ============================================================================
    SECTION 5: EXACT `(ω² - 4)` HERONIAN POLYNOMIAL FACTORIZATIONS, GLOBAL
               TRICHOTOMY & GEOMETRIC-PROPORTION RIGIDITY (`M5`)
    ============================================================================ -/

/-- Heronian quadratic form `P(ω, u, v) = u² + ω u v + v²`. -/
def heronianP (ω u v : ℝ) : ℝ := u ^ 2 + ω * u * v + v ^ 2

/-- **First Exact `(ω² - 4)` Heronian Polynomial Identity (`heronian_poly_id_adj_int`)** (`M5`). -/
theorem heronian_poly_id_adj_int (ω a b c d : ℝ) :
    let P12 := heronianP ω a b
    let P34 := heronianP ω c d
    let P13 := heronianP ω a c
    let P24 := heronianP ω b d
    (P13 * P24 - P12 * P34 - (d - a) ^ 2 * (c - b) ^ 2) ^ 2 -
      4 * (d - a) ^ 2 * (c - b) ^ 2 * (P12 * P34) =
    (ω ^ 2 - 4) * (d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2 := by
  simp only [heronianP]; ring

/-- **Second Exact `(ω² - 4)` Heronian Polynomial Identity (`heronian_poly_id_int_pol`)** (`M5`). -/
theorem heronian_poly_id_int_pol (ω a b c d : ℝ) :
    let P13 := heronianP ω a c
    let P24 := heronianP ω b d
    let P14 := heronianP ω a d
    let P23 := heronianP ω b c
    (P14 * P23 - P13 * P24 - (d - c) ^ 2 * (b - a) ^ 2) ^ 2 -
      4 * (d - c) ^ 2 * (b - a) ^ 2 * (P13 * P24) =
    (ω ^ 2 - 4) * (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 := by
  simp only [heronianP]; ring

/-- Exact positive sign factorization of the residual terms `E₁` and `E₂` for `0 < a < b < c < d`, `ω > 0`. -/
theorem heronian_E_identities (ω a b c d : ℝ) :
    (heronianP ω a c * heronianP ω b d - heronianP ω a b * heronianP ω c d - (d - a) ^ 2 * (c - b) ^ 2 =
      (d - a) * (c - b) * (2 * (a * c + b * d) + ω * (a * d + b * c))) ∧
    (heronianP ω a d * heronianP ω b c - heronianP ω a c * heronianP ω b d - (d - c) ^ 2 * (b - a) ^ 2 =
      (d - c) * (b - a) * (2 * (a * d + b * c) + ω * (a * b + c * d))) := by
  constructor <;> (simp only [heronianP]; ring)

/-- Exact evaluation of `bAdj (heronianMean ω)` on squared positive inputs `a², b², c², d²`. -/
theorem heronian_bracket_eval_sq {ω a b c d : ℝ} (hω : 0 < ω)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    bAdj (heronianMean ω) (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) =
      (heronianP ω a b + heronianP ω c d + ω * Real.sqrt (heronianP ω a b * heronianP ω c d)) /
      (2 + ω) ^ 2 := by
  have h2ω : 0 < 2 + ω := by linarith
  have hsq : ∀ {u v : ℝ}, 0 < u → 0 < v → heronianMean ω (u ^ 2) (v ^ 2) = heronianP ω u v / (2 + ω) := by
    intro u v hu hv
    simp only [heronianMean, heronianP]
    have hmul : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by ring
    rw [hmul, Real.sqrt_sq (mul_pos hu hv).le]
    ring
  unfold bAdj
  rw [hsq ha hb, hsq hc hd]
  simp only [heronianMean]
  have hP1 : 0 < heronianP ω a b := by simp only [heronianP]; positivity
  have hP2 : 0 < heronianP ω c d := by simp only [heronianP]; positivity
  have hdiv_sq : (heronianP ω a b / (2 + ω)) * (heronianP ω c d / (2 + ω)) =
      (heronianP ω a b * heronianP ω c d) / (2 + ω) ^ 2 := by
    rw [div_mul_div_comm, ← sq]
  rw [hdiv_sq, Real.sqrt_div (mul_pos hP1 hP2).le, Real.sqrt_sq h2ω.le]
  field_simp [h2ω.ne']; ring

/-- Elementary sign equivalence for `K + √P - √Q` when `K, P, Q > 0` and `E = Q - P - K² > 0`:
    `K + √P - √Q` has the exact same sign as `4 K² P - E²`. -/
theorem heronian_sqrt_sign_iff {K P Q : ℝ} (hK : 0 < K) (hP : 0 < P) (hQ : 0 < Q)
    (hE : 0 < Q - P - K ^ 2) :
    (K + Real.sqrt P - Real.sqrt Q > 0 ↔ 4 * K ^ 2 * P - (Q - P - K ^ 2) ^ 2 > 0) ∧
    (K + Real.sqrt P - Real.sqrt Q = 0 ↔ 4 * K ^ 2 * P - (Q - P - K ^ 2) ^ 2 = 0) ∧
    (K + Real.sqrt P - Real.sqrt Q < 0 ↔ 4 * K ^ 2 * P - (Q - P - K ^ 2) ^ 2 < 0) := by
  set E := Q - P - K ^ 2
  have hL : 0 < K + Real.sqrt P := by positivity
  have hR : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have h2K : 0 < 2 * K * Real.sqrt P := by positivity
  have hsq1 : (K + Real.sqrt P) ^ 2 - (Real.sqrt Q) ^ 2 = 2 * K * Real.sqrt P - E := by
    rw [add_sq, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]; simp only [E]; ring
  have hsq2 : (2 * K * Real.sqrt P) ^ 2 - E ^ 2 = 4 * K ^ 2 * P - E ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP.le]; ring
  have hdiff1 : ∀ x y : ℝ, 0 < x → 0 < y → (x - y > 0 ↔ x ^ 2 - y ^ 2 > 0) ∧
      (x - y = 0 ↔ x ^ 2 - y ^ 2 = 0) ∧ (x - y < 0 ↔ x ^ 2 - y ^ 2 < 0) := by
    intro x y hx hy
    have hfac : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    have hsum : 0 < x + y := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hfac]; constructor <;> intro h <;> nlinarith
    · rw [hfac]; constructor <;> intro h <;> nlinarith
    · rw [hfac]; constructor <;> intro h <;> nlinarith
  have s1 := hdiff1 (K + Real.sqrt P) (Real.sqrt Q) hL hR
  have s2 := hdiff1 (2 * K * Real.sqrt P) E h2K hE
  rw [hsq1] at s1
  rw [hsq2] at s2
  exact ⟨s1.1.trans s2.1, s1.2.1.trans s2.2.1, s1.2.2.trans s2.2.2⟩

/-- **THEOREM 5 (`heronian_global_trichotomy_and_rigidity`)** (`M5`):
    On EVERY strictly sorted positive quadruple `0 < x₁ < x₂ < x₃ < x₄`, the generalized Heronian
    mean `H_ω` (`ω > 0`) undergoes an exact global phase transition at `ω = 2` (`H_2 = M_{1/2}`):
      1. `0 < ω < 2`: `bAdj ≥ bInt > bPol` (strictly assortative);
      2. `ω = 2`: `bAdj = bInt = bPol` (exact bisymmetry);
      3. `ω > 2`: `bAdj ≤ bInt < bPol` (strictly polarized);
      4. Rigidity (`ω ≠ 2`): `bAdj = bInt ↔ x₁ * x₄ = x₂ * x₃`, while `bInt ≠ bPol` strictly! -/
theorem heronian_global_trichotomy_and_rigidity {ω x₁ x₂ x₃ x₄ : ℝ} (hω : 0 < ω)
    (h1 : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    (ω < 2 → bInt (heronianMean ω) x₁ x₂ x₃ x₄ ≤ bAdj (heronianMean ω) x₁ x₂ x₃ x₄ ∧
             bPol (heronianMean ω) x₁ x₂ x₃ x₄ < bInt (heronianMean ω) x₁ x₂ x₃ x₄) ∧
    (ω = 2 → bAdj (heronianMean ω) x₁ x₂ x₃ x₄ = bInt (heronianMean ω) x₁ x₂ x₃ x₄ ∧
             bInt (heronianMean ω) x₁ x₂ x₃ x₄ = bPol (heronianMean ω) x₁ x₂ x₃ x₄) ∧
    (2 < ω → bAdj (heronianMean ω) x₁ x₂ x₃ x₄ ≤ bInt (heronianMean ω) x₁ x₂ x₃ x₄ ∧
             bInt (heronianMean ω) x₁ x₂ x₃ x₄ < bPol (heronianMean ω) x₁ x₂ x₃ x₄) ∧
    (ω ≠ 2 → (bAdj (heronianMean ω) x₁ x₂ x₃ x₄ = bInt (heronianMean ω) x₁ x₂ x₃ x₄ ↔
              x₁ * x₄ = x₂ * x₃) ∧
             bInt (heronianMean ω) x₁ x₂ x₃ x₄ ≠ bPol (heronianMean ω) x₁ x₂ x₃ x₄) := by
  set a := Real.sqrt x₁
  set b := Real.sqrt x₂
  set c := Real.sqrt x₃
  set d := Real.sqrt x₄
  have ha : 0 < a := Real.sqrt_pos.mpr h1
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hab : a < b := Real.sqrt_lt_sqrt h1.le h12
  have hbc : b < c := Real.sqrt_lt_sqrt (by linarith) h23
  have hcd : c < d := Real.sqrt_lt_sqrt (by linarith) h34
  have hx1 : x₁ = a ^ 2 := (Real.sq_sqrt h1.le).symm
  have hx2 : x₂ = b ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hx3 : x₃ = c ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hx4 : x₄ = d ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have h2ω : 0 < 2 + ω := by linarith
  have hP12 : 0 < heronianP ω a b := by simp only [heronianP]; positivity
  have hP34 : 0 < heronianP ω c d := by simp only [heronianP]; positivity
  have hP13 : 0 < heronianP ω a c := by simp only [heronianP]; positivity
  have hP24 : 0 < heronianP ω b d := by simp only [heronianP]; positivity
  have hP14 : 0 < heronianP ω a d := by simp only [heronianP]; positivity
  have hP23 : 0 < heronianP ω b c := by simp only [heronianP]; positivity
  have hBadj : bAdj (heronianMean ω) x₁ x₂ x₃ x₄ =
      (heronianP ω a b + heronianP ω c d + ω * Real.sqrt (heronianP ω a b * heronianP ω c d)) / (2 + ω) ^ 2 := by
    rw [hx1, hx2, hx3, hx4]; exact heronian_bracket_eval_sq hω ha hb hc hd
  have hBint : bInt (heronianMean ω) x₁ x₂ x₃ x₄ =
      (heronianP ω a c + heronianP ω b d + ω * Real.sqrt (heronianP ω a c * heronianP ω b d)) / (2 + ω) ^ 2 := by
    change bAdj (heronianMean ω) x₁ x₃ x₂ x₄ = _
    rw [hx1, hx2, hx3, hx4]; exact heronian_bracket_eval_sq hω ha hc hb hd
  have hBpol : bPol (heronianMean ω) x₁ x₂ x₃ x₄ =
      (heronianP ω a d + heronianP ω b c + ω * Real.sqrt (heronianP ω a d * heronianP ω b c)) / (2 + ω) ^ 2 := by
    change bAdj (heronianMean ω) x₁ x₄ x₂ x₃ = _
    rw [hx1, hx2, hx3, hx4]; exact heronian_bracket_eval_sq hω ha hd hb hc
  set K1 := (d - a) * (c - b)
  set K2 := (d - c) * (b - a)
  have hK1 : 0 < K1 := mul_pos (by linarith) (by linarith)
  have hK2 : 0 < K2 := mul_pos (by linarith) (by linarith)
  have hE1_pos : 0 < heronianP ω a c * heronianP ω b d - heronianP ω a b * heronianP ω c d - K1 ^ 2 := by
    have h := (heronian_E_identities ω a b c d).1
    have hK1sq : K1 ^ 2 = (d - a) ^ 2 * (c - b) ^ 2 := by simp only [K1]; ring
    rw [hK1sq, h]; positivity
  have hE2_pos : 0 < heronianP ω a d * heronianP ω b c - heronianP ω a c * heronianP ω b d - K2 ^ 2 := by
    have h := (heronian_E_identities ω a b c d).2
    have hK2sq : K2 ^ 2 = (d - c) ^ 2 * (b - a) ^ 2 := by simp only [K2]; ring
    rw [hK2sq, h]; positivity
  have hdiff1 : (2 + ω) ^ 2 * (bAdj (heronianMean ω) x₁ x₂ x₃ x₄ - bInt (heronianMean ω) x₁ x₂ x₃ x₄) =
      ω * (K1 + Real.sqrt (heronianP ω a b * heronianP ω c d) - Real.sqrt (heronianP ω a c * heronianP ω b d)) := by
    rw [hBadj, hBint]; field_simp [h2ω.ne']; simp only [heronianP, K1]; ring
  have hdiff2 : (2 + ω) ^ 2 * (bInt (heronianMean ω) x₁ x₂ x₃ x₄ - bPol (heronianMean ω) x₁ x₂ x₃ x₄) =
      ω * (K2 + Real.sqrt (heronianP ω a c * heronianP ω b d) - Real.sqrt (heronianP ω a d * heronianP ω b c)) := by
    rw [hBint, hBpol]; field_simp [h2ω.ne']; simp only [heronianP, K2]; ring
  have hs1 := heronian_sqrt_sign_iff hK1 (mul_pos hP12 hP34) (mul_pos hP13 hP24) hE1_pos
  have hs2 := heronian_sqrt_sign_iff hK2 (mul_pos hP13 hP24) (mul_pos hP14 hP23) hE2_pos
  have hid1 : 4 * K1 ^ 2 * (heronianP ω a b * heronianP ω c d) -
      (heronianP ω a c * heronianP ω b d - heronianP ω a b * heronianP ω c d - K1 ^ 2) ^ 2 =
      (4 - ω ^ 2) * (d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2 := by
    have h := heronian_poly_id_adj_int ω a b c d
    have hK1sq : K1 ^ 2 = (d - a) ^ 2 * (c - b) ^ 2 := by simp only [K1]; ring
    rw [hK1sq]; linarith
  have hid2 : 4 * K2 ^ 2 * (heronianP ω a c * heronianP ω b d) -
      (heronianP ω a d * heronianP ω b c - heronianP ω a c * heronianP ω b d - K2 ^ 2) ^ 2 =
      (4 - ω ^ 2) * (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 := by
    have h := heronian_poly_id_int_pol ω a b c d
    have hK2sq : K2 ^ 2 = (d - c) ^ 2 * (b - a) ^ 2 := by simp only [K2]; ring
    rw [hK2sq]; linarith
  have habcd_ne : a * b - c * d ≠ 0 := by
    have hlt_ab : a * b < c * d := mul_lt_mul (lt_trans hab hbc) (le_of_lt (lt_trans hbc hcd)) hb hc.le
    linarith
  have hgp_iff : a * d - b * c = 0 ↔ x₁ * x₄ = x₂ * x₃ := by
    rw [hx1, hx2, hx3, hx4]
    constructor
    · intro h
      have heq : a * d = b * c := sub_eq_zero.mp h
      rw [← mul_pow, heq, mul_pow]
    · intro h
      have hsq : (a * d) ^ 2 = (b * c) ^ 2 := by rw [mul_pow, mul_pow]; exact h
      have had : 0 < a * d := mul_pos ha hd
      have hbc_pos : 0 < b * c := mul_pos hb hc
      have hfac : (a * d + b * c) * (a * d - b * c) = 0 := by
        rw [← sq_sub_sq, hsq, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (add_pos had hbc_pos).ne'
  have hda2 : 0 < (d - a) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hcb2 : 0 < (c - b) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hdc2 : 0 < (d - c) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hba2 : 0 < (b - a) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have habcd2 : 0 < (a * b - c * d) ^ 2 := sq_pos_of_ne_zero habcd_ne
  have h2ωsq : 0 < (2 + ω) ^ 2 := sq_pos_of_pos h2ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt
    have h4 : 0 < 4 - ω ^ 2 := by
      have : 4 - ω ^ 2 = (2 - ω) * (2 + ω) := by ring
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have h2pos : 0 < (4 - ω ^ 2) * (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 := by positivity
    have h2gt := hs2.1.mpr (by rw [hid2]; exact h2pos)
    have h1ge : 0 ≤ K1 + Real.sqrt (heronianP ω a b * heronianP ω c d) - Real.sqrt (heronianP ω a c * heronianP ω b d) := by
      by_cases h0 : a * d - b * c = 0
      · have heq := hs1.2.1.mpr (by rw [hid1, h0]; ring)
        linarith
      · have h0sq : 0 < (a * d - b * c) ^ 2 := sq_pos_of_ne_zero h0
        exact (hs1.1.mpr (by rw [hid1]; positivity)).le
    constructor
    · have hmul : 0 ≤ (2 + ω) ^ 2 * (bAdj (heronianMean ω) x₁ x₂ x₃ x₄ - bInt (heronianMean ω) x₁ x₂ x₃ x₄) := by
        rw [hdiff1]; exact mul_nonneg hω.le h1ge
      linarith [nonneg_of_mul_nonneg_right hmul h2ωsq]
    · have hmul : 0 < (2 + ω) ^ 2 * (bInt (heronianMean ω) x₁ x₂ x₃ x₄ - bPol (heronianMean ω) x₁ x₂ x₃ x₄) := by
        rw [hdiff2]; exact mul_pos hω h2gt
      linarith [pos_of_mul_pos_right hmul h2ωsq.le]
  · intro heq2
    subst heq2
    have hz1 := hs1.2.1.mpr (by rw [hid1]; ring)
    have hz2 := hs2.2.1.mpr (by rw [hid2]; ring)
    constructor
    · rw [hz1, mul_zero] at hdiff1
      linarith [(mul_eq_zero.mp hdiff1).resolve_left h2ωsq.ne']
    · rw [hz2, mul_zero] at hdiff2
      linarith [(mul_eq_zero.mp hdiff2).resolve_left h2ωsq.ne']
  · intro hgt
    have h4 : 4 - ω ^ 2 < 0 := by
      have : 4 - ω ^ 2 = (2 - ω) * (2 + ω) := by ring
      rw [this]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h2neg : (4 - ω ^ 2) * (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 < 0 := by
      have hp : 0 < (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 := by positivity
      have heq : (4 - ω ^ 2) * (d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2 =
          (4 - ω ^ 2) * ((d - c) ^ 2 * (b - a) ^ 2 * (a * b - c * d) ^ 2) := by ring
      rw [heq]; exact mul_neg_of_neg_of_pos h4 hp
    have h2lt := hs2.2.2.mpr (by rw [hid2]; exact h2neg)
    have h1le : K1 + Real.sqrt (heronianP ω a b * heronianP ω c d) - Real.sqrt (heronianP ω a c * heronianP ω b d) ≤ 0 := by
      by_cases h0 : a * d - b * c = 0
      · have heq := hs1.2.1.mpr (by rw [hid1, h0]; ring)
        linarith
      · have hp : 0 < (d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2 :=
          mul_pos (mul_pos hda2 hcb2) (sq_pos_of_ne_zero h0)
        have h1neg : (4 - ω ^ 2) * (d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2 < 0 := by
          have heq : (4 - ω ^ 2) * (d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2 =
              (4 - ω ^ 2) * ((d - a) ^ 2 * (c - b) ^ 2 * (a * d - b * c) ^ 2) := by ring
          rw [heq]; exact mul_neg_of_neg_of_pos h4 hp
        exact (hs1.2.2.mpr (by rw [hid1]; exact h1neg)).le
    constructor
    · have hmul : (2 + ω) ^ 2 * (bAdj (heronianMean ω) x₁ x₂ x₃ x₄ - bInt (heronianMean ω) x₁ x₂ x₃ x₄) ≤ 0 := by
        rw [hdiff1]; exact mul_nonpos_of_nonneg_of_nonpos hω.le h1le
      have hmul' : 0 ≤ (2 + ω) ^ 2 * (bInt (heronianMean ω) x₁ x₂ x₃ x₄ - bAdj (heronianMean ω) x₁ x₂ x₃ x₄) := by
        linarith
      linarith [nonneg_of_mul_nonneg_right hmul' h2ωsq]
    · have hmul : (2 + ω) ^ 2 * (bInt (heronianMean ω) x₁ x₂ x₃ x₄ - bPol (heronianMean ω) x₁ x₂ x₃ x₄) < 0 := by
        rw [hdiff2]; exact mul_neg_of_pos_of_neg hω h2lt
      have hmul' : 0 < (2 + ω) ^ 2 * (bPol (heronianMean ω) x₁ x₂ x₃ x₄ - bInt (heronianMean ω) x₁ x₂ x₃ x₄) := by
        linarith
      linarith [pos_of_mul_pos_right hmul' h2ωsq.le]
  · intro hne2
    have h4ne : 4 - ω ^ 2 ≠ 0 := by
      intro h; have : (2 - ω) * (2 + ω) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1' | h2'
      · exact hne2 (by linarith)
      · linarith
    constructor
    · constructor
      · intro hEq
        have hzero : K1 + Real.sqrt (heronianP ω a b * heronianP ω c d) - Real.sqrt (heronianP ω a c * heronianP ω b d) = 0 := by
          rw [hEq, sub_self, mul_zero] at hdiff1
          exact (mul_eq_zero.mp hdiff1.symm).resolve_left hω.ne'
        have hsq0 := hs1.2.1.mp hzero
        rw [hid1] at hsq0
        have hadbc2 : (a * d - b * c) ^ 2 = 0 := by
          have h1' : ((4 - ω ^ 2) * (d - a) ^ 2 * (c - b) ^ 2) * (a * d - b * c) ^ 2 = 0 := by linarith
          exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero (mul_ne_zero h4ne hda2.ne') hcb2.ne')
        exact hgp_iff.mp (sq_eq_zero_iff.mp hadbc2)
      · intro hgp
        have h0 := hgp_iff.mpr hgp
        have hzero := hs1.2.1.mpr (by rw [hid1, h0]; ring)
        rw [hzero, mul_zero] at hdiff1
        have hsub0 := (mul_eq_zero.mp hdiff1).resolve_left h2ωsq.ne'
        linarith
    · intro hEq
      have hzero : K2 + Real.sqrt (heronianP ω a c * heronianP ω b d) - Real.sqrt (heronianP ω a d * heronianP ω b c) = 0 := by
        rw [hEq, sub_self, mul_zero] at hdiff2
        exact (mul_eq_zero.mp hdiff2.symm).resolve_left hω.ne'
      have hsq0 := hs2.2.1.mp hzero
      rw [hid2] at hsq0
      have habcd0 : (a * b - c * d) ^ 2 = 0 := by
        have h1' : ((4 - ω ^ 2) * (d - c) ^ 2 * (b - a) ^ 2) * (a * b - c * d) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero (mul_ne_zero h4ne hdc2.ne') hba2.ne')
      exact habcd_ne (sq_eq_zero_iff.mp habcd0)

/-! ============================================================================
    SECTION 6: GLOBAL POLARIZED DOMINANCE FOR `M_θ = θ A + (1 - θ) H` (`M6`)
    ============================================================================ -/

/-- **Exact Bernstein Rational Factorization for `arithHarmonicMean θ`** (`M6` engine):
    For ALL `t ∈ (0, 1)` (`s = 1 - t`) and ALL positive `a, b, c, d > 0`, letting
      `As = (a + b + c + d) / 2`,
      `H₁ = 2ac/(a+c) + 2bd/(b+d)`, `H₂ = 2ab/(a+b) + 2cd/(c+d)`,
      `D₁ = As * t + H₁ * s`, `D₂ = As * t + H₂ * s`,
    we have the exact rational identity:
      `2 * D₁ * D₂ * (bInt (M_t) a b c d - bAdj (M_t) a b c d) = t * s * (b₀ * t² + 2 b₁ * t * s + b₂ * s²)`
    where EVERY Bernstein coefficient `b₀, 2 b₁, b₂` factors explicitly with `(a d - b c)² (c - b) (d - a)`
    times a manifestly positive quantity! -/
theorem arithHarmonic_pair_diff_bernstein {t a b c d : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    let s := 1 - t
    let As := (a + b + c + d) / 2
    let H₁ := 2 * a * c / (a + c) + 2 * b * d / (b + d)
    let H₂ := 2 * a * b / (a + b) + 2 * c * d / (c + d)
    let D₁ := As * t + H₁ * s
    let D₂ := As * t + H₂ * s
    let den4 := (a + b) * (c + d) * (a + c) * (b + d)
    let e₃ := a * b * c + a * b * d + a * c * d + b * c * d
    let Qx := c ^ 2 * d ^ 2 * (a + b) + a ^ 2 * b ^ 2 * (c + d) + (a + b) * (c + d) * e₃
    let b₀ := As * (a * d - b * c) ^ 2 * (c - b) * (d - a) / den4
    let tb₁ := b₀ * (4 + (H₁ + H₂) / As)
    let b₂ := 2 * H₁ * H₂ * (d - a) * (c - b) * (a * d - b * c) ^ 2 * Qx / (e₃ ^ 2 * den4)
    2 * D₁ * D₂ * (bInt (arithHarmonicMean t) a b c d - bAdj (arithHarmonicMean t) a b c d) =
      t * s * (b₀ * t ^ 2 + tb₁ * t * s + b₂ * s ^ 2) := by
  intro s As H₁ H₂ D₁ D₂ den4 e₃ Qx b₀ tb₁ b₂
  have hs : 0 < s := by simp only [s]; linarith
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hac : 0 < a + c := by linarith
  have hbd : 0 < b + d := by linarith
  have hAs : 0 < As := by simp only [As]; linarith
  have hH1 : 0 < H₁ := by simp only [H₁]; positivity
  have hH2 : 0 < H₂ := by simp only [H₂]; positivity
  have hD1 : 0 < D₁ := by simp only [D₁]; positivity
  have hD2 : 0 < D₂ := by simp only [D₂]; positivity
  have he3 : 0 < e₃ := by simp only [e₃]; positivity
  have hden4 : 0 < den4 := by simp only [den4]; positivity
  have hMpos : ∀ {u v : ℝ}, 0 < u → 0 < v →
      arithHarmonicMean t u v = t * ((u + v) / 2) + s * (2 * u * v / (u + v)) := by
    intro u v hu hv
    have huv : u + v ≠ 0 := by linarith
    simp only [arithHarmonicMean, huv, ↓reduceIte, s]
  have hsum1 : arithHarmonicMean t a c + arithHarmonicMean t b d = D₁ := by
    rw [hMpos ha hc, hMpos hb hd]; simp only [D₁, As, H₁]; ring
  have hsum2 : arithHarmonicMean t a b + arithHarmonicMean t c d = D₂ := by
    rw [hMpos ha hb, hMpos hc hd]; simp only [D₂, As, H₂]; ring
  have hBint_eq : bInt (arithHarmonicMean t) a b c d =
      t * (D₁ / 2) + s * (2 * arithHarmonicMean t a c * arithHarmonicMean t b d / D₁) := by
    unfold bInt
    conv_lhs => rw [arithHarmonicMean]
    simp only [hsum1, hD1.ne', ↓reduceIte, s]
  have hBadj_eq : bAdj (arithHarmonicMean t) a b c d =
      t * (D₂ / 2) + s * (2 * arithHarmonicMean t a b * arithHarmonicMean t c d / D₂) := by
    unfold bAdj
    conv_lhs => rw [arithHarmonicMean]
    simp only [hsum2, hD2.ne', ↓reduceIte, s]
  rw [hBint_eq, hBadj_eq, hMpos ha hc, hMpos hb hd, hMpos ha hb, hMpos hc hd]
  -- Reduce the rational identity cleanly: first clear `D₁, D₂` on the LHS before unfolding `D₁, D₂`!
  have hLHS : 2 * D₁ * D₂ *
      ((t * (D₁ / 2) + s * (2 * (t * ((a + c) / 2) + s * (2 * a * c / (a + c))) *
          (t * ((b + d) / 2) + s * (2 * b * d / (b + d))) / D₁)) -
       (t * (D₂ / 2) + s * (2 * (t * ((a + b) / 2) + s * (2 * a * b / (a + b))) *
          (t * ((c + d) / 2) + s * (2 * c * d / (c + d))) / D₂))) =
      D₂ * (t * D₁ ^ 2 + 4 * s * (t * ((a + c) / 2) + s * (2 * a * c / (a + c))) *
          (t * ((b + d) / 2) + s * (2 * b * d / (b + d)))) -
      D₁ * (t * D₂ ^ 2 + 4 * s * (t * ((a + b) / 2) + s * (2 * a * b / (a + b))) *
          (t * ((c + d) / 2) + s * (2 * c * d / (c + d)))) := by
    field_simp [hD1.ne', hD2.ne']; ring
  rw [hLHS]
  simp only [b₀, tb₁, b₂, D₁, D₂, Qx, den4, H₁, H₂, As, e₃, s]
  field_simp [hab.ne', hcd.ne', hac.ne', hbd.ne', he3.ne']
  ring

/-- Sign corollary of `arithHarmonic_pair_diff_bernstein`: for ANY `t ∈ (0, 1)` and ANY
    positive `a, b, c, d > 0` with `b < c` and `a < d`, `bAdj ≤ bInt` with equality iff `a d = b c`. -/
theorem arithHarmonic_adj_le_int_of_ordered {t a b c d : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbc : b < c) (had : a < d) :
    bAdj (arithHarmonicMean t) a b c d ≤ bInt (arithHarmonicMean t) a b c d ∧
    (bAdj (arithHarmonicMean t) a b c d = bInt (arithHarmonicMean t) a b c d ↔ a * d = b * c) := by
  have hs : 0 < 1 - t := by linarith
  have hid := arithHarmonic_pair_diff_bernstein ht0 ht1 ha hb hc hd
  dsimp only at hid
  set As := (a + b + c + d) / 2
  set H₁ := 2 * a * c / (a + c) + 2 * b * d / (b + d)
  set H₂ := 2 * a * b / (a + b) + 2 * c * d / (c + d)
  set D₁ := As * t + H₁ * (1 - t)
  set D₂ := As * t + H₂ * (1 - t)
  set den4 := (a + b) * (c + d) * (a + c) * (b + d)
  set e₃ := a * b * c + a * b * d + a * c * d + b * c * d
  set Qx := c ^ 2 * d ^ 2 * (a + b) + a ^ 2 * b ^ 2 * (c + d) + (a + b) * (c + d) * e₃
  have hAs : 0 < As := by positivity
  have hH1 : 0 < H₁ := by positivity
  have hH2 : 0 < H₂ := by positivity
  have hD1 : 0 < D₁ := by positivity
  have hD2 : 0 < D₂ := by positivity
  have hden4 : 0 < den4 := by positivity
  have he3 : 0 < e₃ := by positivity
  have hQx : 0 < Qx := by positivity
  have hcb : 0 < c - b := by linarith
  have hda : 0 < d - a := by linarith
  set K := (As * (c - b) * (d - a) / den4) * (t ^ 2 + (4 + (H₁ + H₂) / As) * t * (1 - t)) +
           (2 * H₁ * H₂ * (d - a) * (c - b) * Qx / (e₃ ^ 2 * den4)) * (1 - t) ^ 2
  have hK : 0 < K := by positivity
  have hfac : 2 * D₁ * D₂ * (bInt (arithHarmonicMean t) a b c d - bAdj (arithHarmonicMean t) a b c d) =
      t * (1 - t) * K * (a * d - b * c) ^ 2 := by
    rw [hid]; simp only [K]; ring
  have hDpos : 0 < 2 * D₁ * D₂ := by positivity
  constructor
  · have hnn : 0 ≤ 2 * D₁ * D₂ * (bInt (arithHarmonicMean t) a b c d - bAdj (arithHarmonicMean t) a b c d) := by
      rw [hfac]; positivity
    nlinarith
  · constructor
    · intro hEq
      have h0 : t * (1 - t) * K * (a * d - b * c) ^ 2 = 0 := by rw [← hfac, hEq, sub_self, mul_zero]
      have hpos : 0 < t * (1 - t) * K := by positivity
      have hsq0 : (a * d - b * c) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro hgp
      have h0 : 2 * D₁ * D₂ * (bInt (arithHarmonicMean t) a b c d - bAdj (arithHarmonicMean t) a b c d) = 0 := by
        rw [hfac, hgp, sub_self]; ring
      have hsub0 := (mul_eq_zero.mp h0).resolve_left hDpos.ne'
      linarith

/-- **THEOREM 6 (`arithHarmonic_global_polarized_dominance`)** (`M6`):
    For EVERY `θ ∈ (0, 1)` and EVERY strictly sorted positive quadruple `0 < x₁ < x₂ < x₃ < x₄`:
      1. `bAdj (M_θ) x ≤ bInt (M_θ) x`;
      2. `bInt (M_θ) x < bPol (M_θ) x` (strict inequality everywhere);
      3. Geometric-proportion rigidity: `bAdj (M_θ) x = bInt (M_θ) x ↔ x₁ * x₄ = x₂ * x₃`. -/
theorem arithHarmonic_global_polarized_dominance {θ x₁ x₂ x₃ x₄ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h1 : 0 < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    bAdj (arithHarmonicMean θ) x₁ x₂ x₃ x₄ ≤ bInt (arithHarmonicMean θ) x₁ x₂ x₃ x₄ ∧
    bInt (arithHarmonicMean θ) x₁ x₂ x₃ x₄ < bPol (arithHarmonicMean θ) x₁ x₂ x₃ x₄ ∧
    (bAdj (arithHarmonicMean θ) x₁ x₂ x₃ x₄ = bInt (arithHarmonicMean θ) x₁ x₂ x₃ x₄ ↔
      x₁ * x₄ = x₂ * x₃) := by
  have h2 : 0 < x₂ := by linarith
  have h3 : 0 < x₃ := by linarith
  have h4 : 0 < x₄ := by linarith
  have hpart1 := arithHarmonic_adj_le_int_of_ordered hθ0 hθ1 h1 h2 h3 h4 h23 (by linarith)
  -- Apply the EXACT SAME theorem at permuted `(x₁, x₃, x₄, x₂)` where `x₃ < x₄` and `x₁ < x₂`!
  have hpart2 := arithHarmonic_adj_le_int_of_ordered hθ0 hθ1 h1 h3 h4 h2 h34 h12
  have hsymM : ∀ u v : ℝ, arithHarmonicMean θ u v = arithHarmonicMean θ v u := by
    intro u v
    unfold arithHarmonicMean
    rw [add_comm u v, mul_right_comm 2 u v]
  have hpol_eq : bInt (arithHarmonicMean θ) x₁ x₃ x₄ x₂ = bPol (arithHarmonicMean θ) x₁ x₂ x₃ x₄ := by
    simp only [bInt, bPol, hsymM x₃ x₂]
  have hint_eq : bAdj (arithHarmonicMean θ) x₁ x₃ x₄ x₂ = bInt (arithHarmonicMean θ) x₁ x₂ x₃ x₄ := by
    simp only [bAdj, bInt, hsymM x₄ x₂]
  rw [hpol_eq, hint_eq] at hpart2
  have hne : bInt (arithHarmonicMean θ) x₁ x₂ x₃ x₄ ≠ bPol (arithHarmonicMean θ) x₁ x₂ x₃ x₄ := by
    intro hEq
    have hgp := hpart2.2.mp hEq
    nlinarith
  exact ⟨hpart1.1, lt_of_le_of_ne hpart2.1 hne, hpart1.2⟩

/-! ============================================================================
    SECTION 7: CATERPILLAR-OPTIMALITY BREAKDOWN & EXACT LIMIT `2` FOR `M_θ` (`M7`)
    ============================================================================ -/

/-- **THEOREM 7 (`arithHarmonic_caterpillar_breakdown_and_limit_two`)** (`M7`):
    For the arithmetic–harmonic blend `M_θ = θ A + (1 - θ) H`:
      1. Exact boundary witness at `θ = 1/20`, `x = (0, 2/25, 2/25, 1)`:
         `bPol > catMax4` strictly;
      2. Strictly positive witness at `θ = 1/20`, `x = (1/100000, 2/25, 2/25, 1)`:
         `bPol > catMax4` strictly;
      3. Exact asymptotic ratio limit `2` along `(0, √(θ/6), √(θ/6), 1)` as `θ → 0⁺`:
         `Tendsto (fun θ => bPol (M_θ) 0 √(θ/6) √(θ/6) 1 / catMax4 (M_θ) 0 √(θ/6) √(θ/6) 1) (𝓝[>] 0) (𝓝 2)`. -/
theorem arithHarmonic_caterpillar_breakdown_and_limit_two :
    catMax4 (arithHarmonicMean (1 / 20)) 0 (2 / 25) (2 / 25) 1 <
      bPol (arithHarmonicMean (1 / 20)) 0 (2 / 25) (2 / 25) 1 ∧
    catMax4 (arithHarmonicMean (1 / 20)) (1 / 100000) (2 / 25) (2 / 25) 1 <
      bPol (arithHarmonicMean (1 / 20)) (1 / 100000) (2 / 25) (2 / 25) 1 ∧
    Tendsto (fun θ : ℝ =>
      bPol (arithHarmonicMean θ) 0 (Real.sqrt (θ / 6)) (Real.sqrt (θ / 6)) 1 /
      catMax4 (arithHarmonicMean θ) 0 (Real.sqrt (θ / 6)) (Real.sqrt (θ / 6)) 1)
      (𝓝[>] 0) (𝓝 2) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold catMax4 bPol arithHarmonicMean; norm_num
  · unfold catMax4 bPol arithHarmonicMean; norm_num
  · have hs_tend : Tendsto (fun θ : ℝ => Real.sqrt (θ / 6)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ => Real.sqrt (θ / 6)) := by fun_prop
      have h0 : Tendsto (fun θ : ℝ => Real.sqrt (θ / 6)) (𝓝 0) (𝓝 0) := by
        simpa using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    let ratClean : ℝ → ℝ := fun s =>
      let num := 3 * s * (3 * s + 1) + (1 - 6 * s ^ 2) * (6 / (3 * s + 1))
      let v2 := 3 * s * (3 * s ^ 2 + 1) + (1 - 6 * s ^ 2) * (6 * s / (3 * s ^ 2 + 1))
      let den := 3 * (s ^ 2 * v2 + 1) + (1 - 6 * s ^ 2) * (2 * v2 / (s ^ 2 * v2 + 1))
      num / den
    have hcont : ContinuousAt ratClean 0 := by
      have hd1 : (3 * (0 : ℝ) + 1) ≠ 0 := by norm_num
      have hd2 : (3 * (0 : ℝ) ^ 2 + 1) ≠ 0 := by norm_num
      have hd3 : ((0 : ℝ) ^ 2 * (3 * 0 * (3 * 0 ^ 2 + 1) + (1 - 6 * 0 ^ 2) * (6 * 0 / (3 * 0 ^ 2 + 1))) + 1) ≠ 0 := by
        norm_num
      have hd4 : (3 * ((0 : ℝ) ^ 2 * (3 * 0 * (3 * 0 ^ 2 + 1) + (1 - 6 * 0 ^ 2) * (6 * 0 / (3 * 0 ^ 2 + 1))) + 1) +
        (1 - 6 * 0 ^ 2) * (2 * (3 * 0 * (3 * 0 ^ 2 + 1) + (1 - 6 * 0 ^ 2) * (6 * 0 / (3 * 0 ^ 2 + 1))) /
        ((0 : ℝ) ^ 2 * (3 * 0 * (3 * 0 ^ 2 + 1) + (1 - 6 * 0 ^ 2) * (6 * 0 / (3 * 0 ^ 2 + 1))) + 1))) ≠ 0 := by
        norm_num
      unfold ratClean
      fun_prop (disch := assumption)
    have hrat0 : ratClean 0 = 2 := by simp [ratClean]; norm_num
    have htend_clean : Tendsto (fun θ : ℝ => ratClean (Real.sqrt (θ / 6))) (𝓝[>] 0) (𝓝 2) := by
      rw [← hrat0]
      exact hcont.tendsto.comp hs_tend
    apply htend_clean.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 6)] with θ hθ
    rcases hθ with ⟨hθ0, hθ1⟩
    set s := Real.sqrt (θ / 6)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hsq : s ^ 2 = θ / 6 := Real.sq_sqrt (by linarith)
    have hθ_eq : θ = 6 * s ^ 2 := by linarith
    have hs1 : 1 - 6 * s ^ 2 > 0 := by linarith
    have hM01 : arithHarmonicMean θ 0 1 = 3 * s ^ 2 := by
      simp only [arithHarmonicMean]; norm_num; linarith
    have hMss : arithHarmonicMean θ s s = s := by
      have h2s : s + s ≠ 0 := by linarith
      simp only [arithHarmonicMean, h2s, ↓reduceIte]
      field_simp [hspos.ne']; ring
    have hM0s : arithHarmonicMean θ 0 s = 3 * s ^ 3 := by
      have h0s : 0 + s ≠ 0 := by linarith
      simp only [arithHarmonicMean, h0s, ↓reduceIte]; rw [hθ_eq]; ring
    have hsum_pol : 3 * s ^ 2 + s ≠ 0 := by positivity
    have hBpol : bPol (arithHarmonicMean θ) 0 s s 1 =
        s ^ 2 * (3 * s * (3 * s + 1) + (1 - 6 * s ^ 2) * (6 / (3 * s + 1))) := by
      unfold bPol
      rw [hM01, hMss]
      simp only [arithHarmonicMean, hsum_pol, ↓reduceIte, hθ_eq]
      have h3s1 : 3 * s + 1 ≠ 0 := by positivity
      field_simp [hspos.ne', hsum_pol, h3s1]; ring
    let v2 := 3 * s * (3 * s ^ 2 + 1) + (1 - 6 * s ^ 2) * (6 * s / (3 * s ^ 2 + 1))
    have hv2_pos : 0 < v2 := by simp only [v2]; positivity
    have hsum_c1 : 3 * s ^ 3 + s ≠ 0 := by positivity
    have hM_c1 : arithHarmonicMean θ (3 * s ^ 3) s = s ^ 2 * v2 := by
      simp only [arithHarmonicMean, hsum_c1, ↓reduceIte, hθ_eq, v2]
      have h3s21 : 3 * s ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hspos.ne', hsum_c1, h3s21]; ring
    have hsum_c2 : s ^ 2 * v2 + 1 ≠ 0 := by positivity
    have hCmax : catMax4 (arithHarmonicMean θ) 0 s s 1 =
        s ^ 2 * (3 * (s ^ 2 * v2 + 1) + (1 - 6 * s ^ 2) * (2 * v2 / (s ^ 2 * v2 + 1))) := by
      unfold catMax4
      rw [hM0s, hM_c1]
      simp only [arithHarmonicMean, hsum_c2, ↓reduceIte, hθ_eq]
      field_simp [hsum_c2]; ring
    rw [hBpol, hCmax]
    simp only [ratClean, v2]
    rw [mul_div_mul_left _ _ (sq_pos_of_pos hspos).ne']

/-! ============================================================================
    SECTION 8: UNBOUNDED POLARIZED-TO-CATERPILLAR EXPLOSION FOR GENUINELY
               CONCAVE HOMOGENEOUS MEANS `concaveMean k` (`M8`)
    ============================================================================ -/

/-- Genuinely concave (`ConcaveOn ℝ Set.univ`), symmetric, strictly increasing, degree-1
    homogeneous real mean family `M_k(x, y) := min(k x + k⁻³ y, k⁻³ x + k y, (x + y)/2)` for `k ≥ 4`. -/
def concaveMean (k : ℕ) (x y : ℝ) : ℝ :=
  min ((k : ℝ) * x + ((k : ℝ)⁻¹) ^ 3 * y)
    (min (((k : ℝ)⁻¹) ^ 3 * x + (k : ℝ) * y) ((x + y) / 2))

/-- All structural regularity properties of `concaveMean k` (`k ≥ 4`):
    symmetry, idempotence, positive degree-1 homogeneity, strict monotonicity on `ℝ²`,
    and **global concavity `ConcaveOn ℝ Set.univ`** (hence concave on `(0,∞)²` and `[0,∞)²`)! -/
theorem concaveMean_properties {k : ℕ} (hk : 4 ≤ k) :
    (∀ x y : ℝ, concaveMean k x y = concaveMean k y x) ∧
    (∀ x : ℝ, 0 ≤ x → concaveMean k x x = x) ∧
    (∀ t x y : ℝ, 0 ≤ t → concaveMean k (t * x) (t * y) = t * concaveMean k x y) ∧
    (∀ x₁ x₂ y₁ y₂ : ℝ, x₁ < x₂ → y₁ ≤ y₂ → concaveMean k x₁ y₁ < concaveMean k x₂ y₂) ∧
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => concaveMean k p.1 p.2) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk3pos : (0 : ℝ) < ((k : ℝ)⁻¹) ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [concaveMean]
    rw [add_comm x y, min_left_comm, add_comm ((k : ℝ) * x), add_comm (((k : ℝ)⁻¹) ^ 3 * x)]
  · intro x hx
    simp only [concaveMean]
    have h1 : (x + x) / 2 = x := by ring
    rw [h1]
    have hge : x ≤ (k : ℝ) * x + ((k : ℝ)⁻¹) ^ 3 * x := by nlinarith
    have hge2 : x ≤ ((k : ℝ)⁻¹) ^ 3 * x + (k : ℝ) * x := by nlinarith
    rw [min_eq_right hge2, min_eq_right hge]
  · intro t x y ht
    simp only [concaveMean]
    rw [mul_min_of_nonneg _ _ ht, mul_min_of_nonneg _ _ ht]
    congr 1
    · ring
    · congr 1 <;> ring
  · intro x₁ x₂ y₁ y₂ hx hy
    simp only [concaveMean]
    have h1 : (k : ℝ) * x₁ + ((k : ℝ)⁻¹) ^ 3 * y₁ < (k : ℝ) * x₂ + ((k : ℝ)⁻¹) ^ 3 * y₂ := by nlinarith
    have h2 : ((k : ℝ)⁻¹) ^ 3 * x₁ + (k : ℝ) * y₁ < ((k : ℝ)⁻¹) ^ 3 * x₂ + (k : ℝ) * y₂ := by nlinarith
    have h3 : (x₁ + y₁) / 2 < (x₂ + y₂) / 2 := by linarith
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) h1)
      (lt_min (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) h2)
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) h3))
  · refine ⟨convex_univ, fun p _ q _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, concaveMean]
    have hl1 : a * min ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2)
          (min (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2)) +
        b * min ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2)
          (min (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2)) ≤
        (k : ℝ) * (a * p.1 + b * q.1) + ((k : ℝ)⁻¹) ^ 3 * (a * p.2 + b * q.2) := by
      have hp := min_le_left ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2)
        (min (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2))
      have hq := min_le_left ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2)
        (min (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2))
      nlinarith
    have hl2 : a * min ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2)
          (min (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2)) +
        b * min ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2)
          (min (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2)) ≤
        ((k : ℝ)⁻¹) ^ 3 * (a * p.1 + b * q.1) + (k : ℝ) * (a * p.2 + b * q.2) := by
      have hp := (min_le_right ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2) _).trans
        (min_le_left (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2))
      have hq := (min_le_right ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2) _).trans
        (min_le_left (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2))
      nlinarith
    have hl3 : a * min ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2)
          (min (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2)) +
        b * min ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2)
          (min (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2)) ≤
        ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) / 2 := by
      have hp := (min_le_right ((k : ℝ) * p.1 + ((k : ℝ)⁻¹) ^ 3 * p.2) _).trans
        (min_le_right (((k : ℝ)⁻¹) ^ 3 * p.1 + (k : ℝ) * p.2) ((p.1 + p.2) / 2))
      have hq := (min_le_right ((k : ℝ) * q.1 + ((k : ℝ)⁻¹) ^ 3 * q.2) _).trans
        (min_le_right (((k : ℝ)⁻¹) ^ 3 * q.1 + (k : ℝ) * q.2) ((q.1 + q.2) / 2))
      nlinarith
    exact le_min hl1 (le_min hl2 hl3)

/-- **THEOREM 8 (`concave_mean_unbounded_ratio`)** (`M8`):
    For EVERY integer `k ≥ 4`, the genuinely concave homogeneous mean `concaveMean k` satisfies:
      1. Exact boundary ratio on `(0, k⁻², k⁻², 1)`:
         `bPol / catMax4 = k(k + 1) / (2(2k + 1))` (strictly `> 1` for all `k ≥ 4`);
      2. Exact **strictly positive** ratio on `(k⁻⁷, k⁻², k⁻², 1)`:
         `bPol / catMax4 = (k⁴ + k³ + 1) / (4 k² (k + 1))` (strictly `> 1` for all `k ≥ 4`);
      3. Strictly positive ratio diverges to `+∞` as `k → ∞` (`Filter.Tendsto ... atTop atTop`)! -/
theorem concave_mean_unbounded_ratio :
    (∀ k : ℕ, 4 ≤ k →
      bPol (concaveMean k) 0 (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 /
      catMax4 (concaveMean k) 0 (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 =
      (k : ℝ) * ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1))) ∧
    (∀ k : ℕ, 4 ≤ k →
      bPol (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 /
      catMax4 (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 =
      ((k : ℝ) ^ 4 + (k : ℝ) ^ 3 + 1) / (4 * (k : ℝ) ^ 2 * ((k : ℝ) + 1))) ∧
    Tendsto (fun k : ℕ =>
      bPol (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 /
      catMax4 (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1)
      atTop atTop := by
  have hbound : ∀ k : ℕ, 4 ≤ k →
      bPol (concaveMean k) 0 (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 /
      catMax4 (concaveMean k) 0 (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 =
      (k : ℝ) * ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1)) := by
    intro k hk
    have hr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    set r : ℝ := (k : ℝ)
    have hrpos : 0 < r := by linarith
    have hi : r⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hrpos (by norm_num)]; linarith
    have hi0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hrpos.le
    have h01 : concaveMean k 0 1 = r⁻¹ ^ 3 := by
      simp only [concaveMean, mul_zero, zero_add, mul_one]
      have h3 : r⁻¹ ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi0 hi 3).trans (by norm_num)
      have h1 : r⁻¹ ^ 3 ≤ r := by linarith
      have h2 : r⁻¹ ^ 3 ≤ 1 / 2 := by linarith
      exact min_eq_left (le_min h1 h2)
    have h22 : concaveMean k (r⁻¹ ^ 2) (r⁻¹ ^ 2) = r⁻¹ ^ 2 :=
      (concaveMean_properties hk).2.1 _ (by positivity)
    have hBpol : bPol (concaveMean k) 0 (r⁻¹ ^ 2) (r⁻¹ ^ 2) 1 = (r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 := by
      unfold bPol; rw [h01, h22]
      simp only [concaveMean]
      have h1 : (r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 ≤ r * r⁻¹ ^ 3 + r⁻¹ ^ 3 * r⁻¹ ^ 2 := by
        have hA : r * r⁻¹ ^ 3 = r⁻¹ ^ 2 := by field_simp [hrpos.ne']
        have hlt : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 := by nlinarith [pow_nonneg hi0 2]
        nlinarith [pow_nonneg hi0 5]
      have h2 : (r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 ≤ r⁻¹ ^ 3 * r⁻¹ ^ 3 + r * r⁻¹ ^ 2 := by
        have hA : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hrpos.ne']
        have hlt1 : r⁻¹ ^ 2 ≤ r⁻¹ := by nlinarith
        have hlt2 : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 := by nlinarith [pow_nonneg hi0 2]
        nlinarith [pow_nonneg hi0 6]
      rw [min_eq_right h2, min_eq_right h1]
    have h02 : concaveMean k 0 (r⁻¹ ^ 2) = r⁻¹ ^ 5 := by
      have h := (concaveMean_properties hk).2.2.1 (r⁻¹ ^ 2) 0 1 (by positivity)
      rw [mul_zero, mul_one, h01] at h
      rw [h]; ring
    have hc123 : concaveMean k (r⁻¹ ^ 5) (r⁻¹ ^ 2) = r⁻¹ ^ 4 + r⁻¹ ^ 5 := by
      simp only [concaveMean]
      have hA : r * r⁻¹ ^ 5 + r⁻¹ ^ 3 * r⁻¹ ^ 2 = r⁻¹ ^ 4 + r⁻¹ ^ 5 := by field_simp [hrpos.ne']
      rw [hA]
      have h1 : r⁻¹ ^ 4 + r⁻¹ ^ 5 ≤ r⁻¹ ^ 3 * r⁻¹ ^ 5 + r * r⁻¹ ^ 2 := by
        have hB : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hrpos.ne']
        have h3 : r⁻¹ ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi0 hi 3).trans (by norm_num)
        have h4 : r⁻¹ ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ hi0 hi 4).trans (by norm_num)
        have h4r : r⁻¹ ^ 4 ≤ r⁻¹ / 2 := by
          have : r⁻¹ ^ 4 = r⁻¹ ^ 3 * r⁻¹ := by ring
          nlinarith
        have h5r : r⁻¹ ^ 5 ≤ r⁻¹ / 2 := by
          have : r⁻¹ ^ 5 = r⁻¹ ^ 4 * r⁻¹ := by ring
          nlinarith
        nlinarith [pow_nonneg hi0 8]
      have h2 : r⁻¹ ^ 4 + r⁻¹ ^ 5 ≤ (r⁻¹ ^ 5 + r⁻¹ ^ 2) / 2 := by
        have h2a : r⁻¹ ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hi0 hi 2).trans (by norm_num)
        have h3a : r⁻¹ ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi0 hi 3).trans (by norm_num)
        have hmul : r⁻¹ ^ 2 + r⁻¹ ^ 3 / 2 ≤ 1 / 2 := by linarith
        have := mul_le_mul_of_nonneg_left hmul (pow_nonneg hi0 2)
        nlinarith
      exact min_eq_left (le_min h1 h2)
    have hCmax : catMax4 (concaveMean k) 0 (r⁻¹ ^ 2) (r⁻¹ ^ 2) 1 = 2 * r⁻¹ ^ 3 + r⁻¹ ^ 4 := by
      unfold catMax4; rw [h02, hc123]
      simp only [concaveMean, mul_one]
      have hA : r * (r⁻¹ ^ 4 + r⁻¹ ^ 5) + r⁻¹ ^ 3 = 2 * r⁻¹ ^ 3 + r⁻¹ ^ 4 := by
        field_simp [hrpos.ne']; ring
      rw [hA]
      have h3 : r⁻¹ ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi0 hi 3).trans (by norm_num)
      have h4 : r⁻¹ ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ hi0 hi 4).trans (by norm_num)
      have h1 : 2 * r⁻¹ ^ 3 + r⁻¹ ^ 4 ≤ r⁻¹ ^ 3 * (r⁻¹ ^ 4 + r⁻¹ ^ 5) + r := by
        nlinarith [pow_nonneg hi0 7, pow_nonneg hi0 8]
      have h2 : 2 * r⁻¹ ^ 3 + r⁻¹ ^ 4 ≤ (r⁻¹ ^ 4 + r⁻¹ ^ 5 + 1) / 2 := by
        nlinarith [pow_nonneg hi0 5]
      exact min_eq_left (le_min h1 h2)
    rw [hBpol, hCmax]
    have hden : 2 * r + 1 ≠ 0 := by linarith
    field_simp [hrpos.ne', hden]; ring
  have hpos_rat : ∀ k : ℕ, 4 ≤ k →
      bPol (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 /
      catMax4 (concaveMean k) (((k : ℝ)⁻¹) ^ 7) (((k : ℝ)⁻¹) ^ 2) (((k : ℝ)⁻¹) ^ 2) 1 =
      ((k : ℝ) ^ 4 + (k : ℝ) ^ 3 + 1) / (4 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
    intro k hk
    have hr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    set r : ℝ := (k : ℝ)
    have hrpos : 0 < r := by linarith
    have hi : r⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hrpos (by norm_num)]; linarith
    have hi0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hrpos.le
    have h2b : r⁻¹ ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ hi0 hi 2).trans (by norm_num)
    have h3b : r⁻¹ ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hi0 hi 3).trans (by norm_num)
    have h4b : r⁻¹ ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ hi0 hi 4).trans (by norm_num)
    have h5b : r⁻¹ ^ 5 ≤ 1 / 1024 := (pow_le_pow_left₀ hi0 hi 5).trans (by norm_num)
    have h6b : r⁻¹ ^ 6 ≤ 1 / 4096 := (pow_le_pow_left₀ hi0 hi 6).trans (by norm_num)
    have h14 : concaveMean k (r⁻¹ ^ 7) 1 = r⁻¹ ^ 6 + r⁻¹ ^ 3 := by
      simp only [concaveMean, mul_one]
      have hA : r * r⁻¹ ^ 7 + r⁻¹ ^ 3 = r⁻¹ ^ 6 + r⁻¹ ^ 3 := by field_simp [hrpos.ne']
      rw [hA]
      have h1 : r⁻¹ ^ 6 + r⁻¹ ^ 3 ≤ r⁻¹ ^ 3 * r⁻¹ ^ 7 + r := by nlinarith [pow_nonneg hi0 10]
      have h2 : r⁻¹ ^ 6 + r⁻¹ ^ 3 ≤ (r⁻¹ ^ 7 + 1) / 2 := by nlinarith [pow_nonneg hi0 7]
      exact min_eq_left (le_min h1 h2)
    have h22 : concaveMean k (r⁻¹ ^ 2) (r⁻¹ ^ 2) = r⁻¹ ^ 2 :=
      (concaveMean_properties hk).2.1 _ (by positivity)
    have hBpol : bPol (concaveMean k) (r⁻¹ ^ 7) (r⁻¹ ^ 2) (r⁻¹ ^ 2) 1 =
        (r⁻¹ ^ 6 + r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 := by
      unfold bPol; rw [h14, h22]
      simp only [concaveMean]
      have h1 : (r⁻¹ ^ 6 + r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 ≤
          r * (r⁻¹ ^ 6 + r⁻¹ ^ 3) + r⁻¹ ^ 3 * r⁻¹ ^ 2 := by
        have hA : r * (r⁻¹ ^ 6 + r⁻¹ ^ 3) + r⁻¹ ^ 3 * r⁻¹ ^ 2 = 2 * r⁻¹ ^ 5 + r⁻¹ ^ 2 := by
          field_simp [hrpos.ne']; ring
        rw [hA]
        have h3a : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 / 4 := by
          have : r⁻¹ ^ 3 = r⁻¹ ^ 2 * r⁻¹ := by ring
          nlinarith [pow_nonneg hi0 2]
        have h6a : r⁻¹ ^ 6 ≤ r⁻¹ ^ 5 / 4 := by
          have : r⁻¹ ^ 6 = r⁻¹ ^ 5 * r⁻¹ := by ring
          nlinarith [pow_nonneg hi0 5]
        nlinarith [pow_nonneg hi0 2, pow_nonneg hi0 5]
      have h2 : (r⁻¹ ^ 6 + r⁻¹ ^ 3 + r⁻¹ ^ 2) / 2 ≤
          r⁻¹ ^ 3 * (r⁻¹ ^ 6 + r⁻¹ ^ 3) + r * r⁻¹ ^ 2 := by
        have hA : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hrpos.ne']
        have h2a : r⁻¹ ^ 2 ≤ r⁻¹ / 4 := by
          have : r⁻¹ ^ 2 = r⁻¹ * r⁻¹ := by ring
          nlinarith
        have h3a : r⁻¹ ^ 3 ≤ r⁻¹ / 16 := by
          have : r⁻¹ ^ 3 = r⁻¹ ^ 2 * r⁻¹ := by ring
          nlinarith
        have h6a : r⁻¹ ^ 6 ≤ r⁻¹ / 16 := by
          have : r⁻¹ ^ 6 = r⁻¹ ^ 5 * r⁻¹ := by ring
          nlinarith
        nlinarith [pow_nonneg hi0 9, pow_nonneg hi0 6]
      rw [min_eq_right h2, min_eq_right h1]
    have h12 : concaveMean k (r⁻¹ ^ 7) (r⁻¹ ^ 2) = r⁻¹ ^ 6 + r⁻¹ ^ 5 := by
      simp only [concaveMean]
      have hA : r * r⁻¹ ^ 7 + r⁻¹ ^ 3 * r⁻¹ ^ 2 = r⁻¹ ^ 6 + r⁻¹ ^ 5 := by field_simp [hrpos.ne']
      rw [hA]
      have h1 : r⁻¹ ^ 6 + r⁻¹ ^ 5 ≤ r⁻¹ ^ 3 * r⁻¹ ^ 7 + r * r⁻¹ ^ 2 := by
        have hB : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hrpos.ne']
        have h5a : r⁻¹ ^ 5 ≤ r⁻¹ / 2 := by
          have : r⁻¹ ^ 5 = r⁻¹ ^ 4 * r⁻¹ := by ring
          nlinarith
        have h6a : r⁻¹ ^ 6 ≤ r⁻¹ / 2 := by
          have : r⁻¹ ^ 6 = r⁻¹ ^ 5 * r⁻¹ := by ring
          nlinarith
        nlinarith [pow_nonneg hi0 10]
      have h2 : r⁻¹ ^ 6 + r⁻¹ ^ 5 ≤ (r⁻¹ ^ 7 + r⁻¹ ^ 2) / 2 := by
        have hmul : r⁻¹ ^ 3 + r⁻¹ ^ 4 ≤ 1 / 2 := by linarith
        have := mul_le_mul_of_nonneg_left hmul (pow_nonneg hi0 2)
        nlinarith [pow_nonneg hi0 7]
      exact min_eq_left (le_min h1 h2)
    have hc123 : concaveMean k (r⁻¹ ^ 6 + r⁻¹ ^ 5) (r⁻¹ ^ 2) = 2 * r⁻¹ ^ 5 + r⁻¹ ^ 4 := by
      simp only [concaveMean]
      have hA : r * (r⁻¹ ^ 6 + r⁻¹ ^ 5) + r⁻¹ ^ 3 * r⁻¹ ^ 2 = 2 * r⁻¹ ^ 5 + r⁻¹ ^ 4 := by
        field_simp [hrpos.ne']; ring
      rw [hA]
      have h1 : 2 * r⁻¹ ^ 5 + r⁻¹ ^ 4 ≤ r⁻¹ ^ 3 * (r⁻¹ ^ 6 + r⁻¹ ^ 5) + r * r⁻¹ ^ 2 := by
        have hB : r * r⁻¹ ^ 2 = r⁻¹ := by field_simp [hrpos.ne']
        have h4a : r⁻¹ ^ 4 ≤ r⁻¹ / 2 := by
          have : r⁻¹ ^ 4 = r⁻¹ ^ 3 * r⁻¹ := by ring
          nlinarith
        have h5a : r⁻¹ ^ 5 ≤ r⁻¹ / 4 := by
          have : r⁻¹ ^ 5 = r⁻¹ ^ 4 * r⁻¹ := by ring
          nlinarith
        nlinarith [pow_nonneg hi0 9, pow_nonneg hi0 8]
      have h2 : 2 * r⁻¹ ^ 5 + r⁻¹ ^ 4 ≤ (r⁻¹ ^ 6 + r⁻¹ ^ 5 + r⁻¹ ^ 2) / 2 := by
        have hmul : 3 / 2 * r⁻¹ ^ 3 + r⁻¹ ^ 2 ≤ 1 / 2 := by linarith
        have := mul_le_mul_of_nonneg_left hmul (pow_nonneg hi0 2)
        nlinarith [pow_nonneg hi0 6]
      exact min_eq_left (le_min h1 h2)
    have hCmax : catMax4 (concaveMean k) (r⁻¹ ^ 7) (r⁻¹ ^ 2) (r⁻¹ ^ 2) 1 =
        2 * r⁻¹ ^ 4 + 2 * r⁻¹ ^ 3 := by
      unfold catMax4; rw [h12, hc123]
      simp only [concaveMean, mul_one]
      have hA : r * (2 * r⁻¹ ^ 5 + r⁻¹ ^ 4) + r⁻¹ ^ 3 = 2 * r⁻¹ ^ 4 + 2 * r⁻¹ ^ 3 := by
        field_simp [hrpos.ne']; ring
      rw [hA]
      have h1 : 2 * r⁻¹ ^ 4 + 2 * r⁻¹ ^ 3 ≤ r⁻¹ ^ 3 * (2 * r⁻¹ ^ 5 + r⁻¹ ^ 4) + r := by
        nlinarith [pow_nonneg hi0 8, pow_nonneg hi0 7]
      have h2 : 2 * r⁻¹ ^ 4 + 2 * r⁻¹ ^ 3 ≤ (2 * r⁻¹ ^ 5 + r⁻¹ ^ 4 + 1) / 2 := by
        nlinarith [pow_nonneg hi0 5]
      exact min_eq_left (le_min h1 h2)
    rw [hBpol, hCmax]
    have hden : r + 1 ≠ 0 := by linarith
    field_simp [hrpos.ne', hden]; ring
  refine ⟨hbound, hpos_rat, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.eventually_ge_atTop (max 4 (Nat.ceil (4 * B)))] with k hk
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hkB : 4 * B ≤ (k : ℝ) := by
    have : Nat.ceil (4 * B) ≤ k := le_trans (le_max_right _ _) hk
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  rw [hpos_rat k hk4]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hden : (0 : ℝ) < 4 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

/-- Non-concave piecewise-linear variant `M_k^{draft}(x, y) = min(k min + k⁻³ max, k⁻³ min + (1-k⁻³) max)`
    from preliminary exploration: we prove explicitly that it fails concavity along `x = y = 1`. -/
def draftPiecewiseMean (k : ℕ) (x y : ℝ) : ℝ :=
  min ((k : ℝ) * min x y + ((k : ℝ)⁻¹) ^ 3 * max x y)
      (((k : ℝ)⁻¹) ^ 3 * min x y + (1 - ((k : ℝ)⁻¹) ^ 3) * max x y)

theorem draft_piecewise_not_concave :
    ¬ ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun p : ℝ × ℝ => draftPiecewiseMean 4 p.1 p.2) := by
  intro hconc
  have hp : ((1 / 2 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by norm_num
  have hq : ((3 / 2 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by norm_num
  have hineq := hconc.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    draftPiecewiseMean] at hineq
  norm_num at hineq

/-! ============================================================================
    SECTION 9: 8-LEAF BREAKDOWN OF GREEDY ASSORTATIVE SEEDING FOR `H₁` (`M9`)
    ============================================================================ -/

/-- Helper: monotonicity of the classical Heronian mean `H₁(x, y) = (x + √(xy) + y) / 3`. -/
theorem heronian1_mono {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    heronianMean 1 x₁ y₁ ≤ heronianMean 1 x₂ y₂ := by
  simp only [heronianMean, one_mul]
  have hsq : Real.sqrt (x₁ * y₁) ≤ Real.sqrt (x₂ * y₂) :=
    Real.sqrt_le_sqrt (mul_le_mul hx hy hy₁ (le_trans hx₁ hx))
  linarith

/-- Evaluate a depth-3 balanced 8-leaf bracket `(((a,b),(c,d)), ((e,f),(g,h)))`. -/
def bal8 (M : ℝ → ℝ → ℝ) (a b c d e f g h : ℝ) : ℝ :=
  M (M (M a b) (M c d)) (M (M e f) (M g h))

/-- **THEOREM 9 (`eight_leaf_heronian_greedy_breakdown`)** (`M9`):
    Even though `H₁` is globally assortative on every 4-leaf balanced tree (`M5`),
    greedy assortative seeding FAILS on 8 leaves! Swapping the middle pair `(x₄, x₅)`
    across halves (`(((x₁,x₂),(x₃,x₅)), ((x₄,x₆),(x₇,x₈)))`) strictly beats the fully
    assortative bracket `(((x₁,x₂),(x₃,x₄)), ((x₅,x₆),(x₇,x₈)))` on BOTH:
      1. `x = (1, 1, 100, 100, 400, 400, 1600, 1600)` (certified via `< 3855 / 10 < 3856 / 10 <`);
      2. Strictly distinct `x = (1, 2, 100, 101, 400, 401, 1600, 1601)` (certified via `< 387 < 3872 / 10 <`)! -/
theorem eight_leaf_heronian_greedy_breakdown :
    bal8 (heronianMean 1) 1 1 100 100 400 400 1600 1600 <
      bal8 (heronianMean 1) 1 1 100 400 100 400 1600 1600 ∧
    bal8 (heronianMean 1) 1 2 100 101 400 401 1600 1601 <
      bal8 (heronianMean 1) 1 2 100 400 101 401 1600 1601 := by
  have hsq_ub : ∀ {x y : ℝ}, 0 < y → x < y ^ 2 → Real.sqrt x < y := fun hy hxy =>
    (Real.sqrt_lt' hy).mpr hxy
  have hsq_lb : ∀ {x y : ℝ}, 0 ≤ y → y ^ 2 < x → y < Real.sqrt x := fun hy hxy =>
    (Real.lt_sqrt hy).mpr hxy
  constructor
  · have hH_self : ∀ u : ℝ, 0 ≤ u → heronianMean 1 u u = u := by
      intro u hu; simp only [heronianMean, one_mul, ← sq, Real.sqrt_sq hu]; ring
    have h1_100 : heronianMean 1 1 100 = 37 := by
      simp only [heronianMean, one_mul]
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have h400_1600 : heronianMean 1 400 1600 = 2800 / 3 := by
      simp only [heronianMean, one_mul]
      rw [show (400 : ℝ) * 1600 = 800 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have h100_400 : heronianMean 1 100 400 = 700 / 3 := by
      simp only [heronianMean, one_mul]
      rw [show (100 : ℝ) * 400 = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hassort : bal8 (heronianMean 1) 1 1 100 100 400 400 1600 1600 < 3855 / 10 := by
      unfold bal8
      rw [hH_self 1 (by norm_num), hH_self 100 (by norm_num), hH_self 400 (by norm_num),
          hH_self 1600 (by norm_num), h1_100, h400_1600]
      simp only [heronianMean, one_mul]
      have hsq : Real.sqrt (37 * (2800 / 3)) < 186 := hsq_ub (by norm_num) (by norm_num)
      linarith
    have hswap : (3856 / 10 : ℝ) < bal8 (heronianMean 1) 1 1 100 400 100 400 1600 1600 := by
      unfold bal8
      rw [hH_self 1 (by norm_num), hH_self 1600 (by norm_num), h100_400]
      have hL : (831 / 10 : ℝ) < heronianMean 1 1 (700 / 3) := by
        simp only [heronianMean, one_mul]
        have hs : (152 / 10 : ℝ) < Real.sqrt (1 * (700 / 3)) := hsq_lb (by norm_num) (by norm_num)
        linarith
      have hR : (814 : ℝ) < heronianMean 1 (700 / 3) 1600 := by
        simp only [heronianMean, one_mul]
        have hs : (610 : ℝ) < Real.sqrt (700 / 3 * 1600) := hsq_lb (by norm_num) (by norm_num)
        linarith
      have hmono := heronian1_mono (by norm_num : (0 : ℝ) ≤ 831 / 10) (by norm_num : (0 : ℝ) ≤ 814) hL.le hR.le
      have hfin : (3856 / 10 : ℝ) < heronianMean 1 (831 / 10) 814 := by
        simp only [heronianMean, one_mul]
        have hs : (260 : ℝ) < Real.sqrt (831 / 10 * 814) := hsq_lb (by norm_num) (by norm_num)
        linarith
      linarith
    linarith
  · have hassort : bal8 (heronianMean 1) 1 2 100 101 400 401 1600 1601 < 387 := by
      unfold bal8
      have h12 : heronianMean 1 1 2 ≤ 148 / 100 := by
        simp only [heronianMean, one_mul]
        have hs : Real.sqrt (1 * 2) < 144 / 100 := hsq_ub (by norm_num) (by norm_num)
        linarith
      have h34 : heronianMean 1 100 101 ≤ 1006 / 10 := by
        simp only [heronianMean, one_mul]
        have hs : Real.sqrt (100 * 101) < 1008 / 10 := hsq_ub (by norm_num) (by norm_num)
        linarith
      have h56 : heronianMean 1 400 401 ≤ 4006 / 10 := by
        simp only [heronianMean, one_mul]
        have hs : Real.sqrt (400 * 401) < 4008 / 10 := hsq_ub (by norm_num) (by norm_num)
        linarith
      have h78 : heronianMean 1 1600 1601 ≤ 16006 / 10 := by
        simp only [heronianMean, one_mul]
        have hs : Real.sqrt (1600 * 1601) < 16008 / 10 := hsq_ub (by norm_num) (by norm_num)
        linarith
      have hL : heronianMean 1 (heronianMean 1 1 2) (heronianMean 1 100 101) ≤ 381 / 10 := by
        have hpos1 : 0 ≤ heronianMean 1 1 2 := by simp only [heronianMean]; positivity
        have hpos2 : 0 ≤ heronianMean 1 100 101 := by simp only [heronianMean]; positivity
        have hm := heronian1_mono hpos1 hpos2 h12 h34
        have hub : heronianMean 1 (148 / 100) (1006 / 10) ≤ 381 / 10 := by
          simp only [heronianMean, one_mul]
          have hs : Real.sqrt (148 / 100 * (1006 / 10)) < 1222 / 100 := hsq_ub (by norm_num) (by norm_num)
          linarith
        exact hm.trans hub
      have hR : heronianMean 1 (heronianMean 1 400 401) (heronianMean 1 1600 1601) ≤ 934 := by
        have hpos1 : 0 ≤ heronianMean 1 400 401 := by simp only [heronianMean]; positivity
        have hpos2 : 0 ≤ heronianMean 1 1600 1601 := by simp only [heronianMean]; positivity
        have hm := heronian1_mono hpos1 hpos2 h56 h78
        have hub : heronianMean 1 (4006 / 10) (16006 / 10) ≤ 934 := by
          simp only [heronianMean, one_mul]
          have hs : Real.sqrt (4006 / 10 * (16006 / 10)) < 8008 / 10 := hsq_ub (by norm_num) (by norm_num)
          linarith
        exact hm.trans hub
      have hposL : 0 ≤ heronianMean 1 (heronianMean 1 1 2) (heronianMean 1 100 101) := by
        simp only [heronianMean]; positivity
      have hposR : 0 ≤ heronianMean 1 (heronianMean 1 400 401) (heronianMean 1 1600 1601) := by
        simp only [heronianMean]; positivity
      have hm := heronian1_mono hposL hposR hL hR
      have hfin : heronianMean 1 (381 / 10) 934 < 387 := by
        simp only [heronianMean, one_mul]
        have hs : Real.sqrt (381 / 10 * 934) < 1889 / 10 := hsq_ub (by norm_num) (by norm_num)
        linarith
      linarith
    have hswap : (3872 / 10 : ℝ) < bal8 (heronianMean 1) 1 2 100 400 101 401 1600 1601 := by
      unfold bal8
      have h12 : (147 / 100 : ℝ) ≤ heronianMean 1 1 2 := by
        simp only [heronianMean, one_mul]
        have hs : (141 / 100 : ℝ) < Real.sqrt (1 * 2) := hsq_lb (by norm_num) (by norm_num)
        linarith
      have h35 : (2333 / 10 : ℝ) ≤ heronianMean 1 100 400 := by
        simp only [heronianMean, one_mul]
        rw [show (100 : ℝ) * 400 = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      have h46 : (2344 / 10 : ℝ) ≤ heronianMean 1 101 401 := by
        simp only [heronianMean, one_mul]
        have hs : (2012 / 10 : ℝ) < Real.sqrt (101 * 401) := hsq_lb (by norm_num) (by norm_num)
        linarith
      have h78 : (16004 / 10 : ℝ) ≤ heronianMean 1 1600 1601 := by
        simp only [heronianMean, one_mul]
        have hs : (16004 / 10 : ℝ) < Real.sqrt (1600 * 1601) := hsq_lb (by norm_num) (by norm_num)
        linarith
      have hL : (844 / 10 : ℝ) ≤ heronianMean 1 (heronianMean 1 1 2) (heronianMean 1 100 400) := by
        have hm := heronian1_mono (by norm_num) (by norm_num) h12 h35
        have hlb : (844 / 10 : ℝ) ≤ heronianMean 1 (147 / 100) (2333 / 10) := by
          simp only [heronianMean, one_mul]
          have hs : (185 / 10 : ℝ) < Real.sqrt (147 / 100 * (2333 / 10)) := hsq_lb (by norm_num) (by norm_num)
          linarith
        exact hlb.trans hm
      have hR : (8157 / 10 : ℝ) ≤ heronianMean 1 (heronianMean 1 101 401) (heronianMean 1 1600 1601) := by
        have hm := heronian1_mono (by norm_num) (by norm_num) h46 h78
        have hlb : (8157 / 10 : ℝ) ≤ heronianMean 1 (2344 / 10) (16004 / 10) := by
          simp only [heronianMean, one_mul]
          have hs : (6124 / 10 : ℝ) < Real.sqrt (2344 / 10 * (16004 / 10)) := hsq_lb (by norm_num) (by norm_num)
          linarith
        exact hlb.trans hm
      have hm := heronian1_mono (by norm_num) (by norm_num) hL hR
      have hfin : (3872 / 10 : ℝ) < heronianMean 1 (844 / 10) (8157 / 10) := by
        simp only [heronianMean, one_mul]
        have hs : (262 : ℝ) < Real.sqrt (844 / 10 * (8157 / 10)) := hsq_lb (by norm_num) (by norm_num)
        linarith
      linarith
    linarith

end BracketMeanAggregation

end

end
