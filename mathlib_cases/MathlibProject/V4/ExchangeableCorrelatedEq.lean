module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
  ExchangeableCorrelatedEq.lean
  Native Lean 4 (`v4.37.0-rc1`) + Mathlib formalization (zero `sorry`, zero `admit`,
  zero `native_decide`, zero custom ordered-field re-invention) for MSC2020 Route `60-2`
  (`60G09 → 91A10` — Finite Exchangeability → Symmetric Correlated Equilibria, v4.0 Redo `R05`).

  Every theorem is proved directly over an arbitrary Mathlib linearly ordered field
  `{F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]` (specializing immediately
  to `ℚ` and `ℝ`) using Mathlib's `Nat.choose`, `Nat.factorial`, `Finset.sum`, and `Finset.prod`.

  Prior-art attribution (honest boundary):
  - Diaconis & Freedman (1980, *Ann. Probab.*): finite exchangeability & hypergeometric urn kernels.
  - Aumann (1974, 1987): correlated equilibrium and the classical Chicken correlated equilibrium.
  - Stein, Ozdaglar & Parrilo (2010/2011/2013, *Games Econ. Behav.*) and Brandl & Brandt (2024):
    symmetric correlated equilibria (`SCE`) and the infinitely exchangeable endpoint `XESym` (`m = ∞`).
  - Rudov, Sandomirskiy & Yariv (2023/2025): finite-urn extreme-point structure at the `m = n` endpoint.
-/

namespace ExchangeableCorrelatedEq

open scoped BigOperators

/-! ## Section 1: Weak Compositions `allComps r n` and Multivariate Chu–Vandermonde (`M1a`) -/

/-- Append an entry `a` to a tuple `c : Fin r → ℕ` at the last coordinate `Fin.last r`. -/
def snocNat {r : ℕ} (c : Fin r → ℕ) (a : ℕ) : Fin (r + 1) → ℕ :=
  Fin.snoc c a

/-- Computable list of all `r`-part weak compositions of `n` (tuples `c : Fin r → ℕ` summing to `n`). -/
def allCompsList : (r n : ℕ) → List (Fin r → ℕ)
  | 0, 0 => [fun i => Fin.elim0 i]
  | 0, _ + 1 => []
  | r + 1, n =>
      (List.range (n + 1)).flatMap fun a =>
        (allCompsList r (n - a)).map fun c => snocNat c a

/-- Finite set of all `r`-part weak compositions of `n`: `{c : Fin r → ℕ | ∑ x, c x = n}`. -/
def allComps (r n : ℕ) : Finset (Fin r → ℕ) :=
  (allCompsList r n).toFinset

theorem sum_snocNat {r : ℕ} (c : Fin r → ℕ) (a : ℕ) :
    ∑ x : Fin (r + 1), snocNat c a x = (∑ x : Fin r, c x) + a := by
  rw [Fin.sum_univ_castSucc]
  simp [snocNat]

theorem prod_snocNat {r : ℕ} {α : Type*} [CommMonoid α] (f : Fin (r + 1) → ℕ → α)
    (c : Fin r → ℕ) (a : ℕ) :
    ∏ x : Fin (r + 1), f x (snocNat c a x) =
      (∏ x : Fin r, f x.castSucc (c x)) * f (Fin.last r) a := by
  rw [Fin.prod_univ_castSucc]
  simp [snocNat]

theorem mem_allCompsList (r n : ℕ) (c : Fin r → ℕ) :
    c ∈ allCompsList r n ↔ ∑ x : Fin r, c x = n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [allCompsList, List.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, iff_true]
      funext i; exact Fin.elim0 i
    | succ n =>
      simp [allCompsList]
  | succ r ih =>
    simp only [allCompsList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, c0, hc0, rfl⟩
      rw [sum_snocNat, (ih (n - a) c0).mp hc0]
      omega
    · intro hsum
      have hsplit : (∑ x : Fin r, c x.castSucc) + c (Fin.last r) = n := by
        simpa [Fin.sum_univ_castSucc] using hsum
      refine ⟨c (Fin.last r), by omega, Fin.init c, ?_, ?_⟩
      · rw [ih]
        have : ∑ x : Fin r, Fin.init c x = ∑ x : Fin r, c x.castSucc := rfl
        omega
      · funext x
        exact Fin.snoc_init_self c |> fun h => congrFun h x

theorem mem_allComps (r n : ℕ) (c : Fin r → ℕ) :
    c ∈ allComps r n ↔ ∑ x : Fin r, c x = n := by
  rw [allComps, List.mem_toFinset, mem_allCompsList]

/-- Product of binomial coefficients `∏ x : Fin r, (d x).choose (c x)`. -/
def multiChoose {r : ℕ} (d c : Fin r → ℕ) : ℕ :=
  ∏ x : Fin r, (d x).choose (c x)

theorem multiChoose_eq_zero_of_lt {r : ℕ} {d c : Fin r → ℕ} {x : Fin r} (h : d x < c x) :
    multiChoose d c = 0 := by
  unfold multiChoose
  exact Finset.prod_eq_zero (Finset.mem_univ x) (Nat.choose_eq_zero_of_lt h)

theorem multiChoose_self {r : ℕ} (c : Fin r → ℕ) : multiChoose c c = 1 := by
  unfold multiChoose
  exact Finset.prod_eq_one fun x _ => Nat.choose_self (c x)

theorem multiChoose_eq_of_same_sum {r : ℕ} {d c : Fin r → ℕ}
    (hsum : ∑ x : Fin r, d x = ∑ x : Fin r, c x) :
    (d = c → multiChoose d c = 1) ∧ (d ≠ c → multiChoose d c = 0) := by
  refine ⟨fun h => h ▸ multiChoose_self c, fun hne => ?_⟩
  by_contra hnz
  have hle : ∀ x : Fin r, c x ≤ d x := by
    intro x
    by_contra hlt
    exact hnz (multiChoose_eq_zero_of_lt (x := x) (by omega))
  have heq : ∀ x : Fin r, c x = d x := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x0, hx0⟩
    have hlt0 : c x0 < d x0 := lt_of_le_of_ne (hle x0) hx0
    have hsum_lt : ∑ x : Fin r, c x < ∑ x : Fin r, d x :=
      Finset.sum_lt_sum (fun x _ => hle x) ⟨x0, Finset.mem_univ x0, hlt0⟩
    omega
  exact hne (funext fun x => (heq x).symm)

theorem sum_allComps_succ {r n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (r + 1) → ℕ) → α) :
    ∑ c ∈ allComps (r + 1) n, f c =
      ∑ a ∈ Finset.range (n + 1), ∑ c0 ∈ allComps r (n - a), f (snocNat c0 a) := by
  trans ∑ x ∈ (Finset.range (n + 1)).sigma (fun a => allComps r (n - a)), f (snocNat x.2 x.1)
  · refine Finset.sum_bij (fun c _ => ⟨c (Fin.last r), Fin.init c⟩) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_allComps, Fin.sum_univ_castSucc] at hc
      simp only [Finset.mem_sigma, Finset.mem_range, mem_allComps]
      refine ⟨by omega, ?_⟩
      change ∑ x : Fin r, c x.castSucc = n - c (Fin.last r)
      omega
    · intro c1 _ c2 _ h
      have h1 : c1 (Fin.last r) = c2 (Fin.last r) := congrArg Sigma.fst h
      have h2 : Fin.init c1 = Fin.init c2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have he1 := Fin.snoc_init_self c1
      have he2 := Fin.snoc_init_self c2
      rw [← he1, ← he2, h1, h2]
    · intro ⟨a, c0⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_range, mem_allComps] at hmem
      refine ⟨snocNat c0 a, ?_, ?_⟩
      · rw [mem_allComps, sum_snocNat, hmem.2]; omega
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · simp [snocNat]
        · funext x; simp [snocNat, Fin.init]
    · intro c _
      have := Fin.snoc_init_self c
      simp [snocNat]
  · rw [Finset.sum_sigma]

/-- **Theorem 1 (`multivariate_vandermonde`, M1)**:
    General `(r, n)` multivariate Chu–Vandermonde identity over Mathlib's `Nat.choose` and `Finset`:
    `∑ c ∈ allComps r n, ∏ x, (d x).choose (c x) = (∑ x, d x).choose n`. -/
theorem multivariate_vandermonde (r n : ℕ) (d : Fin r → ℕ) :
    ∑ c ∈ allComps r n, multiChoose d c = (∑ x : Fin r, d x).choose n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      have hset : allComps 0 0 = {fun i => Fin.elim0 i} := by
        ext c; simp [mem_allComps]; funext i; exact Fin.elim0 i
      simp [hset, multiChoose]
    | succ n =>
      have hset : allComps 0 (n + 1) = ∅ := by
        ext c; simp [mem_allComps]
      simp [hset]
  | succ r ih =>
    rw [sum_allComps_succ, Fin.sum_univ_castSucc, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (∑ x : Fin r, d x.castSucc).choose i * (d (Fin.last r)).choose j)]
    rw [← Finset.sum_range_reflect (fun k => (∑ x : Fin r, d x.castSucc).choose k * (d (Fin.last r)).choose (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hprod : ∀ c0 : Fin r → ℕ,
        multiChoose d (snocNat c0 a) = multiChoose (Fin.init d) c0 * (d (Fin.last r)).choose a := by
      intro c0
      unfold multiChoose
      rw [Fin.prod_univ_castSucc]
      simp [snocNat, Fin.init]
    simp_rw [hprod, ← Finset.sum_mul, ih (n - a) (Fin.init d)]
    have h1 : n + 1 - 1 - a = n - a := by omega
    have h2 : n - (n - a) = a := by omega
    rw [h1, h2]
    rfl

/-! ## Section 2: Multivariate Hypergeometric Semigroup & Multinomial Invariance (`M1b`) -/

section FieldCore

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Multivariate hypergeometric transition probability `H_{n,m}(c | d)`. -/
def hyperGeomProb {r : ℕ} (n m : ℕ) (d c : Fin r → ℕ) : F :=
  (multiChoose d c : F) / (m.choose n : F)

/-- Hypergeometric pushforward `(H_{n,m} p)(c) = ∑_{d ∈ Comp(r, m)} H_{n,m}(c | d) * p(d)`. -/
def hyperGeomPush {r : ℕ} (n m : ℕ) (p : (Fin r → ℕ) → F) (c : Fin r → ℕ) : F :=
  ∑ d ∈ allComps r m, hyperGeomProb n m d c * p d

/-- Probability distribution on the simplex of `r`-part weak compositions of `n`. -/
def IsProbDist (r n : ℕ) (q : (Fin r → ℕ) → F) : Prop :=
  (∀ c ∈ allComps r n, 0 ≤ q c) ∧ ∑ c ∈ allComps r n, q c = 1

/-- **Theorem 2 (`hyperGeom_stochastic_and_identity`, M1)**:
    For every `r` and `n ≤ m`, `H_{n,m}` is column-stochastic, preserves probability distributions,
    and reduces to the identity operator when `m = n`. -/
theorem hyperGeom_stochastic_and_identity (r n m : ℕ) (hnm : n ≤ m) :
    (∀ d ∈ allComps r m,
      (∀ c ∈ allComps r n, (0 : F) ≤ hyperGeomProb n m d c) ∧
      ∑ c ∈ allComps r n, (hyperGeomProb n m d c : F) = 1) ∧
    (∀ p : (Fin r → ℕ) → F, IsProbDist r m p → IsProbDist r n (hyperGeomPush n m p)) ∧
    (∀ (p : (Fin r → ℕ) → F) (c : Fin r → ℕ), c ∈ allComps r n →
      hyperGeomPush n n p c = p c) := by
  have hcm_pos : (0 : F) < (m.choose n : F) := Nat.cast_pos.mpr (Nat.choose_pos hnm)
  have hcol : ∀ d ∈ allComps r m,
      (∀ c ∈ allComps r n, (0 : F) ≤ hyperGeomProb n m d c) ∧
      ∑ c ∈ allComps r n, (hyperGeomProb n m d c : F) = 1 := by
    intro d hd
    refine ⟨fun c _ => by unfold hyperGeomProb; positivity, ?_⟩
    unfold hyperGeomProb
    rw [← Finset.sum_div, ← Nat.cast_sum, multivariate_vandermonde, (mem_allComps r m d).mp hd]
    exact div_self (ne_of_gt hcm_pos)
  refine ⟨hcol, ?_, ?_⟩
  · intro p ⟨hp_nn, hp_sum⟩
    refine ⟨fun c hc => Finset.sum_nonneg fun d hd => mul_nonneg ((hcol d hd).1 c hc) (hp_nn d hd), ?_⟩
    unfold hyperGeomPush
    rw [Finset.sum_comm]
    calc ∑ d ∈ allComps r m, ∑ c ∈ allComps r n, hyperGeomProb n m d c * p d
        = ∑ d ∈ allComps r m, (∑ c ∈ allComps r n, hyperGeomProb n m d c) * p d := by
            refine Finset.sum_congr rfl fun d _ => (Finset.sum_mul ..).symm
      _ = ∑ d ∈ allComps r m, 1 * p d := by
            refine Finset.sum_congr rfl fun d hd => by rw [(hcol d hd).2]
      _ = 1 := by simp [hp_sum]
  · intro p c hc
    unfold hyperGeomPush
    rw [Finset.sum_eq_single c]
    · unfold hyperGeomProb
      rw [multiChoose_self, Nat.choose_self]
      simp
    · intro d hd hne
      unfold hyperGeomProb
      have hsum : ∑ x : Fin r, d x = ∑ x : Fin r, c x := by
        rw [(mem_allComps r n d).mp hd, (mem_allComps r n c).mp hc]
      rw [(multiChoose_eq_of_same_sum hsum).2 hne]
      simp
    · intro hnc; exact absurd hc hnc

/-- Scalar binomial absorption: `C(e, d) * C(d, c) = C(e, c) * C(e - c, d - c)` for `c ≤ d ≤ e`. -/
theorem choose_mul_choose_eq {e d c : ℕ} (hcd : c ≤ d) (hde : d ≤ e) :
    e.choose d * d.choose c = e.choose c * (e - c).choose (d - c) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hde
  have h2 := Nat.choose_mul_factorial_mul_factorial hcd
  have h3 := Nat.choose_mul_factorial_mul_factorial (hcd.trans hde)
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hde c)
  have hsub : e - c - (d - c) = e - d := by omega
  rw [hsub] at h4
  have hpos : 0 < c.factorial * (d - c).factorial * (e - d).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc e.choose d * d.choose c * (c.factorial * (d - c).factorial * (e - d).factorial)
      = e.choose d * (d.choose c * c.factorial * (d - c).factorial) * (e - d).factorial := by ring
    _ = e.choose d * d.factorial * (e - d).factorial := by rw [h2]
    _ = e.factorial := h1
    _ = e.choose c * c.factorial * (e - c).factorial := h3.symm
    _ = e.choose c * c.factorial * ((e - c).choose (d - c) * (d - c).factorial * (e - d).factorial) := by rw [h4]
    _ = e.choose c * (e - c).choose (d - c) * (c.factorial * (d - c).factorial * (e - d).factorial) := by ring

/-- Multivariate binomial absorption for count vectors `c ≤ d ≤ e`. -/
theorem multiChoose_mul_multiChoose {r : ℕ} {e d c : Fin r → ℕ}
    (hcd : ∀ x, c x ≤ d x) (hde : ∀ x, d x ≤ e x) :
    multiChoose e d * multiChoose d c =
      multiChoose e c * multiChoose (fun x => e x - c x) (fun x => d x - c x) := by
  unfold multiChoose
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => choose_mul_choose_eq (hcd x) (hde x)

/-- **Theorem 3 (`hyperGeom_tower_law`, M1)**:
    Exact semigroup composition `H_{n,m1} ∘ H_{m1,m2} = H_{n,m2}` for all `n ≤ m1 ≤ m2`. -/
theorem hyperGeom_tower_law (r n m1 m2 : ℕ) (h1 : n ≤ m1) (h2 : m1 ≤ m2)
    (p : (Fin r → ℕ) → F) (c : Fin r → ℕ) (hc : c ∈ allComps r n) :
    hyperGeomPush n m1 (hyperGeomPush m1 m2 p) c = hyperGeomPush n m2 p c := by
  unfold hyperGeomPush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hfactor : ∑ d ∈ allComps r m1, hyperGeomProb n m1 d c * (hyperGeomProb m1 m2 e d * p e) =
      (∑ d ∈ allComps r m1, hyperGeomProb n m1 d c * hyperGeomProb m1 m2 e d) * p e := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hfactor]
  congr 1
  have hcm1_ne : (m1.choose n : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h1).ne'
  have hcm2_ne : (m2.choose m1 : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h2).ne'
  have hcm3_ne : (m2.choose n : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (h1.trans h2)).ne'
  have hcomb_eq : (m2.choose m1 : F) * (m1.choose n : F) =
      (m2.choose n : F) * ((m2 - n).choose (m1 - n) : F) := by
    exact_mod_cast choose_mul_choose_eq h1 h2
  have hsum_nat : ∑ d ∈ allComps r m1, multiChoose e d * multiChoose d c =
      multiChoose e c * (m2 - n).choose (m1 - n) := by
    by_cases hce : ∀ x : Fin r, c x ≤ e x
    · have hsum_sub : ∑ x : Fin r, (e x - c x) = m2 - n := by
        have hadd : ∑ x : Fin r, ((e x - c x) + c x) = ∑ x : Fin r, e x :=
          Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hce x)
        rw [Finset.sum_add_distrib, (mem_allComps r n c).mp hc, (mem_allComps r m2 e).mp he] at hadd
        omega
      have hbij : ∑ d ∈ allComps r m1, multiChoose e d * multiChoose d c =
          ∑ d' ∈ allComps r (m1 - n), multiChoose e c * multiChoose (fun x => e x - c x) d' := by
        refine Finset.sum_bij_ne_zero (fun d _ _ x => d x - c x) ?_ ?_ ?_ ?_
        · intro d hd hnz
          have hcd : ∀ x : Fin r, c x ≤ d x := by
            intro x; by_contra hlt
            exact hnz (by rw [multiChoose_eq_zero_of_lt (by omega : d x < c x), mul_zero])
          rw [mem_allComps] at hd ⊢
          have hadd : ∑ x : Fin r, ((d x - c x) + c x) = ∑ x : Fin r, d x :=
            Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hcd x)
          rw [Finset.sum_add_distrib, (mem_allComps r n c).mp hc, hd] at hadd
          omega
        · intro d1 _ hnz1 d2 _ hnz2 heq
          have hcd1 : ∀ x : Fin r, c x ≤ d1 x := by
            intro x; by_contra hlt
            exact hnz1 (by rw [multiChoose_eq_zero_of_lt (by omega : d1 x < c x), mul_zero])
          have hcd2 : ∀ x : Fin r, c x ≤ d2 x := by
            intro x; by_contra hlt
            exact hnz2 (by rw [multiChoose_eq_zero_of_lt (by omega : d2 x < c x), mul_zero])
          funext x
          have hx := congrFun heq x
          have := hcd1 x; have := hcd2 x; omega
        · intro d' hd' hnz'
          have hd'e : ∀ x : Fin r, d' x ≤ e x - c x := by
            intro x; by_contra hlt
            exact hnz' (by rw [multiChoose_eq_zero_of_lt (d := fun y => e y - c y) (c := d') (x := x) (by omega), mul_zero])
          refine ⟨fun x => d' x + c x, ?_, ?_, ?_⟩
          · rw [mem_allComps] at hd' ⊢
            rw [Finset.sum_add_distrib, hd', (mem_allComps r n c).mp hc]
            omega
          · have hcd : ∀ x : Fin r, c x ≤ d' x + c x := fun x => Nat.le_add_left _ _
            have hde : ∀ x : Fin r, d' x + c x ≤ e x := fun x => by have := hd'e x; have := hce x; omega
            rw [multiChoose_mul_multiChoose hcd hde]
            simpa [Nat.add_sub_cancel] using hnz'
          · funext x; exact Nat.add_sub_cancel (d' x) (c x)
        · intro d _ hnz
          have hcd : ∀ x : Fin r, c x ≤ d x := by
            intro x; by_contra hlt
            exact hnz (by rw [multiChoose_eq_zero_of_lt (x := x) (by omega : d x < c x), mul_zero])
          have hde : ∀ x : Fin r, d x ≤ e x := by
            intro x; by_contra hlt
            exact hnz (by rw [multiChoose_eq_zero_of_lt (x := x) (by omega : e x < d x), zero_mul])
          exact multiChoose_mul_multiChoose hcd hde
      rw [hbij, ← Finset.mul_sum, multivariate_vandermonde, hsum_sub]
    · push Not at hce
      rcases hce with ⟨x0, hx0⟩
      rw [multiChoose_eq_zero_of_lt hx0, zero_mul]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hdx : d x0 < c x0
      · rw [multiChoose_eq_zero_of_lt hdx, mul_zero]
      · rw [multiChoose_eq_zero_of_lt (by omega : e x0 < d x0), zero_mul]
  have hpull : ∑ d ∈ allComps r m1, (hyperGeomProb n m1 d c : F) * hyperGeomProb m1 m2 e d =
      ((∑ d ∈ allComps r m1, multiChoose e d * multiChoose d c : ℕ) : F) /
        ((m2.choose m1 : F) * (m1.choose n : F)) := by
    unfold hyperGeomProb
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [hpull, hsum_nat, Nat.cast_mul, hcomb_eq]
  unfold hyperGeomProb
  have hcm4_ne : ((m2 - n).choose (m1 - n) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp

/-- Multinomial distribution `Mult(n; θ)(c) = (n! / ∏ x, (c x)!) * ∏ x, θ x ^ c x`. -/
def multinomialDist {r : ℕ} (n : ℕ) (θ : Fin r → F) (c : Fin r → ℕ) : F :=
  ((n.factorial : F) / ∏ x : Fin r, ((c x).factorial : F)) * ∏ x : Fin r, θ x ^ c x

/-- Multinomial theorem over `allComps r n`: `∑ c ∈ allComps r n, Mult(n; θ)(c) = (∑ x, θ x) ^ n`. -/
theorem multinomial_sum_eq_pow (r n : ℕ) (θ : Fin r → F) :
    ∑ c ∈ allComps r n, multinomialDist n θ c = (∑ x : Fin r, θ x) ^ n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      have hset : allComps 0 0 = {fun i => Fin.elim0 i} := by
        ext c; simp [mem_allComps]; funext i; exact Fin.elim0 i
      simp [hset, multinomialDist]
    | succ n =>
      have hset : allComps 0 (n + 1) = ∅ := by
        ext c; simp [mem_allComps]
      simp [hset]
  | succ r ih =>
    rw [sum_allComps_succ, Fin.sum_univ_castSucc, add_pow]
    rw [← Finset.sum_range_reflect (fun k => (∑ x : Fin r, θ x.castSucc) ^ k * θ (Fin.last r) ^ (n - k) * (n.choose k : F)) (n + 1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : n + 1 - 1 - a = n - a := by omega
    have hsub : n - (n - a) = a := by omega
    have hinit : ∑ x : Fin r, θ x.castSucc = ∑ x : Fin r, Fin.init θ x := rfl
    rw [h1, hsub, hinit, ← ih (n - a) (Fin.init θ)]
    have hch_symm : n.choose (n - a) = n.choose a := Nat.choose_symm han
    rw [hch_symm]
    have hfact_eq : (n.factorial : F) =
        ((n - a).factorial : F) * (a.factorial : F) * (n.choose a : F) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial han
      have hnat' : n.factorial = (n - a).factorial * a.factorial * n.choose a := by
        calc n.factorial = n.choose a * a.factorial * (n - a).factorial := hnat.symm
          _ = (n - a).factorial * a.factorial * n.choose a := by ring
      exact_mod_cast hnat'
    have hfa_ne : (a.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hfna_ne : ((n - a).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    unfold multinomialDist
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [snocNat, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
    have hprod_ne : (∏ x : Fin r, ((c0 x).factorial : F)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c0 x))
    rw [hfact_eq]
    field_simp

theorem multinomialDist_isProbDist (r n : ℕ) (θ : Fin r → F)
    (hθ_nn : ∀ x : Fin r, 0 ≤ θ x) (hθ_sum : ∑ x : Fin r, θ x = 1) :
    IsProbDist r n (multinomialDist n θ) := by
  refine ⟨fun c _ => ?_, ?_⟩
  · unfold multinomialDist
    have h1 : (0 : F) ≤ (n.factorial : F) / ∏ x : Fin r, ((c x).factorial : F) :=
      div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun x _ => Nat.cast_nonneg _)
    have h2 : (0 : F) ≤ ∏ x : Fin r, θ x ^ c x :=
      Finset.prod_nonneg fun x _ => pow_nonneg (hθ_nn x) (c x)
    exact mul_nonneg h1 h2
  · rw [multinomial_sum_eq_pow, hθ_sum, one_pow]

/-- **Theorem 4 (`hyperGeom_preserves_multinomial`, M1)**:
    For every `r`, every `n ≤ m`, every simplex parameter `θ` (`∑ x, θ x = 1`), and every `c ∈ allComps r n`:
    `H_{n,m}(Mult(m; θ))(c) = Mult(n; θ)(c)`. -/
theorem hyperGeom_preserves_multinomial (r n m : ℕ) (hnm : n ≤ m)
    (θ : Fin r → F) (hθ : ∑ x : Fin r, θ x = 1) (c : Fin r → ℕ) (hc : c ∈ allComps r n) :
    hyperGeomPush n m (multinomialDist m θ) c = multinomialDist n θ c := by
  unfold hyperGeomPush
  have hcm_ne : (m.choose n : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnm).ne'
  have hfm_eq : (m.factorial : F) / (m.choose n : F) =
      (n.factorial : F) * ((m - n).factorial : F) := by
    have hnat : m.choose n * n.factorial * (m - n).factorial = m.factorial :=
      Nat.choose_mul_factorial_mul_factorial hnm
    have hcast : (m.choose n : F) * (n.factorial : F) * ((m - n).factorial : F) = (m.factorial : F) := by
      exact_mod_cast hnat
    rw [div_eq_iff hcm_ne]
    linarith [hcast]
  have hbij : ∑ d ∈ allComps r m, hyperGeomProb n m d c * multinomialDist m θ d =
      ∑ d' ∈ allComps r (m - n), multinomialDist n θ c * multinomialDist (m - n) θ d' := by
    refine Finset.sum_bij_ne_zero (fun d _ _ x => d x - c x) ?_ ?_ ?_ ?_
    · intro d hd hnz
      have hcd : ∀ x : Fin r, c x ≤ d x := by
        intro x; by_contra hlt
        exact hnz (by unfold hyperGeomProb; rw [multiChoose_eq_zero_of_lt (by omega : d x < c x)]; simp)
      rw [mem_allComps] at hd ⊢
      have hadd : ∑ x : Fin r, ((d x - c x) + c x) = ∑ x : Fin r, d x :=
        Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hcd x)
      rw [Finset.sum_add_distrib, (mem_allComps r n c).mp hc, hd] at hadd
      omega
    · intro d1 _ hnz1 d2 _ hnz2 heq
      have hcd1 : ∀ x : Fin r, c x ≤ d1 x := by
        intro x; by_contra hlt
        exact hnz1 (by unfold hyperGeomProb; rw [multiChoose_eq_zero_of_lt (by omega : d1 x < c x)]; simp)
      have hcd2 : ∀ x : Fin r, c x ≤ d2 x := by
        intro x; by_contra hlt
        exact hnz2 (by unfold hyperGeomProb; rw [multiChoose_eq_zero_of_lt (by omega : d2 x < c x)]; simp)
      funext x
      have hx := congrFun heq x
      have := hcd1 x; have := hcd2 x; omega
    · intro d' hd' hnz'
      have hterm : hyperGeomProb n m (fun x => d' x + c x) c * multinomialDist m θ (fun x => d' x + c x) =
          multinomialDist n θ c * multinomialDist (m - n) θ d' := by
        unfold hyperGeomProb multinomialDist multiChoose
        have hch_prod : (∏ x : Fin r, ((d' x + c x).choose (c x) : F)) /
            (∏ x : Fin r, (((d' x + c x).factorial : F))) =
            1 / ((∏ x : Fin r, ((c x).factorial : F)) * (∏ x : Fin r, ((d' x).factorial : F))) := by
          have hden1 : (∏ x : Fin r, (((d' x + c x).factorial : F))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hden2 : (∏ x : Fin r, ((c x).factorial : F)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hden3 : (∏ x : Fin r, ((d' x).factorial : F)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [div_eq_div_iff hden1 (mul_ne_zero hden2 hden3), one_mul]
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun x _ => ?_
          have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (c x) (d' x))
          rw [Nat.add_sub_cancel, mul_assoc] at hnat
          exact_mod_cast hnat
        have hpow_prod : ∏ x : Fin r, θ x ^ (d' x + c x) =
            (∏ x : Fin r, θ x ^ c x) * (∏ x : Fin r, θ x ^ d' x) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun x _ => by rw [pow_add, mul_comm]
        rw [Nat.cast_prod, hpow_prod]
        calc ((∏ x : Fin r, ((d' x + c x).choose (c x) : F)) / (m.choose n : F)) *
              (((m.factorial : F) / ∏ x : Fin r, (((d' x + c x).factorial : F))) *
                ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ d' x))
            = ((m.factorial : F) / (m.choose n : F)) *
              ((∏ x : Fin r, ((d' x + c x).choose (c x) : F)) /
                ∏ x : Fin r, (((d' x + c x).factorial : F))) *
              ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ d' x) := by ring
          _ = ((n.factorial : F) * ((m - n).factorial : F)) *
              (1 / ((∏ x : Fin r, ((c x).factorial : F)) * ∏ x : Fin r, ((d' x).factorial : F))) *
              ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ d' x) := by rw [hfm_eq, hch_prod]
          _ = ((n.factorial : F) / ∏ x : Fin r, ((c x).factorial : F)) * (∏ x : Fin r, θ x ^ c x) *
              ((((m - n).factorial : F) / ∏ x : Fin r, ((d' x).factorial : F)) *
                ∏ x : Fin r, θ x ^ d' x) := by ring
      refine ⟨fun x => d' x + c x, ?_, ?_, ?_⟩
      · rw [mem_allComps] at hd' ⊢
        rw [Finset.sum_add_distrib, hd', (mem_allComps r n c).mp hc]
        omega
      · rw [hterm]; exact hnz'
      · funext x; exact Nat.add_sub_cancel (d' x) (c x)
    · intro d _ hnz
      have hcd : ∀ x : Fin r, c x ≤ d x := by
        intro x; by_contra hlt
        exact hnz (by unfold hyperGeomProb; rw [multiChoose_eq_zero_of_lt (by omega : d x < c x)]; simp)
      have hdeq : d = fun x => (d x - c x) + c x := funext fun x => (Nat.sub_add_cancel (hcd x)).symm
      conv_lhs => rw [hdeq]
      unfold hyperGeomProb multinomialDist multiChoose
      have hch_prod : (∏ x : Fin r, (((d x - c x) + c x).choose (c x) : F)) /
          (∏ x : Fin r, ((((d x - c x) + c x).factorial : F))) =
          1 / ((∏ x : Fin r, ((c x).factorial : F)) * (∏ x : Fin r, (((d x - c x).factorial : F)))) := by
        have hden1 : (∏ x : Fin r, ((((d x - c x) + c x).factorial : F))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hden2 : (∏ x : Fin r, ((c x).factorial : F)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hden3 : (∏ x : Fin r, (((d x - c x).factorial : F))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [div_eq_div_iff hden1 (mul_ne_zero hden2 hden3), one_mul]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (c x) (d x - c x))
        rw [Nat.add_sub_cancel, mul_assoc] at hnat
        exact_mod_cast hnat
      have hpow_prod : ∏ x : Fin r, θ x ^ ((d x - c x) + c x) =
          (∏ x : Fin r, θ x ^ c x) * (∏ x : Fin r, θ x ^ (d x - c x)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => by rw [pow_add, mul_comm]
      rw [Nat.cast_prod, hpow_prod]
      calc ((∏ x : Fin r, (((d x - c x) + c x).choose (c x) : F)) / (m.choose n : F)) *
            (((m.factorial : F) / ∏ x : Fin r, ((((d x - c x) + c x).factorial : F))) *
              ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ (d x - c x)))
          = ((m.factorial : F) / (m.choose n : F)) *
            ((∏ x : Fin r, (((d x - c x) + c x).choose (c x) : F)) /
              ∏ x : Fin r, ((((d x - c x) + c x).factorial : F))) *
            ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ (d x - c x)) := by ring
        _ = ((n.factorial : F) * ((m - n).factorial : F)) *
            (1 / ((∏ x : Fin r, ((c x).factorial : F)) * ∏ x : Fin r, (((d x - c x).factorial : F)))) *
            ((∏ x : Fin r, θ x ^ c x) * ∏ x : Fin r, θ x ^ (d x - c x)) := by rw [hfm_eq, hch_prod]
        _ = ((n.factorial : F) / ∏ x : Fin r, ((c x).factorial : F)) * (∏ x : Fin r, θ x ^ c x) *
            ((((m - n).factorial : F) / ∏ x : Fin r, (((d x - c x).factorial : F))) *
              ∏ x : Fin r, θ x ^ (d x - c x)) := by ring
  rw [hbij, ← Finset.mul_sum, multinomial_sum_eq_pow, hθ, one_pow, mul_one]

/-! ## Section 3: Symmetric Games, Hypergeometric IC Lifting Identity & Full Filtration (`M2`) -/

/-- Symmetric `n`-player `r`-action game: `G.u a c'` is the payoff to a player choosing action `a`
    when the remaining `n - 1` opponents' action counts are `c'`. -/
structure SymGame (r n : ℕ) (F : Type*) where
  u : Fin r → (Fin r → ℕ) → F

/-- Decrement coordinate `a` of a count vector `c` by `1`. -/
def decAt {r : ℕ} (c : Fin r → ℕ) (a : Fin r) : Fin r → ℕ :=
  fun x => if x = a then c x - 1 else c x

/-- Increment coordinate `a` of a count vector `c` by `1`. -/
def incAt {r : ℕ} (c : Fin r → ℕ) (a : Fin r) : Fin r → ℕ :=
  fun x => if x = a then c x + 1 else c x

theorem sum_incAt {r : ℕ} (c : Fin r → ℕ) (a : Fin r) :
    ∑ x : Fin r, incAt c a x = (∑ x : Fin r, c x) + 1 := by
  have h : ∑ x : Fin r, incAt c a x = ∑ x : Fin r, (c x + if x = a then 1 else 0) :=
    Finset.sum_congr rfl fun x _ => by unfold incAt; split <;> omega
  rw [h, Finset.sum_add_distrib]
  simp

theorem incAt_decAt {r : ℕ} {c : Fin r → ℕ} {a : Fin r} (ha : 1 ≤ c a) :
    incAt (decAt c a) a = c := by
  funext x; unfold incAt decAt
  by_cases hxa : x = a
  · subst hxa; simp; omega
  · simp [hxa]

theorem decAt_incAt {r : ℕ} (c : Fin r → ℕ) (a : Fin r) :
    decAt (incAt c a) a = c := by
  funext x; unfold incAt decAt
  by_cases hxa : x = a
  · subst hxa; simp
  · simp [hxa]

theorem sum_decAt {r : ℕ} {c : Fin r → ℕ} {a : Fin r} (ha : 1 ≤ c a) :
    ∑ x : Fin r, decAt c a x = (∑ x : Fin r, c x) - 1 := by
  have h := sum_incAt (decAt c a) a
  rw [incAt_decAt ha] at h
  omega

/-- Incentive-compatibility linear functional `L_{a → b}(q)` for a symmetric `n`-player `r`-action game. -/
def icFunc {r n : ℕ} (G : SymGame r n F) (q : (Fin r → ℕ) → F) (a b : Fin r) : F :=
  ∑ c ∈ allComps r n, (c a : F) * q c * (G.u a (decAt c a) - G.u b (decAt c a))

/-- Induced `m`-player random `n`-subsample game `G^{(m)}`. -/
def subsampleGame {r n : ℕ} (G : SymGame r n F) (m : ℕ) : SymGame r m F where
  u := fun a d' =>
    (∑ c' ∈ allComps r (n - 1), (multiChoose d' c' : F) * G.u a c') / (((m - 1).choose (n - 1) : ℕ) : F)

/-- Symmetric correlated equilibrium (`SCE`): probability distribution with all `L_{a → b}(q) ≥ 0`. -/
def InSCE {r n : ℕ} (G : SymGame r n F) (q : (Fin r → ℕ) → F) : Prop :=
  IsProbDist r n q ∧ ∀ a b : Fin r, 0 ≤ icFunc G q a b

/-- `m`-extendable symmetric correlated equilibrium (`SCE_m`). -/
def InSCE_m {r n : ℕ} (G : SymGame r n F) (m : ℕ) (q : (Fin r → ℕ) → F) : Prop :=
  InSCE G q ∧ ∃ p : (Fin r → ℕ) → F, IsProbDist r m p ∧ ∀ c ∈ allComps r n, hyperGeomPush n m p c = q c

/-- **Finitely supported** de Finetti mixture `q = ∑_{i=0}^{k-1} w_i Mult(n; θ_i)`. -/
def InDeFinetti (r n : ℕ) (q : (Fin r → ℕ) → F) : Prop :=
  ∃ (k : ℕ) (w : Fin k → F) (θ : Fin k → Fin r → F),
    (∀ i : Fin k, 0 ≤ w i) ∧
    ∑ i : Fin k, w i = 1 ∧
    (∀ i : Fin k, (∀ x : Fin r, 0 ≤ θ i x) ∧ ∑ x : Fin r, θ i x = 1) ∧
    (∀ c ∈ allComps r n, q c = ∑ i : Fin k, w i * multinomialDist n (θ i) c)

/-- Finitely supported de Finetti symmetric correlated equilibrium (`SCE_∞`). -/
def InSCE_inf {r n : ℕ} (G : SymGame r n F) (q : (Fin r → ℕ) → F) : Prop :=
  InSCE G q ∧ InDeFinetti r n q

/-- Expected total social welfare `W(G, q) = ∑_{c ∈ Comp(r, n)} q(c) * ∑_a c_a u_a(c - e_a)`. -/
def totalWelfare {r n : ℕ} (G : SymGame r n F) (q : (Fin r → ℕ) → F) : F :=
  ∑ c ∈ allComps r n, q c * ∑ a : Fin r, (c a : F) * G.u a (decAt c a)

/-- Scalar absorption `k * C(n, k) = n * C(n - 1, k - 1)` for `1 ≤ k`. -/
theorem mul_choose_eq_of_pos (n k : ℕ) (hk : 1 ≤ k) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases n with
    | zero => simp
    | succ n' =>
      by_cases hle : k' ≤ n'
      · have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hle)
        have h2 := Nat.choose_mul_factorial_mul_factorial hle
        have hsub : n' + 1 - (k' + 1) = n' - k' := by omega
        rw [hsub] at h1
        have hpos : 0 < k'.factorial * (n' - k').factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (k' + 1) * (n' + 1).choose (k' + 1) * (k'.factorial * (n' - k').factorial)
            = (n' + 1).choose (k' + 1) * ((k' + 1) * k'.factorial) * (n' - k').factorial := by ring
          _ = (n' + 1).choose (k' + 1) * (k' + 1).factorial * (n' - k').factorial := by
                rw [Nat.factorial_succ]
          _ = (n' + 1).factorial := h1
          _ = (n' + 1) * n'.factorial := Nat.factorial_succ n'
          _ = (n' + 1) * (n'.choose k' * k'.factorial * (n' - k').factorial) := by rw [h2]
          _ = (n' + 1) * n'.choose k' * (k'.factorial * (n' - k').factorial) := by ring
      · have hgt : n' < k' := by omega
        simp only [Nat.add_sub_cancel]
        rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hgt), Nat.choose_eq_zero_of_lt hgt]
        simp

/-- Multivariate absorption `c a * multiChoose d c = d a * multiChoose (decAt d a) (decAt c a)` for `1 ≤ c a`. -/
theorem mul_multiChoose_eq {r : ℕ} (d c : Fin r → ℕ) (a : Fin r) (hca : 1 ≤ c a) :
    c a * multiChoose d c = d a * multiChoose (decAt d a) (decAt c a) := by
  unfold multiChoose
  rw [← Finset.mul_prod_erase Finset.univ (fun x => (d x).choose (c x)) (Finset.mem_univ a)]
  rw [← Finset.mul_prod_erase Finset.univ (fun x => (decAt d a x).choose (decAt c a x)) (Finset.mem_univ a)]
  have herase : ∏ x ∈ Finset.univ.erase a, (decAt d a x).choose (decAt c a x) =
      ∏ x ∈ Finset.univ.erase a, (d x).choose (c x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    simp [decAt, hne]
  rw [herase, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [decAt, ↓reduceIte]
  exact mul_choose_eq_of_pos (d a) (c a) hca

/-- **Theorem 5 (`hyperGeom_ic_lifting_identity`, M2)**:
    For every `r`, every `n ≥ 1`, every `m ≥ n`, every symmetric game `G`, every `p`, and every `a, b : Fin r`:
    `icFunc G (hyperGeomPush n m p) a b = (n / m) * icFunc (subsampleGame G m) p a b`. -/
theorem hyperGeom_ic_lifting_identity {r n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (G : SymGame r n F) (p : (Fin r → ℕ) → F) (a b : Fin r) :
    icFunc G (hyperGeomPush n m p) a b =
      ((n : F) / (m : F)) * icFunc (subsampleGame G m) p a b := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hn_ne : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcmn_ne : (m.choose n : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnm).ne'
  have hcm1_ne : ((m - 1).choose (n - 1) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hratio : (1 : F) / (m.choose n : F) =
      ((n : F) / (m : F)) / ((m - 1).choose (n - 1) : F) := by
    have habs : (n : F) * (m.choose n : F) = (m : F) * ((m - 1).choose (n - 1) : F) := by
      exact_mod_cast mul_choose_eq_of_pos m n hn
    field_simp
    linarith
  unfold icFunc hyperGeomPush
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hinner : ∑ c ∈ allComps r n, (c a : F) * (hyperGeomProb n m d c * p d) * (G.u a (decAt c a) - G.u b (decAt c a)) =
      ∑ c' ∈ allComps r (n - 1),
        ((n : F) / (m : F)) * ((d a : F) * p d * ((multiChoose (decAt d a) c' : F) * (G.u a c' - G.u b c') / ((m - 1).choose (n - 1) : F))) := by
    refine Finset.sum_bij_ne_zero (fun c _ _ => decAt c a) ?_ ?_ ?_ ?_
    · intro c hc hnz
      have hca : 1 ≤ c a := by
        by_contra h0; push Not at h0
        have : c a = 0 := by omega
        exact hnz (by simp [this])
      rw [mem_allComps] at hc ⊢
      rw [sum_decAt hca, hc]
    · intro c1 _ hnz1 c2 _ hnz2 heq
      have hca1 : 1 ≤ c1 a := by
        by_contra h0; push Not at h0
        have : c1 a = 0 := by omega
        exact hnz1 (by simp [this])
      have hca2 : 1 ≤ c2 a := by
        by_contra h0; push Not at h0
        have : c2 a = 0 := by omega
        exact hnz2 (by simp [this])
      rw [← incAt_decAt hca1, ← incAt_decAt hca2, heq]
    · intro c' hc' hnz'
      have hterm : (incAt c' a a : F) * (hyperGeomProb n m d (incAt c' a) * p d) *
          (G.u a (decAt (incAt c' a) a) - G.u b (decAt (incAt c' a) a)) =
          ((n : F) / (m : F)) * ((d a : F) * p d *
            ((multiChoose (decAt d a) c' : F) * (G.u a c' - G.u b c') / ((m - 1).choose (n - 1) : F))) := by
        have hca : 1 ≤ incAt c' a a := by simp [incAt]
        have hmc : ((incAt c' a a : ℕ) : F) * (multiChoose d (incAt c' a) : F) =
            (d a : F) * (multiChoose (decAt d a) c' : F) := by
          have := mul_multiChoose_eq d (incAt c' a) a hca
          rw [decAt_incAt] at this
          exact_mod_cast this
        rw [decAt_incAt]
        unfold hyperGeomProb
        have h1 : (incAt c' a a : F) * ((multiChoose d (incAt c' a) : F) / (m.choose n : F) * p d) =
            ((incAt c' a a : F) * (multiChoose d (incAt c' a) : F)) * (1 / (m.choose n : F)) * p d := by ring
        rw [h1, hmc, hratio]
        ring
      refine ⟨incAt c' a, ?_, ?_, decAt_incAt c' a⟩
      · rw [mem_allComps] at hc' ⊢
        rw [sum_incAt, hc']; omega
      · rw [hterm]; exact hnz'
    · intro c _ hnz
      have hca : 1 ≤ c a := by
        by_contra h0; push Not at h0
        have : c a = 0 := by omega
        exact hnz (by simp [this])
      have hmc : (c a : F) * (multiChoose d c : F) =
          (d a : F) * (multiChoose (decAt d a) (decAt c a) : F) := by
        exact_mod_cast mul_multiChoose_eq d c a hca
      unfold hyperGeomProb
      have h1 : (c a : F) * ((multiChoose d c : F) / (m.choose n : F) * p d) =
          ((c a : F) * (multiChoose d c : F)) * (1 / (m.choose n : F)) * p d := by ring
      rw [h1, hmc, hratio]
      ring
  rw [hinner]
  unfold subsampleGame
  simp only
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Congruence of `icFunc` for distributions agreeing on `allComps r n`. -/
theorem icFunc_congr {r n : ℕ} (G : SymGame r n F) {q1 q2 : (Fin r → ℕ) → F}
    (h : ∀ c ∈ allComps r n, q1 c = q2 c) (a b : Fin r) :
    icFunc G q1 a b = icFunc G q2 a b := by
  unfold icFunc
  refine Finset.sum_congr rfl fun c hc => by rw [h c hc]

/-- **Theorem 6 (`sce_m_exact_lifting_and_filtration`, M2)**:
    1. Exact lifting equivalence: `InSCE G (H_{n,m} p) ↔ InSCE (subsampleGame G m) p`;
    2. Automatic subsample-game equilibrium for any `m`-extension `p` of `q ∈ SCE_m(G)`;
    3. Full monotone filtration: `SCE_∞(G) ⊆ SCE_{m2}(G) ⊆ SCE_{m1}(G) ⊆ SCE_n(G) = SCE(G)`. -/
theorem sce_m_exact_lifting_and_filtration {r n : ℕ} (hn : 1 ≤ n) (G : SymGame r n F) :
    (∀ (m : ℕ) (_hnm : n ≤ m) (p : (Fin r → ℕ) → F), IsProbDist r m p →
      (InSCE G (hyperGeomPush n m p) ↔ InSCE (subsampleGame G m) p)) ∧
    (∀ (m : ℕ) (_hnm : n ≤ m) (q p : (Fin r → ℕ) → F),
      InSCE G q → IsProbDist r m p → (∀ c ∈ allComps r n, hyperGeomPush n m p c = q c) →
      InSCE (subsampleGame G m) p) ∧
    (∀ (m : ℕ) (_hnm : n ≤ m) (q : (Fin r → ℕ) → F), InSCE_inf G q → InSCE_m G m q) ∧
    (∀ (m1 m2 : ℕ) (_h1 : n ≤ m1) (_h2 : m1 ≤ m2) (q : (Fin r → ℕ) → F),
      InSCE_m G m2 q → InSCE_m G m1 q) ∧
    (∀ (q : (Fin r → ℕ) → F), InSCE_m G n q ↔ InSCE G q) := by
  have hlift : ∀ (m : ℕ) (hnm : n ≤ m) (p : (Fin r → ℕ) → F), IsProbDist r m p →
      (InSCE G (hyperGeomPush n m p) ↔ InSCE (subsampleGame G m) p) := by
    intro m hnm p hp
    have hpos : (0 : F) < (n : F) / (m : F) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    constructor
    · intro ⟨_, hic⟩
      refine ⟨hp, fun a b => ?_⟩
      have h := hic a b
      rw [hyperGeom_ic_lifting_identity hn hnm G p a b] at h
      exact nonneg_of_mul_nonneg_right h hpos
    · intro ⟨_, hic⟩
      refine ⟨(hyperGeom_stochastic_and_identity r n m hnm).2.1 p hp, fun a b => ?_⟩
      rw [hyperGeom_ic_lifting_identity hn hnm G p a b]
      exact mul_nonneg (le_of_lt hpos) (hic a b)
  refine ⟨hlift, ?_, ?_, ?_, ?_⟩
  · intro m hnm q p hq hp heq
    have hpush_sce : InSCE G (hyperGeomPush n m p) := by
      refine ⟨(hyperGeom_stochastic_and_identity r n m hnm).2.1 p hp, fun a b => ?_⟩
      rw [icFunc_congr G heq a b]
      exact hq.2 a b
    exact (hlift m hnm p hp).mp hpush_sce
  · intro m hnm q ⟨hq_sce, k, w, θ, hw_nn, hw_sum, hθ, hq_eq⟩
    refine ⟨hq_sce, fun d => ∑ i : Fin k, w i * multinomialDist m (θ i) d, ?_, ?_⟩
    · refine ⟨fun d hd => Finset.sum_nonneg fun i _ =>
          mul_nonneg (hw_nn i) ((multinomialDist_isProbDist r m (θ i) (hθ i).1 (hθ i).2).1 d hd), ?_⟩
      rw [Finset.sum_comm]
      calc ∑ i : Fin k, ∑ d ∈ allComps r m, w i * multinomialDist m (θ i) d
          = ∑ i : Fin k, w i * ∑ d ∈ allComps r m, multinomialDist m (θ i) d :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = ∑ i : Fin k, w i * 1 :=
              Finset.sum_congr rfl fun i _ => by rw [(multinomialDist_isProbDist r m (θ i) (hθ i).1 (hθ i).2).2]
        _ = 1 := by simp [hw_sum]
    · intro c hc
      unfold hyperGeomPush
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [hq_eq c hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ d ∈ allComps r m, hyperGeomProb n m d c * (w i * multinomialDist m (θ i) d)
          = w i * ∑ d ∈ allComps r m, hyperGeomProb n m d c * multinomialDist m (θ i) d := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by ring
        _ = w i * multinomialDist n (θ i) c := by
              rw [← hyperGeomPush, hyperGeom_preserves_multinomial r n m hnm (θ i) (hθ i).2 c hc]
  · intro m1 m2 h1 h2 q ⟨hq_sce, p, hp, hpush⟩
    refine ⟨hq_sce, hyperGeomPush m1 m2 p, (hyperGeom_stochastic_and_identity r m1 m2 h2).2.1 p hp, ?_⟩
    intro c hc
    rw [hyperGeom_tower_law r n m1 m2 h1 h2 p c hc, hpush c hc]
  · intro q
    constructor
    · exact fun h => h.1
    · intro hq
      refine ⟨hq, q, hq.1, fun c hc => (hyperGeom_stochastic_and_identity r n n (le_refl n)).2.2 q c hc⟩

/-! ## Section 4: Binary Single-Crossing de Finetti Collapse & Immediate Collapse Dichotomy (`M3`) -/

/-- Binary count vector `(n - k, k) : Fin 2 → ℕ` with `k` players choosing action `1`. -/
def binComp (n k : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then n - k else k

@[simp] theorem binComp_zero (n k : ℕ) : binComp n k 0 = n - k := rfl
@[simp] theorem binComp_one (n k : ℕ) : binComp n k 1 = k := rfl

/-- Binary simplex parameter `(1 - t, t) : Fin 2 → F`. -/
def binTheta (t : F) : Fin 2 → F :=
  fun i => if i = 0 then 1 - t else t

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem binTheta_zero (t : F) : binTheta t 0 = 1 - t := rfl
omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem binTheta_one (t : F) : binTheta t 1 = t := rfl

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

@[simp] theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-- Construct a 2-action symmetric `n`-player game from payoff functions `u0, u1 : ℕ → F`
    indexed by the number of opponents choosing action `1`. -/
def mkBinGame (n : ℕ) (u0 u1 : ℕ → F) : SymGame 2 n F where
  u := fun a c' => if a = 0 then u0 (c' 1) else u1 (c' 1)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem mkBinGame_zero (n : ℕ) (u0 u1 : ℕ → F) (c' : Fin 2 → ℕ) :
    (mkBinGame n u0 u1).u 0 c' = u0 (c' 1) := rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem mkBinGame_one (n : ℕ) (u0 u1 : ℕ → F) (c' : Fin 2 → ℕ) :
    (mkBinGame n u0 u1).u 1 c' = u1 (c' 1) := rfl

/-- Marginal incentive Bernstein polynomial `g(t) = ∑_{k=0}^{n-1} C(n-1, k) t^k (1-t)^{n-1-k} (u1 k - u0 k)`. -/
def binMargPoly (n : ℕ) (u0 u1 : ℕ → F) (t : F) : F :=
  ∑ k ∈ Finset.range n, (((n - 1).choose k : ℕ) : F) * t ^ k * (1 - t) ^ (n - 1 - k) * (u1 k - u0 k)

theorem binComp_mem_allComps {n k : ℕ} (hk : k ≤ n) : binComp n k ∈ allComps 2 n := by
  rw [mem_allComps, Fin.sum_univ_two, binComp_zero, binComp_one]
  omega

theorem sum_allComps_two {n : ℕ} {α : Type*} [AddCommMonoid α] (f : (Fin 2 → ℕ) → α) :
    ∑ c ∈ allComps 2 n, f c = ∑ k ∈ Finset.range (n + 1), f (binComp n k) := by
  refine Finset.sum_bij (fun c _ => c 1) ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_allComps, Fin.sum_univ_two] at hc
    rw [Finset.mem_range]
    omega
  · intro c1 hc1 c2 hc2 h1
    rw [mem_allComps, Fin.sum_univ_two] at hc1 hc2
    funext i
    rcases fin2_cases i with rfl | rfl
    · omega
    · exact h1
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨binComp n k, binComp_mem_allComps hkn, binComp_one n k⟩
  · intro c hc
    rw [mem_allComps, Fin.sum_univ_two] at hc
    congr 1
    funext i
    rcases fin2_cases i with rfl | rfl
    · rw [binComp_zero]; omega
    · rw [binComp_one]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem binTheta_sum (t : F) : ∑ x : Fin 2, binTheta t x = 1 := by
  rw [Fin.sum_univ_two, binTheta_zero, binTheta_one]
  ring

theorem binTheta_nonneg {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ∀ x : Fin 2, 0 ≤ binTheta t x := by
  intro x
  rcases fin2_cases x with rfl | rfl
  · rw [binTheta_zero]; linarith
  · rw [binTheta_one]; exact ht0

theorem multinomialDist_bin {n k : ℕ} (hk : k ≤ n) (t : F) :
    multinomialDist n (binTheta t) (binComp n k) =
      (n.choose k : F) * (1 - t) ^ (n - k) * t ^ k := by
  unfold multinomialDist
  rw [Fin.prod_univ_two, Fin.prod_univ_two, binComp_zero, binComp_one, binTheta_zero, binTheta_one]
  have hnat := Nat.choose_mul_factorial_mul_factorial hk
  have hcast : (n.choose k : F) * (k.factorial : F) * ((n - k).factorial : F) = (n.factorial : F) := by
    exact_mod_cast hnat
  have hfk : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← hcast]
  field_simp

theorem decAt_binComp_zero {n k : ℕ} : decAt (binComp n k) 0 1 = k := by
  simp [decAt]

theorem decAt_binComp_one {n k : ℕ} : decAt (binComp n k) 1 1 = k - 1 := by
  simp [decAt]

theorem icFunc_bin_01 {n : ℕ} (_hn : 1 ≤ n) (u0 u1 : ℕ → F) (t : F) :
    icFunc (mkBinGame n u0 u1) (multinomialDist n (binTheta t)) 0 1 =
      -(n : F) * (1 - t) * binMargPoly n u0 u1 t := by
  unfold icFunc binMargPoly
  rw [sum_allComps_two, Finset.sum_range_succ, Finset.mul_sum]
  have hlast : (binComp n n 0 : F) * multinomialDist n (binTheta t) (binComp n n) *
      ((mkBinGame n u0 u1).u 0 (decAt (binComp n n) 0) - (mkBinGame n u0 u1).u 1 (decAt (binComp n n) 0)) = 0 := by
    simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  rw [multinomialDist_bin (le_of_lt hkn)]
  have hpow : (1 - t) ^ (n - k) = (1 - t) * (1 - t) ^ (n - 1 - k) := by
    have heq : n - k = (n - 1 - k) + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  have hchoose : ((n - k : ℕ) : F) * (n.choose k : F) = (n : F) * ((n - 1).choose k : F) := by
    have hsym1 := Nat.choose_symm (le_of_lt hkn)
    have hsym2 := Nat.choose_symm (by omega : k ≤ n - 1)
    have habs := mul_choose_eq_of_pos n (n - k) (by omega)
    have hsub2 : n - k - 1 = n - 1 - k := by omega
    rw [hsub2, hsym1, hsym2] at habs
    exact_mod_cast habs
  simp only [binComp_zero, mkBinGame, decAt_binComp_zero, ↓reduceIte, Fin.one_eq_zero_iff]
  rw [hpow]
  calc ((n - k : ℕ) : F) * ((n.choose k : F) * ((1 - t) * (1 - t) ^ (n - 1 - k)) * t ^ k) * (u0 k - u1 k)
      = (((n - k : ℕ) : F) * (n.choose k : F)) * ((1 - t) * (1 - t) ^ (n - 1 - k) * t ^ k * (u0 k - u1 k)) := by ring
    _ = ((n : F) * ((n - 1).choose k : F)) * ((1 - t) * (1 - t) ^ (n - 1 - k) * t ^ k * (u0 k - u1 k)) := by rw [hchoose]
    _ = -(n : F) * (1 - t) * (((n - 1).choose k : F) * t ^ k * (1 - t) ^ (n - 1 - k) * (u1 k - u0 k)) := by ring

theorem icFunc_bin_10 {n : ℕ} (_hn : 1 ≤ n) (u0 u1 : ℕ → F) (t : F) :
    icFunc (mkBinGame n u0 u1) (multinomialDist n (binTheta t)) 1 0 =
      (n : F) * t * binMargPoly n u0 u1 t := by
  unfold icFunc binMargPoly
  rw [sum_allComps_two, Finset.sum_range_succ', Finset.mul_sum]
  have hfirst : (binComp n 0 1 : F) * multinomialDist n (binTheta t) (binComp n 0) *
      ((mkBinGame n u0 u1).u 1 (decAt (binComp n 0) 1) - (mkBinGame n u0 u1).u 0 (decAt (binComp n 0) 1)) = 0 := by
    simp
  rw [hfirst, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  rw [multinomialDist_bin (by omega : k + 1 ≤ n)]
  have hchoose : ((k + 1 : ℕ) : F) * (n.choose (k + 1) : F) = (n : F) * ((n - 1).choose k : F) := by
    have habs := mul_choose_eq_of_pos n (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at habs
    exact_mod_cast habs
  have hsub : n - (k + 1) = n - 1 - k := by omega
  simp only [binComp_one, mkBinGame, decAt_binComp_one, Nat.add_sub_cancel, ↓reduceIte, Fin.one_eq_zero_iff]
  rw [hsub, pow_succ]
  calc ((k + 1 : ℕ) : F) * ((n.choose (k + 1) : F) * (1 - t) ^ (n - 1 - k) * (t ^ k * t)) * (u1 k - u0 k)
      = (((k + 1 : ℕ) : F) * (n.choose (k + 1) : F)) * ((1 - t) ^ (n - 1 - k) * t ^ k * t * (u1 k - u0 k)) := by ring
    _ = ((n : F) * ((n - 1).choose k : F)) * ((1 - t) ^ (n - 1 - k) * t ^ k * t * (u1 k - u0 k)) := by rw [hchoose]
    _ = (n : F) * t * (((n - 1).choose k : F) * t ^ k * (1 - t) ^ (n - 1 - k) * (u1 k - u0 k)) := by ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Linearity of `icFunc` over a finite mixture `q c = ∑ i, w i * μ i c`. -/
theorem icFunc_sum_mixture {r n k : ℕ} (G : SymGame r n F) (w : Fin k → F)
    (μ : Fin k → (Fin r → ℕ) → F) (a b : Fin r) :
    icFunc G (fun c => ∑ i : Fin k, w i * μ i c) a b =
      ∑ i : Fin k, w i * icFunc G (μ i) a b := by
  unfold icFunc
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun c _ => by ring

/-- **Theorem 7 (`binary_single_crossing_deFinetti_collapse`, M3)**:
    For every `n ≥ 1` and every binary symmetric game whose marginal incentive polynomial `g(t)`
    strictly single-crosses `0` at `t* ∈ [0, 1]`, every finitely supported de Finetti equilibrium
    `q ∈ SCE_∞(G)` collapses uniquely to the symmetric mixed Nash product distribution `Bin(n, t*)`. -/
theorem binary_single_crossing_deFinetti_collapse {n : ℕ} (hn : 1 ≤ n)
    (u0 u1 : ℕ → F) (tStar : F) (ht0 : 0 ≤ tStar) (ht1 : tStar ≤ 1)
    (hpos : ∀ t : F, 0 ≤ t → t < tStar → 0 < binMargPoly n u0 u1 t)
    (hneg : ∀ t : F, tStar < t → t ≤ 1 → binMargPoly n u0 u1 t < 0)
    (q : (Fin 2 → ℕ) → F) (hq : InSCE_inf (mkBinGame n u0 u1) q) :
    ∀ c ∈ allComps 2 n, q c = multinomialDist n (binTheta tStar) c := by
  rcases hq with ⟨⟨_, hic⟩, k, w, θ, hw_nn, hw_sum, hθ, hq_eq⟩
  let G := mkBinGame n u0 u1
  have hθ_eq : ∀ i : Fin k, θ i = binTheta (θ i 1) := by
    intro i; funext x
    rcases fin2_cases x with rfl | rfl
    · have hs := (hθ i).2; rw [Fin.sum_univ_two] at hs
      rw [binTheta_zero]; linarith
    · rw [binTheta_one]
  have hcomb_nn : 0 ≤ tStar * icFunc G q 0 1 + (1 - tStar) * icFunc G q 1 0 :=
    add_nonneg (mul_nonneg ht0 (hic 0 1)) (mul_nonneg (by linarith) (hic 1 0))
  have hmix01 : icFunc G q 0 1 = ∑ i : Fin k, w i * (-(n : F) * (1 - θ i 1) * binMargPoly n u0 u1 (θ i 1)) := by
    rw [icFunc_congr G hq_eq, icFunc_sum_mixture]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ_eq i]
    exact congrArg (w i * ·) (icFunc_bin_01 hn u0 u1 (θ i 1))
  have hmix10 : icFunc G q 1 0 = ∑ i : Fin k, w i * ((n : F) * (θ i 1) * binMargPoly n u0 u1 (θ i 1)) := by
    rw [icFunc_congr G hq_eq, icFunc_sum_mixture]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ_eq i]
    exact congrArg (w i * ·) (icFunc_bin_10 hn u0 u1 (θ i 1))
  have hcomb_eq : tStar * icFunc G q 0 1 + (1 - tStar) * icFunc G q 1 0 =
      ∑ i : Fin k, w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) := by
    rw [hmix01, hmix10, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hterm_le : ∀ i : Fin k, w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) ≤ 0 := by
    intro i
    have ht_lo : 0 ≤ θ i 1 := (hθ i).1 1
    have ht_hi : θ i 1 ≤ 1 := by
      have hs := (hθ i).2; rw [Fin.sum_univ_two] at hs
      have h0 := (hθ i).1 0; linarith
    have hn_pos : (0 : F) < (n : F) := Nat.cast_pos.mpr (by omega)
    rcases lt_trichotomy (θ i 1) tStar with hlt | heq | hgt
    · have hg := hpos (θ i 1) ht_lo hlt
      have h1 : (n : F) * (θ i 1 - tStar) < 0 := mul_neg_of_pos_of_neg hn_pos (sub_neg.mpr hlt)
      have hprod : (n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1) < 0 := mul_neg_of_neg_of_pos h1 hg
      exact mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (le_of_lt hprod)
    · rw [heq, sub_self, mul_zero, zero_mul, mul_zero]
    · have hg := hneg (θ i 1) hgt ht_hi
      have h1 : 0 < (n : F) * (θ i 1 - tStar) := mul_pos hn_pos (sub_pos.mpr hgt)
      have hprod : (n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1) < 0 := mul_neg_of_pos_of_neg h1 hg
      exact mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (le_of_lt hprod)
  have hzero_each : ∀ i : Fin k, w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) = 0 := by
    intro i
    by_contra hne
    have hlt_i : w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) < 0 :=
      lt_of_le_of_ne (hterm_le i) hne
    have hsum_lt : ∑ j : Fin k, w j * ((n : F) * (θ j 1 - tStar) * binMargPoly n u0 u1 (θ j 1)) < 0 := by
      have hsum_lt' := Finset.sum_lt_sum (s := Finset.univ)
        (f := fun j => w j * ((n : F) * (θ j 1 - tStar) * binMargPoly n u0 u1 (θ j 1)))
        (g := fun _ => (0 : F)) (fun j _ => hterm_le j) ⟨i, Finset.mem_univ i, hlt_i⟩
      simpa using hsum_lt'
    linarith [hcomb_nn, hcomb_eq]
  have hterm_eq : ∀ i : Fin k, ∀ c, w i * multinomialDist n (θ i) c = w i * multinomialDist n (binTheta tStar) c := by
    intro i c
    by_cases hw0 : w i = 0
    · simp [hw0]
    · have ht_eq : θ i 1 = tStar := by
        have ht_lo : 0 ≤ θ i 1 := (hθ i).1 1
        have ht_hi : θ i 1 ≤ 1 := by
          have hs := (hθ i).2; rw [Fin.sum_univ_two] at hs
          have h0 := (hθ i).1 0; linarith
        have hn_pos : (0 : F) < (n : F) := Nat.cast_pos.mpr (by omega)
        have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hw0)
        rcases lt_trichotomy (θ i 1) tStar with hlt | heq | hgt
        · have hg := hpos (θ i 1) ht_lo hlt
          have h1 : (n : F) * (θ i 1 - tStar) < 0 := mul_neg_of_pos_of_neg hn_pos (sub_neg.mpr hlt)
          have hprod : (n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1) < 0 := mul_neg_of_neg_of_pos h1 hg
          have hlt0 : w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) < 0 :=
            mul_neg_of_pos_of_neg hwi_pos hprod
          linarith [hzero_each i]
        · exact heq
        · have hg := hneg (θ i 1) hgt ht_hi
          have h1 : 0 < (n : F) * (θ i 1 - tStar) := mul_pos hn_pos (sub_pos.mpr hgt)
          have hprod : (n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1) < 0 := mul_neg_of_pos_of_neg h1 hg
          have hlt0 : w i * ((n : F) * (θ i 1 - tStar) * binMargPoly n u0 u1 (θ i 1)) < 0 :=
            mul_neg_of_pos_of_neg hwi_pos hprod
          linarith [hzero_each i]
      rw [hθ_eq i, ht_eq]
  intro c hc
  rw [hq_eq c hc]
  calc ∑ i : Fin k, w i * multinomialDist n (θ i) c
      = ∑ i : Fin k, w i * multinomialDist n (binTheta tStar) c :=
          Finset.sum_congr rfl fun i _ => hterm_eq i c
    _ = (∑ i : Fin k, w i) * multinomialDist n (binTheta tStar) c := (Finset.sum_mul ..).symm
    _ = multinomialDist n (binTheta tStar) c := by rw [hw_sum, one_mul]

/-- **Theorem 8 (`strict_dominance_and_coordination_immediate_collapse`, M3)**:
    Immediate collapse regimes with zero extendability gap (`SCE = SCE_m = SCE_∞`):
    1. Strict dominance (`∀ k < n, u1 k < u0 k`) collapses every `q ∈ SCE` to the pure Nash point mass
       `Bin(n, 0)` for arbitrary `n ≥ 1`;
    2. 2-player strict coordination (`u1 0 < u0 0`, `u0 1 < u1 1`) collapses `SCE = SCE_m = SCE_∞`
       for all `m ≥ 2` via an explicit 3-point de Finetti decomposition on `{0, 1, t*}`. -/
theorem strict_dominance_and_coordination_immediate_collapse :
    (∀ (n : ℕ) (_hn : 1 ≤ n) (u0 u1 : ℕ → F),
      (∀ k : ℕ, k < n → u1 k < u0 k) →
      ∀ (q : (Fin 2 → ℕ) → F), InSCE (mkBinGame n u0 u1) q →
        (q (binComp n 0) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → q (binComp n k) = 0) ∧
        InSCE_inf (mkBinGame n u0 u1) q) ∧
    (∀ (u0 u1 : ℕ → F),
      u1 0 < u0 0 → u0 1 < u1 1 →
      ∀ (q : (Fin 2 → ℕ) → F),
        (InSCE (mkBinGame 2 u0 u1) q ↔ InSCE_inf (mkBinGame 2 u0 u1) q) ∧
        (∀ m : ℕ, 2 ≤ m → (InSCE_m (mkBinGame 2 u0 u1) m q ↔ InSCE (mkBinGame 2 u0 u1) q))) := by
  constructor
  · intro n _hn u0 u1 hdom q hq
    have hq_nn := hq.1.1
    have hq_sum := hq.1.2
    have hic10 := hq.2 1 0
    unfold icFunc at hic10
    rw [sum_allComps_two] at hic10
    have hterm_le : ∀ k ∈ Finset.range (n + 1),
        (binComp n k 1 : F) * q (binComp n k) *
          ((mkBinGame n u0 u1).u 1 (decAt (binComp n k) 1) - (mkBinGame n u0 u1).u 0 (decAt (binComp n k) 1)) ≤ 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hpos_k : (0 : F) < (k : F) := Nat.cast_pos.mpr (by omega)
        have hq_k : 0 ≤ q (binComp n k) := hq_nn _ (binComp_mem_allComps hkn)
        have hlt_u : u1 (k - 1) < u0 (k - 1) := hdom (k - 1) (by omega)
        simp only [binComp_one, mkBinGame_one, mkBinGame_zero, decAt_binComp_one]
        have h1 : 0 ≤ (k : F) * q (binComp n k) := mul_nonneg (le_of_lt hpos_k) hq_k
        exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have hzero_k : ∀ k : ℕ, 1 ≤ k → k ≤ n → q (binComp n k) = 0 := by
      intro k hk1 hkn
      by_contra hqne
      have hq_pos : 0 < q (binComp n k) := lt_of_le_of_ne (hq_nn _ (binComp_mem_allComps hkn)) (Ne.symm hqne)
      have hk_pos : (0 : F) < (k : F) := Nat.cast_pos.mpr (by omega)
      have hlt_u : u1 (k - 1) < u0 (k - 1) := hdom (k - 1) (by omega)
      have hlt_term : (binComp n k 1 : F) * q (binComp n k) *
          ((mkBinGame n u0 u1).u 1 (decAt (binComp n k) 1) - (mkBinGame n u0 u1).u 0 (decAt (binComp n k) 1)) < 0 := by
        simp only [binComp_one, mkBinGame_one, mkBinGame_zero, decAt_binComp_one]
        exact mul_neg_of_pos_of_neg (mul_pos hk_pos hq_pos) (by linarith)
      have hsum_lt := Finset.sum_lt_sum (s := Finset.range (n + 1))
        (f := fun j => (binComp n j 1 : F) * q (binComp n j) *
          ((mkBinGame n u0 u1).u 1 (decAt (binComp n j) 1) - (mkBinGame n u0 u1).u 0 (decAt (binComp n j) 1)))
        (g := fun _ => (0 : F)) hterm_le ⟨k, Finset.mem_range.mpr (by omega), hlt_term⟩
      simp only [Finset.sum_const_zero] at hsum_lt
      linarith
    have hq0 : q (binComp n 0) = 1 := by
      rw [sum_allComps_two, Finset.sum_range_succ'] at hq_sum
      have htail : ∑ k ∈ Finset.range n, q (binComp n (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk => hzero_k (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)
      linarith
    refine ⟨⟨hq0, hzero_k⟩, hq, 1, fun _ => 1, fun _ => binTheta 0, fun _ => by norm_num, by simp, ?_, ?_⟩
    · intro _; exact ⟨binTheta_nonneg (le_refl 0) zero_le_one, binTheta_sum 0⟩
    · intro c hc
      have hc_eq : c = binComp n (c 1) := by
        rw [mem_allComps, Fin.sum_univ_two] at hc
        funext i; rcases fin2_cases i with rfl | rfl
        · rw [binComp_zero]; omega
        · rw [binComp_one]
      have hle : c 1 ≤ n := by rw [mem_allComps, Fin.sum_univ_two] at hc; omega
      rw [hc_eq, Fin.sum_univ_one, one_mul, multinomialDist_bin hle 0]
      by_cases hk0 : c 1 = 0
      · rw [hk0, hq0]; simp
      · rw [hzero_k (c 1) (by omega) hle, zero_pow hk0, mul_zero]
  · intro u0 u1 ha_lt hb_lt q
    let G := mkBinGame 2 u0 u1
    have hiff : InSCE G q ↔ InSCE_inf G q := by
      constructor
      · intro hq
        refine ⟨hq, ?_⟩
        set a : F := u0 0 - u1 0
        set b : F := u1 1 - u0 1
        have ha : 0 < a := sub_pos.mpr ha_lt
        have hb : 0 < b := sub_pos.mpr hb_lt
        have hab : 0 < a + b := add_pos ha hb
        let tStar : F := a / (a + b)
        have ht0 : 0 ≤ tStar := div_nonneg (le_of_lt ha) (le_of_lt hab)
        have ht1 : tStar ≤ 1 := (div_le_one hab).mpr (by linarith)
        have hq1_nn := hq.1.1 (binComp 2 1) (binComp_mem_allComps (by omega))
        have hq_sum : q (binComp 2 0) + q (binComp 2 1) + q (binComp 2 2) = 1 := by
          have hs := hq.1.2
          rw [sum_allComps_two] at hs
          simpa [Finset.sum_range_succ, add_assoc] using hs
        have hic01 : icFunc G q 0 1 = 2 * a * q (binComp 2 0) - b * q (binComp 2 1) := by
          unfold icFunc; rw [sum_allComps_two]
          simp [Finset.sum_range_succ, G, mkBinGame, decAt, a, b]
          ring
        have hic10 : icFunc G q 1 0 = 2 * b * q (binComp 2 2) - a * q (binComp 2 1) := by
          unfold icFunc; rw [sum_allComps_two]
          simp [Finset.sum_range_succ, G, mkBinGame, decAt, a, b]
          ring
        let w0 : F := icFunc G q 0 1 / (2 * a)
        let w1 : F := icFunc G q 1 0 / (2 * b)
        let wM : F := (a + b) ^ 2 / (2 * a * b) * q (binComp 2 1)
        let w : Fin 3 → F := ![w0, w1, wM]
        let θ : Fin 3 → Fin 2 → F := ![binTheta 0, binTheta 1, binTheta tStar]
        refine ⟨3, w, θ, ?_, ?_, ?_, ?_⟩
        · intro i; rcases fin3_cases i with rfl | rfl | rfl
          · exact div_nonneg (hq.2 0 1) (by positivity)
          · exact div_nonneg (hq.2 1 0) (by positivity)
          · exact mul_nonneg (by positivity) hq1_nn
        · rw [Fin.sum_univ_three]
          dsimp [w, w0, w1, wM]
          rw [hic01, hic10]
          have ha_ne : a ≠ 0 := ne_of_gt ha
          have hb_ne : b ≠ 0 := ne_of_gt hb
          field_simp
          calc b * (2 * a * q (binComp 2 0) - b * q (binComp 2 1)) +
                a * (2 * b * q (binComp 2 2) - a * q (binComp 2 1)) +
                q (binComp 2 1) * (a + b) ^ 2
              = 2 * a * b * (q (binComp 2 0) + q (binComp 2 1) + q (binComp 2 2)) := by ring
            _ = 2 * a * b := by rw [hq_sum, mul_one]
        · intro i; rcases fin3_cases i with rfl | rfl | rfl
          · exact ⟨binTheta_nonneg (le_refl 0) zero_le_one, binTheta_sum 0⟩
          · exact ⟨binTheta_nonneg zero_le_one (le_refl 1), binTheta_sum 1⟩
          · exact ⟨binTheta_nonneg ht0 ht1, binTheta_sum tStar⟩
        · intro c hc
          have hle : c 1 ≤ 2 := by rw [mem_allComps, Fin.sum_univ_two] at hc; omega
          have hc_eq : c = binComp 2 (c 1) := by
            rw [mem_allComps, Fin.sum_univ_two] at hc
            funext i; rcases fin2_cases i with rfl | rfl
            · rw [binComp_zero]; omega
            · rw [binComp_one]
          rw [hc_eq, Fin.sum_univ_three]
          dsimp [w, θ, w0, w1, wM]
          have ha_ne : a ≠ 0 := ne_of_gt ha
          have hb_ne : b ≠ 0 := ne_of_gt hb
          have hab_ne : a + b ≠ 0 := ne_of_gt hab
          have hk_cases : c 1 = 0 ∨ c 1 = 1 ∨ c 1 = 2 := by omega
          rcases hk_cases with h0 | h1 | h2
          · rw [h0, multinomialDist_bin (by omega), multinomialDist_bin (by omega),
                multinomialDist_bin (by omega), hic01]
            dsimp [tStar]
            norm_num
            field_simp
            ring
          · rw [h1, multinomialDist_bin (by omega), multinomialDist_bin (by omega),
                multinomialDist_bin (by omega)]
            dsimp [tStar]
            norm_num
            field_simp
            ring
          · rw [h2, multinomialDist_bin (by omega), multinomialDist_bin (by omega),
                multinomialDist_bin (by omega), hic10]
            dsimp [tStar]
            norm_num
            field_simp
            ring
      · exact fun h => h.1
    refine ⟨hiff, fun m hm => ?_⟩
    constructor
    · exact fun h => h.1
    · intro hq
      exact (sce_m_exact_lifting_and_filtration (by omega : 1 ≤ 2) G).2.2.1 m hm q (hiff.mp hq)

/-! ## Section 5: 2-Player Urn Formulas & General Period-`q` Arithmetic Plateau Theorem (`M4`) -/

/-- Expected social welfare of the 2-player pushforward `H_{2, m}(δ_k)` from an `m`-ball urn with `k` action-1 balls. -/
def urnWelfare (m : ℕ) (A B C D : F) (k : ℕ) : F :=
  (((m : F) - k) * ((m : F) - k - 1) * (2 * A) +
   2 * (k : F) * ((m : F) - k) * (B + C) +
   (k : F) * ((k : F) - 1) * (2 * D)) / ((m : F) * ((m : F) - 1))

/-- Incentive functional `L_{0 → 1}(H_{2, m}(δ_k))` for a 2-player game `(A, B, C, D)`. -/
def urnIc0 (m : ℕ) (A B C D : F) (k : ℕ) : F :=
  2 * ((m : F) - k) * (((m : F) - k - 1) * (A - B) + (k : F) * (C - D)) / ((m : F) * ((m : F) - 1))

/-- Incentive functional `L_{1 → 0}(H_{2, m}(δ_k))` for a 2-player game `(A, B, C, D)`. -/
def urnIc1 (m : ℕ) (A B C D : F) (k : ℕ) : F :=
  2 * (k : F) * (((m : F) - k) * (B - A) + ((k : F) - 1) * (D - C)) / ((m : F) * ((m : F) - 1))

/-- Pure point-mass urn distribution `δ_j` supported on `c 1 = j`. -/
def pointUrn (j : ℕ) : (Fin 2 → ℕ) → F :=
  fun c => if c 1 = j then 1 else 0

/-- Two-point urn distribution `w0 * δ_j + w1 * δ_{j + 1}`. -/
def twoPointUrn (j : ℕ) (w0 w1 : F) : (Fin 2 → ℕ) → F :=
  fun c => if c 1 = j then w0 else if c 1 = j + 1 then w1 else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem sum_range_pointUrn {m j : ℕ} (hjm : j ≤ m) (f : ℕ → F) :
    ∑ k ∈ Finset.range (m + 1), pointUrn (F := F) j (binComp m k) * f k = f j := by
  rw [Finset.sum_eq_single j]
  · simp [pointUrn]
  · intro k _ hne; simp [pointUrn, hne]
  · intro hnj; exact absurd (Finset.mem_range.mpr (by omega)) hnj

theorem pointUrn_isProbDist {m j : ℕ} (hjm : j ≤ m) : IsProbDist 2 m (pointUrn (F := F) j) := by
  refine ⟨fun c _ => by unfold pointUrn; split <;> norm_num, ?_⟩
  rw [sum_allComps_two]
  simpa using sum_range_pointUrn (F := F) hjm (fun _ => (1 : F))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem sum_range_twoPointUrn {m j : ℕ} (hjm : j + 1 ≤ m) (w0 w1 : F) (f : ℕ → F) :
    ∑ k ∈ Finset.range (m + 1), twoPointUrn j w0 w1 (binComp m k) * f k =
      w0 * f j + w1 * f (j + 1) := by
  have hsplit : ∀ k : ℕ, twoPointUrn j w0 w1 (binComp m k) * f k =
      pointUrn j (binComp m k) * (w0 * f k) + pointUrn (j + 1) (binComp m k) * (w1 * f k) := by
    intro k
    unfold twoPointUrn pointUrn
    simp only [binComp_one]
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k = j + 1
      · subst h2; simp
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, sum_range_pointUrn (by omega : j ≤ m), sum_range_pointUrn hjm]

theorem twoPointUrn_isProbDist {m j : ℕ} (hjm : j + 1 ≤ m) {w0 w1 : F}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = 1) :
    IsProbDist 2 m (twoPointUrn j w0 w1) := by
  refine ⟨fun c _ => by unfold twoPointUrn; split <;> [exact hw0; (split <;> [exact hw1; norm_num])], ?_⟩
  rw [sum_allComps_two]
  simpa [hsum] using sum_range_twoPointUrn hjm w0 w1 (fun _ => (1 : F))

theorem choose_two_cast (k : ℕ) : (k.choose 2 : F) = (k : F) * ((k : F) - 1) / 2 := by
  cases k with
  | zero => simp
  | succ k' =>
    have hnat : 2 * (k' + 1).choose 2 = (k' + 1) * k' := by
      rw [Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k' + 1)).two_dvd
    have hcast : (2 : F) * ((k' + 1).choose 2 : F) = ((k' + 1 : ℕ) : F) * ((k' : ℕ) : F) := by
      exact_mod_cast hnat
    have hsub : ((k' + 1 : ℕ) : F) - 1 = (k' : F) := by push_cast; ring
    rw [hsub]
    linarith

theorem hyperGeomProb_two_eval {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) :
    hyperGeomProb (F := F) 2 m (binComp m k) (binComp 2 0) =
      ((m : F) - k) * ((m : F) - k - 1) / ((m : F) * ((m : F) - 1)) ∧
    hyperGeomProb (F := F) 2 m (binComp m k) (binComp 2 1) =
      2 * (k : F) * ((m : F) - k) / ((m : F) * ((m : F) - 1)) ∧
    hyperGeomProb (F := F) 2 m (binComp m k) (binComp 2 2) =
      (k : F) * ((k : F) - 1) / ((m : F) * ((m : F) - 1)) := by
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : F) - 1 ≠ 0 := by
    have : (2 : F) ≤ (m : F) := by exact_mod_cast hm
    linarith
  have hmk_cast : ((m - k : ℕ) : F) = (m : F) - (k : F) := Nat.cast_sub hk
  refine ⟨?_, ?_, ?_⟩
  · unfold hyperGeomProb multiChoose
    rw [Fin.prod_univ_two, binComp_zero, binComp_one, binComp_zero, binComp_one]
    simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
    rw [choose_two_cast (m - k), choose_two_cast m, hmk_cast]
    field_simp
  · unfold hyperGeomProb multiChoose
    rw [Fin.prod_univ_two, binComp_zero, binComp_one, binComp_zero, binComp_one]
    simp only [Nat.reduceSub, Nat.choose_one_right]
    rw [Nat.cast_mul, hmk_cast, choose_two_cast m]
    field_simp
  · unfold hyperGeomProb multiChoose
    rw [Fin.prod_univ_two, binComp_zero, binComp_one, binComp_zero, binComp_one]
    simp only [Nat.sub_self, Nat.choose_zero_right, one_mul]
    rw [choose_two_cast k, choose_two_cast m]
    field_simp

/-- Exact 2-player urn evaluation formulas for welfare and both IC functionals under `H_{2, m}`. -/
theorem bin2_hyperGeom_urn_formulas {m : ℕ} (hm : 2 ≤ m) (u0 u1 : ℕ → F) (p : (Fin 2 → ℕ) → F) :
    let G := mkBinGame 2 u0 u1
    totalWelfare G (hyperGeomPush 2 m p) =
      ∑ k ∈ Finset.range (m + 1), p (binComp m k) * urnWelfare m (u0 0) (u1 0) (u0 1) (u1 1) k ∧
    icFunc G (hyperGeomPush 2 m p) 0 1 =
      ∑ k ∈ Finset.range (m + 1), p (binComp m k) * urnIc0 m (u0 0) (u1 0) (u0 1) (u1 1) k ∧
    icFunc G (hyperGeomPush 2 m p) 1 0 =
      ∑ k ∈ Finset.range (m + 1), p (binComp m k) * urnIc1 m (u0 0) (u1 0) (u0 1) (u1 1) k := by
  intro G
  have hpush_val : ∀ j : ℕ, hyperGeomPush 2 m p (binComp 2 j) =
      ∑ k ∈ Finset.range (m + 1), p (binComp m k) * hyperGeomProb 2 m (binComp m k) (binComp 2 j) := by
    intro j; unfold hyperGeomPush; rw [sum_allComps_two]
    refine Finset.sum_congr rfl fun k _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs =>
      unfold totalWelfare
      rw [sum_allComps_two]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_two,
                 binComp_zero, binComp_one, G, mkBinGame_zero, mkBinGame_one, decAt_binComp_zero,
                 decAt_binComp_one, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.cast_ofNat,
                 Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    rw [hpush_val 0, hpush_val 1, hpush_val 2]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases hyperGeomProb_two_eval (F := F) hm hkm with ⟨h0, h1, h2⟩
    rw [h0, h1, h2]; unfold urnWelfare; ring
  · conv_lhs =>
      unfold icFunc
      rw [sum_allComps_two]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                 binComp_zero, G, mkBinGame_zero, mkBinGame_one, decAt_binComp_zero,
                 Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one,
                 Nat.cast_zero, zero_mul, add_zero, one_mul]
    rw [hpush_val 0, hpush_val 1]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases hyperGeomProb_two_eval (F := F) hm hkm with ⟨h0, h1, _⟩
    rw [h0, h1]; unfold urnIc0; ring
  · conv_lhs =>
      unfold icFunc
      rw [sum_allComps_two]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
                 binComp_one, G, mkBinGame_zero, mkBinGame_one, decAt_binComp_one,
                 Nat.sub_self, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
                 zero_mul, zero_add, one_mul]
    rw [hpush_val 1, hpush_val 2]
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases hyperGeomProb_two_eval (F := F) hm hkm with ⟨_, h1, h2⟩
    rw [h1, h2]; unfold urnIc1; ring

/-- Integer step positivity `(k - j) * (k - j + 1) ≥ 0` in any linearly ordered ring. -/
theorem nat_step_quad_nonneg (k j : ℕ) : (0 : F) ≤ ((k : F) - (j : F)) * ((k : F) - (j : F) + 1) := by
  by_cases h1 : j ≤ k
  · have hle : (j : F) ≤ (k : F) := Nat.cast_le.mpr h1
    nlinarith
  · have hle : k + 1 ≤ j := by omega
    have hcast : (k : F) + 1 ≤ (j : F) := by exact_mod_cast hle
    nlinarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Congruence of `totalWelfare` for distributions agreeing on `allComps r n`. -/
theorem totalWelfare_congr {r n : ℕ} (G : SymGame r n F) {q1 q2 : (Fin r → ℕ) → F}
    (h : ∀ c ∈ allComps r n, q1 c = q2 c) :
    totalWelfare G q1 = totalWelfare G q2 := by
  unfold totalWelfare
  refine Finset.sum_congr rfl fun c hc => by rw [h c hc]

/-- **Theorem 9 (`general_period_q_arithmetic_plateau`, M4)**:
    For every `q ≥ 2`, every `j ≥ 1`, and every 2-player concave monotone anti-coordination game
    with mixed Nash equilibrium `t* = 1/q`, optimal welfare exhibits an exact period-`q` arithmetic plateau:
    `W_{q*j}(G) = W_{q*j + 1}(G) = W(q*j + 1, j)`. -/
theorem general_period_q_arithmetic_plateau {q j : ℕ} (hq2 : 2 ≤ q) (hj1 : 1 ≤ j)
    (u0 u1 : ℕ → F)
    (hd0_pos : 0 < u1 0 - u0 0)
    (hratio : u0 1 - u1 1 = ((q - 1 : ℕ) : F) * (u1 0 - u0 0))
    (hmono1 : u1 0 + u0 1 ≤ 2 * u0 0)
    (hconc : 2 * u0 0 + 2 * u1 1 ≤ 2 * (u1 0 + u0 1)) :
    let G := mkBinGame 2 u0 u1
    let Wstar := urnWelfare (q * j + 1) (u0 0) (u1 0) (u0 1) (u1 1) j
    let qStar := hyperGeomPush 2 (q * j + 1) (pointUrn j)
    (∀ qDist : (Fin 2 → ℕ) → F, InSCE_m G (q * j) qDist → totalWelfare G qDist ≤ Wstar) ∧
    (∀ qDist : (Fin 2 → ℕ) → F, InSCE_m G (q * j + 1) qDist → totalWelfare G qDist ≤ Wstar) ∧
    InSCE_m G (q * j + 1) qStar ∧
    InSCE_m G (q * j) qStar ∧
    totalWelfare G qStar = Wstar := by
  intro G Wstar qStar
  set A := u0 0; set B := u1 0; set C := u0 1; set D := u1 1
  set d0 : F := B - A
  set w0 : F := 2 * A
  set w1 : F := B + C
  set w2 : F := 2 * D
  set u : F := w0 - w1
  set s : F := 2 * w1 - w0 - w2
  have hu_nn : 0 ≤ u := by dsimp [u, w0, w1]; linarith
  have hs_nn : 0 ≤ s := by dsimp [s, w0, w1, w2]; linarith
  have hmqj : 2 ≤ q * j := by nlinarith
  have hmqj1 : 2 ≤ q * j + 1 := by omega
  have hqf : (2 : F) ≤ (q : F) := by exact_mod_cast hq2
  have hjf : (1 : F) ≤ (j : F) := by exact_mod_cast hj1
  have hqm1_cast : ((q - 1 : ℕ) : F) = (q : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hCD : C - D = ((q : F) - 1) * d0 := by rw [← hqm1_cast]; exact hratio
  have hBA : A - B = -d0 := by dsimp [d0]; ring
  have hw0_eq : 2 * A = w2 + 2 * u + s := by dsimp [w0, w1, w2, u, s]; ring
  have hw1_eq : B + C = w2 + u + s := by dsimp [w0, w1, w2, u, s]; ring
  have hq1_pos : (0 : F) < (q : F) - 1 := by linarith
  have hqj_pos : (0 : F) < (q : F) * (j : F) := by positivity
  have hqj1_pos : (0 : F) < (q : F) * (j : F) + 1 := by positivity
  have hqjm1_pos : (0 : F) < (q : F) * (j : F) - 1 := by nlinarith
  let μ : F := ((((q : F) - 1) * j + (j - 1)) * u + (j - 1) * s) / (d0 * ((q : F) - 1) * ((q : F) * j + 1))
  have hμ_nn : 0 ≤ μ := by
    dsimp [μ]
    have hnum : 0 ≤ (((q : F) - 1) * j + (j - 1)) * u + (j - 1) * s := by nlinarith
    have hden : 0 < d0 * ((q : F) - 1) * ((q : F) * j + 1) := by positivity
    exact div_nonneg hnum (le_of_lt hden)
  -- Core dual certificate pointwise bound at `m = q * j` for every `k : ℕ`
  have hdual_k : ∀ k : ℕ, urnWelfare (q * j) A B C D k + μ * urnIc0 (q * j) A B C D k ≤ Wstar := by
    intro k
    have hquad := nat_step_quad_nonneg (F := F) k j
    have hCu : 0 ≤ 2 * (q : F) * ((q : F) * j - 1) := by nlinarith
    have hCs : 0 ≤ ((q : F) - 1) * ((q : F) * j + 1) + 2 * (q : F) * (j - 1) := by nlinarith
    have hden_pos : 0 < ((q : F) - 1) * ((q : F) * j + 1) * ((q : F) * j) * ((q : F) * j - 1) := by positivity
    have hdiff : Wstar - urnWelfare (q * j) A B C D k - μ * urnIc0 (q * j) A B C D k =
        ((2 * (q : F) * ((q : F) * j - 1) * u + (((q : F) - 1) * ((q : F) * j + 1) + 2 * (q : F) * (j - 1)) * s) *
          (((k : F) - j) * ((k : F) - j + 1))) /
        (((q : F) - 1) * ((q : F) * j + 1) * ((q : F) * j) * ((q : F) * j - 1)) := by
      dsimp [Wstar, μ, urnWelfare, urnIc0]
      push_cast
      rw [hw0_eq, hw1_eq, hCD, hBA]
      have hd0_ne : d0 ≠ 0 := ne_of_gt hd0_pos
      have hq1_ne : (q : F) - 1 ≠ 0 := ne_of_gt hq1_pos
      have hqj_ne : (q : F) * j ≠ 0 := ne_of_gt hqj_pos
      have hqj1_ne : (q : F) * j + 1 ≠ 0 := ne_of_gt hqj1_pos
      have hqjm1_ne : (q : F) * j - 1 ≠ 0 := ne_of_gt hqjm1_pos
      field_simp
      ring
    have hge : 0 ≤ Wstar - urnWelfare (q * j) A B C D k - μ * urnIc0 (q * j) A B C D k := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by nlinarith) hquad) (le_of_lt hden_pos)
    linarith
  have hub_qj : ∀ qDist : (Fin 2 → ℕ) → F, InSCE_m G (q * j) qDist → totalWelfare G qDist ≤ Wstar := by
    intro qDist ⟨⟨_, hic⟩, p, hp, hpush⟩
    have hw_eq := totalWelfare_congr G hpush
    have hic_eq := icFunc_congr G hpush 0 1
    rcases bin2_hyperGeom_urn_formulas hmqj u0 u1 p with ⟨hW, hI0, _⟩
    have hsum_le : totalWelfare G (hyperGeomPush 2 (q * j) p) + μ * icFunc G (hyperGeomPush 2 (q * j) p) 0 1 ≤ Wstar := by
      rw [hW, hI0, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hp_sum : ∑ k ∈ Finset.range (q * j + 1), p (binComp (q * j) k) = 1 := by
        rw [← sum_allComps_two]; exact hp.2
      calc ∑ k ∈ Finset.range (q * j + 1),
              (p (binComp (q * j) k) * urnWelfare (q * j) A B C D k +
               μ * (p (binComp (q * j) k) * urnIc0 (q * j) A B C D k))
          = ∑ k ∈ Finset.range (q * j + 1),
              p (binComp (q * j) k) * (urnWelfare (q * j) A B C D k + μ * urnIc0 (q * j) A B C D k) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k ∈ Finset.range (q * j + 1), p (binComp (q * j) k) * Wstar := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkm : k ≤ q * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              exact mul_le_mul_of_nonneg_left (hdual_k k) (hp.1 _ (binComp_mem_allComps hkm))
        _ = (∑ k ∈ Finset.range (q * j + 1), p (binComp (q * j) k)) * Wstar := (Finset.sum_mul ..).symm
        _ = Wstar := by rw [hp_sum, one_mul]
    have hμic : 0 ≤ μ * icFunc G (hyperGeomPush 2 (q * j) p) 0 1 :=
      mul_nonneg hμ_nn (by rw [hic_eq]; exact hic 0 1)
    linarith [hw_eq, hsum_le, hμic]
  -- Exact achievability at `m = q * j + 1` via `pointUrn j`
  have hj_le : j ≤ q * j + 1 := by nlinarith
  have hpoint_prob : IsProbDist 2 (q * j + 1) (pointUrn (F := F) j) := pointUrn_isProbDist hj_le
  have hqStar_prob : IsProbDist 2 2 qStar :=
    (hyperGeom_stochastic_and_identity 2 2 (q * j + 1) hmqj1).2.1 _ hpoint_prob
  have hqStar_formulas := bin2_hyperGeom_urn_formulas hmqj1 u0 u1 (pointUrn j)
  have hqStar_W : totalWelfare G qStar = Wstar := by
    rw [hqStar_formulas.1, sum_range_pointUrn hj_le]
  have hqStar_I0 : icFunc G qStar 0 1 = 0 := by
    rw [hqStar_formulas.2.1, sum_range_pointUrn hj_le]
    unfold urnIc0
    push_cast
    rw [hCD, hBA]
    ring
  have hqStar_I1 : 0 ≤ icFunc G qStar 1 0 := by
    rw [hqStar_formulas.2.2, sum_range_pointUrn hj_le]
    unfold urnIc1
    push_cast
    have hDC : D - C = -(((q : F) - 1) * d0) := by linarith [hCD]
    rw [hDC]
    have hnum : 2 * (j : F) * (((q : F) * j + 1 - j) * d0 + (j - 1) * -(((q : F) - 1) * d0)) =
        2 * (j : F) * (q : F) * d0 := by ring
    rw [hnum]
    have hden : 0 < ((q : F) * j + 1) * ((q : F) * j + 1 - 1) := by nlinarith
    exact div_nonneg (by positivity) (le_of_lt hden)
  have hqStar_sce : InSCE G qStar := by
    refine ⟨hqStar_prob, fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · unfold icFunc; simp
    · rw [hqStar_I0]
    · exact hqStar_I1
    · unfold icFunc; simp
  have hqStar_m1 : InSCE_m G (q * j + 1) qStar := ⟨hqStar_sce, pointUrn j, hpoint_prob, fun _ _ => rfl⟩
  have hqStar_m0 : InSCE_m G (q * j) qStar :=
    (sce_m_exact_lifting_and_filtration (by omega : 1 ≤ 2) G).2.2.2.1 (q * j) (q * j + 1) hmqj (by omega) qStar hqStar_m1
  have hub_qj1 : ∀ qDist : (Fin 2 → ℕ) → F, InSCE_m G (q * j + 1) qDist → totalWelfare G qDist ≤ Wstar := by
    intro qDist hq1
    exact hub_qj qDist ((sce_m_exact_lifting_and_filtration (by omega : 1 ≤ 2) G).2.2.2.1 (q * j) (q * j + 1) hmqj (by omega) qDist hq1)
  exact ⟨hub_qj, hub_qj1, hqStar_m1, hqStar_m0, hqStar_W⟩

/-! ## Section 6: Complete Closed-Form Chicken Hierarchy for All `m ≥ 2` (`M5`) -/

/-- Payoffs for the classical Chicken game (`A = 6, B = 7, C = 2, D = 0`). -/
def chickenU0 : ℕ → F | 0 => 6 | _ => 2
def chickenU1 : ℕ → F | 0 => 7 | _ => 0

/-- Classical 2-player Chicken game `G_Chicken`. -/
def chickenGame : SymGame 2 2 F := mkBinGame 2 chickenU0 chickenU1

/-- Closed-form plateau welfare `W_{3j} = W_{3j+1} = 14 (2j + 1) / (3j + 1)`. -/
def chickenW3j (j : ℕ) : F := 14 * (2 * (j : F) + 1) / (3 * (j : F) + 1)

/-- Closed-form intermediate step welfare `W_{3j+2} = 42 (2j + 1)(j + 1) / (3j + 2)^2`. -/
def chickenW3j2 (j : ℕ) : F := 42 * (2 * (j : F) + 1) * ((j : F) + 1) / (3 * (j : F) + 2) ^ 2

/-- **Theorem 10 (`chicken_complete_exact_hierarchy`, M5)**:
    Complete closed-form solution of classical 2-player Chicken for every `m ≥ 2`:
    1. Initial plateau `W_2 = W_3 = W_4 = 21/2` and exact Aumann extendability index `M* = 4`;
    2. Period-3 plateaus `W_{3j} = W_{3j+1} = 14(2j+1)/(3j+1)` for all `j ≥ 1`;
    3. Strict intermediate steps `W_{3j+2} = 42(2j+1)(j+1)/(3j+2)^2` for all `j ≥ 1`;
    4. Strict infinite descending chain `W_{3j} = W_{3j+1} > W_{3j+2} > W_{3j+3} > 28/3 = W_∞`;
    5. Exact `SCE_∞` collapse to `Bin(2, 1/3)` with welfare `28/3`. -/
theorem chicken_complete_exact_hierarchy :
    let G : SymGame 2 2 F := chickenGame
    let qAumann := hyperGeomPush 2 4 (pointUrn (F := F) 1)
    let W_inf : F := 28 / 3
    ((∀ q : (Fin 2 → ℕ) → F, InSCE_m G 2 q → totalWelfare G q ≤ chickenW3j 1) ∧
     InSCE_m G 4 qAumann ∧
     totalWelfare G qAumann = chickenW3j 1 ∧
     ¬ InSCE_m G 5 qAumann) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j) q → totalWelfare G q ≤ chickenW3j j) ∧
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 1) q → totalWelfare G q ≤ chickenW3j j) ∧
      ∃ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 1) q ∧ InSCE_m G (3 * j) q ∧ totalWelfare G q = chickenW3j j) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 2) q → totalWelfare G q ≤ chickenW3j2 j) ∧
      ∃ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 2) q ∧ totalWelfare G q = chickenW3j2 j) ∧
    (∀ j : ℕ, 1 ≤ j →
      chickenW3j2 (F := F) j < chickenW3j j ∧
      chickenW3j (F := F) (j + 1) < chickenW3j2 j ∧
      W_inf < chickenW3j j) ∧
    (∀ q : (Fin 2 → ℕ) → F, InSCE_inf G q →
      (∀ c ∈ allComps 2 2, q c = multinomialDist 2 (binTheta (1 / 3 : F)) c) ∧
      totalWelfare G q = W_inf) := by
  intro G qAumann W_inf
  -- (2) Period-3 plateaus directly from Theorem 9 (`q = 3`)
  have hplat : ∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j) q → totalWelfare G q ≤ chickenW3j j) ∧
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 1) q → totalWelfare G q ≤ chickenW3j j) ∧
      InSCE_m G (3 * j + 1) (hyperGeomPush 2 (3 * j + 1) (pointUrn j)) ∧
      InSCE_m G (3 * j) (hyperGeomPush 2 (3 * j + 1) (pointUrn j)) ∧
      totalWelfare G (hyperGeomPush 2 (3 * j + 1) (pointUrn j)) = chickenW3j j := by
    intro j hj1
    have h9 := general_period_q_arithmetic_plateau (F := F) (q := 3) (j := j) (by omega) hj1
      chickenU0 chickenU1 (by simp [chickenU0, chickenU1]; norm_num)
      (by simp [chickenU0, chickenU1]; norm_num)
      (by simp [chickenU0, chickenU1]; norm_num)
      (by simp [chickenU0, chickenU1]; norm_num)
    have hW_eq : urnWelfare (3 * j + 1) (chickenU0 (F := F) 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) j =
        chickenW3j j := by
      unfold urnWelfare chickenW3j chickenU0 chickenU1
      push_cast
      have hj_pos : (0 : F) < (j : F) := Nat.cast_pos.mpr (by omega)
      have h3j1 : (3 : F) * j + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hW_eq] at h9
    exact h9
  -- (3) Strict intermediate steps at `m = 3 * j + 2`
  have hstep : ∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 2) q → totalWelfare G q ≤ chickenW3j2 j) ∧
      ∃ q : (Fin 2 → ℕ) → F, InSCE_m G (3 * j + 2) q ∧ totalWelfare G q = chickenW3j2 j := by
    intro j hj1
    let m : ℕ := 3 * j + 2
    have hm2 : 2 ≤ m := by omega
    have hj_pos : (0 : F) < (j : F) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : F) < (m : F) := Nat.cast_pos.mpr (by omega)
    have hm_cast : (m : F) = 3 * (j : F) + 2 := by dsimp [m]; push_cast; ring
    let ν : F := 3 * (5 * (j : F) + 1) / (2 * (3 * (j : F) + 2))
    have hν_nn : 0 ≤ ν := by dsimp [ν]; positivity
    have hdual_k : ∀ k : ℕ,
        urnWelfare m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k +
        ν * urnIc0 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k ≤ chickenW3j2 j := by
      intro k
      have hquad := nat_step_quad_nonneg (F := F) k (j + 1)
      have hquad' : (0 : F) ≤ ((k : F) - (j : F) - 1) * ((k : F) - (j : F)) := by
        have : ((k : F) - ((j + 1 : ℕ) : F)) * ((k : F) - ((j + 1 : ℕ) : F) + 1) =
            ((k : F) - (j : F) - 1) * ((k : F) - (j : F)) := by push_cast; ring
        linarith
      have hden_pos : 0 < 2 * (3 * (j : F) + 2) ^ 2 * (3 * (j : F) + 1) := by positivity
      have hdiff : chickenW3j2 j -
          urnWelfare m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k -
          ν * urnIc0 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k =
          42 * (3 * (j : F) + 1) * (((k : F) - (j : F) - 1) * ((k : F) - (j : F))) /
            (2 * (3 * (j : F) + 2) ^ 2 * (3 * (j : F) + 1)) := by
        dsimp [chickenW3j2, urnWelfare, urnIc0, chickenU0, chickenU1, ν]
        have h3j2m1 : (3 : F) * j + 2 - 1 = 3 * j + 1 := by ring
        rw [hm_cast, h3j2m1]
        have h3j1 : (3 : F) * j + 1 ≠ 0 := by positivity
        have h3j2 : (3 : F) * j + 2 ≠ 0 := by positivity
        field_simp
        ring
      have hge : 0 ≤ chickenW3j2 j -
          urnWelfare m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k -
          ν * urnIc0 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k := by
        rw [hdiff]
        exact div_nonneg (mul_nonneg (by positivity) hquad') (le_of_lt hden_pos)
      linarith
    have hub : ∀ q : (Fin 2 → ℕ) → F, InSCE_m G m q → totalWelfare G q ≤ chickenW3j2 j := by
      intro q ⟨⟨_, hic⟩, p, hp, hpush⟩
      have hw_eq := totalWelfare_congr G hpush
      have hic_eq := icFunc_congr G hpush 0 1
      rcases bin2_hyperGeom_urn_formulas hm2 chickenU0 chickenU1 p with ⟨hW, hI0, _⟩
      have hp_sum : ∑ k ∈ Finset.range (m + 1), p (binComp m k) = 1 := by
        rw [← sum_allComps_two]; exact hp.2
      have hsum_le : totalWelfare G (hyperGeomPush 2 m p) + ν * icFunc G (hyperGeomPush 2 m p) 0 1 ≤ chickenW3j2 j := by
        dsimp [G, chickenGame]
        rw [hW, hI0, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ k ∈ Finset.range (m + 1),
                (p (binComp m k) * urnWelfare m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k +
                 ν * (p (binComp m k) * urnIc0 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k))
            = ∑ k ∈ Finset.range (m + 1),
                p (binComp m k) * (urnWelfare m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k +
                  ν * urnIc0 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) k) :=
                Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ k ∈ Finset.range (m + 1), p (binComp m k) * chickenW3j2 j := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact mul_le_mul_of_nonneg_left (hdual_k k) (hp.1 _ (binComp_mem_allComps hkm))
          _ = (∑ k ∈ Finset.range (m + 1), p (binComp m k)) * chickenW3j2 j := (Finset.sum_mul ..).symm
          _ = chickenW3j2 j := by rw [hp_sum, one_mul]
      have hνic : 0 ≤ ν * icFunc G (hyperGeomPush 2 m p) 0 1 :=
        mul_nonneg hν_nn (by rw [hic_eq]; exact hic 0 1)
      linarith [hw_eq, hsum_le, hνic]
    -- Achievability via 2-point urn `(2j+1)/(3j+2) δ_j + (j+1)/(3j+2) δ_{j+1}`
    let w0 : F := (2 * (j : F) + 1) / (3 * (j : F) + 2)
    let w1 : F := ((j : F) + 1) / (3 * (j : F) + 2)
    have hw0_nn : 0 ≤ w0 := by dsimp [w0]; positivity
    have hw1_nn : 0 ≤ w1 := by dsimp [w1]; positivity
    have hw_sum : w0 + w1 = 1 := by
      dsimp [w0, w1]; have h3j2 : (3 : F) * j + 2 ≠ 0 := by positivity
      field_simp; ring
    have hjm : j + 1 ≤ m := by omega
    let p2 := twoPointUrn j w0 w1
    have hp2 : IsProbDist 2 m p2 := twoPointUrn_isProbDist hjm hw0_nn hw1_nn hw_sum
    let q2 := hyperGeomPush 2 m p2
    have hq2_prob : IsProbDist 2 2 q2 := (hyperGeom_stochastic_and_identity 2 2 m hm2).2.1 _ hp2
    have hq2_form := bin2_hyperGeom_urn_formulas hm2 chickenU0 chickenU1 p2
    have hq2_W : totalWelfare G q2 = chickenW3j2 j := by
      dsimp [G, chickenGame, q2]
      rw [hq2_form.1, sum_range_twoPointUrn hjm]
      dsimp [urnWelfare, chickenW3j2, chickenU0, chickenU1, w0, w1]
      have h3j2m1 : (3 : F) * j + 2 - 1 = 3 * j + 1 := by ring
      rw [hm_cast, h3j2m1]; push_cast
      have h3j1 : (3 : F) * j + 1 ≠ 0 := by positivity
      have h3j2 : (3 : F) * j + 2 ≠ 0 := by positivity
      field_simp; ring
    have hq2_I0 : icFunc G q2 0 1 = 0 := by
      dsimp [G, chickenGame, q2]
      rw [hq2_form.2.1, sum_range_twoPointUrn hjm]
      dsimp [urnIc0, chickenU0, chickenU1, w0, w1]
      have h3j2m1 : (3 : F) * j + 2 - 1 = 3 * j + 1 := by ring
      rw [hm_cast, h3j2m1]; push_cast
      have h3j1 : (3 : F) * j + 1 ≠ 0 := by positivity
      have h3j2 : (3 : F) * j + 2 ≠ 0 := by positivity
      field_simp; ring
    have hq2_I1 : 0 ≤ icFunc G q2 1 0 := by
      dsimp [G, chickenGame, q2]
      rw [hq2_form.2.2, sum_range_twoPointUrn hjm]
      have heq : w0 * urnIc1 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) j +
          w1 * urnIc1 m (chickenU0 0) (chickenU1 0) (chickenU0 1) (chickenU1 1) (j + 1) =
          2 * (3 * (j : F) + 1) / (3 * (j : F) + 2) ^ 2 := by
        dsimp [urnIc1, chickenU0, chickenU1, w0, w1]
        have h3j2m1 : (3 : F) * j + 2 - 1 = 3 * j + 1 := by ring
        rw [hm_cast, h3j2m1]; push_cast
        have h3j1 : (3 : F) * j + 1 ≠ 0 := by positivity
        have h3j2 : (3 : F) * j + 2 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]; positivity
    have hq2_sce : InSCE G q2 := by
      refine ⟨hq2_prob, fun a b => ?_⟩
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      · unfold icFunc; simp
      · rw [hq2_I0]
      · exact hq2_I1
      · unfold icFunc; simp
    exact ⟨hub, q2, ⟨hq2_sce, p2, hp2, fun _ _ => rfl⟩, hq2_W⟩
  -- (4) Strict infinite descending chain above `W_∞ = 28/3`
  have hchain : ∀ j : ℕ, 1 ≤ j →
      chickenW3j2 (F := F) j < chickenW3j j ∧
      chickenW3j (F := F) (j + 1) < chickenW3j2 j ∧
      W_inf < chickenW3j j := by
    intro j hj1
    have hj_pos : (0 : F) < (j : F) := Nat.cast_pos.mpr (by omega)
    have h3j1 : (0 : F) < 3 * (j : F) + 1 := by positivity
    have h3j2 : (0 : F) < 3 * (j : F) + 2 := by positivity
    have h3j4 : (0 : F) < 3 * (j : F) + 4 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · dsimp [chickenW3j2, chickenW3j]
      rw [div_lt_div_iff₀ (by positivity) h3j1]
      nlinarith
    · dsimp [chickenW3j, chickenW3j2]
      push_cast
      rw [div_lt_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    · dsimp [W_inf, chickenW3j]
      rw [div_lt_div_iff₀ (by norm_num) h3j1]
      nlinarith
  -- (1) Initial plateau `m = 2, 3, 4` and exact Aumann index `M* = 4`
  have hinit : (∀ q : (Fin 2 → ℕ) → F, InSCE_m G 2 q → totalWelfare G q ≤ chickenW3j 1) ∧
      InSCE_m G 4 qAumann ∧
      totalWelfare G qAumann = chickenW3j 1 ∧
      ¬ InSCE_m G 5 qAumann := by
    have h1 := hplat 1 (le_refl 1)
    have h2ub : ∀ q : (Fin 2 → ℕ) → F, InSCE_m G 2 q → totalWelfare G q ≤ chickenW3j 1 := by
      intro q ⟨⟨⟨hq_nn, hq_sum⟩, hic⟩, _⟩
      have hq_s : q (binComp 2 0) + q (binComp 2 1) + q (binComp 2 2) = 1 := by
        rw [sum_allComps_two] at hq_sum
        simpa [Finset.sum_range_succ, add_assoc] using hq_sum
      have hq2_nn : 0 ≤ q (binComp 2 2) := hq_nn _ (binComp_mem_allComps (by omega))
      have hic01 : icFunc G q 0 1 = -2 * q (binComp 2 0) + 2 * q (binComp 2 1) := by
        unfold icFunc; rw [sum_allComps_two]
        simp [Finset.sum_range_succ, binComp, G, chickenGame, mkBinGame, decAt, chickenU0, chickenU1]
        ring
      have hW_eq : totalWelfare G q = 12 * q (binComp 2 0) + 9 * q (binComp 2 1) := by
        unfold totalWelfare; rw [sum_allComps_two]
        simp [Finset.sum_range_succ, Fin.sum_univ_two, binComp, G, chickenGame, mkBinGame, decAt, chickenU0, chickenU1]
        ring
      have hW1 : chickenW3j (F := F) 1 = 21 / 2 := by dsimp [chickenW3j]; norm_num
      have h01 := hic 0 1
      linarith
    have hnot5 : ¬ InSCE_m G 5 qAumann := by
      intro h5
      have hle5 := (hstep 1 (le_refl 1)).1 qAumann h5
      have hlt := (hchain 1 (le_refl 1)).1
      linarith [h1.2.2.2.2, hle5, hlt]
    exact ⟨h2ub, h1.2.2.1, h1.2.2.2.2, hnot5⟩
  -- (5) Exact `SCE_∞` collapse to `Bin(2, 1/3)` with welfare `28/3`
  have hinf : ∀ q : (Fin 2 → ℕ) → F, InSCE_inf G q →
      (∀ c ∈ allComps 2 2, q c = multinomialDist 2 (binTheta (1 / 3 : F)) c) ∧
      totalWelfare G q = W_inf := by
    intro q hq
    have hmarg : ∀ t : F, binMargPoly 2 chickenU0 chickenU1 t = 1 - 3 * t := by
      intro t; unfold binMargPoly
      simp [Finset.sum_range_succ, chickenU0, chickenU1]
      ring
    have hcoll := binary_single_crossing_deFinetti_collapse (n := 2) (by omega)
      chickenU0 chickenU1 (1 / 3 : F) (by norm_num) (by norm_num)
      (fun t _ hlt => by rw [hmarg]; linarith)
      (fun t hgt _ => by rw [hmarg]; linarith) q hq
    refine ⟨hcoll, ?_⟩
    rw [totalWelfare_congr G hcoll]
    unfold totalWelfare
    rw [sum_allComps_two]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_two,
               binComp_zero, binComp_one, G, chickenGame, mkBinGame, decAt, chickenU0, chickenU1,
               ↓reduceIte, Fin.one_eq_zero_iff]
    rw [multinomialDist_bin (by omega), multinomialDist_bin (by omega), multinomialDist_bin (by omega)]
    dsimp [W_inf]
    norm_num
  exact ⟨hinit, fun j hj => ⟨(hplat j hj).1, (hplat j hj).2.1, _, (hplat j hj).2.2.1, (hplat j hj).2.2.2.1, (hplat j hj).2.2.2.2⟩,
         hstep, hchain, hinf⟩

/-! ## Section 7: 3-Player Double-Root Non-Collapse Witness (`M6`) -/

/-- Payoffs for the 3-player double-root binary game (`u0 = (0, 0, 0)`, `u1 = (-9, 15, -9)`). -/
def doubleRootU0 : ℕ → F := fun _ => 0
def doubleRootU1 : ℕ → F | 1 => 15 | _ => -9

/-- 3-player double-root binary game `G_DoubleRoot`. -/
def doubleRootGame : SymGame 2 3 F := mkBinGame 3 doubleRootU0 doubleRootU1

/-- **Theorem 11 (`three_player_double_root_noncollapse`, M6)**:
    Sharpness of the single-crossing condition: in the 3-player double-root game `u0 = (0,0,0)`,
    `u1 = (-9, 15, -9)`, every symmetric Nash equilibrium `Bin(3, t) ∈ SCE` has social welfare `0`,
    whereas the 2-point finitely supported de Finetti mixture `(6/7) Bin(3, 1/2) + (1/7) Bin(3, 0) ∈ SCE_∞`
    achieves strictly positive welfare `27/7 > 0`. -/
theorem three_player_double_root_noncollapse :
    let G : SymGame 2 3 F := doubleRootGame
    (∀ t : F, 0 ≤ t → t ≤ 1 →
      InSCE G (multinomialDist 3 (binTheta t)) →
      totalWelfare G (multinomialDist 3 (binTheta t)) = 0) ∧
    ∃ μ : (Fin 2 → ℕ) → F,
      InSCE_inf G μ ∧
      totalWelfare G μ = 27 / 7 ∧
      (0 : F) < totalWelfare G μ := by
  intro G
  have hmarg : ∀ t : F, binMargPoly 3 doubleRootU0 doubleRootU1 t = -48 * t ^ 2 + 48 * t - 9 := by
    intro t; unfold binMargPoly
    simp [Finset.sum_range_succ, doubleRootU0, doubleRootU1]
    ring
  have hW_bin : ∀ t : F, totalWelfare G (multinomialDist 3 (binTheta t)) =
      3 * t * binMargPoly 3 doubleRootU0 doubleRootU1 t := by
    intro t
    unfold totalWelfare
    rw [sum_allComps_two, hmarg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_two,
               binComp_zero, binComp_one, G, doubleRootGame, mkBinGame, decAt, doubleRootU0,
               doubleRootU1, ↓reduceIte, Fin.one_eq_zero_iff]
    rw [multinomialDist_bin (by omega), multinomialDist_bin (by omega),
        multinomialDist_bin (by omega), multinomialDist_bin (by omega)]
    norm_num
    ring
  constructor
  · intro t ht0 ht1 hne
    have h01 := hne.2 0 1
    have h10 := hne.2 1 0
    dsimp [G, doubleRootGame] at h01 h10
    rw [icFunc_bin_01 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 t] at h01
    rw [icFunc_bin_10 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 t] at h10
    rw [hW_bin t]
    by_cases ht_zero : t = 0
    · simp [ht_zero]
    · by_cases ht_one : t = 1
      · rw [ht_one, hmarg] at h10
        norm_num at h10
      · have hpos_t : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hpos_1mt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
        push_cast at h01 h10
        have hg_le : binMargPoly 3 doubleRootU0 doubleRootU1 t ≤ 0 := by nlinarith
        have hg_ge : 0 ≤ binMargPoly 3 doubleRootU0 doubleRootU1 t := by nlinarith
        have hg0 : binMargPoly 3 doubleRootU0 doubleRootU1 t = 0 := le_antisymm hg_le hg_ge
        rw [hg0, mul_zero]
  · let w : Fin 2 → F := ![(6 / 7 : F), (1 / 7 : F)]
    let θ : Fin 2 → Fin 2 → F := ![binTheta (1 / 2 : F), binTheta (0 : F)]
    let μ : (Fin 2 → ℕ) → F := fun c => ∑ i : Fin 2, w i * multinomialDist 3 (θ i) c
    have hdef : InDeFinetti 2 3 μ := by
      refine ⟨2, w, θ, ?_, ?_, ?_, fun _ _ => rfl⟩
      · intro i; rcases fin2_cases i with rfl | rfl <;> norm_num [w]
      · rw [Fin.sum_univ_two]; norm_num [w]
      · intro i; rcases fin2_cases i with rfl | rfl
        · exact ⟨binTheta_nonneg (by norm_num) (by norm_num), binTheta_sum _⟩
        · exact ⟨binTheta_nonneg (le_refl 0) zero_le_one, binTheta_sum _⟩
    have hprob : IsProbDist 2 3 μ := by
      refine ⟨fun c hc => Finset.sum_nonneg fun i _ => ?_, ?_⟩
      · rcases fin2_cases i with rfl | rfl
        · exact mul_nonneg (by norm_num [w]) ((multinomialDist_isProbDist 2 3 _ (binTheta_nonneg (by norm_num) (by norm_num)) (binTheta_sum _)).1 c hc)
        · exact mul_nonneg (by norm_num [w]) ((multinomialDist_isProbDist 2 3 _ (binTheta_nonneg (le_refl 0) zero_le_one) (binTheta_sum _)).1 c hc)
      · dsimp [μ]; rw [Finset.sum_comm]
        calc ∑ i : Fin 2, ∑ c ∈ allComps 2 3, w i * multinomialDist 3 (θ i) c
            = ∑ i : Fin 2, w i * ∑ c ∈ allComps 2 3, multinomialDist 3 (θ i) c :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
          _ = ∑ i : Fin 2, w i * 1 := Finset.sum_congr rfl fun i _ => by
                rcases fin2_cases i with rfl | rfl
                · dsimp [θ]; rw [(multinomialDist_isProbDist 2 3 _ (binTheta_nonneg (by norm_num) (by norm_num)) (binTheta_sum _)).2]
                · dsimp [θ]; rw [(multinomialDist_isProbDist 2 3 _ (binTheta_nonneg (le_refl 0) zero_le_one) (binTheta_sum _)).2]
          _ = 1 := by rw [Fin.sum_univ_two]; norm_num [w]
    have hic01 : icFunc G μ 0 1 = 0 := by
      dsimp [G, doubleRootGame, μ]; rw [icFunc_sum_mixture, Fin.sum_univ_two]
      dsimp [w, θ]
      rw [icFunc_bin_01 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 (1 / 2 : F),
          icFunc_bin_01 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 (0 : F), hmarg, hmarg]
      norm_num
    have hic10 : icFunc G μ 1 0 = 27 / 7 := by
      dsimp [G, doubleRootGame, μ]; rw [icFunc_sum_mixture, Fin.sum_univ_two]
      dsimp [w, θ]
      rw [icFunc_bin_10 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 (1 / 2 : F),
          icFunc_bin_10 (by omega : 1 ≤ 3) doubleRootU0 doubleRootU1 (0 : F), hmarg, hmarg]
      norm_num
    have hW_μ : totalWelfare G μ = 27 / 7 := by
      have hlin : totalWelfare G μ = ∑ i : Fin 2, w i * totalWelfare G (multinomialDist 3 (θ i)) := by
        unfold totalWelfare; dsimp [μ]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hlin, Fin.sum_univ_two]
      dsimp [w, θ]
      rw [hW_bin (1 / 2 : F), hW_bin (0 : F), hmarg, hmarg]
      norm_num
    have hsce : InSCE G μ := by
      refine ⟨hprob, fun a b => ?_⟩
      rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
      · unfold icFunc; simp
      · rw [hic01]
      · rw [hic10]; norm_num
      · unfold icFunc; simp
    exact ⟨μ, ⟨hsce, hdef⟩, hW_μ, by rw [hW_μ]; norm_num⟩

end FieldCore

/-! ## Section 8: Concrete Mathlib `ℚ` and `ℝ` Specializations (`M7`) -/

section ConcreteSpecializations

/-- Concrete specialization of Theorem 9 (Period-`q` Arithmetic Plateau) to Mathlib's real field `ℝ`. -/
theorem general_period_q_arithmetic_plateau_real {q j : ℕ} (hq2 : 2 ≤ q) (hj1 : 1 ≤ j)
    (u0 u1 : ℕ → ℝ) (hd0_pos : 0 < u1 0 - u0 0)
    (hratio : u0 1 - u1 1 = ((q - 1 : ℕ) : ℝ) * (u1 0 - u0 0))
    (hmono1 : u1 0 + u0 1 ≤ 2 * u0 0)
    (hconc : 2 * u0 0 + 2 * u1 1 ≤ 2 * (u1 0 + u0 1)) :
    let G := mkBinGame 2 u0 u1
    let Wstar := urnWelfare (q * j + 1) (u0 0) (u1 0) (u0 1) (u1 1) j
    let qStar := hyperGeomPush 2 (q * j + 1) (pointUrn j)
    (∀ qDist : (Fin 2 → ℕ) → ℝ, InSCE_m G (q * j) qDist → totalWelfare G qDist ≤ Wstar) ∧
    (∀ qDist : (Fin 2 → ℕ) → ℝ, InSCE_m G (q * j + 1) qDist → totalWelfare G qDist ≤ Wstar) ∧
    InSCE_m G (q * j + 1) qStar ∧
    InSCE_m G (q * j) qStar ∧
    totalWelfare G qStar = Wstar :=
  general_period_q_arithmetic_plateau hq2 hj1 u0 u1 hd0_pos hratio hmono1 hconc

/-- Concrete specialization of Theorem 10 (Complete Chicken Hierarchy) to Mathlib's real field `ℝ`. -/
theorem chicken_complete_exact_hierarchy_real :
    let G : SymGame 2 2 ℝ := chickenGame
    let qAumann := hyperGeomPush 2 4 (pointUrn (F := ℝ) 1)
    let W_inf : ℝ := 28 / 3
    ((∀ q : (Fin 2 → ℕ) → ℝ, InSCE_m G 2 q → totalWelfare G q ≤ chickenW3j 1) ∧
     InSCE_m G 4 qAumann ∧
     totalWelfare G qAumann = chickenW3j 1 ∧
     ¬ InSCE_m G 5 qAumann) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → ℝ, InSCE_m G (3 * j) q → totalWelfare G q ≤ chickenW3j j) ∧
      (∀ q : (Fin 2 → ℕ) → ℝ, InSCE_m G (3 * j + 1) q → totalWelfare G q ≤ chickenW3j j) ∧
      ∃ q : (Fin 2 → ℕ) → ℝ, InSCE_m G (3 * j + 1) q ∧ InSCE_m G (3 * j) q ∧ totalWelfare G q = chickenW3j j) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∀ q : (Fin 2 → ℕ) → ℝ, InSCE_m G (3 * j + 2) q → totalWelfare G q ≤ chickenW3j2 j) ∧
      ∃ q : (Fin 2 → ℕ) → ℝ, InSCE_m G (3 * j + 2) q ∧ totalWelfare G q = chickenW3j2 j) ∧
    (∀ j : ℕ, 1 ≤ j →
      chickenW3j2 (F := ℝ) j < chickenW3j j ∧
      chickenW3j (F := ℝ) (j + 1) < chickenW3j2 j ∧
      W_inf < chickenW3j j) ∧
    (∀ q : (Fin 2 → ℕ) → ℝ, InSCE_inf G q →
      (∀ c ∈ allComps 2 2, q c = multinomialDist 2 (binTheta (1 / 3 : ℝ)) c) ∧
      totalWelfare G q = W_inf) :=
  chicken_complete_exact_hierarchy

/-- Concrete specialization of Theorem 11 (3-Player Double-Root Non-Collapse) to Mathlib's rational field `ℚ`. -/
theorem three_player_double_root_noncollapse_rat :
    let G : SymGame 2 3 ℚ := doubleRootGame
    (∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      InSCE G (multinomialDist 3 (binTheta t)) →
      totalWelfare G (multinomialDist 3 (binTheta t)) = 0) ∧
    ∃ μ : (Fin 2 → ℕ) → ℚ,
      InSCE_inf G μ ∧
      totalWelfare G μ = 27 / 7 ∧
      (0 : ℚ) < totalWelfare G μ :=
  three_player_double_root_noncollapse

end ConcreteSpecializations

end ExchangeableCorrelatedEq

