module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Closure
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
  LocalRepairClosure.lean
  Native Lean 4 (`v4.37.0-rc1`) + Mathlib formalization (complete kernel-checked proofs,
  standard Lean axioms only, zero custom field re-invention) for MSC2020 Route `94-1`
  (`94B05 → 06A15 / 06C10` — Linear Codes / LRC → Closure Operators / Exchange Lattices,
  v4.0 Redo `R07`).

  Every theorem is proved natively over an arbitrary Mathlib `[Field F]`, using
  `Submodule F (Fin n → F)`, `ClosureOperator (Set (Fin n))`, `Finset.card`, and
  concrete Mathlib field instantiations `ZMod 2` and `ZMod 3`.

  Prior-art attribution (honest boundary):
  - Dvir, Gopi, Gu & Wigderson (ITCS 2018 / *SIAM J. Comput.* 2020): Spanoids — abstract
    spanning structures and LCC barriers.
  - Tamo, Papailiopoulos & Dimakis (2013/2016); Westerbäck, Freij-Hollanti, Ernvall &
    Hollanti (*IEEE TIT* 2016); Grezet, Freij-Hollanti, Westerbäck & Hollanti (2019):
    LRC matroid theory via the global vector matroid `M(C)`.
  - Di, Proietti, Telatar, Richardson & Urbanke (*IEEE TIT* 2002): Tanner-graph stopping sets.
  - Bollobás (1968); Balogh, Bollobás & Morris (2012): graph `K_3`-bootstrap percolation /
    weak saturation (the graphic `(|F| = 2, r = 2)` special case).
-/

namespace LocalRepairClosure

open scoped BigOperators

/-! ## Section 1: Binary vs. Non-Binary Fields, Dot Product, Hamming Weight, and Orthogonal Duals (`M1a`) -/

section CoreDefs

variable {F : Type*} [Field F]

/-- A field `F` is binary iff every element equals `0` or `1`. -/
def IsBinaryField (F : Type*) [Field F] : Prop :=
  ∀ a : F, a = 0 ∨ a = 1

/-- A field `F` has at least three elements iff it contains an element distinct from `0` and `1`. -/
def HasAtLeastThree (F : Type*) [Field F] : Prop :=
  ∃ a : F, a ≠ 0 ∧ a ≠ 1

theorem isBinaryField_iff_not_three : IsBinaryField F ↔ ¬ HasAtLeastThree F := by
  constructor
  · rintro h2 ⟨a, ha0, ha1⟩
    rcases h2 a with rfl | rfl
    · exact ha0 rfl
    · exact ha1 rfl
  · intro hnot a
    by_contra h
    exact hnot ⟨a, fun h0 => h (Or.inl h0), fun h1 => h (Or.inr h1)⟩

theorem binary_one_add_one (h2 : IsBinaryField F) : (1 : F) + 1 = 0 := by
  rcases h2 (1 + 1) with h0 | h1
  · exact h0
  · exfalso
    have := congrArg (· - 1) h1
    simp at this

theorem binary_neg_eq (h2 : IsBinaryField F) (a : F) : -a = a := by
  rcases h2 a with rfl | rfl
  · simp
  · have h := binary_one_add_one h2
    exact neg_eq_of_add_eq_zero_right h

/-- Every field with `|F| ≥ 3` contains a scalar `β ∉ {0, -1}` (handles both `char F = 2` with `|F| ≥ 4`
    and `char F ≠ 2` where `β = 1` works). -/
theorem hasAtLeastThree_iff_exists_beta :
    HasAtLeastThree F ↔ ∃ β : F, β ≠ 0 ∧ β ≠ -1 := by
  constructor
  · rintro ⟨a, ha0, ha1⟩
    by_cases h2 : (1 : F) + 1 = 0
    · refine ⟨a, ha0, ?_⟩
      have hneg1 : (-1 : F) = 1 := neg_eq_of_add_eq_zero_right h2
      rw [hneg1]; exact ha1
    · refine ⟨1, one_ne_zero, ?_⟩
      intro h1
      apply h2
      have hsum := congrArg (· + 1) h1
      rw [neg_add_cancel] at hsum
      exact hsum
  · rintro ⟨β, hβ0, hβn1⟩
    by_cases hβ1 : β = 1
    · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
      intro h; exact hβn1 (hβ1.trans h.symm)
    · exact ⟨β, hβ0, hβ1⟩

/-- Standard dot product `⟨u, v⟩ = ∑ i : Fin n, u i * v i` on `Fin n → F`. -/
def dot {n : ℕ} (u v : Fin n → F) : F :=
  ∑ i : Fin n, u i * v i

theorem dot_comm {n : ℕ} (u v : Fin n → F) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

theorem dot_add_right {n : ℕ} (u v w : Fin n → F) : dot u (v + w) = dot u v + dot u w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_add]

theorem dot_smul_right {n : ℕ} (c : F) (u v : Fin n → F) : dot u (c • v) = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

theorem dot_zero_right {n : ℕ} (u : Fin n → F) : dot u 0 = 0 := by
  simp [dot]

/-- Orthogonal dual linear code `C^⊥ = {h : Fin n → F | ∀ c ∈ C, ⟨c, h⟩ = 0}` as a Mathlib `Submodule`. -/
def dualCode {n : ℕ} (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {h | ∀ c ∈ C, dot c h = 0}
  zero_mem' := fun c _ => dot_zero_right c
  add_mem' := fun ha hb c hc => by rw [dot_add_right, ha c hc, hb c hc, add_zero]
  smul_mem' := fun a _ hx c hc => by rw [dot_smul_right, hx c hc, mul_zero]

/-- Orthogonal complement of a finite family of parity-check rows `rows : Fin k → Fin n → F`. -/
def orthoSubspace {k n : ℕ} (rows : Fin k → Fin n → F) : Submodule F (Fin n → F) where
  carrier := {c | ∀ s : Fin k, dot (rows s) c = 0}
  zero_mem' := fun s => dot_zero_right (rows s)
  add_mem' := fun ha hb s => by rw [dot_add_right, ha s, hb s, add_zero]
  smul_mem' := fun a _ hx s => by rw [dot_smul_right, hx s, mul_zero]

/-- Membership in the row span `span(rows)` of `rows : Fin k → Fin n → F`. -/
def inRowSpan {k n : ℕ} (rows : Fin k → Fin n → F) (h : Fin n → F) : Prop :=
  ∃ coef : Fin k → F, ∀ i : Fin n, h i = ∑ s : Fin k, coef s * rows s i

/-- **Exact Dual-Span Characterization (`dualCode_ortho_iff_span`)**:
    Whenever `rows : Fin k → Fin n → F` contains a `k × k` identity pivot submatrix at `piv : Fin k → Fin n`,
    the dual of `orthoSubspace rows` equals `inRowSpan rows` exactly (no dimension axioms needed!). -/
theorem dualCode_ortho_iff_span {k n : ℕ} (rows : Fin k → Fin n → F) (piv : Fin k → Fin n)
    (hpiv : ∀ s t : Fin k, rows s (piv t) = if s = t then 1 else 0) (h : Fin n → F) :
    h ∈ dualCode (orthoSubspace rows) ↔ inRowSpan rows h := by
  have hpiv_inj : Function.Injective piv := by
    intro s t heq
    have h1 := hpiv s s
    have h2 := hpiv s t
    rw [heq] at h1
    simp only [↓reduceIte] at h1
    by_contra hne
    simp only [hne, ↓reduceIte] at h2
    exact one_ne_zero (h1.symm.trans h2)
  constructor
  · intro hdual
    refine ⟨fun s => h (piv s), fun j => ?_⟩
    by_cases hj : ∃ t : Fin k, piv t = j
    · rcases hj with ⟨t, rfl⟩
      rw [Finset.sum_eq_single t]
      · rw [hpiv t t]; simp
      · intro s _ hst; rw [hpiv s t]; simp [hst]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    · -- Construct the canonical codeword `cj ∈ orthoSubspace rows` with `cj j = 1` and `cj (piv s) = -rows s j`
      open scoped Classical in
      let cj : Fin n → F := fun i =>
        if i = j then 1
        else if h_ex : ∃ s : Fin k, piv s = i then -rows (Classical.choose h_ex) j
        else 0
      have hcj_j : cj j = 1 := by simp [cj]
      have hcj_piv : ∀ s : Fin k, cj (piv s) = -rows s j := by
        intro s
        have hne : piv s ≠ j := fun e => hj ⟨s, e⟩
        have hex : ∃ t : Fin k, piv t = piv s := ⟨s, rfl⟩
        have hch : Classical.choose hex = s := hpiv_inj (Classical.choose_spec hex)
        simp only [cj, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
      have hcj_other : ∀ i : Fin n, i ≠ j → (∀ s : Fin k, piv s ≠ i) → cj i = 0 := by
        intro i hij hnp
        have hnot : ¬ ∃ s : Fin k, piv s = i := fun ⟨s, hs⟩ => hnp s hs
        simp only [cj, hij, ↓reduceIte, hnot, ↓reduceDIte]
      have hcj_mem : cj ∈ orthoSubspace rows := by
        intro s
        unfold dot
        have hne_sj : piv s ≠ j := fun e => hj ⟨s, e⟩
        have hsum_pair : ∑ i : Fin n, rows s i * cj i =
            rows s j * cj j + rows s (piv s) * cj (piv s) := by
          have hsub : ∀ i : Fin n, i ≠ j → i ≠ piv s → rows s i * cj i = 0 := by
            intro i hij hip
            by_cases hex : ∃ t : Fin k, piv t = i
            · rcases hex with ⟨t, rfl⟩
              have hst : s ≠ t := fun e => hip (by rw [e])
              rw [hpiv s t]; simp [hst]
            · rw [hcj_other i hij (fun t ht => hex ⟨t, ht⟩), mul_zero]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          congr 1
          rw [Finset.sum_eq_single (piv s)]
          · intro i hi hip
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            exact hsub i hij hip
          · intro hnp
            exact absurd (Finset.mem_erase.mpr ⟨hne_sj, Finset.mem_univ _⟩) hnp
        rw [hsum_pair, hcj_j, hcj_piv s, hpiv s s]
        simp
      have hdot0 : dot cj h = 0 := hdual cj hcj_mem
      unfold dot at hdot0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj_j, one_mul] at hdot0
      have hrest : ∑ i ∈ Finset.univ.erase j, cj i * h i =
          ∑ s : Fin k, (-rows s j) * h (piv s) := by
        symm
        refine Finset.sum_bij_ne_zero (fun s _ _ => piv s) ?_ ?_ ?_ ?_
        · intro s _ _
          exact Finset.mem_erase.mpr ⟨fun e => hj ⟨s, e⟩, Finset.mem_univ _⟩
        · intro s1 _ _ s2 _ _ heq
          exact hpiv_inj heq
        · intro i hi hnz
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          by_cases hex : ∃ s : Fin k, piv s = i
          · rcases hex with ⟨s, rfl⟩
            exact ⟨s, Finset.mem_univ s, by rw [← hcj_piv s]; exact hnz, rfl⟩
          · exfalso
            exact hnz (by rw [hcj_other i hij (fun s hs => hex ⟨s, hs⟩), zero_mul])
        · intro s _ _
          rw [hcj_piv s]
      rw [hrest] at hdot0
      have hneg : ∑ s : Fin k, (-rows s j) * h (piv s) = -∑ s : Fin k, h (piv s) * rows s j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hneg] at hdot0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hdot0)
  · rintro ⟨coef, hcoef⟩ c hc
    unfold dot
    have h1 : ∑ i : Fin n, c i * h i = ∑ i : Fin n, ∑ s : Fin k, coef s * (rows s i * c i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcoef i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i : Fin n, rows s i * c i = 0 := hc s
    rw [hs, mul_zero]

/-! ## Section 2: Hamming Weight, Canonical `r`-Local-Repair Closure, and Mathlib `ClosureOperator` (`M1`) -/

open scoped Classical in
/-- Hamming weight `wt(h) = |{i : Fin n | h i ≠ 0}|` via Mathlib's `Finset.card`. -/
noncomputable def hammingWt {n : ℕ} (h : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i : Fin n => h i ≠ 0).card

open scoped Classical in
theorem hammingWt_le_n {n : ℕ} (h : Fin n → F) : hammingWt h ≤ n := by
  unfold hammingWt
  calc (Finset.univ.filter fun i : Fin n => h i ≠ 0).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

open scoped Classical in
theorem hammingWt_le_of_subset_finset {n : ℕ} {h : Fin n → F} {S : Finset (Fin n)}
    (hsub : ∀ i : Fin n, h i ≠ 0 → i ∈ S) : hammingWt h ≤ S.card := by
  unfold hammingWt
  refine Finset.card_le_card fun i hi => ?_
  exact hsub i (Finset.mem_filter.mp hi).2

theorem hammingWt_le_3_of_subset {n : ℕ} {h : Fin n → F} (a b c : Fin n)
    (hsub : ∀ i : Fin n, h i ≠ 0 → i = a ∨ i = b ∨ i = c) : hammingWt h ≤ 3 := by
  have h1 := hammingWt_le_of_subset_finset (S := ({a, b, c} : Finset (Fin n))) fun i hi => by
    rcases hsub i hi with rfl | rfl | rfl <;> simp
  have h2 : ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
    calc ({a, b, c} : Finset (Fin n)).card
        ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c} : Finset (Fin n)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  omega

open scoped Classical in
theorem hammingWt_le_2_only_two {n : ℕ} {h : Fin n → F} {a b : Fin n}
    (hwt : hammingWt h ≤ 2) (hab : a ≠ b) (ha : h a ≠ 0) (hb : h b ≠ 0) :
    ∀ i : Fin n, h i ≠ 0 → i = a ∨ i = b := by
  intro i hi
  by_contra hnot
  have hia : i ≠ a := fun e => hnot (Or.inl e)
  have hib : i ≠ b := fun e => hnot (Or.inr e)
  have hsub : ({a, b, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j : Fin n => h j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_filter]
    rcases hj with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
  have hcard : ({a, b, i} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hib.symm]
    · simp [hab, hia.symm]
  have hle : 3 ≤ hammingWt h := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

open scoped Classical in
theorem hammingWt_le_3_only_three {n : ℕ} {h : Fin n → F} {a b c : Fin n}
    (hwt : hammingWt h ≤ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : h a ≠ 0) (hb : h b ≠ 0) (hc : h c ≠ 0) :
    ∀ i : Fin n, h i ≠ 0 → i = a ∨ i = b ∨ i = c := by
  intro i hi
  by_contra hnot
  have hia : i ≠ a := fun e => hnot (Or.inl e)
  have hib : i ≠ b := fun e => hnot (Or.inr (Or.inl e))
  have hic : i ≠ c := fun e => hnot (Or.inr (Or.inr e))
  have hsub : ({a, b, c, i} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j : Fin n => h j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_filter]
    rcases hj with rfl | rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by assumption⟩
  have hcard : ({a, b, c, i} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hic.symm]
    · simp [hbc, hib.symm]
    · simp [hab, hac, hia.symm]
  have hle : 4 ≤ hammingWt h := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

/-- Inductive predicate for canonical `r`-local-repair closure `clR C r A`. -/
inductive clRPred {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (A : Set (Fin n)) : Fin n → Prop
  | base {x : Fin n} : x ∈ A → clRPred C r A x
  | repair {h : Fin n → F} {z : Fin n} :
      h ∈ dualCode C → hammingWt h ≤ r + 1 → h z ≠ 0 →
      (∀ i : Fin n, i ≠ z → h i ≠ 0 → clRPred C r A i) →
      clRPred C r A z

/-- Canonical `r`-local-repair closure operator on subsets `A : Set (Fin n)`. -/
def clR {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (A : Set (Fin n)) : Set (Fin n) :=
  {x | clRPred C r A x}

/-- Inductive predicate for unrestricted global matroid closure `clGlob C A`. -/
inductive clGlobPred {n : ℕ} (C : Submodule F (Fin n → F)) (A : Set (Fin n)) : Fin n → Prop
  | base {x : Fin n} : x ∈ A → clGlobPred C A x
  | repair {h : Fin n → F} {z : Fin n} :
      h ∈ dualCode C → h z ≠ 0 →
      (∀ i : Fin n, i ≠ z → h i ≠ 0 → clGlobPred C A i) →
      clGlobPred C A z

/-- Unrestricted global matroid closure `clGlob C A` (closure in the column vector matroid `M(C)`). -/
def clGlob {n : ℕ} (C : Submodule F (Fin n → F)) (A : Set (Fin n)) : Set (Fin n) :=
  {x | clGlobPred C A x}

theorem clR_extensive {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (A : Set (Fin n)) :
    A ⊆ clR C r A :=
  fun _ hx => clRPred.base hx

theorem clR_mono {n : ℕ} {C : Submodule F (Fin n → F)} {r : ℕ} {A B : Set (Fin n)} (hAB : A ⊆ B) :
    clR C r A ⊆ clR C r B := by
  intro x hx
  induction hx with
  | base h => exact clRPred.base (hAB h)
  | repair hd hwt hnz _ ih => exact clRPred.repair hd hwt hnz ih

theorem clR_idem {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (A : Set (Fin n)) :
    clR C r (clR C r A) ⊆ clR C r A := by
  intro x hx
  induction hx with
  | base h => exact h
  | repair hd hwt hnz _ ih => exact clRPred.repair hd hwt hnz ih

theorem clGlob_extensive {n : ℕ} (C : Submodule F (Fin n → F)) (A : Set (Fin n)) :
    A ⊆ clGlob C A :=
  fun _ hx => clGlobPred.base hx

theorem clGlob_mono {n : ℕ} {C : Submodule F (Fin n → F)} {A B : Set (Fin n)} (hAB : A ⊆ B) :
    clGlob C A ⊆ clGlob C B := by
  intro x hx
  induction hx with
  | base h => exact clGlobPred.base (hAB h)
  | repair hd hnz _ ih => exact clGlobPred.repair hd hnz ih

theorem clGlob_idem {n : ℕ} (C : Submodule F (Fin n → F)) (A : Set (Fin n)) :
    clGlob C (clGlob C A) ⊆ clGlob C A := by
  intro x hx
  induction hx with
  | base h => exact h
  | repair hd hnz _ ih => exact clGlobPred.repair hd hnz ih

/-- Canonical `r`-local-repair closure packaged natively as a Mathlib `ClosureOperator (Set (Fin n))`. -/
def clRClosure {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) : ClosureOperator (Set (Fin n)) where
  toFun := clR C r
  monotone' _ _ h := clR_mono h
  le_closure' A := clR_extensive C r A
  idempotent' A := Set.Subset.antisymm (clR_idem C r A) (clR_extensive C r (clR C r A))

/-- Unrestricted global matroid closure packaged natively as a Mathlib `ClosureOperator (Set (Fin n))`. -/
def clGlobClosure {n : ℕ} (C : Submodule F (Fin n → F)) : ClosureOperator (Set (Fin n)) where
  toFun := clGlob C
  monotone' _ _ h := clGlob_mono h
  le_closure' A := clGlob_extensive C A
  idempotent' A := Set.Subset.antisymm (clGlob_idem C A) (clGlob_extensive C (clGlob C A))

theorem clR_mono_r {n : ℕ} (C : Submodule F (Fin n → F)) {r1 r2 : ℕ} (h : r1 ≤ r2) (A : Set (Fin n)) :
    clR C r1 A ⊆ clR C r2 A := by
  intro x hx
  induction hx with
  | base hA => exact clRPred.base hA
  | repair hd hwt hnz _ ih => exact clRPred.repair hd (le_trans hwt (Nat.add_le_add_right h 1)) hnz ih

theorem clR_sub_clGlob {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (A : Set (Fin n)) :
    clR C r A ⊆ clGlob C A := by
  intro x hx
  induction hx with
  | base hA => exact clGlobPred.base hA
  | repair hd _ hnz _ ih => exact clGlobPred.repair hd hnz ih

theorem clR_eq_clGlob_of_le {n : ℕ} (C : Submodule F (Fin n → F)) {r : ℕ} (hn : n ≤ r + 1)
    (A : Set (Fin n)) : clR C r A = clGlob C A := by
  ext x
  constructor
  · exact fun hx => clR_sub_clGlob C r A hx
  · intro hx
    induction hx with
    | base hA => exact clRPred.base hA
    | repair hd hnz _ ih =>
      exact clRPred.repair hd (le_trans (hammingWt_le_n _) hn) hnz ih

/-- **Theorem 1 (`clR_closure_axioms`, M1)**:
    Canonical `r`-local-repair closure `clRClosure C r` is a Mathlib `ClosureOperator (Set (Fin n))`
    (extensive, monotone, idempotent), monotone in `r`, bounded above by `clGlobClosure C`,
    and saturates to `clGlobClosure C` whenever `n ≤ r + 1`. -/
theorem clR_closure_axioms {n : ℕ} (C : Submodule F (Fin n → F)) :
    (∀ r A, A ⊆ clRClosure C r A) ∧
    (∀ r A B, A ⊆ B → clRClosure C r A ⊆ clRClosure C r B) ∧
    (∀ r A, clRClosure C r (clRClosure C r A) = clRClosure C r A) ∧
    (∀ r1 r2, r1 ≤ r2 → ∀ A, clRClosure C r1 A ⊆ clRClosure C r2 A) ∧
    (∀ r A, clRClosure C r A ⊆ clGlobClosure C A) ∧
    (∀ r, n ≤ r + 1 → clRClosure C r = clGlobClosure C) := by
  refine ⟨fun r A => (clRClosure C r).le_closure A,
          fun r _ _ h => (clRClosure C r).monotone h,
          fun r A => (clRClosure C r).idempotent A,
          fun r1 r2 h A => clR_mono_r C h A,
          fun r A => clR_sub_clGlob C r A,
          fun r hn => ?_⟩
  ext A x
  change x ∈ clR C r A ↔ x ∈ clGlob C A
  rw [clR_eq_clGlob_of_le C hn A]

/-- A subset `S : Set (Fin n)` is a global flat of `C` iff `clGlob C S = S`. -/
def IsGlobalFlat {n : ℕ} (C : Submodule F (Fin n → F)) (S : Set (Fin n)) : Prop :=
  ∀ x : Fin n, x ∈ clGlob C S → x ∈ S

theorem isGlobalFlat_iff_no_single_ext {n : ℕ} (C : Submodule F (Fin n → F)) (S : Set (Fin n)) :
    IsGlobalFlat C S ↔
      ∀ (h : Fin n → F) (z : Fin n), h ∈ dualCode C → h z ≠ 0 →
        (∀ i : Fin n, i ≠ z → h i ≠ 0 → i ∈ S) → z ∈ S := by
  constructor
  · intro hfl h z hd hnz hall
    exact hfl z (clGlobPred.repair hd hnz fun i hiz hhi => clGlobPred.base (hall i hiz hhi))
  · intro hno x hx
    induction hx with
    | base h => exact h
    | repair hd hnz _ ih => exact hno _ _ hd hnz ih

theorem clR_closed_of_no_single_ext {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) (S : Set (Fin n))
    (hno : ∀ (h : Fin n → F) (z : Fin n), h ∈ dualCode C → hammingWt h ≤ r + 1 → h z ≠ 0 →
      (∀ i : Fin n, i ≠ z → h i ≠ 0 → i ∈ S) → z ∈ S) :
    ∀ x : Fin n, x ∈ clR C r S → x ∈ S := by
  intro x hx
  induction hx with
  | base h => exact h
  | repair hd hwt hnz _ ih => exact hno _ _ hd hwt hnz ih

/-- The **flat-exchange property** for `clR C r`: for every global flat `S` and `x, y ∉ S`,
    `x ∈ clR C r (insert y S) ↔ y ∈ clR C r (insert x S)`. -/
def FlatExchange {n : ℕ} (C : Submodule F (Fin n → F)) (r : ℕ) : Prop :=
  ∀ S : Set (Fin n), IsGlobalFlat C S →
    ∀ x y : Fin n, x ∉ S → y ∉ S →
      (x ∈ clR C r (insert y S) ↔ y ∈ clR C r (insert x S))

/-! ## Section 3: `r = 1` Full Mac Lane–Steinitz Exchange (`M2`) -/

/-- **Theorem 2 (`cl1_full_maclane_steinitz_exchange`, M2)**:
    At `r = 1`, for EVERY field `F`, EVERY linear code `C`, and EVERY arbitrary subset `A`
    (no flatness hypothesis!), `clR C 1` satisfies full Mac Lane–Steinitz exchange, and hence
    `FlatExchange C 1` holds universally. -/
theorem cl1_full_maclane_steinitz_exchange {n : ℕ} (C : Submodule F (Fin n → F)) :
    (∀ (A : Set (Fin n)) (x y : Fin n),
      x ∉ clR C 1 A → x ∈ clR C 1 (insert y A) → y ∈ clR C 1 (insert x A)) ∧
    FlatExchange C 1 := by
  have hexch : ∀ (A : Set (Fin n)) (x y : Fin n),
      x ∉ clR C 1 A → x ∈ clR C 1 (insert y A) → y ∈ clR C 1 (insert x A) := by
    intro A x y hnx hxy
    induction hxy with
    | base h =>
      rcases Set.mem_insert_iff.mp h with rfl | hA
      · exact clRPred.base (Set.mem_insert _ _)
      · exact absurd (clRPred.base hA) hnx
    | repair hd hwt hnz hall ih =>
      rename_i h z
      by_cases hother : ∃ u : Fin n, u ≠ z ∧ h u ≠ 0 ∧ u ∉ clR C 1 A
      · rcases hother with ⟨u, huz, hhu, hun⟩
        have hy_from_u : y ∈ clR C 1 (insert u A) := ih u huz hhu hun
        have hsupp : ∀ i : Fin n, h i ≠ 0 → i = z ∨ i = u :=
          hammingWt_le_2_only_two hwt huz.symm hnz hhu
        have hu_from_z : u ∈ clR C 1 (insert z A) := by
          refine clRPred.repair hd hwt hhu fun i hiu hhi => ?_
          rcases hsupp i hhi with rfl | rfl
          · exact clRPred.base (Set.mem_insert _ _)
          · exact absurd rfl hiu
        exact clR_idem C 1 (insert z A)
          (clR_mono (fun w hw => by
            rcases Set.mem_insert_iff.mp hw with rfl | hA
            · exact hu_from_z
            · exact clRPred.base (Set.mem_insert_of_mem _ hA)) hy_from_u)
      · exfalso
        apply hnx
        refine clRPred.repair hd hwt hnz fun i hiz hhi => ?_
        by_contra hni
        exact hother ⟨i, hiz, hhi, hni⟩
  refine ⟨hexch, fun S hfl x y hnx hny => ⟨?_, ?_⟩⟩
  · intro hxy
    have hnx1 : x ∉ clR C 1 S := fun hx => hnx (hfl x (clR_sub_clGlob C 1 S hx))
    exact hexch S x y hnx1 hxy
  · intro hyx
    have hny1 : y ∉ clR C 1 S := fun hy => hny (hfl y (clR_sub_clGlob C 1 S hy))
    exact hexch S y x hny1 hyx

/-! ## Section 4: Universal Flat Eliminator & Binary `r = 2` Flat Exchange (`M3`) -/

/-- **Universal Flat Eliminator (`flat_eliminator`, M3a)**:
    Over EVERY field `F`, if `S` is a global flat of `C`, `w ∉ S`, `w ≠ y`, and
    `w ∈ clGlob C (insert y S)`, then there exists a dual codeword `g ∈ dualCode C`
    with `g w ≠ 0`, `g y ≠ 0`, and `supp(g) ⊆ S ∪ {w, y}`. -/
theorem flat_eliminator {n : ℕ} {C : Submodule F (Fin n → F)} {S : Set (Fin n)}
    (hfl : IsGlobalFlat C S) {w y : Fin n} (hw : w ∈ clGlob C (insert y S))
    (hnw : w ∉ S) (hwy : w ≠ y) :
    ∃ g : Fin n → F, g ∈ dualCode C ∧ g w ≠ 0 ∧ g y ≠ 0 ∧
      ∀ i : Fin n, g i ≠ 0 → i ∈ S ∨ i = w ∨ i = y := by
  induction hw with
  | base h =>
    rcases Set.mem_insert_iff.mp h with rfl | hS
    · exact absurd rfl hwy
    · exact absurd hS hnw
  | repair hd hnz hall ih =>
    rename_i h z
    -- Eliminate all non-`S`, non-`{z, y}` coordinates from `h` one by one up to index `m ≤ n`
    have helim : ∀ (m : ℕ), m ≤ n →
        ∃ h' : Fin n → F, h' ∈ dualCode C ∧ h' z ≠ 0 ∧
          (∀ i : Fin n, h' i ≠ 0 → i.val < m → i ∈ S ∨ i = z ∨ i = y) ∧
          (∀ i : Fin n, h' i ≠ 0 → m ≤ i.val → i ∈ S ∨ i = z ∨ i = y ∨ (i ≠ z ∧ h i ≠ 0)) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨h, hd, hnz, fun i _ hi => by omega, fun i hhi _ => ?_⟩
        by_cases hiz : i = z
        · exact Or.inr (Or.inl hiz)
        · exact Or.inr (Or.inr (Or.inr ⟨hiz, hhi⟩))
      | succ m ihm =>
        intro hm
        rcases ihm (Nat.le_of_succ_le hm) with ⟨h', hh'd, hh'z, hlt, hge⟩
        let idx : Fin n := ⟨m, hm⟩
        by_cases hkeep : h' idx = 0 ∨ idx ∈ S ∨ idx = z ∨ idx = y
        · refine ⟨h', hh'd, hh'z, fun i hhi him => ?_, fun i hhi him => ?_⟩
          · by_cases hltm : i.val < m
            · exact hlt i hhi hltm
            · have hi_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
              subst hi_eq
              rcases hkeep with h0 | hS | hz | hy
              · exact absurd h0 hhi
              · exact Or.inl hS
              · exact Or.inr (Or.inl hz)
              · exact Or.inr (Or.inr hy)
          · exact hge i hhi (by omega)
        · push Not at hkeep
          rcases hkeep with ⟨hh'idx, hidxS, hidxz, hidxy⟩
          have hh_idx : h idx ≠ 0 := by
            rcases hge idx hh'idx (le_refl m) with hS | hz | hy | ⟨_, hhi⟩
            · exact absurd hS hidxS
            · exact absurd hz hidxz
            · exact absurd hy hidxy
            · exact hhi
          rcases ih idx hidxz hh_idx hidxS hidxy with ⟨g, hgd, hg_idx, _, hg_supp⟩
          let sc : F := -(h' idx / g idx)
          let h'' : Fin n → F := h' + sc • g
          have hh''d : h'' ∈ dualCode C := (dualCode C).add_mem hh'd ((dualCode C).smul_mem sc hgd)
          have hgz0 : g z = 0 := by
            by_contra hgz
            rcases hg_supp z hgz with hS | hzi | hzy
            · exact hnw hS
            · exact hidxz hzi.symm
            · exact hwy hzy
          have hh''z : h'' z ≠ 0 := by
            simp only [h'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgz0, mul_zero, add_zero]
            exact hh'z
          have hh''idx : h'' idx = 0 := by
            simp only [h'', sc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hg_idx]
            ring
          refine ⟨h'', hh''d, hh''z, fun i hhi him => ?_, fun i hhi him => ?_⟩
          · by_cases hltm : i.val < m
            · by_cases hgi0 : g i = 0
              · have hh'i : h' i ≠ 0 := by
                  intro h0; apply hhi
                  simp [h'', h0, hgi0]
                exact hlt i hh'i hltm
              · rcases hg_supp i hgi0 with hS | hi_idx | hiy
                · exact Or.inl hS
                · exfalso; have : i.val = m := by rw [hi_idx]
                  omega
                · exact Or.inr (Or.inr hiy)
            · have hi_eq : i = idx := Fin.ext (by dsimp [idx]; omega)
              subst hi_eq
              exact absurd hh''idx hhi
          · by_cases hgi0 : g i = 0
            · have hh'i : h' i ≠ 0 := by
                intro h0; apply hhi
                simp [h'', h0, hgi0]
              exact hge i hh'i (by omega)
            · rcases hg_supp i hgi0 with hS | hi_idx | hiy
              · exact Or.inl hS
              · exfalso; subst hi_idx; exact hhi hh''idx
              · exact Or.inr (Or.inr (Or.inl hiy))
    rcases helim n (le_refl n) with ⟨g, hgd, hgz, hsupp, _⟩
    have hsupp' : ∀ i : Fin n, g i ≠ 0 → i ∈ S ∨ i = z ∨ i = y := fun i hi => hsupp i hi i.isLt
    have hgy : g y ≠ 0 := by
      intro hgy0
      exact hnw ((isGlobalFlat_iff_no_single_ext C S).mp hfl g z hgd hgz fun i hiz hgi => by
        rcases hsupp' i hgi with hS | rfl | rfl
        · exact hS
        · exact absurd rfl hiz
        · exact absurd hgy0 hgi)
    exact ⟨g, hgd, hgz, hgy, hsupp'⟩

/-- **Theorem 3 (`binary_r2_flat_exchange`, M3b)**:
    Over EVERY binary field `F` (`IsBinaryField F`), EVERY linear code `C` of EVERY length `n`
    satisfies `FlatExchange C 2`. -/
theorem binary_r2_flat_exchange (h2 : IsBinaryField F) {n : ℕ} (C : Submodule F (Fin n → F)) :
    FlatExchange C 2 := by
  have hdir : ∀ (S : Set (Fin n)), IsGlobalFlat C S →
      ∀ (x y : Fin n), x ∉ S → y ∉ S →
        x ∈ clR C 2 (insert y S) → y ∈ clR C 2 (insert x S) := by
    intro S hfl x y hnx hny hxy
    induction hxy with
    | base h =>
      rcases Set.mem_insert_iff.mp h with rfl | hS
      · exact clRPred.base (Set.mem_insert _ _)
      · exact absurd hS hnx
    | repair hd hwt hnz hall ih =>
      rename_i h z
      by_cases hzy : z = y
      · subst hzy; exact clRPred.base (Set.mem_insert _ _)
      · -- Check whether `h` has any nonzero coordinate outside `S ∪ {z}`
        by_cases hex1 : ∃ u : Fin n, u ≠ z ∧ h u ≠ 0 ∧ u ∉ S
        · rcases hex1 with ⟨u, huz, hhu, huS⟩
          -- Can there be a SECOND distinct coordinate `v ∉ S` with `v ≠ z, v ≠ u, h v ≠ 0`?
          by_cases hex2 : ∃ v : Fin n, v ≠ z ∧ v ≠ u ∧ h v ≠ 0 ∧ v ∉ S
          · -- Impossible over a binary field! Adding `g_u` and `g_v` cancels ALL of `{u, v, y}` and contradicts `IsGlobalFlat C S`!
            exfalso
            rcases hex2 with ⟨v, hvz, hvu, hhv, hvS⟩
            have hsupp_h : ∀ i : Fin n, h i ≠ 0 → i = z ∨ i = u ∨ i = v :=
              hammingWt_le_3_only_three hwt huz.symm hvz.symm hvu.symm hnz hhu hhv
            have hhz1 : h z = 1 := (h2 (h z)).resolve_left hnz
            have hhu1 : h u = 1 := (h2 (h u)).resolve_left hhu
            have hhv1 : h v = 1 := (h2 (h v)).resolve_left hhv
            have h11 : (1 : F) + 1 = 0 := binary_one_add_one h2
            by_cases huy : u = y
            · subst huy
              have hvy : v ≠ u := hvu
              obtain ⟨gv, hgvd, hgv_v, hgv_y, hgv_supp⟩ :=
                flat_eliminator hfl (clR_sub_clGlob C 2 _ (hall v hvz hhv)) hvS hvy
              have hgv_v1 : gv v = 1 := (h2 (gv v)).resolve_left hgv_v
              have hgv_y1 : gv u = 1 := (h2 (gv u)).resolve_left hgv_y
              have hgv_z0 : gv z = 0 := by
                by_contra hgvz
                rcases hgv_supp z hgvz with hS | rfl | rfl
                · exact hnx hS
                · exact hvz rfl
                · exact hzy rfl
              let h' : Fin n → F := h + gv
              have hh'd : h' ∈ dualCode C := (dualCode C).add_mem hd hgvd
              have hh'z : h' z ≠ 0 := by simp [h', hgv_z0, hnz]
              exact hnx ((isGlobalFlat_iff_no_single_ext C S).mp hfl h' z hh'd hh'z fun i hiz hhi => by
                by_cases hiu : i = u
                · subst hiu; exfalso; apply hhi; simp [h', hhu1, hgv_y1, h11]
                · by_cases hiv : i = v
                  · subst hiv; exfalso; apply hhi; simp [h', hhv1, hgv_v1, h11]
                  · have hhi0 : h i = 0 := by
                      by_contra h0
                      rcases hsupp_h i h0 with rfl | rfl | rfl <;> contradiction
                    have hgvi : gv i ≠ 0 := by intro h0; apply hhi; simp [h', hhi0, h0]
                    rcases hgv_supp i hgvi with hS | rfl | rfl
                    · exact hS
                    · exact absurd rfl hiv
                    · exact absurd rfl hiu)
            · by_cases hvy : v = y
              · subst hvy
                obtain ⟨gu, hgud, hgu_u, hgu_y, hgu_supp⟩ :=
                  flat_eliminator hfl (clR_sub_clGlob C 2 _ (hall u huz hhu)) huS huy
                have hgu_u1 : gu u = 1 := (h2 (gu u)).resolve_left hgu_u
                have hgu_y1 : gu v = 1 := (h2 (gu v)).resolve_left hgu_y
                have hgu_z0 : gu z = 0 := by
                  by_contra hguz
                  rcases hgu_supp z hguz with hS | rfl | rfl
                  · exact hnx hS
                  · exact huz rfl
                  · exact hzy rfl
                let h' : Fin n → F := h + gu
                have hh'd : h' ∈ dualCode C := (dualCode C).add_mem hd hgud
                have hh'z : h' z ≠ 0 := by simp [h', hgu_z0, hnz]
                exact hnx ((isGlobalFlat_iff_no_single_ext C S).mp hfl h' z hh'd hh'z fun i hiz hhi => by
                  by_cases hiu : i = u
                  · subst hiu; exfalso; apply hhi; simp [h', hhu1, hgu_u1, h11]
                  · by_cases hiv : i = v
                    · subst hiv; exfalso; apply hhi; simp [h', hhv1, hgu_y1, h11]
                    · have hhi0 : h i = 0 := by
                        by_contra h0
                        rcases hsupp_h i h0 with rfl | rfl | rfl <;> contradiction
                      have hgui : gu i ≠ 0 := by intro h0; apply hhi; simp [h', hhi0, h0]
                      rcases hgu_supp i hgui with hS | rfl | rfl
                      · exact hS
                      · exact absurd rfl hiu
                      · exact absurd rfl hiv)
              · -- Both `u ≠ y` and `v ≠ y`: `h + gu + gv` cancels `u`, `v`, AND `y` simultaneously!
                obtain ⟨gu, hgud, hgu_u, hgu_y, hgu_supp⟩ :=
                  flat_eliminator hfl (clR_sub_clGlob C 2 _ (hall u huz hhu)) huS huy
                obtain ⟨gv, hgvd, hgv_v, hgv_y, hgv_supp⟩ :=
                  flat_eliminator hfl (clR_sub_clGlob C 2 _ (hall v hvz hhv)) hvS hvy
                have hgu_u1 : gu u = 1 := (h2 (gu u)).resolve_left hgu_u
                have hgu_y1 : gu y = 1 := (h2 (gu y)).resolve_left hgu_y
                have hgv_v1 : gv v = 1 := (h2 (gv v)).resolve_left hgv_v
                have hgv_y1 : gv y = 1 := (h2 (gv y)).resolve_left hgv_y
                have hgu_z0 : gu z = 0 := by
                  by_contra h0; rcases hgu_supp z h0 with hS | rfl | rfl
                  · exact hnx hS
                  · exact huz rfl
                  · exact hzy rfl
                have hgv_z0 : gv z = 0 := by
                  by_contra h0; rcases hgv_supp z h0 with hS | rfl | rfl
                  · exact hnx hS
                  · exact hvz rfl
                  · exact hzy rfl
                have hgu_v0 : gu v = 0 := by
                  by_contra h0; rcases hgu_supp v h0 with hS | rfl | rfl
                  · exact hvS hS
                  · exact hvu rfl
                  · exact hvy rfl
                have hgv_u0 : gv u = 0 := by
                  by_contra h0; rcases hgv_supp u h0 with hS | rfl | rfl
                  · exact huS hS
                  · exact hvu rfl
                  · exact huy rfl
                have hh_y0 : h y = 0 := by
                  by_contra h0; rcases hsupp_h y h0 with rfl | rfl | rfl
                  · exact hzy rfl
                  · exact huy rfl
                  · exact hvy rfl
                let h' : Fin n → F := h + gu + gv
                have hh'd : h' ∈ dualCode C := (dualCode C).add_mem ((dualCode C).add_mem hd hgud) hgvd
                have hh'z : h' z ≠ 0 := by simp [h', hgu_z0, hgv_z0, hnz]
                exact hnx ((isGlobalFlat_iff_no_single_ext C S).mp hfl h' z hh'd hh'z fun i hiz hhi => by
                  by_cases hiu : i = u
                  · subst hiu; exfalso; apply hhi; simp [h', hhu1, hgu_u1, hgv_u0, h11]
                  · by_cases hiv : i = v
                    · subst hiv; exfalso; apply hhi; simp [h', hhv1, hgu_v0, hgv_v1, h11]
                    · by_cases hiy : i = y
                      · subst hiy; exfalso; apply hhi; simp [h', hh_y0, hgu_y1, hgv_y1, h11]
                      · have hhi0 : h i = 0 := by
                          by_contra h0
                          rcases hsupp_h i h0 with rfl | rfl | rfl <;> contradiction
                        by_cases hgui : gu i = 0
                        · have hgvi : gv i ≠ 0 := by intro h0; apply hhi; simp [h', hhi0, hgui, h0]
                          rcases hgv_supp i hgvi with hS | rfl | rfl
                          · exact hS
                          · exact absurd rfl hiv
                          · exact absurd rfl hiy
                        · rcases hgu_supp i hgui with hS | rfl | rfl
                          · exact hS
                          · exact absurd rfl hiu
                          · exact absurd rfl hiy)
          · -- Only `u` lies outside `S ∪ {z}`: `h` immediately reverses to repair `u` from `insert z S`!
            have hu_from_z : u ∈ clR C 2 (insert z S) := by
              refine clRPred.repair hd hwt hhu fun i hiu hhi => ?_
              by_cases hiz : i = z
              · subst hiz; exact clRPred.base (Set.mem_insert _ _)
              · by_cases hiS : i ∈ S
                · exact clRPred.base (Set.mem_insert_of_mem _ hiS)
                · exact absurd ⟨i, hiz, hiu, hhi, hiS⟩ hex2
            have hy_from_u : y ∈ clR C 2 (insert u S) := ih u huz hhu huS
            exact clR_idem C 2 (insert z S)
              (clR_mono (fun w hw => by
                rcases Set.mem_insert_iff.mp hw with rfl | hS
                · exact hu_from_z
                · exact clRPred.base (Set.mem_insert_of_mem _ hS)) hy_from_u)
        · exfalso
          exact hnx ((isGlobalFlat_iff_no_single_ext C S).mp hfl h z hd hnz fun i hiz hhi => by
            by_contra hiS; exact hex1 ⟨i, hiz, hhi, hiS⟩)
  intro S hfl x y hnx hny
  exact ⟨hdir S hfl x y hnx hny, hdir S hfl y x hny hnx⟩

/-! ## Section 5: Universal Minimum Length `n = 6` at `r = 2` (`M7`) -/

/-- **Theorem 7 (`min_length_6_r2_flat_exchange`, M7)**:
    Over EVERY field `F` (arbitrary cardinality and characteristic), EVERY linear code `C` of
    length `n ≤ 5` satisfies `FlatExchange C 2`. -/
theorem min_length_6_r2_flat_exchange {n : ℕ} (hn : n ≤ 5) (C : Submodule F (Fin n → F)) :
    FlatExchange C 2 := by
  have hdir : ∀ (S : Set (Fin n)), IsGlobalFlat C S →
      ∀ (x y : Fin n), x ∉ S → y ∉ S →
        x ∈ clR C 2 (insert y S) → y ∈ clR C 2 (insert x S) := by
    intro S hfl x y hnx hny hxy
    by_cases hxy_eq : x = y
    · subst hxy_eq; exact clRPred.base (Set.mem_insert _ _)
    · by_cases hS_two : ∃ a b : Fin n, a ≠ b ∧ a ∈ S ∧ b ∈ S
      · rcases hS_two with ⟨a, b, hab, haS, hbS⟩
        have h_at_most_one : ∀ u v : Fin n, u ∉ S → v ∉ S → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = v := by
          intro u v huS hvS hux huy hvx hvy
          by_contra huv
          have hax : a ≠ x := fun e => hnx (e ▸ haS)
          have hay : a ≠ y := fun e => hny (e ▸ haS)
          have hau : a ≠ u := fun e => huS (e ▸ haS)
          have hav : a ≠ v := fun e => hvS (e ▸ haS)
          have hbx : b ≠ x := fun e => hnx (e ▸ hbS)
          have hby : b ≠ y := fun e => hny (e ▸ hbS)
          have hbu : b ≠ u := fun e => huS (e ▸ hbS)
          have hbv : b ≠ v := fun e => hvS (e ▸ hbS)
          have hcard : ({a, b, x, y, u, v} : Finset (Fin n)).card = 6 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [huv]
            · simp [huy.symm, hvy.symm]
            · simp [hxy_eq, hux.symm, hvx.symm]
            · simp [hbx, hby, hbu, hbv]
            · simp [hab, hax, hay, hau, hav]
          have hle : ({a, b, x, y, u, v} : Finset (Fin n)).card ≤ n :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          omega
        have hstep1 : ∀ (z : Fin n) (h : Fin n → F), h ∈ dualCode C → hammingWt h ≤ 3 → h z ≠ 0 →
            (∀ i : Fin n, i ≠ z → h i ≠ 0 → i ∈ S ∨ i = y) → z ∉ S →
            h y ≠ 0 ∧ y ∈ clR C 2 (insert z S) := by
          intro z h hd hwt hnz hall hzS
          have hy_nz : h y ≠ 0 := by
            intro hy0
            exact hzS ((isGlobalFlat_iff_no_single_ext C S).mp hfl h z hd hnz fun i hiz hhi => by
              rcases hall i hiz hhi with hS | rfl
              · exact hS
              · exact absurd hy0 hhi)
          refine ⟨hy_nz, clRPred.repair hd hwt hy_nz fun i hiy hhi => ?_⟩
          by_cases hiz : i = z
          · subst hiz; exact clRPred.base (Set.mem_insert _ _)
          · rcases hall i hiz hhi with hS | rfl
            · exact clRPred.base (Set.mem_insert_of_mem _ hS)
            · exact absurd rfl hiy
        have hex_first :
            (∃ h : Fin n → F, h ∈ dualCode C ∧ hammingWt h ≤ 3 ∧ h x ≠ 0 ∧
              ∀ i : Fin n, i ≠ x → h i ≠ 0 → i ∈ S ∨ i = y) ∨
            (∃ (v : Fin n) (hv : Fin n → F), v ∉ S ∧ v ≠ x ∧ v ≠ y ∧
              hv ∈ dualCode C ∧ hammingWt hv ≤ 3 ∧ hv v ≠ 0 ∧
              (∀ i : Fin n, i ≠ v → hv i ≠ 0 → i ∈ S ∨ i = y) ∧
              ∃ hx : Fin n → F, hx ∈ dualCode C ∧ hammingWt hx ≤ 3 ∧ hx x ≠ 0 ∧
                ∀ i : Fin n, i ≠ x → hx i ≠ 0 → i ∈ S ∨ i = y ∨ i = v) := by
          have hgen : ∀ z : Fin n, z ∈ clR C 2 (insert y S) → z ∉ S → z ≠ y →
              (∃ h : Fin n → F, h ∈ dualCode C ∧ hammingWt h ≤ 3 ∧ h z ≠ 0 ∧
                ∀ i : Fin n, i ≠ z → h i ≠ 0 → i ∈ S ∨ i = y) ∨
              (∃ (v : Fin n) (hv : Fin n → F), v ∉ S ∧ v ≠ z ∧ v ≠ y ∧
                hv ∈ dualCode C ∧ hammingWt hv ≤ 3 ∧ hv v ≠ 0 ∧
                ∀ i : Fin n, i ≠ v → hv i ≠ 0 → i ∈ S ∨ i = y) := by
            intro z hz hzS hzy
            induction hz with
            | base h =>
              rcases Set.mem_insert_iff.mp h with rfl | hS
              · exact absurd rfl hzy
              · exact absurd hS hzS
            | @repair h z' hd hwt hnz _ ih =>
              by_cases hall1 : ∀ i : Fin n, i ≠ z' → h i ≠ 0 → i ∈ S ∨ i = y
              · exact Or.inl ⟨h, hd, hwt, hnz, hall1⟩
              · push Not at hall1
                rcases hall1 with ⟨w, hwz, hhw, hwS, hwy⟩
                rcases ih w hwz hhw hwS hwy with ⟨hw_chk, h1, h2, h3, h4⟩ | ⟨v, hv_chk, hvS, _, hvy, h1, h2, h3, h4⟩
                · exact Or.inr ⟨w, hw_chk, hwS, hwz, hwy, h1, h2, h3, h4⟩
                · by_cases hvz' : v = z'
                  · subst hvz'; exact Or.inl ⟨hv_chk, h1, h2, h3, h4⟩
                  · exact Or.inr ⟨v, hv_chk, hvS, hvz', hvy, h1, h2, h3, h4⟩
          rcases hgen x hxy hnx hxy_eq with h1 | ⟨v, hv, hvS, hvx, hvy, hvd, hvwt, hvnz, hvall⟩
          · exact Or.inl h1
          · right
            refine ⟨v, hv, hvS, hvx, hvy, hvd, hvwt, hvnz, hvall, ?_⟩
            have hstep_x : ∀ z : Fin n, z ∈ clR C 2 (insert y S) → z = x →
                ∃ hx : Fin n → F, hx ∈ dualCode C ∧ hammingWt hx ≤ 3 ∧ hx x ≠ 0 ∧
                  ∀ i : Fin n, i ≠ x → hx i ≠ 0 → i ∈ S ∨ i = y ∨ i = v := by
              intro z hz hzx
              induction hz with
              | base h =>
                subst hzx
                rcases Set.mem_insert_iff.mp h with rfl | hS
                · exact absurd rfl hxy_eq
                · exact absurd hS hnx
              | repair hd hwt hnz _ _ =>
                subst hzx
                refine ⟨_, hd, hwt, hnz, fun i hix _ => ?_⟩
                by_cases hS : i ∈ S
                · exact Or.inl hS
                · by_cases hiy : i = y
                  · exact Or.inr (Or.inl hiy)
                  · exact Or.inr (Or.inr (h_at_most_one i v hS hvS hix hiy hvx hvy))
            exact hstep_x x hxy rfl
        rcases hex_first with ⟨hx, hxd, hxwt, hxnz, hxall⟩ | ⟨v, hv, hvS, hvx, hvy, hvd, hvwt, hvnz, hvall, hx, hxd, hxwt, hxnz, hxall⟩
        · exact (hstep1 x hx hxd hxwt hxnz hxall hnx).2
        · have ⟨hvy_nz, hy_from_v⟩ := hstep1 v hv hvd hvwt hvnz hvall hvS
          by_cases hxv0 : hx v = 0
          · exact (hstep1 x hx hxd hxwt hxnz (fun i hix hhi => by
              rcases hxall i hix hhi with hS | hiy | rfl
              · exact Or.inl hS
              · exact Or.inr hiy
              · exact absurd hxv0 hhi) hnx).2
          · by_cases hxy0 : hx y = 0
            · have hv_from_x : v ∈ clR C 2 (insert x S) := by
                refine clRPred.repair hxd hxwt hxv0 fun i hiv hhi => ?_
                by_cases hix : i = x
                · subst hix; exact clRPred.base (Set.mem_insert _ _)
                · rcases hxall i hix hhi with hS | rfl | rfl
                  · exact clRPred.base (Set.mem_insert_of_mem _ hS)
                  · exact absurd hxy0 hhi
                  · exact absurd rfl hiv
              exact clR_idem C 2 (insert x S)
                (clR_mono (fun w hw => by
                  rcases Set.mem_insert_iff.mp hw with rfl | hS
                  · exact hv_from_x
                  · exact clRPred.base (Set.mem_insert_of_mem _ hS)) hy_from_v)
            · have hx_supp : ∀ i : Fin n, hx i ≠ 0 → i = x ∨ i = y ∨ i = v :=
                hammingWt_le_3_only_three hxwt hxy_eq hvx.symm hvy.symm hxnz hxy0 hxv0
              have hv_supp_3 : ∃ c : Fin n, ∀ i : Fin n, hv i ≠ 0 → i = v ∨ i = y ∨ i = c := by
                by_cases hex : ∃ c : Fin n, hv c ≠ 0 ∧ c ≠ v ∧ c ≠ y
                · rcases hex with ⟨c, hhc, hcv, hcy⟩
                  exact ⟨c, hammingWt_le_3_only_three hvwt hvy hcv.symm hcy.symm hvnz hvy_nz hhc⟩
                · refine ⟨x, fun i hhi => ?_⟩
                  by_cases hiv : i = v
                  · exact Or.inl hiv
                  · by_cases hiy : i = y
                    · exact Or.inr (Or.inl hiy)
                    · exact absurd ⟨i, hhi, hiv, hiy⟩ hex
              rcases hv_supp_3 with ⟨c, hvc_supp⟩
              let sc : F := -(hx v / hv v)
              let h' : Fin n → F := hx + sc • hv
              have hh'_dual : h' ∈ dualCode C := (dualCode C).add_mem hxd ((dualCode C).smul_mem sc hvd)
              have hhv_x0 : hv x = 0 := by
                by_contra h0
                rcases hvall x hvx.symm h0 with hS | hxy'
                · exact hnx hS
                · exact hxy_eq hxy'
              have hh'_x : h' x ≠ 0 := by simp [h', hhv_x0, hxnz]
              have hh'_v0 : h' v = 0 := by
                simp only [h', sc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                field_simp [hvnz]
                ring
              have hh'_supp3 : ∀ i : Fin n, h' i ≠ 0 → i = x ∨ i = y ∨ i = c := by
                intro i hhi
                by_cases hiv : i = v
                · subst hiv; exact absurd hh'_v0 hhi
                · by_cases hix : i = x
                  · exact Or.inl hix
                  · by_cases hiy : i = y
                    · exact Or.inr (Or.inl hiy)
                    · have hhx0 : hx i = 0 := by
                        by_contra h0
                        rcases hx_supp i h0 with rfl | rfl | rfl <;> contradiction
                      have hhv_nz : hv i ≠ 0 := by intro h0; apply hhi; simp [h', hhx0, h0]
                      rcases hvc_supp i hhv_nz with rfl | rfl | rfl
                      · exact absurd rfl hiv
                      · exact absurd rfl hiy
                      · exact Or.inr (Or.inr rfl)
              have hh'_wt : hammingWt h' ≤ 3 := hammingWt_le_3_of_subset x y c hh'_supp3
              have hh'_all : ∀ i : Fin n, i ≠ x → h' i ≠ 0 → i ∈ S ∨ i = y := by
                intro i hix hhi
                by_cases hiy : i = y
                · exact Or.inr hiy
                · by_cases hiv : i = v
                  · subst hiv; exact absurd hh'_v0 hhi
                  · have hhx0 : hx i = 0 := by
                      by_contra h0
                      rcases hx_supp i h0 with rfl | rfl | rfl <;> contradiction
                    have hhv_nz : hv i ≠ 0 := by intro h0; apply hhi; simp [h', hhx0, h0]
                    exact hvall i hiv hhv_nz
              exact (hstep1 x h' hh'_dual hh'_wt hh'_x hh'_all hnx).2
      · obtain ⟨g, hg_dual, hg_x, hg_y, hg_supp⟩ :=
          flat_eliminator hfl (clR_sub_clGlob C 2 _ hxy) hnx hxy_eq
        have hg_wt : hammingWt g ≤ 3 := by
          by_cases hex : ∃ a : Fin n, a ∈ S
          · rcases hex with ⟨a, haS⟩
            refine hammingWt_le_3_of_subset x y a fun i hgi => ?_
            rcases hg_supp i hgi with hS | rfl | rfl
            · right; right
              by_contra hia
              exact hS_two ⟨i, a, hia, hS, haS⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · refine hammingWt_le_3_of_subset x y x fun i hgi => ?_
            rcases hg_supp i hgi with hS | rfl | rfl
            · exact absurd ⟨i, hS⟩ hex
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        refine clRPred.repair hg_dual hg_wt hg_y fun i hiy hgi => ?_
        rcases hg_supp i hgi with hS | rfl | rfl
        · exact clRPred.base (Set.mem_insert_of_mem _ hS)
        · exact clRPred.base (Set.mem_insert _ _)
        · exact absurd rfl hiy
  intro S hfl x y hnx hny
  exact ⟨hdir S hfl x y hnx hny, hdir S hfl y x hny hnx⟩

/-! ## Section 6: Non-Binary Failure Family (`|F| ≥ 3`, `r ≥ 2`, Length `n = 2r + 2`) (`M4`) -/

/-- **Theorem 4 (`nonbinary_flat_exchange_failure`, M4)**:
    For EVERY field `F` with `|F| ≥ 3` (`HasAtLeastThree F`) and EVERY locality `r ≥ 2`,
    there exists an explicit linear code `C : Submodule F (Fin (2 * r + 2) → F)`
    (yielding a `[6, 3, 3]_F` code at `r = 2`) failing `FlatExchange C r`. -/
theorem nonbinary_flat_exchange_failure
    (h3 : HasAtLeastThree F) (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C : Submodule F (Fin (2 * r + 2) → F)), ¬ FlatExchange C r := by
  obtain ⟨β, hβ0, hβn1⟩ := (hasAtLeastThree_iff_exists_beta (F := F)).mp h3
  have h1pβ : (1 : F) + β ≠ 0 := by
    intro h0
    exact hβn1 (neg_eq_of_add_eq_zero_right h0).symm
  let n : ℕ := 2 * r + 2
  let y  : Fin n := ⟨2 * r - 2, by omega⟩
  let u1 : Fin n := ⟨2 * r - 1, by omega⟩
  let u2 : Fin n := ⟨2 * r,     by omega⟩
  let x  : Fin n := ⟨2 * r + 1, by omega⟩
  let row0 : Fin n → F := fun i =>
    if i.val < r - 1 ∨ i.val = 2 * r - 2 ∨ i.val = 2 * r - 1 then 1 else 0
  let row1 : Fin n → F := fun i =>
    if (r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∨ i.val = 2 * r then 1
    else if i.val = 2 * r - 2 then β else 0
  let row2 : Fin n → F := fun i =>
    if i.val = 2 * r - 1 ∨ i.val = 2 * r ∨ i.val = 2 * r + 1 then 1 else 0
  let rows : Fin 3 → Fin n → F := fun s =>
    match s.val with
    | 0 => row0
    | 1 => row1
    | _ => row2
  let piv : Fin 3 → Fin n := fun s =>
    match s.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨r - 1, by omega⟩
    | _ => ⟨2 * r + 1, by omega⟩
  have hpiv : ∀ s t : Fin 3, rows s (piv t) = if s = t then 1 else 0 := by
    intro s t
    rcases s with ⟨sv, hsv⟩; rcases t with ⟨tv, htv⟩
    match sv, tv with
    | 0, 0 =>
      change row0 ⟨0, by omega⟩ = if _ then 1 else 0
      simp only [row0, ↓reduceIte]; split <;> first | rfl | omega
    | 0, 1 =>
      have hne : (⟨0, hsv⟩ : Fin 3) ≠ ⟨1, htv⟩ := by intro e; cases e
      change row0 ⟨r - 1, by omega⟩ = if _ then 1 else 0
      simp only [hne, row0, ↓reduceIte]; split <;> first | rfl | omega
    | 0, 2 =>
      have hne : (⟨0, hsv⟩ : Fin 3) ≠ ⟨2, htv⟩ := by intro e; cases e
      change row0 ⟨2 * r + 1, by omega⟩ = if _ then 1 else 0
      simp only [hne, row0, ↓reduceIte]; split <;> first | rfl | omega
    | 1, 0 =>
      have hne : (⟨1, hsv⟩ : Fin 3) ≠ ⟨0, htv⟩ := by intro e; cases e
      change row1 ⟨0, by omega⟩ = if _ then 1 else 0
      simp only [hne, row1, ↓reduceIte]; split <;> first | omega | (split <;> first | rfl | omega)
    | 1, 1 =>
      change row1 ⟨r - 1, by omega⟩ = if _ then 1 else 0
      simp only [row1, ↓reduceIte]; split <;> first | rfl | omega
    | 1, 2 =>
      have hne : (⟨1, hsv⟩ : Fin 3) ≠ ⟨2, htv⟩ := by intro e; cases e
      change row1 ⟨2 * r + 1, by omega⟩ = if _ then 1 else 0
      simp only [hne, row1, ↓reduceIte]; split <;> first | omega | (split <;> first | rfl | omega)
    | 2, 0 =>
      have hne : (⟨2, hsv⟩ : Fin 3) ≠ ⟨0, htv⟩ := by intro e; cases e
      change row2 ⟨0, by omega⟩ = if _ then 1 else 0
      simp only [hne, row2, ↓reduceIte]; split <;> first | rfl | omega
    | 2, 1 =>
      have hne : (⟨2, hsv⟩ : Fin 3) ≠ ⟨1, htv⟩ := by intro e; cases e
      change row2 ⟨r - 1, by omega⟩ = if _ then 1 else 0
      simp only [hne, row2, ↓reduceIte]; split <;> first | rfl | omega
    | 2, 2 =>
      change row2 ⟨2 * r + 1, by omega⟩ = if _ then 1 else 0
      dsimp only [row2]; simp
  let C : Submodule F (Fin n → F) := orthoSubspace rows
  have hdual : ∀ h : Fin n → F, h ∈ dualCode C ↔ inRowSpan rows h :=
    dualCode_ortho_iff_span rows piv hpiv
  -- Evaluate any `h ∈ inRowSpan rows` at each region
  have hspan_eval : ∀ (coef : Fin 3 → F) (h : Fin n → F),
      (∀ i : Fin n, h i = ∑ s : Fin 3, coef s * rows s i) →
      (∀ i : Fin n, i.val < r - 1 → h i = coef 0) ∧
      (∀ i : Fin n, r - 1 ≤ i.val → i.val < 2 * r - 2 → h i = coef 1) ∧
      h y = coef 0 + coef 1 * β ∧
      h u1 = coef 0 + coef 2 ∧
      h u2 = coef 1 + coef 2 ∧
      h x = coef 2 := by
    intro coef h hcoef
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hcoef i, Fin.sum_univ_three]
      have h0 : rows 0 i = 1 := by change row0 i = 1; dsimp [row0]; simp [hi]
      have h1 : rows 1 i = 0 := by
        change row1 i = 0; dsimp only [row1]
        split <;> [omega; (split <;> [omega; rfl])]
      have h2 : rows 2 i = 0 := by
        change row2 i = 0; dsimp only [row2]
        split <;> [omega; rfl]
      rw [h0, h1, h2]; ring
    · intro i hi1 hi2
      rw [hcoef i, Fin.sum_univ_three]
      have h0 : rows 0 i = 0 := by
        change row0 i = 0; dsimp only [row0]
        split <;> [omega; rfl]
      have h1 : rows 1 i = 1 := by
        change row1 i = 1; dsimp only [row1]
        split <;> [rfl; omega]
      have h2 : rows 2 i = 0 := by
        change row2 i = 0; dsimp only [row2]
        split <;> [omega; rfl]
      rw [h0, h1, h2]; ring
    · rw [hcoef y, Fin.sum_univ_three]
      have h0 : rows 0 y = 1 := by change row0 y = 1; dsimp only [row0, y]; simp
      have h1 : rows 1 y = β := by
        change row1 y = β; dsimp only [row1, y]
        split <;> [omega; (split <;> [rfl; omega])]
      have h2 : rows 2 y = 0 := by
        change row2 y = 0; dsimp only [row2, y]
        split <;> [omega; rfl]
      rw [h0, h1, h2]; ring
    · rw [hcoef u1, Fin.sum_univ_three]
      have h0 : rows 0 u1 = 1 := by change row0 u1 = 1; dsimp only [row0, u1]; simp
      have h1 : rows 1 u1 = 0 := by
        change row1 u1 = 0; dsimp only [row1, u1]
        split <;> [omega; (split <;> [omega; rfl])]
      have h2 : rows 2 u1 = 1 := by change row2 u1 = 1; dsimp only [row2, u1]; simp
      rw [h0, h1, h2]; ring
    · rw [hcoef u2, Fin.sum_univ_three]
      have h0 : rows 0 u2 = 0 := by
        change row0 u2 = 0; dsimp only [row0, u2]
        split <;> [omega; rfl]
      have h1 : rows 1 u2 = 1 := by change row1 u2 = 1; dsimp only [row1, u2]; simp
      have h2 : rows 2 u2 = 1 := by change row2 u2 = 1; dsimp only [row2, u2]; simp
      rw [h0, h1, h2]; ring
    · rw [hcoef x, Fin.sum_univ_three]
      have h0 : rows 0 x = 0 := by
        change row0 x = 0; dsimp only [row0, x]
        split <;> [omega; rfl]
      have h1 : rows 1 x = 0 := by
        change row1 x = 0; dsimp only [row1, x]
        split <;> [omega; (split <;> [omega; rfl])]
      have h2 : rows 2 x = 1 := by change row2 x = 1; dsimp only [row2, x]; simp
      rw [h0, h1, h2]; ring
  let S : Set (Fin n) := {i : Fin n | i.val < 2 * r - 2}
  have hnx : x ∉ S := by dsimp [S, x]; omega
  have hny : y ∉ S := by dsimp [S, y]; omega
  -- Key linear-algebra fact: if at most 1 of `(c0 + c1*β, c0 + c2, c1 + c2, c2)` is nonzero, then `c0 = c1 = c2 = 0`!
  have htail_ge2 : ∀ c0 c1 c2 : F,
      ((c0 + c1 * β = 0 ∧ c0 + c2 = 0 ∧ c1 + c2 = 0) ∨
       (c0 + c1 * β = 0 ∧ c0 + c2 = 0 ∧ c2 = 0) ∨
       (c0 + c1 * β = 0 ∧ c1 + c2 = 0 ∧ c2 = 0) ∨
       (c0 + c2 = 0 ∧ c1 + c2 = 0 ∧ c2 = 0)) →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2 hcases
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have h01 : c0 = c1 := by
        have hsub : (c0 + c2) - (c1 + c2) = 0 := by rw [hb, hc, sub_self]
        exact sub_eq_zero.mp (by linear_combination hsub)
      rw [h01] at ha
      have hfac : c1 * (1 + β) = 0 := by linear_combination ha
      have hc1 : c1 = 0 := (mul_eq_zero.mp hfac).resolve_right h1pβ
      rw [hc1] at h01 hc
      exact ⟨h01, hc1, by linear_combination hc⟩
    · have hc0 : c0 = 0 := by linear_combination hb - hc
      rw [hc0, zero_add] at ha
      exact ⟨hc0, (mul_eq_zero.mp ha).resolve_right hβ0, hc⟩
    · have hc1 : c1 = 0 := by linear_combination hb - hc
      rw [hc1, zero_mul, add_zero] at ha
      exact ⟨ha, hc1, hc⟩
    · exact ⟨by linear_combination ha - hc, by linear_combination hb - hc, hc⟩
  -- 1. `S` is a global flat of `C`
  have hfl : IsGlobalFlat C S := by
    rw [isGlobalFlat_iff_no_single_ext]
    intro h z hd hnz hall
    by_contra hzS
    obtain ⟨coef, hcoef⟩ := (hdual h).mp hd
    rcases hspan_eval coef h hcoef with ⟨_, _, hy, hu1, hu2, hx⟩
    have hz_cases : z = y ∨ z = u1 ∨ z = u2 ∨ z = x := by
      have : 2 * r - 2 ≤ z.val := by dsimp [S] at hzS; omega
      have hzn : z.val < 2 * r + 2 := z.isLt
      have h4 : z.val = 2 * r - 2 ∨ z.val = 2 * r - 1 ∨ z.val = 2 * r ∨ z.val = 2 * r + 1 := by omega
      rcases h4 with e | e | e | e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Or.inl (Fin.ext e))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))
    have hzero_other : ∀ w : Fin n, w ∉ S → w ≠ z → h w = 0 := by
      intro w hwS hwz
      by_contra hhw
      exact hwS (hall w hwz hhw)
    have hnu1 : u1 ∉ S := by dsimp [S, u1]; omega
    have hnu2 : u2 ∉ S := by dsimp [S, u2]; omega
    have hkill : coef 0 = 0 ∧ coef 1 = 0 ∧ coef 2 = 0 := by
      apply htail_ge2
      rcases hz_cases with rfl | rfl | rfl | rfl
      · right; right; right
        refine ⟨?_, ?_, ?_⟩
        · rw [← hu1]; exact hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, y] at this; omega)
        · rw [← hu2]; exact hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, y] at this; omega)
        · rw [← hx]; exact hzero_other x hnx (by intro e; have := congrArg Fin.val e; dsimp [x, y] at this; omega)
      · right; right; left
        refine ⟨?_, ?_, ?_⟩
        · rw [← hy]; exact hzero_other y hny (by intro e; have := congrArg Fin.val e; dsimp [y, u1] at this; omega)
        · rw [← hu2]; exact hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, u1] at this; omega)
        · rw [← hx]; exact hzero_other x hnx (by intro e; have := congrArg Fin.val e; dsimp [x, u1] at this; omega)
      · right; left
        refine ⟨?_, ?_, ?_⟩
        · rw [← hy]; exact hzero_other y hny (by intro e; have := congrArg Fin.val e; dsimp [y, u2] at this; omega)
        · rw [← hu1]; exact hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, u2] at this; omega)
        · rw [← hx]; exact hzero_other x hnx (by intro e; have := congrArg Fin.val e; dsimp [x, u2] at this; omega)
      · left
        refine ⟨?_, ?_, ?_⟩
        · rw [← hy]; exact hzero_other y hny (by intro e; have := congrArg Fin.val e; dsimp [y, x] at this; omega)
        · rw [← hu1]; exact hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, x] at this; omega)
        · rw [← hu2]; exact hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, x] at this; omega)
    rcases hkill with ⟨hc0, hc1, hc2⟩
    apply hnz
    rw [hcoef z, Fin.sum_univ_three, hc0, hc1, hc2]
    ring
  -- 2. `x ∈ clR C r (insert y S)` in 3 repair steps: `row0` (`u1`), `row1` (`u2`), `row2` (`x`)
  have hrow_mem : ∀ s : Fin 3, rows s ∈ dualCode C := by
    intro s; rw [hdual]
    refine ⟨fun t => if t = s then 1 else 0, fun i => ?_⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hwt0 : hammingWt (rows 0) ≤ r + 1 := by
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < r - 1 ∨ i.val = 2 * r - 2 ∨ i.val = 2 * r - 1
    have hsub : ∀ i : Fin n, rows 0 i ≠ 0 → i ∈ T := by
      intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
      dsimp [rows, row0] at hi; by_contra hnot; simp [hnot] at hi
    have hcard : T.card ≤ r + 1 := by
      have hsub_u : T ⊆ (Finset.univ.filter fun i : Fin n => i.val < r - 1) ∪ {y, u1} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases hi.2 with h1 | h2 | h3
        · exact Or.inl ⟨Finset.mem_univ i, h1⟩
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (Fin.ext h3))
      have hb1 : (Finset.univ.filter fun i : Fin n => i.val < r - 1).card = r - 1 := by
        trans (Finset.range (r - 1)).card
        · refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i1 _ i2 _ heq; exact Fin.ext heq
          · intro k hk; refine ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
        · exact Finset.card_range (r - 1)
      calc T.card ≤ ((Finset.univ.filter fun i : Fin n => i.val < r - 1) ∪ {y, u1}).card :=
              Finset.card_le_card hsub_u
        _ ≤ (Finset.univ.filter fun i : Fin n => i.val < r - 1).card + ({y, u1} : Finset (Fin n)).card :=
              Finset.card_union_le _ _
        _ ≤ (r - 1) + 2 := Nat.add_le_add (le_of_eq hb1) (by
              calc ({y, u1} : Finset (Fin n)).card ≤ ({u1} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
                _ = 2 := by simp)
        _ = r + 1 := by omega
    exact le_trans (hammingWt_le_of_subset_finset hsub) hcard
  have hwt1 : hammingWt (rows 1) ≤ r + 1 := by
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∨ i.val = 2 * r - 2 ∨ i.val = 2 * r
    have hsub : ∀ i : Fin n, rows 1 i ≠ 0 → i ∈ T := by
      intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
      change row1 i ≠ 0 at hi; dsimp only [row1] at hi
      split at hi
      · rename_i hcond
        rcases hcond with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · split at hi
        · rename_i h3
          exact Or.inr (Or.inl h3)
        · exact absurd rfl hi
    have hcard : T.card ≤ r + 1 := by
      have hsub_u : T ⊆ (Finset.univ.filter fun i : Fin n => r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∪ {y, u2} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases hi.2 with h1 | h2 | h3
        · exact Or.inl ⟨Finset.mem_univ i, h1⟩
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (Fin.ext h3))
      have hb2 : (Finset.univ.filter fun i : Fin n => r - 1 ≤ i.val ∧ i.val < 2 * r - 2).card = r - 1 := by
        trans (Finset.range (r - 1)).card
        · refine Finset.card_bij (fun i _ => i.val - (r - 1)) ?_ ?_ ?_
          · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
          · intro i1 hi1 i2 hi2 heq
            have := (Finset.mem_filter.mp hi1).2; have := (Finset.mem_filter.mp hi2).2
            exact Fin.ext (by omega)
          · intro k hk
            have hklt := Finset.mem_range.mp hk
            refine ⟨⟨r - 1 + k, by dsimp only [n]; omega⟩, ?_, by dsimp only; omega⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
        · exact Finset.card_range (r - 1)
      calc T.card ≤ ((Finset.univ.filter fun i : Fin n => r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∪ {y, u2}).card :=
              Finset.card_le_card hsub_u
        _ ≤ (Finset.univ.filter fun i : Fin n => r - 1 ≤ i.val ∧ i.val < 2 * r - 2).card + ({y, u2} : Finset (Fin n)).card :=
              Finset.card_union_le _ _
        _ ≤ (r - 1) + 2 := Nat.add_le_add (le_of_eq hb2) (by
              calc ({y, u2} : Finset (Fin n)).card ≤ ({u2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
                _ = 2 := by simp)
        _ = r + 1 := by omega
    exact le_trans (hammingWt_le_of_subset_finset hsub) hcard
  have hwt2 : hammingWt (rows 2) ≤ r + 1 := by
    have hle3 : hammingWt (rows 2) ≤ 3 := by
      refine hammingWt_le_3_of_subset u1 u2 x fun i hi => ?_
      dsimp [rows, row2] at hi
      by_contra hnot
      have ha : ¬ (i.val = 2 * r - 1 ∨ i.val = 2 * r ∨ i.val = 2 * r + 1) := by
        intro h; rcases h with e | e | e
        · exact hnot (Or.inl (Fin.ext e))
        · exact hnot (Or.inr (Or.inl (Fin.ext e)))
        · exact hnot (Or.inr (Or.inr (Fin.ext e)))
      simp [ha] at hi
    omega
  have hu1_cl : u1 ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 0) hwt0 (by dsimp [rows, row0, u1]; simp) fun i hiu1 hi => ?_
    dsimp [rows, row0] at hi
    have hcase : i.val < r - 1 ∨ i.val = 2 * r - 2 ∨ i.val = 2 * r - 1 := by
      by_contra hnot; simp [hnot] at hi
    rcases hcase with h1 | h2 | h3
    · exact clRPred.base (Set.mem_insert_of_mem _ (by dsimp [S]; omega))
    · exact clRPred.base (Set.mem_insert_iff.mpr (Or.inl (Fin.ext h2)))
    · exact absurd (Fin.ext h3) hiu1
  have hu2_cl : u2 ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 1) hwt1 (by dsimp [rows, row1, u2]; simp) fun i hiu2 hi => ?_
    change row1 i ≠ 0 at hi; dsimp only [row1] at hi
    have hcase : (r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∨ i.val = 2 * r ∨ i.val = 2 * r - 2 := by
      split at hi
      · rename_i hcond
        rcases hcond with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · split at hi
        · rename_i h3
          exact Or.inr (Or.inr h3)
        · exact absurd rfl hi
    rcases hcase with h1 | h2 | h3
    · exact clRPred.base (Set.mem_insert_of_mem _ (by dsimp [S]; exact h1.2))
    · exact absurd (Fin.ext h2) hiu2
    · exact clRPred.base (Set.mem_insert_iff.mpr (Or.inl (Fin.ext h3)))
  have hx_cl : x ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 2) hwt2 (by dsimp [rows, row2, x]; simp) fun i hix hi => ?_
    dsimp [rows, row2] at hi
    have hcase : i.val = 2 * r - 1 ∨ i.val = 2 * r ∨ i.val = 2 * r + 1 := by
      by_contra hnot; simp [hnot] at hi
    rcases hcase with h1 | h2 | h3
    · rw [show i = u1 from Fin.ext h1]; exact hu1_cl
    · rw [show i = u2 from Fin.ext h2]; exact hu2_cl
    · exact absurd (Fin.ext h3) hix
  -- 3. `y ∉ clR C r (insert x S)`: `insert x S` is already `clR C r`-closed!
  have hy_not_cl : y ∉ clR C r (insert x S) := by
    intro hy_cl
    have hclosed : ∀ z : Fin n, z ∈ clR C r (insert x S) → z ∈ insert x S := by
      refine clR_closed_of_no_single_ext C r (insert x S) fun h z hd hwt hnz hall => ?_
      by_contra hznot
      have hzS : z ∉ S := fun hS => hznot (Set.mem_insert_of_mem _ hS)
      have hzx : z ≠ x := fun hzx => hznot (Set.mem_insert_iff.mpr (Or.inl hzx))
      obtain ⟨coef, hcoef⟩ := (hdual h).mp hd
      rcases hspan_eval coef h hcoef with ⟨hb1_val, hb2_val, hy_val, hu1_val, hu2_val, hx_val⟩
      have hz_cases : z = y ∨ z = u1 ∨ z = u2 := by
        have : 2 * r - 2 ≤ z.val := by dsimp [S] at hzS; omega
        have hzn : z.val < 2 * r + 2 := z.isLt
        have hzne : z.val ≠ 2 * r + 1 := fun e => hzx (Fin.ext e)
        have h3' : z.val = 2 * r - 2 ∨ z.val = 2 * r - 1 ∨ z.val = 2 * r := by omega
        rcases h3' with e | e | e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Or.inl (Fin.ext e))
        · exact Or.inr (Or.inr (Fin.ext e))
      have hzero_other : ∀ w : Fin n, w ∉ insert x S → w ≠ z → h w = 0 := by
        intro w hw hwz; by_contra hhw; exact hw (hall w hwz hhw)
      have hny' : y ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [y, x] at this; omega
        · exact hny hS
      have hnu1' : u1 ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [u1, x] at this; omega
        · dsimp [S, u1] at hS; omega
      have hnu2' : u2 ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [u2, x] at this; omega
        · dsimp [S, u2] at hS; omega
      -- Must have BOTH `coef 0 ≠ 0` and `coef 1 ≠ 0`, AND `h x ≠ 0`!
      have hboth : coef 0 ≠ 0 ∧ coef 1 ≠ 0 ∧ h x ≠ 0 := by
        have htwo_zero : (h u1 = 0 ∧ h u2 = 0) ∨ (h y = 0 ∧ h u2 = 0) ∨ (h y = 0 ∧ h u1 = 0) := by
          rcases hz_cases with rfl | rfl | rfl
          · exact Or.inl ⟨hzero_other u1 hnu1' (by intro e; have := congrArg Fin.val e; dsimp [u1, y] at this; omega),
                          hzero_other u2 hnu2' (by intro e; have := congrArg Fin.val e; dsimp [u2, y] at this; omega)⟩
          · exact Or.inr (Or.inl ⟨hzero_other y hny' (by intro e; have := congrArg Fin.val e; dsimp [y, u1] at this; omega),
                                  hzero_other u2 hnu2' (by intro e; have := congrArg Fin.val e; dsimp [u2, u1] at this; omega)⟩)
          · exact Or.inr (Or.inr ⟨hzero_other y hny' (by intro e; have := congrArg Fin.val e; dsimp [y, u2] at this; omega),
                                  hzero_other u1 hnu1' (by intro e; have := congrArg Fin.val e; dsimp [u1, u2] at this; omega)⟩)
        have hhx_nz : h x ≠ 0 := by
          intro hx0
          have hkill : coef 0 = 0 ∧ coef 1 = 0 ∧ coef 2 = 0 := by
            apply htail_ge2
            rcases htwo_zero with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inr ⟨hu1_val ▸ h1, hu2_val ▸ h2, hx_val ▸ hx0⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hy_val ▸ h1, hu2_val ▸ h2, hx_val ▸ hx0⟩))
            · exact Or.inr (Or.inl ⟨hy_val ▸ h1, hu1_val ▸ h2, hx_val ▸ hx0⟩)
          rcases hkill with ⟨hc0, hc1, hc2⟩
          apply hnz; rw [hcoef z, Fin.sum_univ_three, hc0, hc1, hc2]; ring
        have hc2_nz : coef 2 ≠ 0 := by rwa [← hx_val]
        refine ⟨?_, ?_, hhx_nz⟩
        · intro hc0
          rcases htwo_zero with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
          · rw [hu1_val, hc0, zero_add] at h1; exact hc2_nz h1
          · rw [hy_val, hc0, zero_add] at h1
            have hc1 : coef 1 = 0 := (mul_eq_zero.mp h1).resolve_right hβ0
            rw [hu2_val, hc1, zero_add] at h2; exact hc2_nz h2
          · rw [hu1_val, hc0, zero_add] at h2; exact hc2_nz h2
        · intro hc1
          rcases htwo_zero with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
          · rw [hu2_val, hc1, zero_add] at h2; exact hc2_nz h2
          · rw [hu2_val, hc1, zero_add] at h2; exact hc2_nz h2
          · rw [hy_val, hc1, zero_mul, add_zero] at h1
            rw [hu1_val, h1, zero_add] at h2; exact hc2_nz h2
      -- Now `h` is nonzero on ALL `2r - 2` coordinates in `S` PLUS `z` PLUS `x`, giving `hammingWt h ≥ 2r ≥ r + 2 > r + 1`!
      have hwt_ge : 2 * r ≤ hammingWt h := by
        classical
        have hsub_supp : (Finset.univ.filter fun i : Fin n => i.val < 2 * r - 2) ∪ {z, x} ⊆
            Finset.univ.filter (fun i : Fin n => h i ≠ 0) := by
          intro i hi
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with ⟨_, hilt⟩ | rfl | rfl
          · by_cases h1 : i.val < r - 1
            · rw [hb1_val i h1]; exact hboth.1
            · rw [hb2_val i (by omega) hilt]; exact hboth.2.1
          · exact hnz
          · exact hboth.2.2
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => i.val < 2 * r - 2) ({z, x} : Finset (Fin n)) := by
          rw [Finset.disjoint_right]
          intro i hi hmem
          have hilt := (Finset.mem_filter.mp hmem).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact hzS hilt
          · exact hnx hilt
        have hcard_S : (Finset.univ.filter fun i : Fin n => i.val < 2 * r - 2).card = 2 * r - 2 := by
          trans (Finset.range (2 * r - 2)).card
          · refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i1 _ i2 _ heq; exact Fin.ext heq
            · intro k hk; refine ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩
          · exact Finset.card_range (2 * r - 2)
        have hcard_zx : ({z, x} : Finset (Fin n)).card = 2 := Finset.card_pair hzx
        have h1 : ((Finset.univ.filter fun i : Fin n => i.val < 2 * r - 2) ∪ {z, x}).card ≤ hammingWt h :=
          Finset.card_le_card hsub_supp
        rw [Finset.card_union_of_disjoint hdisj, hcard_S, hcard_zx] at h1
        omega
      omega
    have hy_in := hclosed y hy_cl
    rcases Set.mem_insert_iff.mp hy_in with e | hS
    · have := congrArg Fin.val e; dsimp [y, x] at this; omega
    · exact hny hS
  exact ⟨C, fun hfe => hy_not_cl ((hfe S hfl x y hnx hny).mp hx_cl)⟩

/-! ## Section 7: Universal Binary Homomorphism & Binary `r ≥ 3` Failure Family (`M5`) -/

/-- Canonical map `Bool → F` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToF (b : Bool) : F := if b then 1 else 0

theorem boolToF_eq_zero_iff (b : Bool) : (boolToF b : F) = 0 ↔ b = false := by
  cases b <;> simp [boolToF]

theorem boolToF_eq_true_of_ne_zero {b : Bool} (h : (boolToF b : F) ≠ 0) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem boolToF_xor (h2 : IsBinaryField F) (a b : Bool) :
    (boolToF (a ^^ b) : F) = boolToF a + boolToF b := by
  cases a <;> cases b <;> simp [boolToF, binary_one_add_one h2]

theorem boolToF_and (a b : Bool) :
    (boolToF (a && b) : F) = boolToF a * boolToF b := by
  cases a <;> cases b <;> simp [boolToF]

/-- XOR fold over `Fin k → Bool`. -/
def bXor {k : ℕ} (f : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc s => acc ^^ f s) false

/-- Popcount over `Fin n → Bool`. -/
def bCnt {n : ℕ} (f : Fin n → Bool) : ℕ :=
  ((List.finRange n).filter f).length

theorem boolToF_bXor (h2 : IsBinaryField F) {k : ℕ} (f : Fin k → Bool) :
    (boolToF (bXor f) : F) = ∑ s : Fin k, boolToF (f s) := by
  have hfold : ∀ (L : List (Fin k)) (acc : Bool),
      (boolToF (L.foldl (fun a s => a ^^ f s) acc) : F) =
      boolToF acc + (L.map (fun s => (boolToF (f s) : F))).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToF_xor h2]
      ring
  unfold bXor
  rw [hfold]
  have h0 : (boolToF false : F) = 0 := rfl
  rw [h0, zero_add]
  have hnd := List.nodup_finRange k
  have huniv : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by ext x; simp
  rw [← huniv]
  exact (List.sum_toFinset (fun s => (boolToF (f s) : F)) hnd).symm

open scoped Classical in
theorem bCnt_eq_hammingWt {n : ℕ} (f : Fin n → Bool) :
    hammingWt (fun i => (boolToF (f i) : F)) = bCnt f := by
  unfold hammingWt bCnt
  have hnd : ((List.finRange n).filter f).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [boolToF_eq_zero_iff]

/-- Lift any `coef : Fin k → F` over a binary field to `c : Fin k → Bool` via `boolToF`. -/
theorem binary_lift_span (h2 : IsBinaryField F) {k n : ℕ} (brows : Fin k → Fin n → Bool)
    (h : Fin n → F) (hh : inRowSpan (fun s i => (boolToF (brows s i) : F)) h) :
    ∃ c : Fin k → Bool, ∀ i : Fin n, h i = boolToF (bXor fun s => c s && brows s i) := by
  classical
  rcases hh with ⟨coef, hcoef⟩
  let c : Fin k → Bool := fun s => decide (coef s ≠ 0)
  have hc_eq : ∀ s : Fin k, coef s = boolToF (c s) := by
    intro s
    rcases h2 (coef s) with h0 | h1
    · simp [c, h0, boolToF]
    · simp [c, h1, boolToF]
  refine ⟨c, fun i => ?_⟩
  rw [hcoef i, boolToF_bXor h2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hc_eq s, boolToF_and]

/-- **Theorem 5 (`binary_r_ge_3_flat_exchange_failure`, M5)**:
    For EVERY binary field `F` (`IsBinaryField F`) and EVERY locality `r ≥ 3`,
    there exists an explicit linear code `C : Submodule F (Fin (3 * r + 2) → F)`
    (yielding an `[11, 7, 2]_F` code at `r = 3`) failing `FlatExchange C r`. -/
theorem binary_r_ge_3_flat_exchange_failure
    (h2 : IsBinaryField F) (r : ℕ) (hr : 3 ≤ r) :
    ∃ (C : Submodule F (Fin (3 * r + 2) → F)), ¬ FlatExchange C r := by
  let n : ℕ := 3 * r + 2
  let y  : Fin n := ⟨3 * r - 3, by omega⟩
  let u1 : Fin n := ⟨3 * r - 2, by omega⟩
  let u2 : Fin n := ⟨3 * r - 1, by omega⟩
  let u3 : Fin n := ⟨3 * r,     by omega⟩
  let x  : Fin n := ⟨3 * r + 1, by omega⟩
  let brow : Fin 4 → Fin n → Bool := fun s i =>
    match s.val with
    | 0 => decide (i.val < r - 1 ∨ i.val = 3 * r - 3 ∨ i.val = 3 * r - 2)
    | 1 => decide ((r - 1 ≤ i.val ∧ i.val < 2 * r - 2) ∨ i.val = 3 * r - 3 ∨ i.val = 3 * r - 1)
    | 2 => decide ((2 * r - 2 ≤ i.val ∧ i.val < 3 * r - 3) ∨ i.val = 3 * r - 3 ∨ i.val = 3 * r)
    | _ => decide (i.val = 3 * r - 2 ∨ i.val = 3 * r - 1 ∨ i.val = 3 * r ∨ i.val = 3 * r + 1)
  let rows : Fin 4 → Fin n → F := fun s i => boolToF (brow s i)
  let piv : Fin 4 → Fin n := fun s =>
    match s.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨r - 1, by omega⟩
    | 2 => ⟨2 * r - 2, by omega⟩
    | _ => ⟨3 * r + 1, by omega⟩
  have hpiv : ∀ s t : Fin 4, rows s (piv t) = if s = t then 1 else 0 := by
    intro s t
    rcases s with ⟨sv, hsv⟩; rcases t with ⟨tv, htv⟩
    match sv, tv with
    | 0, 0 =>
      have : brow ⟨0, hsv⟩ (piv ⟨0, htv⟩) = true := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨0, hsv⟩ (piv ⟨0, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 0, 1 =>
      have : brow ⟨0, hsv⟩ (piv ⟨1, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨0, hsv⟩ (piv ⟨1, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 0, 2 =>
      have : brow ⟨0, hsv⟩ (piv ⟨2, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨0, hsv⟩ (piv ⟨2, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 0, 3 =>
      have : brow ⟨0, hsv⟩ (piv ⟨3, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨0, hsv⟩ (piv ⟨3, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 1, 0 =>
      have : brow ⟨1, hsv⟩ (piv ⟨0, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨1, hsv⟩ (piv ⟨0, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 1, 1 =>
      have : brow ⟨1, hsv⟩ (piv ⟨1, htv⟩) = true := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨1, hsv⟩ (piv ⟨1, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 1, 2 =>
      have : brow ⟨1, hsv⟩ (piv ⟨2, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨1, hsv⟩ (piv ⟨2, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 1, 3 =>
      have : brow ⟨1, hsv⟩ (piv ⟨3, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨1, hsv⟩ (piv ⟨3, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 2, 0 =>
      have : brow ⟨2, hsv⟩ (piv ⟨0, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨2, hsv⟩ (piv ⟨0, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 2, 1 =>
      have : brow ⟨2, hsv⟩ (piv ⟨1, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨2, hsv⟩ (piv ⟨1, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 2, 2 =>
      have : brow ⟨2, hsv⟩ (piv ⟨2, htv⟩) = true := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨2, hsv⟩ (piv ⟨2, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 2, 3 =>
      have : brow ⟨2, hsv⟩ (piv ⟨3, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨2, hsv⟩ (piv ⟨3, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 3, 0 =>
      have : brow ⟨3, hsv⟩ (piv ⟨0, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨3, hsv⟩ (piv ⟨0, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 3, 1 =>
      have : brow ⟨3, hsv⟩ (piv ⟨1, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨3, hsv⟩ (piv ⟨1, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 3, 2 =>
      have : brow ⟨3, hsv⟩ (piv ⟨2, htv⟩) = false := by dsimp [brow, piv]; simp; omega
      change (boolToF (brow ⟨3, hsv⟩ (piv ⟨2, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
    | 3, 3 =>
      have : brow ⟨3, hsv⟩ (piv ⟨3, htv⟩) = true := by dsimp [brow, piv]; simp
      change (boolToF (brow ⟨3, hsv⟩ (piv ⟨3, htv⟩)) : F) = if _ then 1 else 0
      rw [this]; simp [boolToF]
  let C : Submodule F (Fin n → F) := orthoSubspace rows
  have hdual : ∀ h : Fin n → F, h ∈ dualCode C ↔ inRowSpan rows h :=
    dualCode_ortho_iff_span rows piv hpiv
  -- Evaluate `bXor (fun s => c s && brow s i)` on each region
  have hbxor_eval : ∀ (c : Fin 4 → Bool),
      (∀ i : Fin n, i.val < r - 1 → bXor (fun s => c s && brow s i) = c 0) ∧
      (∀ i : Fin n, r - 1 ≤ i.val → i.val < 2 * r - 2 → bXor (fun s => c s && brow s i) = c 1) ∧
      (∀ i : Fin n, 2 * r - 2 ≤ i.val → i.val < 3 * r - 3 → bXor (fun s => c s && brow s i) = c 2) ∧
      bXor (fun s => c s && brow s y) = (c 0 ^^ c 1 ^^ c 2) ∧
      bXor (fun s => c s && brow s u1) = (c 0 ^^ c 3) ∧
      bXor (fun s => c s && brow s u2) = (c 1 ^^ c 3) ∧
      bXor (fun s => c s && brow s u3) = (c 2 ^^ c 3) ∧
      bXor (fun s => c s && brow s x) = c 3 := by
    intro c
    have hb4 : ∀ g : Fin 4 → Bool, bXor g = ((((false ^^ g 0) ^^ g 1) ^^ g 2) ^^ g 3) := by
      intro g; unfold bXor
      have hr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
      rw [hr4]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [hb4]
      have h0 : brow 0 i = true := by dsimp [brow]; simp; omega
      have h1 : brow 1 i = false := by dsimp [brow]; simp; omega
      have h2 : brow 2 i = false := by dsimp [brow]; simp; omega
      have h3 : brow 3 i = false := by dsimp [brow]; simp; omega
      simp [h0, h1, h2, h3]
    · intro i hi1 hi2; rw [hb4]
      have h0 : brow 0 i = false := by dsimp [brow]; simp; omega
      have h1 : brow 1 i = true := by dsimp [brow]; simp; omega
      have h2 : brow 2 i = false := by dsimp [brow]; simp; omega
      have h3 : brow 3 i = false := by dsimp [brow]; simp; omega
      simp [h0, h1, h2, h3]
    · intro i hi1 hi2; rw [hb4]
      have h0 : brow 0 i = false := by dsimp [brow]; simp; omega
      have h1 : brow 1 i = false := by dsimp [brow]; simp; omega
      have h2 : brow 2 i = true := by dsimp [brow]; simp; omega
      have h3 : brow 3 i = false := by dsimp [brow]; simp; omega
      simp [h0, h1, h2, h3]
    · rw [hb4]
      have h0 : brow 0 y = true := by dsimp [brow, y]; simp
      have h1 : brow 1 y = true := by dsimp [brow, y]; simp
      have h2 : brow 2 y = true := by dsimp [brow, y]; simp
      have h3 : brow 3 y = false := by dsimp [brow, y]; simp; omega
      simp [h0, h1, h2, h3]
    · rw [hb4]
      have h0 : brow 0 u1 = true := by dsimp [brow, u1]; simp
      have h1 : brow 1 u1 = false := by dsimp [brow, u1]; simp; omega
      have h2 : brow 2 u1 = false := by dsimp [brow, u1]; simp; omega
      have h3 : brow 3 u1 = true := by dsimp [brow, u1]; simp
      simp [h0, h1, h2, h3]
    · rw [hb4]
      have h0 : brow 0 u2 = false := by dsimp [brow, u2]; simp; omega
      have h1 : brow 1 u2 = true := by dsimp [brow, u2]; simp
      have h2 : brow 2 u2 = false := by dsimp [brow, u2]; simp; omega
      have h3 : brow 3 u2 = true := by dsimp [brow, u2]; simp
      simp [h0, h1, h2, h3]
    · rw [hb4]
      have h0 : brow 0 u3 = false := by dsimp [brow, u3]; simp; omega
      have h1 : brow 1 u3 = false := by dsimp [brow, u3]; simp; omega
      have h2 : brow 2 u3 = true := by dsimp [brow, u3]; simp
      have h3 : brow 3 u3 = true := by dsimp [brow, u3]; simp
      simp [h0, h1, h2, h3]
    · rw [hb4]
      have h0 : brow 0 x = false := by dsimp [brow, x]; simp; omega
      have h1 : brow 1 x = false := by dsimp [brow, x]; simp; omega
      have h2 : brow 2 x = false := by dsimp [brow, x]; simp; omega
      have h3 : brow 3 x = true := by dsimp [brow, x]; simp
      simp [h0, h1, h2, h3]
  -- Exact 16-case Boolean truth-table lemmas certified in the kernel by `decide`!
  have h16_flat : ∀ c0 c1 c2 c3 : Bool,
      ((if (c0 ^^ c1 ^^ c2) then 1 else 0) + (if (c0 ^^ c3) then 1 else 0) +
       (if (c1 ^^ c3) then 1 else 0) + (if (c2 ^^ c3) then 1 else 0) +
       (if c3 then 1 else 0) ≤ 1) →
      c0 = false ∧ c1 = false ∧ c2 = false ∧ c3 = false := by decide
  have h16_closed : ∀ c0 c1 c2 c3 : Bool,
      ((if (c0 ^^ c1 ^^ c2) then 1 else 0) + (if (c0 ^^ c3) then 1 else 0) +
       (if (c1 ^^ c3) then 1 else 0) + (if (c2 ^^ c3) then 1 else 0) = 1) →
      (c3 = true ∧ ((if c0 then 1 else 0) + (if c1 then 1 else 0) + (if c2 then 1 else 0) ≥ 2)) := by decide
  let S : Set (Fin n) := {i : Fin n | i.val < 3 * r - 3}
  have hnx : x ∉ S := by dsimp [S, x]; omega
  have hny : y ∉ S := by dsimp [S, y]; omega
  -- 1. `S` is a global flat of `C`
  have hfl : IsGlobalFlat C S := by
    rw [isGlobalFlat_iff_no_single_ext]
    intro h z hd hnz hall
    by_contra hzS
    obtain ⟨c, hc⟩ := binary_lift_span h2 brow h ((hdual h).mp hd)
    rcases hbxor_eval c with ⟨_, _, _, hy, hu1, hu2, hu3, hx⟩
    have hzero_other : ∀ w : Fin n, w ∉ S → w ≠ z → bXor (fun s => c s && brow s w) = false := by
      intro w hwS hwz
      rw [← boolToF_eq_zero_iff (F := F), ← hc w]
      by_contra hhw; exact hwS (hall w hwz hhw)
    have hnu1 : u1 ∉ S := by dsimp [S, u1]; omega
    have hnu2 : u2 ∉ S := by dsimp [S, u2]; omega
    have hnu3 : u3 ∉ S := by dsimp [S, u3]; omega
    have htail_le1 :
        (if (c 0 ^^ c 1 ^^ c 2) then 1 else 0) + (if (c 0 ^^ c 3) then 1 else 0) +
        (if (c 1 ^^ c 3) then 1 else 0) + (if (c 2 ^^ c 3) then 1 else 0) +
        (if c 3 then 1 else 0) ≤ 1 := by
      have hz_cases : z = y ∨ z = u1 ∨ z = u2 ∨ z = u3 ∨ z = x := by
        have : 3 * r - 3 ≤ z.val := by dsimp [S] at hzS; omega
        have hzn : z.val < 3 * r + 2 := z.isLt
        have h5 : z.val = 3 * r - 3 ∨ z.val = 3 * r - 2 ∨ z.val = 3 * r - 1 ∨ z.val = 3 * r ∨ z.val = 3 * r + 1 := by omega
        rcases h5 with e | e | e | e | e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Or.inl (Fin.ext e))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext e))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext e))))
      rcases hz_cases with rfl | rfl | rfl | rfl | rfl
      · rw [← hu1, hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, y] at this; omega),
            ← hu2, hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, y] at this; omega),
            ← hu3, hzero_other u3 hnu3 (by intro e; have := congrArg Fin.val e; dsimp [u3, y] at this; omega),
            ← hx,  hzero_other x hnx   (by intro e; have := congrArg Fin.val e; dsimp [x, y] at this; omega)]
        simp; split <;> omega
      · rw [← hy,  hzero_other y hny   (by intro e; have := congrArg Fin.val e; dsimp [y, u1] at this; omega),
            ← hu2, hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, u1] at this; omega),
            ← hu3, hzero_other u3 hnu3 (by intro e; have := congrArg Fin.val e; dsimp [u3, u1] at this; omega),
            ← hx,  hzero_other x hnx   (by intro e; have := congrArg Fin.val e; dsimp [x, u1] at this; omega)]
        simp; split <;> omega
      · rw [← hy,  hzero_other y hny   (by intro e; have := congrArg Fin.val e; dsimp [y, u2] at this; omega),
            ← hu1, hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, u2] at this; omega),
            ← hu3, hzero_other u3 hnu3 (by intro e; have := congrArg Fin.val e; dsimp [u3, u2] at this; omega),
            ← hx,  hzero_other x hnx   (by intro e; have := congrArg Fin.val e; dsimp [x, u2] at this; omega)]
        simp; split <;> omega
      · rw [← hy,  hzero_other y hny   (by intro e; have := congrArg Fin.val e; dsimp [y, u3] at this; omega),
            ← hu1, hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, u3] at this; omega),
            ← hu2, hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, u3] at this; omega),
            ← hx,  hzero_other x hnx   (by intro e; have := congrArg Fin.val e; dsimp [x, u3] at this; omega)]
        simp; split <;> omega
      · rw [← hy,  hzero_other y hny   (by intro e; have := congrArg Fin.val e; dsimp [y, x] at this; omega),
            ← hu1, hzero_other u1 hnu1 (by intro e; have := congrArg Fin.val e; dsimp [u1, x] at this; omega),
            ← hu2, hzero_other u2 hnu2 (by intro e; have := congrArg Fin.val e; dsimp [u2, x] at this; omega),
            ← hu3, hzero_other u3 hnu3 (by intro e; have := congrArg Fin.val e; dsimp [u3, x] at this; omega)]
        simp; split <;> omega
    rcases h16_flat (c 0) (c 1) (c 2) (c 3) htail_le1 with ⟨hc0, hc1, hc2, hc3⟩
    apply hnz; rw [hc z]
    have hbx0 : bXor (fun s => c s && brow s z) = false := by
      unfold bXor
      have hr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
      rw [hr4]; simp [hc0, hc1, hc2, hc3]
    rw [hbx0]; rfl
  -- 2. `x ∈ clR C r (insert y S)` via `row0` (`u1`), `row1` (`u2`), `row2` (`u3`), `row3` (`x`)
  have hrow_mem : ∀ s : Fin 4, rows s ∈ dualCode C := by
    intro s; rw [hdual]
    refine ⟨fun t => if t = s then 1 else 0, fun i => ?_⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hcard_block : ∀ a : ℕ, a + (r - 1) ≤ n →
      (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < a + (r - 1)).card = r - 1 := by
    intro a ha
    trans (Finset.range (r - 1)).card
    · refine Finset.card_bij (fun i _ => i.val - a) ?_ ?_ ?_
      · intro i hi; have h1 := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      · intro i1 hi1 i2 hi2 heq
        have h1 := (Finset.mem_filter.mp hi1).2; have h2 := (Finset.mem_filter.mp hi2).2
        exact Fin.ext (by omega)
      · intro k hk
        have hklt := Finset.mem_range.mp hk
        refine ⟨⟨a + k, by omega⟩, ?_, by dsimp only; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
    · exact Finset.card_range (r - 1)
  have hwt0 : hammingWt (rows 0) ≤ r + 1 := by
    have hsub : ∀ i : Fin n, rows 0 i ≠ 0 →
        i ∈ (Finset.univ.filter fun j : Fin n => 0 ≤ j.val ∧ j.val < 0 + (r - 1)) ∪ {y, u1} := by
      intro i hi
      have hb : brow 0 i = true := boolToF_eq_true_of_ne_zero hi
      dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hb with h1 | h2 | h3
      · exact Or.inl ⟨Finset.mem_univ i, Nat.zero_le _, by omega⟩
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext h3))
    calc hammingWt (rows 0)
        ≤ ((Finset.univ.filter fun j : Fin n => 0 ≤ j.val ∧ j.val < 0 + (r - 1)) ∪ {y, u1}).card :=
            hammingWt_le_of_subset_finset hsub
      _ ≤ (Finset.univ.filter fun j : Fin n => 0 ≤ j.val ∧ j.val < 0 + (r - 1)).card + ({y, u1} : Finset (Fin n)).card :=
            Finset.card_union_le _ _
      _ = (r - 1) + ({y, u1} : Finset (Fin n)).card := by rw [hcard_block 0 (by omega)]
      _ ≤ (r - 1) + 2 := Nat.add_le_add_left (by
            calc ({y, u1} : Finset (Fin n)).card ≤ ({u1} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp) _
      _ = r + 1 := by omega
  have hwt1 : hammingWt (rows 1) ≤ r + 1 := by
    have hsub : ∀ i : Fin n, rows 1 i ≠ 0 →
        i ∈ (Finset.univ.filter fun j : Fin n => (r - 1) ≤ j.val ∧ j.val < (r - 1) + (r - 1)) ∪ {y, u2} := by
      intro i hi
      have hb : brow 1 i = true := boolToF_eq_true_of_ne_zero hi
      dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hb with h1 | h2 | h3
      · exact Or.inl ⟨Finset.mem_univ i, h1.1, by omega⟩
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext h3))
    calc hammingWt (rows 1)
        ≤ ((Finset.univ.filter fun j : Fin n => (r - 1) ≤ j.val ∧ j.val < (r - 1) + (r - 1)) ∪ {y, u2}).card :=
            hammingWt_le_of_subset_finset hsub
      _ ≤ (Finset.univ.filter fun j : Fin n => (r - 1) ≤ j.val ∧ j.val < (r - 1) + (r - 1)).card + ({y, u2} : Finset (Fin n)).card :=
            Finset.card_union_le _ _
      _ = (r - 1) + ({y, u2} : Finset (Fin n)).card := by rw [hcard_block (r - 1) (by omega)]
      _ ≤ (r - 1) + 2 := Nat.add_le_add_left (by
            calc ({y, u2} : Finset (Fin n)).card ≤ ({u2} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp) _
      _ = r + 1 := by omega
  have hwt2 : hammingWt (rows 2) ≤ r + 1 := by
    have hsub : ∀ i : Fin n, rows 2 i ≠ 0 →
        i ∈ (Finset.univ.filter fun j : Fin n => (2 * r - 2) ≤ j.val ∧ j.val < (2 * r - 2) + (r - 1)) ∪ {y, u3} := by
      intro i hi
      have hb : brow 2 i = true := boolToF_eq_true_of_ne_zero hi
      dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hb with h1 | h2 | h3
      · exact Or.inl ⟨Finset.mem_univ i, h1.1, by omega⟩
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext h3))
    calc hammingWt (rows 2)
        ≤ ((Finset.univ.filter fun j : Fin n => (2 * r - 2) ≤ j.val ∧ j.val < (2 * r - 2) + (r - 1)) ∪ {y, u3}).card :=
            hammingWt_le_of_subset_finset hsub
      _ ≤ (Finset.univ.filter fun j : Fin n => (2 * r - 2) ≤ j.val ∧ j.val < (2 * r - 2) + (r - 1)).card + ({y, u3} : Finset (Fin n)).card :=
            Finset.card_union_le _ _
      _ = (r - 1) + ({y, u3} : Finset (Fin n)).card := by rw [hcard_block (2 * r - 2) (by omega)]
      _ ≤ (r - 1) + 2 := Nat.add_le_add_left (by
            calc ({y, u3} : Finset (Fin n)).card ≤ ({u3} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp) _
      _ = r + 1 := by omega
  have hwt3 : hammingWt (rows 3) ≤ r + 1 := by
    have hsub : ∀ i : Fin n, rows 3 i ≠ 0 → i ∈ ({u1, u2, u3, x} : Finset (Fin n)) := by
      intro i hi
      have hb : brow 3 i = true := boolToF_eq_true_of_ne_zero hi
      dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
      rcases hb with h1 | h2 | h3 | h4
      · simp [(Fin.ext h1 : i = u1)]
      · simp [(Fin.ext h2 : i = u2)]
      · simp [(Fin.ext h3 : i = u3)]
      · simp [(Fin.ext h4 : i = x)]
    have hle4 : ({u1, u2, u3, x} : Finset (Fin n)).card ≤ 4 := by
      calc ({u1, u2, u3, x} : Finset (Fin n)).card
          ≤ ({u2, u3, x} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({u3, x} : Finset (Fin n)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({x} : Finset (Fin n)).card + 1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    exact le_trans (hammingWt_le_of_subset_finset hsub) (by omega)
  have hu1_cl : u1 ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 0) hwt0 (by dsimp [rows, brow, u1, boolToF]; simp) fun i hiu1 hi => ?_
    have hb : brow 0 i = true := boolToF_eq_true_of_ne_zero hi
    dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
    rcases hb with h1 | h2 | h3
    · exact clRPred.base (Set.mem_insert_of_mem _ (by dsimp [S]; omega))
    · exact clRPred.base (Set.mem_insert_iff.mpr (Or.inl (Fin.ext h2)))
    · exact absurd (Fin.ext h3) hiu1
  have hu2_cl : u2 ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 1) hwt1 (by dsimp [rows, brow, u2, boolToF]; simp) fun i hiu2 hi => ?_
    have hb : brow 1 i = true := boolToF_eq_true_of_ne_zero hi
    dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
    rcases hb with h1 | h2 | h3
    · exact clRPred.base (Set.mem_insert_of_mem _ (by dsimp [S]; omega))
    · exact clRPred.base (Set.mem_insert_iff.mpr (Or.inl (Fin.ext h2)))
    · exact absurd (Fin.ext h3) hiu2
  have hu3_cl : u3 ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 2) hwt2 (by dsimp [rows, brow, u3, boolToF]; simp) fun i hiu3 hi => ?_
    have hb : brow 2 i = true := boolToF_eq_true_of_ne_zero hi
    dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
    rcases hb with h1 | h2 | h3
    · exact clRPred.base (Set.mem_insert_of_mem _ (by dsimp [S]; omega))
    · exact clRPred.base (Set.mem_insert_iff.mpr (Or.inl (Fin.ext h2)))
    · exact absurd (Fin.ext h3) hiu3
  have hx_cl : x ∈ clR C r (insert y S) := by
    refine clRPred.repair (hrow_mem 3) hwt3 (by dsimp [rows, brow, x, boolToF]; simp) fun i hix hi => ?_
    have hb : brow 3 i = true := boolToF_eq_true_of_ne_zero hi
    dsimp [brow] at hb; simp only [decide_eq_true_eq] at hb
    rcases hb with h1 | h2 | h3 | h4
    · rw [show i = u1 from Fin.ext h1]; exact hu1_cl
    · rw [show i = u2 from Fin.ext h2]; exact hu2_cl
    · rw [show i = u3 from Fin.ext h3]; exact hu3_cl
    · exact absurd (Fin.ext h4) hix
  -- 3. `y ∉ clR C r (insert x S)`: `insert x S` is already `clR C r`-closed!
  have hy_not_cl : y ∉ clR C r (insert x S) := by
    intro hy_cl
    have hclosed : ∀ z : Fin n, z ∈ clR C r (insert x S) → z ∈ insert x S := by
      refine clR_closed_of_no_single_ext C r (insert x S) fun h z hd hwt hnz hall => ?_
      by_contra hznot
      have hzS : z ∉ S := fun hS => hznot (Set.mem_insert_of_mem _ hS)
      have hzx : z ≠ x := fun hzx => hznot (Set.mem_insert_iff.mpr (Or.inl hzx))
      obtain ⟨c, hc⟩ := binary_lift_span h2 brow h ((hdual h).mp hd)
      rcases hbxor_eval c with ⟨hb1, hb2, hb3, hy, hu1, hu2, hu3, hx⟩
      have hzero_other : ∀ w : Fin n, w ∉ insert x S → w ≠ z → bXor (fun s => c s && brow s w) = false := by
        intro w hw hwz
        rw [← boolToF_eq_zero_iff (F := F), ← hc w]
        by_contra hhw; exact hw (hall w hwz hhw)
      have hnz_b : bXor (fun s => c s && brow s z) = true :=
        boolToF_eq_true_of_ne_zero (F := F) (by rw [← hc z]; exact hnz)
      have hny' : y ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [y, x] at this; omega
        · exact hny hS
      have hnu1' : u1 ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [u1, x] at this; omega
        · dsimp [S, u1] at hS; omega
      have hnu2' : u2 ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [u2, x] at this; omega
        · dsimp [S, u2] at hS; omega
      have hnu3' : u3 ∉ insert x S := by
        intro hmem; rcases Set.mem_insert_iff.mp hmem with e | hS
        · have := congrArg Fin.val e; dsimp [u3, x] at this; omega
        · dsimp [S, u3] at hS; omega
      have hsum1 :
          (if (c 0 ^^ c 1 ^^ c 2) then 1 else 0) + (if (c 0 ^^ c 3) then 1 else 0) +
          (if (c 1 ^^ c 3) then 1 else 0) + (if (c 2 ^^ c 3) then 1 else 0) = 1 := by
        have hz_cases : z = y ∨ z = u1 ∨ z = u2 ∨ z = u3 := by
          have : 3 * r - 3 ≤ z.val := by dsimp [S] at hzS; omega
          have hzn : z.val < 3 * r + 2 := z.isLt
          have hzne : z.val ≠ 3 * r + 1 := fun e => hzx (Fin.ext e)
          have h4 : z.val = 3 * r - 3 ∨ z.val = 3 * r - 2 ∨ z.val = 3 * r - 1 ∨ z.val = 3 * r := by omega
          rcases h4 with e | e | e | e
          · exact Or.inl (Fin.ext e)
          · exact Or.inr (Or.inl (Fin.ext e))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext e)))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext e)))
        rcases hz_cases with rfl | rfl | rfl | rfl
        · rw [← hy, hnz_b,
              ← hu1, hzero_other u1 hnu1' (by intro e; have := congrArg Fin.val e; dsimp [u1, y] at this; omega),
              ← hu2, hzero_other u2 hnu2' (by intro e; have := congrArg Fin.val e; dsimp [u2, y] at this; omega),
              ← hu3, hzero_other u3 hnu3' (by intro e; have := congrArg Fin.val e; dsimp [u3, y] at this; omega)]
          decide
        · rw [← hu1, hnz_b,
              ← hy,  hzero_other y hny'   (by intro e; have := congrArg Fin.val e; dsimp [y, u1] at this; omega),
              ← hu2, hzero_other u2 hnu2' (by intro e; have := congrArg Fin.val e; dsimp [u2, u1] at this; omega),
              ← hu3, hzero_other u3 hnu3' (by intro e; have := congrArg Fin.val e; dsimp [u3, u1] at this; omega)]
          decide
        · rw [← hu2, hnz_b,
              ← hy,  hzero_other y hny'   (by intro e; have := congrArg Fin.val e; dsimp [y, u2] at this; omega),
              ← hu1, hzero_other u1 hnu1' (by intro e; have := congrArg Fin.val e; dsimp [u1, u2] at this; omega),
              ← hu3, hzero_other u3 hnu3' (by intro e; have := congrArg Fin.val e; dsimp [u3, u2] at this; omega)]
          decide
        · rw [← hu3, hnz_b,
              ← hy,  hzero_other y hny'   (by intro e; have := congrArg Fin.val e; dsimp [y, u3] at this; omega),
              ← hu1, hzero_other u1 hnu1' (by intro e; have := congrArg Fin.val e; dsimp [u1, u3] at this; omega),
              ← hu2, hzero_other u2 hnu2' (by intro e; have := congrArg Fin.val e; dsimp [u2, u3] at this; omega)]
          decide
      rcases h16_closed (c 0) (c 1) (c 2) (c 3) hsum1 with ⟨hc3, hge2⟩
      have hhx_nz : h x ≠ 0 := by rw [hc x, hx, hc3]; simp [boolToF]
      -- At least 2 of the 3 disjoint blocks `B1, B2, B3` (each size `r - 1`) are active, plus `{z, x}`!
      have htwo_blocks :
          (c 0 = true ∧ c 1 = true) ∨ (c 0 = true ∧ c 2 = true) ∨ (c 1 = true ∧ c 2 = true) := by
        cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
          (simp only [h0, h1, h2] at hge2;
           first | exact Or.inl ⟨rfl, rfl⟩
                 | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                 | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                 | simp at hge2)
      have hwt_ge : 2 * r ≤ hammingWt h := by
        have hblock_pair : ∀ (a1 a2 : ℕ), a1 + (r - 1) ≤ a2 → a2 + (r - 1) ≤ 3 * r - 3 →
            (∀ i : Fin n, a1 ≤ i.val → i.val < a1 + (r - 1) → h i ≠ 0) →
            (∀ i : Fin n, a2 ≤ i.val → i.val < a2 + (r - 1) → h i ≠ 0) →
            2 * r ≤ hammingWt h := by
          intro a1 a2 ha12 ha2S hact1 hact2
          let A1 := Finset.univ.filter fun i : Fin n => a1 ≤ i.val ∧ i.val < a1 + (r - 1)
          let A2 := Finset.univ.filter fun i : Fin n => a2 ≤ i.val ∧ i.val < a2 + (r - 1)
          have hd12 : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            have := (Finset.mem_filter.mp hi1).2; have := (Finset.mem_filter.mp hi2).2; omega
          have hd12_zx : Disjoint (A1 ∪ A2) ({z, x} : Finset (Fin n)) := by
            rw [Finset.disjoint_right]; intro i hzx_m hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzx_m
            have hilt : i.val < 3 * r - 3 := by
              rw [Finset.mem_union] at hu
              rcases hu with h1 | h2
              · have := (Finset.mem_filter.mp h1).2; omega
              · have := (Finset.mem_filter.mp h2).2; omega
            rcases hzx_m with rfl | rfl
            · exact hzS hilt
            · exact hnx hilt
          classical
          have hsub : (A1 ∪ A2) ∪ {z, x} ⊆ Finset.univ.filter (fun i : Fin n => h i ≠ 0) := by
            intro i hi
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
            rw [Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with (h1 | h2) | rfl | rfl
            · exact hact1 i (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h1).2.2
            · exact hact2 i (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h2).2.2
            · exact hnz
            · exact hhx_nz
          have hle : ((A1 ∪ A2) ∪ {z, x}).card ≤ hammingWt h := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd12_zx, Finset.card_union_of_disjoint hd12,
              hcard_block a1 (by omega), hcard_block a2 (by omega), Finset.card_pair hzx] at hle
          omega
        rcases htwo_blocks with ⟨h0, h1⟩ | ⟨h0, h2'⟩ | ⟨h1, h2'⟩
        · exact hblock_pair 0 (r - 1) (by omega) (by omega)
            (fun i _ hi => by rw [hc i, hb1 i (by omega), h0]; simp [boolToF])
            (fun i hi1 hi2 => by rw [hc i, hb2 i hi1 (by omega), h1]; simp [boolToF])
        · exact hblock_pair 0 (2 * r - 2) (by omega) (by omega)
            (fun i _ hi => by rw [hc i, hb1 i (by omega), h0]; simp [boolToF])
            (fun i hi1 hi2 => by rw [hc i, hb3 i hi1 (by omega), h2']; simp [boolToF])
        · exact hblock_pair (r - 1) (2 * r - 2) (by omega) (by omega)
            (fun i hi1 hi2 => by rw [hc i, hb2 i hi1 (by omega), h1]; simp [boolToF])
            (fun i hi1 hi2 => by rw [hc i, hb3 i hi1 (by omega), h2']; simp [boolToF])
      omega
    have hy_in := hclosed y hy_cl
    rcases Set.mem_insert_iff.mp hy_in with e | hS
    · have := congrArg Fin.val e; dsimp [y, x] at this; omega
    · exact hny hS
  exact ⟨C, fun hfe => hy_not_cl ((hfe S hfl x y hnx hny).mp hx_cl)⟩

/-! ## Section 8: Exact `(F, r)` Flat-Exchange Dichotomy (`M6`) -/

/-- **Theorem 6 (`flat_exchange_dichotomy`, M6)**:
    For EVERY Mathlib field `F` and EVERY locality `r ≥ 1`, universal flat exchange across all
    linear codes over `F` holds if and only if `r = 1` or (`IsBinaryField F ∧ r = 2`). -/
theorem flat_exchange_dichotomy (r : ℕ) (hr : 1 ≤ r) :
    (∀ (n : ℕ) (C : Submodule F (Fin n → F)), FlatExchange C r) ↔
      (r = 1 ∨ (IsBinaryField F ∧ r = 2)) := by
  constructor
  · intro hall
    by_cases hr1 : r = 1
    · exact Or.inl hr1
    · have hr2 : 2 ≤ r := by omega
      by_cases hbin : IsBinaryField F
      · by_cases hr2_eq : r = 2
        · exact Or.inr ⟨hbin, hr2_eq⟩
        · exfalso
          obtain ⟨C, hfail⟩ := binary_r_ge_3_flat_exchange_failure hbin r (by omega)
          exact hfail (hall (3 * r + 2) C)
      · exfalso
        have h3 : HasAtLeastThree F := by
          by_contra hnot
          exact hbin ((isBinaryField_iff_not_three (F := F)).mpr hnot)
        obtain ⟨C, hfail⟩ := nonbinary_flat_exchange_failure h3 r hr2
        exact hfail (hall (2 * r + 2) C)
  · rintro (rfl | ⟨hbin, rfl⟩)
    · exact fun _ C => (cl1_full_maclane_steinitz_exchange C).2
    · exact fun _ C => binary_r2_flat_exchange hbin C

/-! ## Section 9: Binary Critical-Point Non-Flat Anatomy (`W_4`, `W_5 + x`) & Native `ZMod 2`/`ZMod 3` Instantiations (`M8`, `M9`) -/

/-- `W_4` dual basis rows over `Bool` (`n = 8`, `dim C = 4`, `dim C^⊥ = 4`), pivots `(4, 5, 2, 7)`:
    `{0, 3, 4}`, `{0, 1, 5}`, `{1, 2, 6}`, `{3, 6, 7}`. -/
def w4Row (s : Fin 4) (i : Fin 8) : Bool :=
  match s.val, i.val with
  | 0, 0 | 0, 3 | 0, 4 => true
  | 1, 0 | 1, 1 | 1, 5 => true
  | 2, 1 | 2, 2 | 2, 6 => true
  | 3, 3 | 3, 6 | 3, 7 => true
  | _, _ => false

def w4Span (c : Fin 4 → Bool) (i : Fin 8) : Bool :=
  bXor fun s => c s && w4Row s i

def w4A (i : Fin 8) : Bool := i.val == 2 || i.val == 4 || i.val == 5

def w4Flat (i : Fin 8) : Bool := i.val == 2 || i.val == 4 || i.val == 5 || i.val == 7

/-- **Theorem 8 (`binary_r2_catalytic_failure_w4`, M8a)**:
    Over EVERY binary field `F`, the explicit `[8, 4, 3]_F` cycle code of the 4-wheel `W_4`
    exhibits a catalytic non-flat exchange failure at `r = 2`: for `A = {2, 4, 5}`,
    `7 ∈ clGlob C A \ clR C 2 A`, `0 ∉ clGlob C A`, yet `7 ∈ clR C 2 (insert 0 A)` while
    `0 ∉ clGlob C (insert 7 A)` (and hence `0 ∉ clR C 2 (insert 7 A)`). -/
theorem binary_r2_catalytic_failure_w4 (h2 : IsBinaryField F) :
    ∃ (C : Submodule F (Fin 8 → F)) (A : Set (Fin 8)) (x y : Fin 8),
      x ∉ clR C 2 A ∧ x ∈ clGlob C A ∧ y ∉ clGlob C A ∧
      x ∈ clR C 2 (insert y A) ∧ y ∉ clGlob C (insert x A) ∧
      y ∉ clR C 2 (insert x A) := by
  let rows : Fin 4 → Fin 8 → F := fun s i => boolToF (w4Row s i)
  let piv : Fin 4 → Fin 8 := ![⟨4, by omega⟩, ⟨5, by omega⟩, ⟨2, by omega⟩, ⟨7, by omega⟩]
  have hpiv : ∀ s t : Fin 4, rows s (piv t) = if s = t then 1 else 0 := by
    intro s t
    have hb : w4Row s (piv t) = decide (s = t) := by revert s t; decide
    dsimp only [rows]; rw [hb]; by_cases h : s = t <;> simp [h, boolToF]
  let C : Submodule F (Fin 8 → F) := orthoSubspace rows
  have hdual : ∀ h : Fin 8 → F, h ∈ dualCode C ↔ inRowSpan rows h :=
    dualCode_ortho_iff_span rows piv hpiv
  let A : Set (Fin 8) := {i | w4A i = true}
  let Fset : Set (Fin 8) := {i | w4Flat i = true}
  have hA_sub_F : A ⊆ Fset := by
    intro i hi; revert i hi; decide
  have hF_eq : insert (⟨7, by omega⟩ : Fin 8) A = Fset := by
    ext i; simp only [Set.mem_insert_iff, A, Fset, Set.mem_ofPred_eq]
    revert i; decide
  -- 1. `A` is `clR C 2`-closed (certified by kernel `decide` over all `2^4 = 16` dual codewords)
  have hcheck_A : ∀ (c : Fin 4 → Bool) (z : Fin 8),
      bCnt (w4Span c) ≤ 3 → w4Span c z = true →
      (∀ i : Fin 8, i ≠ z → w4Span c i = true → w4A i = true) → w4A z = true := by decide
  have hA_closed : ∀ z : Fin 8, z ∈ clR C 2 A → z ∈ A := by
    refine clR_closed_of_no_single_ext C 2 A fun h z hd hwt hnz hall => ?_
    obtain ⟨c, hc⟩ := binary_lift_span h2 w4Row h ((hdual h).mp hd)
    have hwt' : bCnt (w4Span c) ≤ 3 := by
      rw [← bCnt_eq_hammingWt (F := F)]
      have heq : (fun i => (boolToF (w4Span c i) : F)) = h := funext fun i => (hc i).symm
      rw [heq]; exact hwt
    have hnz' : w4Span c z = true := boolToF_eq_true_of_ne_zero (F := F) (by
      change (boolToF (bXor fun s => c s && w4Row s z) : F) ≠ 0; rw [← hc z]; exact hnz)
    refine hcheck_A c z hwt' hnz' fun i hiz hi => hall i hiz ?_
    rw [hc i]; change (boolToF (w4Span c i) : F) ≠ 0; rw [hi]; simp [boolToF]
  have h7_not_clR : (⟨7, by omega⟩ : Fin 8) ∉ clR C 2 A := by
    intro h7; have := hA_closed ⟨7, by omega⟩ h7; revert this; decide
  -- 2. `Fset = insert 7 A` is a global flat (certified by `decide` over all 16 dual codewords)
  have hcheck_F : ∀ (c : Fin 4 → Bool) (z : Fin 8),
      w4Span c z = true →
      (∀ i : Fin 8, i ≠ z → w4Span c i = true → w4Flat i = true) → w4Flat z = true := by decide
  have hF_flat : IsGlobalFlat C Fset := by
    rw [isGlobalFlat_iff_no_single_ext]
    intro h z hd hnz hall
    obtain ⟨c, hc⟩ := binary_lift_span h2 w4Row h ((hdual h).mp hd)
    have hnz' : w4Span c z = true := boolToF_eq_true_of_ne_zero (F := F) (by
      change (boolToF (bXor fun s => c s && w4Row s z) : F) ≠ 0; rw [← hc z]; exact hnz)
    refine hcheck_F c z hnz' fun i hiz hi => hall i hiz ?_
    rw [hc i]; change (boolToF (w4Span c i) : F) ≠ 0; rw [hi]; simp [boolToF]
  have h0_not_clGlob_F : (⟨0, by omega⟩ : Fin 8) ∉ clGlob C Fset := by
    intro h0; have := hF_flat ⟨0, by omega⟩ h0; revert this; decide
  have h0_not_clGlob_A : (⟨0, by omega⟩ : Fin 8) ∉ clGlob C A :=
    fun h0 => h0_not_clGlob_F (clGlob_mono hA_sub_F h0)
  -- 3. `7 ∈ clGlob C A` via `r0 + r1 + r2 + r3 = {2, 4, 5, 7}`
  have h7_clGlob : (⟨7, by omega⟩ : Fin 8) ∈ clGlob C A := by
    let hsum : Fin 8 → F := fun i => boolToF (w4Span (fun _ => true) i)
    have hhd : hsum ∈ dualCode C := by
      rw [hdual]
      refine ⟨fun _ => 1, fun i => ?_⟩
      dsimp only [hsum, w4Span]
      rw [boolToF_bXor h2]
      refine Finset.sum_congr rfl fun s _ => by simp [rows]
    have h7nz : hsum ⟨7, by omega⟩ ≠ 0 := by
      have : w4Span (fun _ => true) ⟨7, by omega⟩ = true := by decide
      dsimp only [hsum]; rw [this]; simp [boolToF]
    refine clGlobPred.repair hhd h7nz fun i hi7 hhi => clGlobPred.base ?_
    have hi_b : w4Span (fun _ => true) i = true := boolToF_eq_true_of_ne_zero hhi
    have hmem : ∀ j : Fin 8, j ≠ ⟨7, by omega⟩ → w4Span (fun _ => true) j = true → w4A j = true := by decide
    exact hmem i hi7 hi_b
  -- 4. `7 ∈ clR C 2 (insert 0 A)` via `r0 → 3`, `r1 → 1`, `r2 → 6`, `r3 → 7`
  have hrow_mem : ∀ s : Fin 4, rows s ∈ dualCode C := by
    intro s; rw [hdual]
    refine ⟨fun t => if t = s then 1 else 0, fun i => ?_⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hrow_wt : ∀ s : Fin 4, hammingWt (rows s) ≤ 3 := by
    intro s; dsimp only [rows]; rw [bCnt_eq_hammingWt]
    have : ∀ t : Fin 4, bCnt (w4Row t) ≤ 3 := by decide
    exact this s
  have h3_cl : (⟨3, by omega⟩ : Fin 8) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 0) (hrow_wt 0) (by change (boolToF (w4Row 0 ⟨3, by omega⟩) : F) ≠ 0; rw [show w4Row 0 ⟨3, by omega⟩ = true by decide]; simp [boolToF]) fun i hi3 hi => ?_
    have hib : w4Row 0 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 8, j ≠ ⟨3, by omega⟩ → w4Row 0 j = true → j = ⟨0, by omega⟩ ∨ w4A j = true := by decide
    rcases hstep i hi3 hib with rfl | hA
    · exact clRPred.base (Set.mem_insert _ _)
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h1_cl : (⟨1, by omega⟩ : Fin 8) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 1) (hrow_wt 1) (by change (boolToF (w4Row 1 ⟨1, by omega⟩) : F) ≠ 0; rw [show w4Row 1 ⟨1, by omega⟩ = true by decide]; simp [boolToF]) fun i hi1 hi => ?_
    have hib : w4Row 1 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 8, j ≠ ⟨1, by omega⟩ → w4Row 1 j = true → j = ⟨0, by omega⟩ ∨ w4A j = true := by decide
    rcases hstep i hi1 hib with rfl | hA
    · exact clRPred.base (Set.mem_insert _ _)
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h6_cl : (⟨6, by omega⟩ : Fin 8) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 2) (hrow_wt 2) (by change (boolToF (w4Row 2 ⟨6, by omega⟩) : F) ≠ 0; rw [show w4Row 2 ⟨6, by omega⟩ = true by decide]; simp [boolToF]) fun i hi6 hi => ?_
    have hib : w4Row 2 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 8, j ≠ ⟨6, by omega⟩ → w4Row 2 j = true → j = ⟨1, by omega⟩ ∨ w4A j = true := by decide
    rcases hstep i hi6 hib with rfl | hA
    · exact h1_cl
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h7_cl : (⟨7, by omega⟩ : Fin 8) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 3) (hrow_wt 3) (by change (boolToF (w4Row 3 ⟨7, by omega⟩) : F) ≠ 0; rw [show w4Row 3 ⟨7, by omega⟩ = true by decide]; simp [boolToF]) fun i hi7 hi => ?_
    have hib : w4Row 3 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 8, j ≠ ⟨7, by omega⟩ → w4Row 3 j = true → j = ⟨3, by omega⟩ ∨ j = ⟨6, by omega⟩ := by decide
    rcases hstep i hi7 hib with rfl | rfl
    · exact h3_cl
    · exact h6_cl
  refine ⟨C, A, ⟨7, by omega⟩, ⟨0, by omega⟩, h7_not_clR, h7_clGlob, h0_not_clGlob_A, h7_cl, ?_, ?_⟩
  · rw [hF_eq]; exact h0_not_clGlob_F
  · intro h0; exact h0_not_clGlob_F (by rw [← hF_eq]; exact clR_sub_clGlob C 2 _ h0)

/-- `W_5 + x` dual basis rows over `Bool` (`n = 11`, `dim C = 5`, `dim C^⊥ = 6`), pivots `(5, 6, 7, 8, 9, 10)`:
    `{0, 1, 5}`, `{1, 2, 6}`, `{2, 3, 7}`, `{3, 4, 8}`, `{0, 4, 9}`, `{0, 2, 3, 10}` (with `r2 ⊕ r5 = {0, 7, 10}`). -/
def w5Row (s : Fin 6) (i : Fin 11) : Bool :=
  match s.val, i.val with
  | 0, 0 | 0, 1 | 0, 5 => true
  | 1, 1 | 1, 2 | 1, 6 => true
  | 2, 2 | 2, 3 | 2, 7 => true
  | 3, 3 | 3, 4 | 3, 8 => true
  | 4, 0 | 4, 4 | 4, 9 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 10 => true
  | _, _ => false

def w5Span (c : Fin 6 → Bool) (i : Fin 11) : Bool :=
  bXor fun s => c s && w5Row s i

def w5A (i : Fin 11) : Bool := i.val == 5 || i.val == 6 || i.val == 8 || i.val == 9

def w5Flat (i : Fin 11) : Bool := i.val == 5 || i.val == 6 || i.val == 7 || i.val == 8 || i.val == 9

def w5AX (i : Fin 11) : Bool := i.val == 5 || i.val == 6 || i.val == 8 || i.val == 9 || i.val == 10

def w5C5 (s : Fin 6) : Bool := decide (s.val < 5)

def w5C25 (s : Fin 6) : Bool := decide (s.val = 2 ∨ s.val = 5)

/-- **Theorem 9 (`binary_r2_noncatalytic_nonflat_failure_w5`, M8b)**:
    Over EVERY binary field `F`, the explicit `[11, 5, 3]_F` code `W_5 + x` (`dim C = 5`, `dim C^⊥ = 6`)
    exhibits a **non-catalytic** non-flat exchange failure at `r = 2`:
    for `A = {5, 6, 8, 9}`, `¬ IsGlobalFlat C A`, NEITHER `x = 10` NOR `y = 0` lies in `clGlob C A`,
    yet `10 ∈ clR C 2 (insert 0 A)` while `0 ∉ clR C 2 (insert 10 A)` even though global exchange
    succeeds (`0 ∈ clGlob C (insert 10 A)`). -/
theorem binary_r2_noncatalytic_nonflat_failure_w5 (h2 : IsBinaryField F) :
    ∃ (C : Submodule F (Fin 11 → F)) (A : Set (Fin 11)) (x y : Fin 11),
      ¬ IsGlobalFlat C A ∧ x ∉ clGlob C A ∧ y ∉ clGlob C A ∧
      x ∈ clR C 2 (insert y A) ∧ y ∉ clR C 2 (insert x A) ∧
      y ∈ clGlob C (insert x A) := by
  let rows : Fin 6 → Fin 11 → F := fun s i => boolToF (w5Row s i)
  let piv : Fin 6 → Fin 11 := fun s => ⟨s.val + 5, by omega⟩
  have hpiv : ∀ s t : Fin 6, rows s (piv t) = if s = t then 1 else 0 := by
    intro s t
    have hb : w5Row s (piv t) = decide (s = t) := by revert s t; decide
    dsimp only [rows]; rw [hb]; by_cases h : s = t <;> simp [h, boolToF]
  let C : Submodule F (Fin 11 → F) := orthoSubspace rows
  have hdual : ∀ h : Fin 11 → F, h ∈ dualCode C ↔ inRowSpan rows h :=
    dualCode_ortho_iff_span rows piv hpiv
  let A : Set (Fin 11) := {i | w5A i = true}
  let Fset : Set (Fin 11) := {i | w5Flat i = true}
  let AX : Set (Fin 11) := {i | w5AX i = true}
  have hA_sub_F : A ⊆ Fset := by intro i hi; revert i hi; decide
  have hAX_eq : insert (⟨10, by omega⟩ : Fin 11) A = AX := by
    ext i; simp only [Set.mem_insert_iff, A, AX, Set.mem_ofPred_eq]
    revert i; decide
  -- 1. `Fset = {5, 6, 7, 8, 9}` is a global flat (certified over all `2^6 = 64` dual codewords)
  have hcheck_F : ∀ (c : Fin 6 → Bool) (z : Fin 11),
      w5Span c z = true →
      (∀ i : Fin 11, i ≠ z → w5Span c i = true → w5Flat i = true) → w5Flat z = true := by decide
  have hF_flat : IsGlobalFlat C Fset := by
    rw [isGlobalFlat_iff_no_single_ext]
    intro h z hd hnz hall
    obtain ⟨c, hc⟩ := binary_lift_span h2 w5Row h ((hdual h).mp hd)
    have hnz' : w5Span c z = true := boolToF_eq_true_of_ne_zero (F := F) (by
      change (boolToF (bXor fun s => c s && w5Row s z) : F) ≠ 0; rw [← hc z]; exact hnz)
    refine hcheck_F c z hnz' fun i hiz hi => hall i hiz ?_
    rw [hc i]; change (boolToF (w5Span c i) : F) ≠ 0; rw [hi]; simp [boolToF]
  have h10_not_clGlob_A : (⟨10, by omega⟩ : Fin 11) ∉ clGlob C A := by
    intro h10
    have := hF_flat ⟨10, by omega⟩ (clGlob_mono hA_sub_F h10)
    revert this; decide
  have h0_not_clGlob_A : (⟨0, by omega⟩ : Fin 11) ∉ clGlob C A := by
    intro h0
    have := hF_flat ⟨0, by omega⟩ (clGlob_mono hA_sub_F h0)
    revert this; decide
  -- 2. `7 ∈ clGlob C A` via `r0 + r1 + r2 + r3 + r4 = {5, 6, 7, 8, 9}`, so `¬ IsGlobalFlat C A`
  have hspan_mem : ∀ c : Fin 6 → Bool, (fun i => (boolToF (w5Span c i) : F)) ∈ dualCode C := by
    intro c; rw [hdual]
    refine ⟨fun s => boolToF (c s), fun i => ?_⟩
    dsimp only [w5Span, rows]
    rw [boolToF_bXor h2]
    refine Finset.sum_congr rfl fun s _ => by rw [boolToF_and]
  have h7_clGlob_A : (⟨7, by omega⟩ : Fin 11) ∈ clGlob C A := by
    have h7nz : (boolToF (w5Span w5C5 ⟨7, by omega⟩) : F) ≠ 0 := by
      rw [show w5Span w5C5 ⟨7, by omega⟩ = true by decide]; simp [boolToF]
    refine clGlobPred.repair (hspan_mem w5C5) h7nz fun i hi7 hi => clGlobPred.base ?_
    have hib : w5Span w5C5 i = true := boolToF_eq_true_of_ne_zero hi
    have hmem : ∀ j : Fin 11, j ≠ ⟨7, by omega⟩ → w5Span w5C5 j = true → w5A j = true := by decide
    exact hmem i hi7 hib
  have hA_not_flat : ¬ IsGlobalFlat C A := by
    intro hfl
    have := hfl ⟨7, by omega⟩ h7_clGlob_A
    revert this; decide
  -- 3. `0 ∈ clGlob C (insert 10 A)` via `7 ∈ clGlob C A` + `r2 + r5 = {0, 7, 10}`
  have h0_clGlob_AX : (⟨0, by omega⟩ : Fin 11) ∈ clGlob C (insert ⟨10, by omega⟩ A) := by
    have h0nz : (boolToF (w5Span w5C25 ⟨0, by omega⟩) : F) ≠ 0 := by
      rw [show w5Span w5C25 ⟨0, by omega⟩ = true by decide]; simp [boolToF]
    refine clGlobPred.repair (hspan_mem w5C25) h0nz fun i hi0 hi => ?_
    have hib : w5Span w5C25 i = true := boolToF_eq_true_of_ne_zero hi
    have hmem : ∀ j : Fin 11, j ≠ ⟨0, by omega⟩ → w5Span w5C25 j = true →
        j = ⟨7, by omega⟩ ∨ j = ⟨10, by omega⟩ := by decide
    rcases hmem i hi0 hib with rfl | rfl
    · exact clGlob_mono (Set.subset_insert _ _) h7_clGlob_A
    · exact clGlobPred.base (Set.mem_insert _ _)
  -- 4. `AX = insert 10 A` is `clR C 2`-closed (certified over all 64 dual codewords)
  have hcheck_AX : ∀ (c : Fin 6 → Bool) (z : Fin 11),
      bCnt (w5Span c) ≤ 3 → w5Span c z = true →
      (∀ i : Fin 11, i ≠ z → w5Span c i = true → w5AX i = true) → w5AX z = true := by decide
  have hAX_closed : ∀ z : Fin 11, z ∈ clR C 2 AX → z ∈ AX := by
    refine clR_closed_of_no_single_ext C 2 AX fun h z hd hwt hnz hall => ?_
    obtain ⟨c, hc⟩ := binary_lift_span h2 w5Row h ((hdual h).mp hd)
    have hwt' : bCnt (w5Span c) ≤ 3 := by
      rw [← bCnt_eq_hammingWt (F := F)]
      have heq : (fun i => (boolToF (w5Span c i) : F)) = h := funext fun i => (hc i).symm
      rw [heq]; exact hwt
    have hnz' : w5Span c z = true := boolToF_eq_true_of_ne_zero (F := F) (by
      change (boolToF (bXor fun s => c s && w5Row s z) : F) ≠ 0; rw [← hc z]; exact hnz)
    refine hcheck_AX c z hwt' hnz' fun i hiz hi => hall i hiz ?_
    rw [hc i]; change (boolToF (w5Span c i) : F) ≠ 0; rw [hi]; simp [boolToF]
  have h0_not_clR_AX : (⟨0, by omega⟩ : Fin 11) ∉ clR C 2 (insert ⟨10, by omega⟩ A) := by
    rw [hAX_eq]
    intro h0
    have := hAX_closed ⟨0, by omega⟩ h0
    revert this; decide
  -- 5. `10 ∈ clR C 2 (insert 0 A)` via `r0→1`, `r1→2`, `r4→4`, `r3→3`, `r2→7`, `(r2⊕r5)→10`
  have hrow_mem : ∀ s : Fin 6, rows s ∈ dualCode C := by
    intro s; rw [hdual]
    refine ⟨fun t => if t = s then 1 else 0, fun i => ?_⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hrow_wt5 : ∀ s : Fin 6, s.val < 5 → hammingWt (rows s) ≤ 3 := by
    intro s hs; dsimp only [rows]; rw [bCnt_eq_hammingWt]
    have : ∀ t : Fin 6, t.val < 5 → bCnt (w5Row t) ≤ 3 := by decide
    exact this s hs
  have h1_cl : (⟨1, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 0) (hrow_wt5 0 (by omega))
      (by change (boolToF (w5Row 0 ⟨1, by omega⟩) : F) ≠ 0; rw [show w5Row 0 ⟨1, by omega⟩ = true by decide]; simp [boolToF]) fun i hi1 hi => ?_
    have hib : w5Row 0 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ ⟨1, by omega⟩ → w5Row 0 j = true → j = ⟨0, by omega⟩ ∨ w5A j = true := by decide
    rcases hstep i hi1 hib with rfl | hA
    · exact clRPred.base (Set.mem_insert _ _)
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h2_cl : (⟨2, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 1) (hrow_wt5 1 (by omega))
      (by change (boolToF (w5Row 1 ⟨2, by omega⟩) : F) ≠ 0; rw [show w5Row 1 ⟨2, by omega⟩ = true by decide]; simp [boolToF]) fun i hi2 hi => ?_
    have hib : w5Row 1 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ ⟨2, by omega⟩ → w5Row 1 j = true → j = ⟨1, by omega⟩ ∨ w5A j = true := by decide
    rcases hstep i hi2 hib with rfl | hA
    · exact h1_cl
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h4_cl : (⟨4, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 4) (hrow_wt5 4 (by omega))
      (by change (boolToF (w5Row 4 ⟨4, by omega⟩) : F) ≠ 0; rw [show w5Row 4 ⟨4, by omega⟩ = true by decide]; simp [boolToF]) fun i hi4 hi => ?_
    have hib : w5Row 4 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ ⟨4, by omega⟩ → w5Row 4 j = true → j = ⟨0, by omega⟩ ∨ w5A j = true := by decide
    rcases hstep i hi4 hib with rfl | hA
    · exact clRPred.base (Set.mem_insert _ _)
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h3_cl : (⟨3, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 3) (hrow_wt5 3 (by omega))
      (by change (boolToF (w5Row 3 ⟨3, by omega⟩) : F) ≠ 0; rw [show w5Row 3 ⟨3, by omega⟩ = true by decide]; simp [boolToF]) fun i hi3 hi => ?_
    have hib : w5Row 3 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ ⟨3, by omega⟩ → w5Row 3 j = true → j = ⟨4, by omega⟩ ∨ w5A j = true := by decide
    rcases hstep i hi3 hib with rfl | hA
    · exact h4_cl
    · exact clRPred.base (Set.mem_insert_of_mem _ hA)
  have h7_cl : (⟨7, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    refine clRPred.repair (hrow_mem 2) (hrow_wt5 2 (by omega))
      (by change (boolToF (w5Row 2 ⟨7, by omega⟩) : F) ≠ 0; rw [show w5Row 2 ⟨7, by omega⟩ = true by decide]; simp [boolToF]) fun i hi7 hi => ?_
    have hib : w5Row 2 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ ⟨7, by omega⟩ → w5Row 2 j = true → j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by decide
    rcases hstep i hi7 hib with rfl | rfl
    · exact h2_cl
    · exact h3_cl
  have h10_cl : (⟨10, by omega⟩ : Fin 11) ∈ clR C 2 (insert ⟨0, by omega⟩ A) := by
    have hwt25 : hammingWt (fun i => (boolToF (w5Span w5C25 i) : F)) ≤ 3 := by
      rw [bCnt_eq_hammingWt]; decide
    have h10nz : (boolToF (w5Span w5C25 ⟨10, by omega⟩) : F) ≠ 0 := by
      have h10t : w5Span w5C25 (10 : Fin 11) = true := by decide
      change (boolToF (w5Span w5C25 (10 : Fin 11)) : F) ≠ 0
      rw [h10t]; simp [boolToF]
    refine clRPred.repair (hspan_mem w5C25) hwt25 h10nz fun i hi10 hi => ?_
    have hib : w5Span w5C25 i = true := boolToF_eq_true_of_ne_zero hi
    have hstep : ∀ j : Fin 11, j ≠ (10 : Fin 11) → w5Span w5C25 j = true →
        j = (0 : Fin 11) ∨ j = (7 : Fin 11) := by decide
    rcases hstep i hi10 hib with rfl | rfl
    · exact clRPred.base (Set.mem_insert _ _)
    · exact h7_cl
  exact ⟨C, A, ⟨10, by omega⟩, ⟨0, by omega⟩,
         hA_not_flat, h10_not_clGlob_A, h0_not_clGlob_A, h10_cl, h0_not_clR_AX, h0_clGlob_AX⟩

end CoreDefs

section ConcreteMathlibFields

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Mathlib's `ZMod 2` (`𝔽₂`) satisfies `IsBinaryField`. -/
theorem isBinaryField_zmod2 : IsBinaryField (ZMod 2) := by
  intro a
  rcases a with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Mathlib's `ZMod 3` (`𝔽₃`) satisfies `HasAtLeastThree`. -/
theorem hasAtLeastThree_zmod3 : HasAtLeastThree (ZMod 3) :=
  ⟨(2 : ZMod 3), by decide, by decide⟩

/-- **Theorem 10 (`concrete_field_instantiations_zmod2_zmod3`, M9)**:
    Native Mathlib `ZMod 2` and `ZMod 3` instantiations of the exact `(F, r)` flat-exchange
    dichotomy (Theorem 6) and the universal `n = 6` minimum-length threshold at `r = 2` (Theorems 4 & 7). -/
theorem concrete_field_instantiations_zmod2_zmod3 :
    IsBinaryField (ZMod 2) ∧
    HasAtLeastThree (ZMod 3) ∧
    (∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)), FlatExchange C 2) ∧
    (∀ r : ℕ, 3 ≤ r → ∃ C : Submodule (ZMod 2) (Fin (3 * r + 2) → ZMod 2), ¬ FlatExchange C r) ∧
    (∀ (n : ℕ), n ≤ 5 → ∀ (C : Submodule (ZMod 3) (Fin n → ZMod 3)), FlatExchange C 2) ∧
    (∃ C : Submodule (ZMod 3) (Fin 6 → ZMod 3), ¬ FlatExchange C 2) := by
  refine ⟨isBinaryField_zmod2, hasAtLeastThree_zmod3,
          fun _ C => binary_r2_flat_exchange isBinaryField_zmod2 C,
          fun r hr => binary_r_ge_3_flat_exchange_failure isBinaryField_zmod2 r hr,
          fun _ hn C => min_length_6_r2_flat_exchange hn C,
          nonbinary_flat_exchange_failure hasAtLeastThree_zmod3 2 (le_refl 2)⟩

end ConcreteMathlibFields

end LocalRepairClosure
