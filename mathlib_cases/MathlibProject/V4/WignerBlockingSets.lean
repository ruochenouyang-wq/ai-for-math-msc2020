module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-
  WignerBlockingSets.lean
  Lean 4 (v4.37.0-rc1) + Mathlib formalization (zero sorry, zero admit, zero native_decide)
  for MSC2020 Route `81-1` (`81P68 → 51E21` — Quantum Information → Finite Geometry):
  **Case R03 (`81-1`)**:
  Quantum PSD Obstructions to Jamison Minimal Affine Blocking Sets in AG(2, p).

  Main results proved over ANY linearly ordered field `F` and its complexification
  `Cx F = F[i]` (with native Mathlib `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`,
  `[Fact (Nat.Prime p)]`, `ZMod p`, `Matrix`, `Finset.card`, and concrete `ℝ` instantiations):
    1. `stab_polytope_achieves_jamison_bound`: For EVERY odd prime `p`, the stabilizer
       dual polytope `W_p` achieves Jamison's bound `|P(w)| = 2p - 1` (`β_W(p) ≤ 2p - 1`).
    2. `wigner_nonneg_support_is_blocking`: For EVERY odd prime `p` and EVERY quantum
       state `ρ` (pure or mixed, Hermitian PSD with trace 1), every affine line sum of
       `W_ρ` is non-negative (via explicit rank-1 stabilizer projectors `∑_{u ∈ ℓ} A(u) = p |ψ_ℓ⟩⟨ψ_ℓ|`),
       so any subset containing the non-negative Wigner support of `ρ` is an affine blocking set.
    3. `p3_quantum_saturates_jamison`: At `p = 3`, the pure state `|v⟩ = (2, 1, 1)/√6`
       achieves exact non-negative Wigner support size `5 = 2·3 - 1` (`β_Q(3) ≤ 5`).
    4. `re_pow_unit_bounds`: For EVERY `OrdField F` and unit-modulus `ζ : Cx F` (`ζ * conj ζ = 1`),
       `-1 ≤ (ζ ^ k).re ≤ 1` (pure ordered-field algebra, no trigonometry).
    5. `line_blocking_sos_identity_all_odd_primes`: For EVERY odd prime `p ≥ 5` and EVERY
       line-containing minimal blocking set `B_y = {q = 0} ∪ {(q, y q) : q ≠ 0}`, the
       explicit weights `w_y(q, r) = 1 + (2 / (p - 2)) * (ζ^(2q(r - y q))).re` are strictly
       positive (`≥ (p - 4) / (p - 2) > 0`) and `∑_{u ∉ B_y} w_y(u) A(u)` equals an exact
       rank-1 sum-of-squares (SOS) matrix `(p / (p - 2)) ∑_{1 ≤ i < j < p, i+j ≢ 0} |u_{ij}⟩⟨u_{ij}|`.
    6. `clifford_conj_preserves_sos_cert`: For EVERY odd prime `p`, the full symplectic-affine
       + conjugation group `SL^{±}_2(F_p) ⋉ F_p^2` (factored via 5 zero-√p elementary generators)
       preserves rank-1 SOS dual certificates.
    7. `no_line_minimal_blocking_all_odd_primes`: For EVERY odd prime `p ≥ 5`, NO quantum
       state `ρ` (pure or mixed) can have its non-negative Wigner support contained in ANY
       `(2p - 1)`-point affine blocking set containing a full affine line (vertical or sloped).
    8. `ag25_blocking9_classification`, `caseB4Rep_is_nonline_blocking9`, and
       `caseB4Rep_orbits_pairwise_disjoint`: Complete in-Lean classification of ALL 9-point
       affine blocking sets in `AG(2, 5)` into line-containing sets plus 4 distinct Case B4 orbits.
    9. `caseB4_all_four_orbits_exact_ldl_certs`: Exact `Q(ζ_5)` `LDL†` 5-term SOS certificates
       with small positive integer weights in `{1, 2, 3}` for all 4 Case B4 orbits.
   10. `quantum_jamison_p5_strict_lower_bound`, `ag25_jamison_lower_bound`, `ag23_jamison_lower_bound`,
       and `quantum_jamison_p5_exact_10`: Exact quantum-vs-polytope separation
       `β_Q(3) = 5 = β_W(3)` and `β_Q(5) = 10 > 9 = β_W(5)` over ANY `OrdField F` (no sign assumption).
   11. `p5_quantum_pure_state_upper_bound_13` & `p5_quantum_pure_state_upper_bound_12`: Explicit `p = 5`
       pure states `(-5, 1, 1, 1, 1)` (size `13`) and `(-8, 7, 6, 2, 8)` (size `12`, `β_Q^pure(5) ≤ 12`).

  Prior-art attribution: Wootters (1987), Gross (2006) discrete Hudson theorem,
  Veitch–Ferrie–Gross–Emerson (2012/2014), Jamison (1977) / Brouwer–Schrijver (1978),
  DeBrota & Fuchs (2017), Jain & Prakash (2020), De Bièvre (2021/2023).
-/

namespace WignerBlockingSets

/-! ## Section 1: Linearly Ordered Field `OrdField F` and Complexification `Cx F = F[i]` -/

/-- Textbook axioms of a linearly ordered field (zero Mathlib, zero circularity). -/
class OrdField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

section OrdFieldProps
variable {F : Type} [OrdField F]

abbrev fZero : F := OrdField.zero
abbrev fOne : F := OrdField.one
abbrev fAdd (a b : F) : F := OrdField.add a b
abbrev fNeg (a : F) : F := OrdField.neg a
abbrev fSub (a b : F) : F := fAdd a (fNeg b)
abbrev fMul (a b : F) : F := OrdField.mul a b
abbrev fInv (a : F) : F := OrdField.inv a
abbrev fLt (a b : F) : Prop := OrdField.lt a b
abbrev fLe (a b : F) : Prop := fLt a b ∨ a = b

theorem fAdd_assoc (a b c : F) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := OrdField.add_assoc a b c
theorem fAdd_comm (a b : F) : fAdd a b = fAdd b a := OrdField.add_comm a b
theorem fZero_add (a : F) : fAdd fZero a = a := OrdField.zero_add a
theorem fAdd_neg (a : F) : fAdd a (fNeg a) = fZero := OrdField.add_neg a
theorem fMul_assoc (a b c : F) : fMul (fMul a b) c = fMul a (fMul b c) := OrdField.mul_assoc a b c
theorem fMul_comm (a b : F) : fMul a b = fMul b a := OrdField.mul_comm a b
theorem fOne_mul (a : F) : fMul fOne a = a := OrdField.one_mul a
theorem fLeft_distrib (a b c : F) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := OrdField.left_distrib a b c
theorem fZero_lt_one : fLt (fZero : F) fOne := OrdField.zero_lt_one
theorem fMul_inv {a : F} (ha : a ≠ fZero) : fMul a (fInv a) = fOne := OrdField.mul_inv a ha
theorem fAdd_lt_add_left (a b c : F) (h : fLt a b) : fLt (fAdd c a) (fAdd c b) := OrdField.add_lt_add_left a b c h
theorem fMul_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fMul a b) := OrdField.mul_pos a b ha hb

def fOfNat : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (fOfNat n) fOne

theorem fAdd_zero (a : F) : fAdd a fZero = a := by
  rw [fAdd_comm]; exact fZero_add a

theorem fNeg_add (a : F) : fAdd (fNeg a) a = fZero := by
  rw [fAdd_comm]; exact fAdd_neg a

theorem fMul_one (a : F) : fMul a fOne = a := by
  rw [fMul_comm]; exact fOne_mul a

theorem fRight_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

theorem fAdd_left_cancel {a b c : F} (h : fAdd c a = fAdd c b) : a = b := by
  have h1 := congrArg (fun x => fAdd (fNeg c) x) h
  rw [← fAdd_assoc, ← fAdd_assoc, fNeg_add, fZero_add, fZero_add] at h1
  exact h1

theorem fMul_zero (a : F) : fMul a fZero = fZero := by
  have h : fAdd (fMul a fZero) (fMul a fZero) = fAdd (fMul a fZero) fZero := by
    rw [fAdd_zero, ← fLeft_distrib, fAdd_zero]
  exact fAdd_left_cancel h

theorem fZero_mul (a : F) : fMul fZero a = fZero := by
  rw [fMul_comm]; exact fMul_zero a

theorem fNeg_eq_of_add {a b : F} (h : fAdd a b = fZero) : b = fNeg a := by
  have h2 : fAdd a b = fAdd a (fNeg a) := by rw [h]; exact (fAdd_neg a).symm
  exact fAdd_left_cancel h2

theorem fNeg_zero : fNeg (fZero : F) = fZero :=
  (fNeg_eq_of_add (fAdd_zero fZero)).symm

theorem fNeg_neg (a : F) : fNeg (fNeg a) = a :=
  (fNeg_eq_of_add (fNeg_add a)).symm

theorem fNeg_add_distrib (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  symm
  apply fNeg_eq_of_add
  rw [fAdd_assoc, ← fAdd_assoc b (fNeg a), fAdd_comm b (fNeg a),
      fAdd_assoc (fNeg a) b, fAdd_neg, fAdd_zero, fAdd_neg]

theorem fMul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  apply fNeg_eq_of_add
  rw [← fLeft_distrib, fAdd_neg, fMul_zero]

theorem fNeg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [fMul_comm, fMul_neg, fMul_comm]

theorem fNeg_mul_neg (a b : F) : fMul (fNeg a) (fNeg b) = fMul a b := by
  rw [fNeg_mul, fMul_neg, fNeg_neg]

theorem fSub_self (a : F) : fSub a a = fZero := fAdd_neg a

theorem fInv_mul {a : F} (ha : a ≠ fZero) : fMul (fInv a) a = fOne := by
  rw [fMul_comm]; exact fMul_inv ha

theorem fNe_of_lt {a b : F} (h : fLt a b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem fLe_refl (a : F) : fLe a a := Or.inr rfl

theorem fLe_of_lt {a b : F} (h : fLt a b) : fLe a b := Or.inl h

theorem fLe_trans {a b c : F} (h1 : fLe a b) (h2 : fLe b c) : fLe a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (OrdField.lt_trans a b c h1 h2)
    · exact Or.inl h1
  · exact h2

theorem fLt_of_lt_of_le {a b c : F} (h1 : fLt a b) (h2 : fLe b c) : fLt a c := by
  rcases h2 with h2 | rfl
  · exact OrdField.lt_trans a b c h1 h2
  · exact h1

theorem fLt_of_le_of_lt {a b c : F} (h1 : fLe a b) (h2 : fLt b c) : fLt a c := by
  rcases h1 with h1 | rfl
  · exact OrdField.lt_trans a b c h1 h2
  · exact h2

theorem fNot_lt_of_le {a b : F} (h : fLe a b) : ¬ fLt b a := by
  intro hlt
  exact OrdField.lt_irrefl a (fLt_of_le_of_lt h hlt)

theorem fLe_of_not_lt {a b : F} (h : ¬ fLt b a) : fLe a b := by
  rcases OrdField.lt_total a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exact (h hgt).elim

theorem fAdd_lt_add_right {a b : F} (c : F) (h : fLt a b) : fLt (fAdd a c) (fAdd b c) := by
  rw [fAdd_comm a c, fAdd_comm b c]
  exact fAdd_lt_add_left a b c h

theorem fAdd_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) : fLe (fAdd a c) (fAdd b d) := by
  have ha : fLe (fAdd a c) (fAdd b c) := by
    rcases h1 with h1 | rfl
    · exact Or.inl (fAdd_lt_add_right c h1)
    · exact Or.inr rfl
  have hb : fLe (fAdd b c) (fAdd b d) := by
    rcases h2 with h2 | rfl
    · exact Or.inl (fAdd_lt_add_left c d b h2)
    · exact Or.inr rfl
  exact fLe_trans ha hb

theorem fAdd_lt_add_of_le_of_lt {a b c d : F} (h1 : fLe a b) (h2 : fLt c d) :
    fLt (fAdd a c) (fAdd b d) := by
  have ha : fLe (fAdd a c) (fAdd b c) := by
    rcases h1 with h1 | rfl
    · exact Or.inl (fAdd_lt_add_right c h1)
    · exact Or.inr rfl
  exact fLt_of_le_of_lt ha (fAdd_lt_add_left c d b h2)

theorem fAdd_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fAdd a b) := by
  have := fAdd_le_add ha hb
  rwa [fZero_add] at this

theorem fAdd_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fAdd a b) := by
  have := fAdd_lt_add_of_le_of_lt (Or.inl ha) hb
  rwa [fZero_add] at this

theorem fNeg_lt_neg {a b : F} (h : fLt a b) : fLt (fNeg b) (fNeg a) := by
  have h1 := fAdd_lt_add_left a b (fAdd (fNeg a) (fNeg b)) h
  have hL : fAdd (fAdd (fNeg a) (fNeg b)) a = fNeg b := by
    rw [fAdd_comm (fNeg a) (fNeg b), fAdd_assoc,
        fNeg_add, fAdd_zero]
  have hR : fAdd (fAdd (fNeg a) (fNeg b)) b = fNeg a := by
    rw [fAdd_assoc, fNeg_add, fAdd_zero]
  rw [hL, hR] at h1
  exact h1

theorem fNeg_le_neg {a b : F} (h : fLe a b) : fLe (fNeg b) (fNeg a) := by
  rcases h with h | rfl
  · exact Or.inl (fNeg_lt_neg h)
  · exact Or.inr rfl

theorem fNeg_pos_of_neg {a : F} (h : fLt a fZero) : fLt fZero (fNeg a) := by
  have := fNeg_lt_neg h
  rwa [fNeg_zero] at this

theorem fSub_pos_iff {a b : F} : fLt fZero (fSub a b) ↔ fLt b a := by
  constructor
  · intro h
    have h1 := fAdd_lt_add_right b h
    rw [fZero_add] at h1
    have hR : fAdd (fSub a b) b = a := by
      unfold fSub
      rw [fAdd_assoc, fNeg_add, fAdd_zero]
    rwa [hR] at h1
  · intro h
    have h1 := fAdd_lt_add_right (fNeg b) h
    have hL : fAdd b (fNeg b) = fZero := fAdd_neg b
    rw [hL] at h1
    exact h1

theorem fSub_nonneg_iff {a b : F} : fLe fZero (fSub a b) ↔ fLe b a := by
  constructor
  · rintro (h | h)
    · exact Or.inl (fSub_pos_iff.mp h)
    · right
      have h1 := congrArg (fun x => fAdd x b) h
      rw [fZero_add] at h1
      have hR : fAdd (fSub a b) b = a := by
        unfold fSub
        rw [fAdd_assoc, fNeg_add, fAdd_zero]
      rwa [hR] at h1
  · rintro (h | rfl)
    · exact Or.inl (fSub_pos_iff.mpr h)
    · exact Or.inr (fSub_self b).symm

theorem fMul_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fMul a b) := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (fMul_pos ha hb)
    · rw [← hb, fMul_zero]; exact Or.inr rfl
  · rw [← ha, fZero_mul]; exact Or.inr rfl

theorem fMul_lt_mul_of_pos_left {a b c : F} (hc : fLt fZero c) (hab : fLt a b) :
    fLt (fMul c a) (fMul c b) := by
  apply fSub_pos_iff.mp
  have hsub : fSub (fMul c b) (fMul c a) = fMul c (fSub b a) := by
    unfold fSub
    rw [fLeft_distrib]
    congr 1
    exact (fMul_neg c a).symm
  rw [hsub]
  exact fMul_pos hc (fSub_pos_iff.mpr hab)

theorem fMul_le_mul_of_nonneg_left {a b c : F} (hc : fLe fZero c) (hab : fLe a b) :
    fLe (fMul c a) (fMul c b) := by
  rcases hc with hc | hc
  · rcases hab with hab | rfl
    · exact Or.inl (fMul_lt_mul_of_pos_left hc hab)
    · exact Or.inr rfl
  · rw [← hc, fZero_mul, fZero_mul]; exact Or.inr rfl

theorem fMul_lt_of_pos_of_neg {a b : F} (ha : fLt fZero a) (hb : fLt b fZero) :
    fLt (fMul a b) fZero := by
  have h := fMul_lt_mul_of_pos_left ha hb
  rwa [fMul_zero] at h

theorem fSq_nonneg (a : F) : fLe fZero (fMul a a) := by
  rcases OrdField.lt_total fZero a with hpos | heq | hneg
  · exact Or.inl (fMul_pos hpos hpos)
  · rw [← heq, fZero_mul]; exact Or.inr rfl
  · have hnp : fLt fZero (fNeg a) := fNeg_pos_of_neg hneg
    have hsq : fLt fZero (fMul (fNeg a) (fNeg a)) := fMul_pos hnp hnp
    rw [fNeg_mul_neg] at hsq
    exact Or.inl hsq

theorem fInv_pos {a : F} (ha : fLt fZero a) : fLt fZero (fInv a) := by
  rcases OrdField.lt_total fZero (fInv a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have hmul := fMul_inv (fNe_of_lt ha).symm
    rw [← heq, fMul_zero] at hmul
    exact fNe_of_lt (fZero_lt_one (F := F)) hmul
  · exfalso
    have h1 := fMul_lt_of_pos_of_neg ha hneg
    have hmul : fMul a (fInv a) = fOne := fMul_inv (fNe_of_lt ha).symm
    rw [hmul] at h1
    exact fNot_lt_of_le (Or.inl fZero_lt_one) h1

theorem fOfNat_pos {n : Nat} (hn : 0 < n) : fLt (fZero : F) (fOfNat n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change fLt fZero (fAdd fZero fOne)
      rw [fZero_add]
      exact fZero_lt_one
    | succ k' =>
      change fLt fZero (fAdd (fOfNat (k' + 1)) fOne)
      exact fAdd_pos (ih (Nat.succ_pos k')) fZero_lt_one

theorem fOfNat_add (m n : Nat) : (fOfNat (m + n) : F) = fAdd (fOfNat m) (fOfNat n) := by
  induction n with
  | zero => simp [fOfNat, fAdd_zero]
  | succ n ih =>
    change fAdd (fOfNat (m + n)) fOne = fAdd (fOfNat m) (fAdd (fOfNat n) fOne)
    rw [ih, fAdd_assoc]

theorem fOfNat_mul (m n : Nat) : (fOfNat (m * n) : F) = fMul (fOfNat m) (fOfNat n) := by
  induction n with
  | zero => simp [fOfNat, fMul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, fOfNat_add, ih]
    change fAdd (fMul (fOfNat m) (fOfNat n)) (fOfNat m) = fMul (fOfNat m) (fAdd (fOfNat n) fOne)
    rw [fLeft_distrib, fMul_one]

/-- Finite sum over `Fin n` in `OrdField F`. -/
def fSumAux {n : Nat} (g : Fin n → F) : (m : Nat) → m ≤ n → F
  | 0, _ => fZero
  | m + 1, hm => fAdd (fSumAux g m (Nat.le_of_succ_le hm)) (g ⟨m, hm⟩)

def fSum {n : Nat} (g : Fin n → F) : F := fSumAux g n (Nat.le_refl n)

theorem fSumAux_add {n : Nat} (g h : Fin n → F) (m : Nat) (hm : m ≤ n) :
    fSumAux (fun i => fAdd (g i) (h i)) m hm = fAdd (fSumAux g m hm) (fSumAux h m hm) := by
  induction m with
  | zero => simp [fSumAux, fAdd_zero]
  | succ m ih =>
    unfold fSumAux
    rw [ih (Nat.le_of_succ_le hm)]
    rw [fAdd_assoc, ← fAdd_assoc (fSumAux h m _),
        fAdd_comm (fSumAux h m _) (g ⟨m, hm⟩), fAdd_assoc (g ⟨m, hm⟩),
        ← fAdd_assoc]

theorem fSum_add {n : Nat} (g h : Fin n → F) :
    fSum (fun i => fAdd (g i) (h i)) = fAdd (fSum g) (fSum h) :=
  fSumAux_add g h n (Nat.le_refl n)

theorem fSumAux_smul {n : Nat} (c : F) (g : Fin n → F) (m : Nat) (hm : m ≤ n) :
    fSumAux (fun i => fMul c (g i)) m hm = fMul c (fSumAux g m hm) := by
  induction m with
  | zero => simp [fSumAux, fMul_zero]
  | succ m ih =>
    unfold fSumAux
    rw [ih (Nat.le_of_succ_le hm), fLeft_distrib]

theorem fSum_smul {n : Nat} (c : F) (g : Fin n → F) :
    fSum (fun i => fMul c (g i)) = fMul c (fSum g) :=
  fSumAux_smul c g n (Nat.le_refl n)

theorem fSumAux_const {n : Nat} (c : F) (m : Nat) (hm : m ≤ n) :
    fSumAux (fun _ : Fin n => c) m hm = fMul (fOfNat m) c := by
  induction m with
  | zero => simp [fSumAux, fOfNat, fZero_mul]
  | succ m ih =>
    unfold fSumAux
    rw [ih (Nat.le_of_succ_le hm)]
    change fAdd (fMul (fOfNat m) c) c = fMul (fAdd (fOfNat m) fOne) c
    rw [fRight_distrib, fOne_mul]

theorem fSum_const {n : Nat} (c : F) :
    fSum (fun _ : Fin n => c) = fMul (fOfNat n) c :=
  fSumAux_const c n (Nat.le_refl n)

theorem fSumAux_congr {n : Nat} {g h : Fin n → F} (m : Nat) (hm : m ≤ n)
    (heq : ∀ i : Fin n, i.val < m → g i = h i) :
    fSumAux g m hm = fSumAux h m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold fSumAux
    rw [ih (Nat.le_of_succ_le hm) (fun i hi => heq i (Nat.lt_succ_of_lt hi)),
        heq ⟨m, hm⟩ (Nat.lt_succ_self m)]

theorem fSum_congr {n : Nat} {g h : Fin n → F} (heq : ∀ i, g i = h i) :
    fSum g = fSum h :=
  fSumAux_congr n (Nat.le_refl n) (fun i _ => heq i)

theorem fSumAux_nonneg {n : Nat} (g : Fin n → F) (m : Nat) (hm : m ≤ n)
    (hnn : ∀ i : Fin n, i.val < m → fLe fZero (g i)) :
    fLe fZero (fSumAux g m hm) := by
  induction m with
  | zero => exact fLe_refl fZero
  | succ m ih =>
    unfold fSumAux
    exact fAdd_nonneg (ih (Nat.le_of_succ_le hm) (fun i hi => hnn i (Nat.lt_succ_of_lt hi)))
      (hnn ⟨m, hm⟩ (Nat.lt_succ_self m))

theorem fSum_nonneg {n : Nat} (g : Fin n → F) (hnn : ∀ i, fLe fZero (g i)) :
    fLe fZero (fSum g) :=
  fSumAux_nonneg g n (Nat.le_refl n) (fun i _ => hnn i)

theorem fSumAux_neg_of_neg_witness {n : Nat} (g : Fin n → F) (m : Nat) (hm : m ≤ n)
    (hle : ∀ i : Fin n, i.val < m → fLe (g i) fZero)
    (i0 : Fin n) (hi0 : i0.val < m) (hlt : fLt (g i0) fZero) :
    fLt (fSumAux g m hm) fZero := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold fSumAux
    by_cases hlt_m : i0.val < m
    · have h1 := ih (Nat.le_of_succ_le hm) (fun i hi => hle i (Nat.lt_succ_of_lt hi)) hlt_m
      have h2 := hle ⟨m, hm⟩ (Nat.lt_succ_self m)
      have h3 := fAdd_lt_add_of_le_of_lt h2 h1
      rw [fZero_add, fAdd_comm] at h3
      exact h3
    · have hEq : i0 = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      subst hEq
      have h1 : fLe (fSumAux g m (Nat.le_of_succ_le hm)) fZero := by
        have hneg : fLe fZero (fSumAux (fun i => fNeg (g i)) m (Nat.le_of_succ_le hm)) :=
          fSumAux_nonneg _ m _ (fun i hi => by
            have := fNeg_le_neg (hle i (Nat.lt_succ_of_lt hi))
            rwa [fNeg_zero] at this)
        have hsumNeg : ∀ (k : Nat) (hk : k ≤ n),
            fSumAux (fun i => fNeg (g i)) k hk = fNeg (fSumAux g k hk) := by
          intro k hk
          induction k with
          | zero => simp [fSumAux, fNeg_zero]
          | succ k ihk =>
            unfold fSumAux
            rw [ihk (Nat.le_of_succ_le hk), fNeg_add_distrib]
        rw [hsumNeg] at hneg
        have := fNeg_le_neg hneg
        rwa [fNeg_neg, fNeg_zero] at this
      have h3 := fAdd_lt_add_of_le_of_lt h1 hlt
      rwa [fZero_add] at h3

theorem fSum_lt_zero {n : Nat} (g : Fin n → F) (hle : ∀ i, fLe (g i) fZero)
    (i0 : Fin n) (hlt : fLt (g i0) fZero) : fLt (fSum g) fZero :=
  fSumAux_neg_of_neg_witness g n (Nat.le_refl n) (fun i _ => hle i) i0 i0.isLt hlt

theorem fSumAux_single {n : Nat} (i0 : Fin n) (val : F) (m : Nat) (hm : m ≤ n) :
    fSumAux (fun i : Fin n => if i = i0 then val else fZero) m hm =
    if i0.val < m then val else fZero := by
  induction m with
  | zero => simp [fSumAux]
  | succ m ih =>
    unfold fSumAux
    rw [ih (Nat.le_of_succ_le hm)]
    by_cases hlt : i0.val < m
    · have hlt2 : i0.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hlt, hlt2, hne, ↓reduceIte, fAdd_zero]
    · by_cases heq : i0.val = m
      · have hlt2 : i0.val < m + 1 := by omega
        have hEq : (⟨m, hm⟩ : Fin n) = i0 := Fin.ext (by dsimp; omega)
        simp only [hlt, hlt2, hEq, ↓reduceIte, fZero_add]
      · have hlt2 : ¬ (i0.val < m + 1) := by omega
        have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hlt, hlt2, hne, ↓reduceIte, fAdd_zero]

theorem fSum_single {n : Nat} (i0 : Fin n) (val : F) :
    fSum (fun i : Fin n => if i = i0 then val else fZero) = val := by
  unfold fSum
  rw [fSumAux_single, ite_eq_left_iff.mpr (fun h => (h i0.isLt).elim)]

/-- Complexification `Cx F = F[i]` of a linearly ordered field `F`. -/
structure Cx (F : Type) where
  re : F
  im : F

def cxZero : Cx F := ⟨fZero, fZero⟩
def cxOne : Cx F := ⟨fOne, fZero⟩
def cxReal (a : F) : Cx F := ⟨a, fZero⟩
def cxAdd (z w : Cx F) : Cx F := ⟨fAdd z.re w.re, fAdd z.im w.im⟩
def cxNeg (z : Cx F) : Cx F := ⟨fNeg z.re, fNeg z.im⟩
def cxSub (z w : Cx F) : Cx F := cxAdd z (cxNeg w)
def cxMul (z w : Cx F) : Cx F :=
  ⟨fSub (fMul z.re w.re) (fMul z.im w.im), fAdd (fMul z.re w.im) (fMul z.im w.re)⟩
def cxConj (z : Cx F) : Cx F := ⟨z.re, fNeg z.im⟩
def cxScale (a : F) (z : Cx F) : Cx F := ⟨fMul a z.re, fMul a z.im⟩
def cxNormSq (z : Cx F) : F := fAdd (fMul z.re z.re) (fMul z.im z.im)

def cxPow (z : Cx F) : Nat → Cx F
  | 0 => cxOne
  | k + 1 => cxMul (cxPow z k) z

omit [OrdField F] in
theorem cxExt {z w : Cx F} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

theorem cxAdd_comm (z w : Cx F) : cxAdd z w = cxAdd w z :=
  cxExt (fAdd_comm _ _) (fAdd_comm _ _)

theorem cxAdd_assoc (a b c : Cx F) : cxAdd (cxAdd a b) c = cxAdd a (cxAdd b c) :=
  cxExt (fAdd_assoc _ _ _) (fAdd_assoc _ _ _)

theorem cxZero_add (z : Cx F) : cxAdd cxZero z = z :=
  cxExt (fZero_add _) (fZero_add _)

theorem cxAdd_zero (z : Cx F) : cxAdd z cxZero = z :=
  cxExt (fAdd_zero _) (fAdd_zero _)

theorem cxAdd_neg (z : Cx F) : cxAdd z (cxNeg z) = cxZero :=
  cxExt (fAdd_neg _) (fAdd_neg _)

theorem cxNeg_add (z : Cx F) : cxAdd (cxNeg z) z = cxZero :=
  cxExt (fNeg_add _) (fNeg_add _)

theorem cxMul_comm (z w : Cx F) : cxMul z w = cxMul w z := by
  apply cxExt
  · simp only [cxMul, fSub]
    rw [fMul_comm z.re w.re, fMul_comm z.im w.im]
  · simp only [cxMul]
    rw [fMul_comm z.re w.im, fMul_comm z.im w.re, fAdd_comm]

theorem cxOne_mul (z : Cx F) : cxMul cxOne z = z := by
  apply cxExt
  · simp only [cxMul, cxOne, fSub, fOne_mul, fZero_mul, fNeg_zero, fAdd_zero]
  · simp only [cxMul, cxOne, fOne_mul, fZero_mul, fAdd_zero]

theorem cxMul_one (z : Cx F) : cxMul z cxOne = z := by
  rw [cxMul_comm]; exact cxOne_mul z

theorem cxZero_mul (z : Cx F) : cxMul cxZero z = cxZero := by
  apply cxExt
  · simp only [cxMul, cxZero, fSub, fZero_mul, fNeg_zero, fAdd_zero]
  · simp only [cxMul, cxZero, fZero_mul, fAdd_zero]

theorem cxMul_zero (z : Cx F) : cxMul z cxZero = cxZero := by
  rw [cxMul_comm]; exact cxZero_mul z

theorem cxLeft_distrib (a b c : Cx F) :
    cxMul a (cxAdd b c) = cxAdd (cxMul a b) (cxMul a c) := by
  apply cxExt
  · simp only [cxMul, cxAdd, fSub]
    rw [fLeft_distrib, fLeft_distrib]
    rw [fNeg_add_distrib]
    rw [fAdd_assoc, ← fAdd_assoc (fMul a.re c.re),
        fAdd_comm (fMul a.re c.re) (fNeg (fMul a.im b.im)),
        fAdd_assoc (fNeg (fMul a.im b.im)), ← fAdd_assoc]
  · simp only [cxMul, cxAdd]
    rw [fLeft_distrib, fLeft_distrib]
    rw [fAdd_assoc, ← fAdd_assoc (fMul a.re c.im),
        fAdd_comm (fMul a.re c.im) (fMul a.im b.re),
        fAdd_assoc (fMul a.im b.re), ← fAdd_assoc]

theorem cxRight_distrib (a b c : Cx F) :
    cxMul (cxAdd a b) c = cxAdd (cxMul a c) (cxMul b c) := by
  rw [cxMul_comm, cxLeft_distrib, cxMul_comm c a, cxMul_comm c b]

theorem cxMul_assoc (a b c : Cx F) : cxMul (cxMul a b) c = cxMul a (cxMul b c) := by
  have h4add : ∀ x y z w : F,
      fAdd (fAdd x y) (fAdd z w) = fAdd (fAdd x z) (fAdd y w) := by
    intro x y z w
    rw [fAdd_assoc, ← fAdd_assoc y z w, fAdd_comm y z,
        fAdd_assoc z y w, ← fAdd_assoc]
  apply cxExt
  · simp only [cxMul, fSub]
    rw [fRight_distrib, fRight_distrib, fLeft_distrib, fLeft_distrib]
    rw [fNeg_mul, fNeg_add_distrib, fMul_neg, fNeg_add_distrib]
    rw [fMul_assoc, fMul_assoc, fMul_assoc, fMul_assoc]
    rw [h4add]
    congr 1
    rw [fAdd_comm]
  · simp only [cxMul, fSub]
    rw [fRight_distrib, fRight_distrib, fLeft_distrib, fLeft_distrib]
    rw [fNeg_mul, fMul_neg]
    rw [fMul_assoc, fMul_assoc, fMul_assoc, fMul_assoc]
    rw [h4add]
    congr 1
    rw [fAdd_comm]

theorem cxMul_neg (a b : Cx F) : cxMul a (cxNeg b) = cxNeg (cxMul a b) := by
  apply cxExt
  · simp only [cxMul, cxNeg, fSub, fMul_neg, fNeg_add_distrib]
  · simp only [cxMul, cxNeg, fMul_neg, fNeg_add_distrib]

theorem cxNeg_mul (a b : Cx F) : cxMul (cxNeg a) b = cxNeg (cxMul a b) := by
  rw [cxMul_comm, cxMul_neg, cxMul_comm]

theorem cxConj_conj (z : Cx F) : cxConj (cxConj z) = z :=
  cxExt rfl (fNeg_neg _)

theorem cxConj_add (z w : Cx F) : cxConj (cxAdd z w) = cxAdd (cxConj z) (cxConj w) :=
  cxExt rfl (fNeg_add_distrib _ _)

theorem cxConj_neg (z : Cx F) : cxConj (cxNeg z) = cxNeg (cxConj z) :=
  cxExt rfl rfl

theorem cxConj_mul (z w : Cx F) : cxConj (cxMul z w) = cxMul (cxConj z) (cxConj w) := by
  apply cxExt
  · simp only [cxConj, cxMul, fSub, fNeg_mul_neg]
  · simp only [cxConj, cxMul, fNeg_add_distrib, fMul_neg, fNeg_mul]

theorem cxMul_conj (z : Cx F) : cxMul z (cxConj z) = cxReal (cxNormSq z) := by
  apply cxExt
  · simp only [cxMul, cxConj, cxReal, cxNormSq, fSub, fMul_neg, fNeg_neg]
  · simp only [cxMul, cxConj, cxReal, fMul_neg, fMul_comm z.im z.re]
    exact fNeg_add _

theorem cxNormSq_nonneg (z : Cx F) : fLe fZero (cxNormSq z) :=
  fAdd_nonneg (fSq_nonneg z.re) (fSq_nonneg z.im)

theorem cxScale_eq_mul (a : F) (z : Cx F) : cxScale a z = cxMul (cxReal a) z := by
  apply cxExt
  · simp only [cxScale, cxMul, cxReal, fSub, fZero_mul, fNeg_zero, fAdd_zero]
  · simp only [cxScale, cxMul, cxReal, fZero_mul, fAdd_zero]

theorem cxReal_add (a b : F) : cxReal (fAdd a b) = cxAdd (cxReal a) (cxReal b) :=
  cxExt rfl (fAdd_zero fZero).symm

theorem cxReal_mul (a b : F) : cxReal (fMul a b) = cxMul (cxReal a) (cxReal b) := by
  rw [← cxScale_eq_mul]; exact cxExt rfl (fMul_zero a).symm

theorem cxPow_add (z : Cx F) (m n : Nat) : cxPow z (m + n) = cxMul (cxPow z m) (cxPow z n) := by
  induction n with
  | zero => simp [cxPow, cxMul_one]
  | succ n ih =>
    change cxMul (cxPow z (m + n)) z = cxMul (cxPow z m) (cxMul (cxPow z n) z)
    rw [ih, cxMul_assoc]

theorem cxPow_mul (z : Cx F) (m n : Nat) : cxPow z (m * n) = cxPow (cxPow z m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, cxPow_add, ih]; rfl

theorem cxPow_unit (z : Cx F) (hz : cxMul z (cxConj z) = cxOne) (k : Nat) :
    cxMul (cxPow z k) (cxConj (cxPow z k)) = cxOne := by
  induction k with
  | zero =>
    apply cxExt
    · simp only [cxPow, cxMul, cxConj, cxOne, fSub, fOne_mul, fNeg_zero, fZero_mul, fAdd_zero]
    · simp only [cxPow, cxMul, cxConj, cxOne, fNeg_zero, fMul_zero, fZero_mul, fAdd_zero]
  | succ k ih =>
    unfold cxPow
    rw [cxConj_mul]
    calc cxMul (cxMul (cxPow z k) z) (cxMul (cxConj (cxPow z k)) (cxConj z))
        = cxMul (cxMul (cxPow z k) (cxConj (cxPow z k))) (cxMul z (cxConj z)) := by
          rw [cxMul_assoc, ← cxMul_assoc z, cxMul_comm z (cxConj (cxPow z k)),
              cxMul_assoc (cxConj (cxPow z k)), ← cxMul_assoc]
      _ = cxMul cxOne cxOne := by rw [ih, hz]
      _ = cxOne := cxOne_mul cxOne

/-- **Theorem 4 (`re_pow_unit_bounds`) — Ordered-Field Unit-Circle Bound**:
    For EVERY linearly ordered field `F`, EVERY unit-modulus `ζ : Cx F` (`ζ * conj ζ = 1`),
    and EVERY `k : Nat`, `-1 ≤ (ζ ^ k).re ≤ 1` (pure ordered-field algebra, zero trigonometry). -/
theorem re_pow_unit_bounds (ζ : Cx F) (hunit : cxMul ζ (cxConj ζ) = cxOne) (k : Nat) :
    fLe (fNeg fOne) (cxPow ζ k).re ∧ fLe (cxPow ζ k).re fOne := by
  have hk := cxPow_unit ζ hunit k
  rw [cxMul_conj] at hk
  have hnorm : cxNormSq (cxPow ζ k) = fOne := congrArg Cx.re hk
  have hre_sq : fLe (fMul (cxPow ζ k).re (cxPow ζ k).re) fOne := by
    have him := fSq_nonneg (cxPow ζ k).im
    have h1 := fAdd_le_add (fLe_refl (fMul (cxPow ζ k).re (cxPow ζ k).re)) him
    rw [fAdd_zero] at h1
    change fLe _ (cxNormSq (cxPow ζ k)) at h1
    rwa [hnorm] at h1
  let x := (cxPow ζ k).re
  constructor
  · apply fLe_of_not_lt
    intro hlt
    -- x < -1 implies 1 < -x, so 1 < (-x)^2 = x^2, contradicting x^2 ≤ 1
    have hnx : fLt fOne (fNeg x) := by
      have := fNeg_lt_neg hlt
      rwa [fNeg_neg] at this
    have hnx_pos : fLt fZero (fNeg x) := OrdField.lt_trans _ _ _ fZero_lt_one hnx
    have h1 : fLt fOne (fMul (fNeg x) (fNeg x)) := by
      have hA := fMul_lt_mul_of_pos_left fZero_lt_one hnx
      rw [fOne_mul] at hA
      have hB := fMul_lt_mul_of_pos_left hnx_pos hnx
      rw [fMul_one] at hB
      exact OrdField.lt_trans _ _ _ hnx hB
    rw [fNeg_mul_neg] at h1
    exact fNot_lt_of_le hre_sq h1
  · apply fLe_of_not_lt
    intro hlt
    have hx_pos : fLt fZero x := OrdField.lt_trans _ _ _ fZero_lt_one hlt
    have hB := fMul_lt_mul_of_pos_left hx_pos hlt
    rw [fMul_one] at hB
    exact fNot_lt_of_le hre_sq (OrdField.lt_trans _ _ _ hlt hB)

/-- Finite sum over `Fin n` in `Cx F`. -/
def cxSumAux {n : Nat} (g : Fin n → Cx F) : (m : Nat) → m ≤ n → Cx F
  | 0, _ => cxZero
  | m + 1, hm => cxAdd (cxSumAux g m (Nat.le_of_succ_le hm)) (g ⟨m, hm⟩)

def cxSum {n : Nat} (g : Fin n → Cx F) : Cx F := cxSumAux g n (Nat.le_refl n)

theorem cxSumAux_re {n : Nat} (g : Fin n → Cx F) (m : Nat) (hm : m ≤ n) :
    (cxSumAux g m hm).re = fSumAux (fun i => (g i).re) m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold cxSumAux fSumAux
    change fAdd (cxSumAux g m _).re (g ⟨m, hm⟩).re = _
    rw [ih (Nat.le_of_succ_le hm)]

theorem cxSum_re {n : Nat} (g : Fin n → Cx F) : (cxSum g).re = fSum (fun i => (g i).re) :=
  cxSumAux_re g n (Nat.le_refl n)

theorem cxSumAux_add {n : Nat} (g h : Fin n → Cx F) (m : Nat) (hm : m ≤ n) :
    cxSumAux (fun i => cxAdd (g i) (h i)) m hm = cxAdd (cxSumAux g m hm) (cxSumAux h m hm) := by
  induction m with
  | zero => simp [cxSumAux, cxAdd_zero]
  | succ m ih =>
    unfold cxSumAux
    rw [ih (Nat.le_of_succ_le hm)]
    rw [cxAdd_assoc, ← cxAdd_assoc (cxSumAux h m _), cxAdd_comm (cxSumAux h m _) (g ⟨m, hm⟩),
        cxAdd_assoc (g ⟨m, hm⟩), ← cxAdd_assoc]

theorem cxSum_add {n : Nat} (g h : Fin n → Cx F) :
    cxSum (fun i => cxAdd (g i) (h i)) = cxAdd (cxSum g) (cxSum h) :=
  cxSumAux_add g h n (Nat.le_refl n)

theorem cxSumAux_mul_left {n : Nat} (c : Cx F) (g : Fin n → Cx F) (m : Nat) (hm : m ≤ n) :
    cxSumAux (fun i => cxMul c (g i)) m hm = cxMul c (cxSumAux g m hm) := by
  induction m with
  | zero => simp [cxSumAux, cxMul_zero]
  | succ m ih =>
    unfold cxSumAux
    rw [ih (Nat.le_of_succ_le hm), cxLeft_distrib]

theorem cxSum_mul_left {n : Nat} (c : Cx F) (g : Fin n → Cx F) :
    cxSum (fun i => cxMul c (g i)) = cxMul c (cxSum g) :=
  cxSumAux_mul_left c g n (Nat.le_refl n)

theorem cxSum_mul_right {n : Nat} (g : Fin n → Cx F) (c : Cx F) :
    cxSum (fun i => cxMul (g i) c) = cxMul (cxSum g) c := by
  have h1 : (fun i => cxMul (g i) c) = (fun i => cxMul c (g i)) := funext fun i => cxMul_comm _ _
  rw [h1, cxSum_mul_left, cxMul_comm]

theorem cxSumAux_congr {n : Nat} {g h : Fin n → Cx F} (m : Nat) (hm : m ≤ n)
    (heq : ∀ i : Fin n, i.val < m → g i = h i) :
    cxSumAux g m hm = cxSumAux h m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold cxSumAux
    rw [ih (Nat.le_of_succ_le hm) (fun i hi => heq i (Nat.lt_succ_of_lt hi)),
        heq ⟨m, hm⟩ (Nat.lt_succ_self m)]

theorem cxSum_congr {n : Nat} {g h : Fin n → Cx F} (heq : ∀ i, g i = h i) :
    cxSum g = cxSum h :=
  cxSumAux_congr n (Nat.le_refl n) (fun i _ => heq i)

theorem cxSumAux_zero {n : Nat} (m : Nat) (hm : m ≤ n) :
    cxSumAux (fun _ : Fin n => (cxZero : Cx F)) m hm = cxZero := by
  induction m with
  | zero => rfl
  | succ m ih => unfold cxSumAux; rw [ih (Nat.le_of_succ_le hm), cxAdd_zero]

theorem cxSum_zero {n : Nat} : cxSum (fun _ : Fin n => (cxZero : Cx F)) = cxZero :=
  cxSumAux_zero n (Nat.le_refl n)

theorem cxSumAux_single {n : Nat} (i0 : Fin n) (val : Cx F) (m : Nat) (hm : m ≤ n) :
    cxSumAux (fun i : Fin n => if i = i0 then val else cxZero) m hm =
    if i0.val < m then val else cxZero := by
  induction m with
  | zero => simp [cxSumAux]
  | succ m ih =>
    unfold cxSumAux
    rw [ih (Nat.le_of_succ_le hm)]
    by_cases hlt : i0.val < m
    · have hlt2 : i0.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hlt, hlt2, hne, ↓reduceIte, cxAdd_zero]
    · by_cases heq : i0.val = m
      · have hlt2 : i0.val < m + 1 := by omega
        have hEq : (⟨m, hm⟩ : Fin n) = i0 := Fin.ext (by dsimp; omega)
        simp only [hlt, hlt2, hEq, ↓reduceIte, cxZero_add]
      · have hlt2 : ¬ (i0.val < m + 1) := by omega
        have hne : (⟨m, hm⟩ : Fin n) ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hlt, hlt2, hne, ↓reduceIte, cxAdd_zero]

theorem cxSum_single {n : Nat} (i0 : Fin n) (val : Cx F) :
    cxSum (fun i : Fin n => if i = i0 then val else cxZero) = val := by
  unfold cxSum
  rw [cxSumAux_single, ite_eq_left_iff.mpr (fun h => (h i0.isLt).elim)]

theorem cxSum_const {n : Nat} (c : Cx F) :
    cxSum (fun _ : Fin n => c) = cxMul (cxReal (fOfNat n)) c := by
  have h : ∀ (m : Nat) (hm : m ≤ n),
      cxSumAux (fun _ : Fin n => c) m hm = cxMul (cxReal (fOfNat m)) c := by
    intro m hm
    induction m with
    | zero => change cxZero = cxMul cxZero c; exact (cxZero_mul c).symm
    | succ m ih =>
      unfold cxSumAux
      rw [ih (Nat.le_of_succ_le hm)]
      change cxAdd (cxMul (cxReal (fOfNat m)) c) c = cxMul (cxReal (fAdd (fOfNat m) fOne)) c
      rw [cxReal_add, cxRight_distrib, show cxReal fOne = cxOne from rfl, cxOne_mul]
  exact h n (Nat.le_refl n)

theorem cxSum_swap {m n : Nat} (g : Fin m → Fin n → Cx F) :
    cxSum (fun i => cxSum (fun j => g i j)) = cxSum (fun j => cxSum (fun i => g i j)) := by
  have h : ∀ (k : Nat) (hk : k ≤ m),
      cxSumAux (fun i => cxSum (fun j => g i j)) k hk =
      cxSum (fun j => cxSumAux (fun i => g i j) k hk) := by
    intro k hk
    induction k with
    | zero =>
      simp only [cxSumAux]
      symm
      exact cxSum_zero
    | succ k ih =>
      unfold cxSumAux
      rw [ih (Nat.le_of_succ_le hk), ← cxSum_add]
  exact h m (Nat.le_refl m)

/-- Reindex a finite sum by any bijection `e : Fin n → Fin n` (with inverse `eInv`). -/
theorem cxSum_bijection {n : Nat} (g : Fin n → Cx F) (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) :
    cxSum (fun i => g (e i)) = cxSum g := by
  calc cxSum (fun i => g (e i))
      = cxSum (fun i => cxSum (fun j => if j = e i then g j else cxZero)) := by
          apply cxSum_congr; intro i
          have h1 : (fun j => if j = e i then g j else cxZero) = (fun j => if j = e i then g (e i) else cxZero) :=
            funext fun j => by by_cases h : j = e i <;> simp [h]
          rw [h1]; exact (cxSum_single (e i) (g (e i))).symm
    _ = cxSum (fun j => cxSum (fun i => if j = e i then g j else cxZero)) := cxSum_swap _
    _ = cxSum (fun j => cxSum (fun i => if i = eInv j then g j else cxZero)) := by
          apply cxSum_congr; intro j; apply cxSum_congr; intro i
          by_cases h : i = eInv j
          · subst h; rw [hr j]; simp
          · have hne : j ≠ e i := fun hje => h (by rw [hje, hl i])
            simp [h, hne]
    _ = cxSum g := by
          apply cxSum_congr; intro j; exact cxSum_single (eInv j) (g j)

theorem cxSum_conj {n : Nat} (g : Fin n → Cx F) :
    cxConj (cxSum g) = cxSum (fun i => cxConj (g i)) := by
  have h : ∀ (m : Nat) (hm : m ≤ n),
      cxConj (cxSumAux g m hm) = cxSumAux (fun i => cxConj (g i)) m hm := by
    intro m hm
    induction m with
    | zero => exact cxExt rfl fNeg_zero
    | succ m ih =>
      unfold cxSumAux
      rw [cxConj_add, ih (Nat.le_of_succ_le hm)]
  exact h n (Nat.le_refl n)

/-- Split off one element `i0` from a finite sum `cxSum g`. -/
theorem cxSum_split_one {n : Nat} (g : Fin n → Cx F) (i0 : Fin n) :
    cxSum g = cxAdd (g i0) (cxSum (fun i => if i = i0 then cxZero else g i)) := by
  calc cxSum g
      = cxSum (fun i => cxAdd (if i = i0 then g i0 else cxZero)
                              (if i = i0 then cxZero else g i)) := by
          apply cxSum_congr; intro i
          by_cases h : i = i0
          · subst h; simp [cxAdd_zero]
          · simp [h, cxZero_add]
    _ = cxAdd (cxSum (fun i => if i = i0 then g i0 else cxZero))
              (cxSum (fun i => if i = i0 then cxZero else g i)) := cxSum_add _ _
    _ = cxAdd (g i0) (cxSum (fun i => if i = i0 then cxZero else g i)) := by
          rw [cxSum_single]

/-! ## Section 2: Odd Primes, Modular Arithmetic, Primitive Roots of Unity, and AG(2, p) -/

/-- Textbook definition of an odd prime `p`. -/
def IsOddPrime (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ d : Nat, 1 < d → d < p → p % d ≠ 0

theorem oddPrime_five : IsOddPrime 5 := by
  refine ⟨by omega, by omega, ?_⟩
  intro d h1 h2
  have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- Modular inverse of `2` modulo odd `p`: `(p + 1) / 2`. -/
def inv2 (p : Nat) : Nat := (p + 1) / 2

theorem two_mul_inv2_mod {p : Nat} (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    (2 * inv2 p) % p = 1 := by
  unfold inv2
  have hEq : 2 * ((p + 1) / 2) = p + 1 := by omega
  rw [hEq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

/-- Elementary modular inverse existence for any odd prime `p` (via Fermat / finite search).
    For any `a ∈ {1, ..., p - 1}`, `a ↦ (a * b) % p` is injective on `Fin p`, hence surjective. -/
theorem mod_mul_eq_zero_of_prime {p : Nat} (hp : IsOddPrime p) {a b : Nat}
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) :
    (a * b) % p ≠ 0 := by
  -- Strong induction on `a` (Euclidean descent: if `p ∣ a * b`, consider `p % a`)
  have hdesc : ∀ a : Nat, 0 < a → a < p → ∀ b : Nat, 0 < b → b < p → (a * b) % p ≠ 0 := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro ha0 hap b hb0 hbp hdiv
      by_cases ha1 : a = 1
      · subst ha1
        rw [Nat.one_mul, Nat.mod_eq_of_lt hbp] at hdiv
        omega
      · have hmod_ne : p % a ≠ 0 := hp.2.2 a (by omega) hap
        have hmod_pos : 0 < p % a := by omega
        have hmod_lt : p % a < a := Nat.mod_lt p ha0
        have hdiv' : ((p % a) * b) % p = 0 := by
          have hq : p = a * (p / a) + p % a := (Nat.div_add_mod p a).symm
          have hmul : (p % a) * b + (a * b) * (p / a) = p * b := by
            have h1 : (a * (p / a) + p % a) * b = p * b := by rw [← hq]
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (p / a) b, ← Nat.mul_assoc] at h1
            omega
          have h1 : ((p % a) * b + (a * b) * (p / a)) % p = 0 := by
            rw [hmul, Nat.mul_mod_right]
          rw [Nat.add_mod, Nat.mul_mod (a * b), hdiv, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at h1
          exact h1
        exact ih (p % a) hmod_lt hmod_pos (Nat.lt_trans hmod_lt hap) b hb0 hbp hdiv'
  exact hdesc a ha0 hap b hb0 hbp

theorem mod_mul_inj_of_prime {p : Nat} (hp : IsOddPrime p) {c : Nat}
    (hc0 : 0 < c) (hcp : c < p) (x y : Fin p)
    (h : (c * x.val) % p = (c * y.val) % p) : x = y := by
  apply Fin.ext
  by_cases hxy : x.val = y.val
  · exact hxy
  · exfalso
    by_cases hlt : x.val < y.val
    · have hd0 : 0 < y.val - x.val := by omega
      have hdp : y.val - x.val < p := by omega
      have hdiv : (c * (y.val - x.val)) % p = 0 := by
        have heq : c * x.val + c * (y.val - x.val) = c * y.val := by
          rw [← Nat.mul_add]; congr 1; omega
        have h1 : (c * x.val + c * (y.val - x.val)) % p = (c * x.val) % p := by
          rw [heq, h]
        have h2 : (c * x.val % p + c * (y.val - x.val) % p) % p = c * x.val % p := by
          rwa [Nat.add_mod] at h1
        have hlt1 := Nat.mod_lt (c * x.val) (by omega : 0 < p)
        have hlt2 := Nat.mod_lt (c * (y.val - x.val)) (by omega : 0 < p)
        by_cases hsum : c * x.val % p + c * (y.val - x.val) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub : (c * x.val % p + c * (y.val - x.val) % p) % p =
              c * x.val % p + c * (y.val - x.val) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at h2; omega
      exact mod_mul_eq_zero_of_prime hp hc0 hcp hd0 hdp hdiv
    · have hd0 : 0 < x.val - y.val := by omega
      have hdp : x.val - y.val < p := by omega
      have hdiv : (c * (x.val - y.val)) % p = 0 := by
        have heq : c * y.val + c * (x.val - y.val) = c * x.val := by
          rw [← Nat.mul_add]; congr 1; omega
        have h1 : (c * y.val + c * (x.val - y.val)) % p = (c * y.val) % p := by
          rw [heq, h]
        have h2 : (c * y.val % p + c * (x.val - y.val) % p) % p = c * y.val % p := by
          rwa [Nat.add_mod] at h1
        have hlt1 := Nat.mod_lt (c * y.val) (by omega : 0 < p)
        have hlt2 := Nat.mod_lt (c * (x.val - y.val)) (by omega : 0 < p)
        by_cases hsum : c * y.val % p + c * (x.val - y.val) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub : (c * y.val % p + c * (x.val - y.val) % p) % p =
              c * y.val % p + c * (x.val - y.val) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at h2; omega
      exact mod_mul_eq_zero_of_prime hp hc0 hcp hd0 hdp hdiv

/-- Existence of a modular inverse for every nonzero `c : Fin p` (prime `p`), via finite search. -/
def modInv (p c : Nat) : Nat :=
  match (List.finRange p).find? (fun b => decide ((c * b.val) % p = 1)) with
  | some b => b.val
  | none => 0

/-- Pigeonhole surjectivity: any injection `f : Fin n → Fin n` is surjective. -/
theorem surj_of_inj_fin {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y : Fin n, f x = f y → x = y) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  -- Proof by induction on `n`: if `y` is missed, `f` injects `Fin n` into `Fin (n - 1)`
  have hle : ∀ {a b : Nat} (g : Fin a → Fin b),
      (∀ x y, g x = g y → x = y) → a ≤ b := by
    intro a b
    induction b generalizing a with
    | zero =>
      intro g _; cases a with | zero => exact Nat.le_refl 0 | succ a' => exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ a'⟩)
    | succ b ih =>
      intro g hginj
      cases a with
      | zero => exact Nat.zero_le _
      | succ a' =>
        let last : Fin (a' + 1) := ⟨a', Nat.lt_succ_self a'⟩
        let g' : Fin a' → Fin b := fun x =>
          let gx := g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          if hlt : gx.val < b then ⟨gx.val, hlt⟩
          else
            let gl := g last
            if hgl : gl.val < b then ⟨gl.val, hgl⟩ else ⟨0, by
              exfalso
              have hxlt := x.isLt
              have heq := hginj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext (by omega))
              have hv := congrArg Fin.val heq; dsimp [last] at hv; omega⟩
        have hginj' : ∀ x y : Fin a', g' x = g' y → x = y := by
          intro x y hxy
          have hv := congrArg Fin.val hxy
          dsimp [g'] at hv
          by_cases hx : (g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < b <;>
          by_cases hy : (g ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < b
          · simp only [hx, hy, ↓reduceDIte] at hv
            exact Fin.ext (by simpa using congrArg Fin.val (hginj _ _ (Fin.ext hv)))
          · exfalso
            have hgl : (g last).val < b := by
              by_cases h0 : (g last).val < b
              · exact h0
              · exfalso
                have hylt := y.isLt
                have heq := hginj ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ last (Fin.ext (by omega))
                have hvv := congrArg Fin.val heq; dsimp [last] at hvv; omega
            simp only [hx, hy, hgl, ↓reduceDIte] at hv
            have hxlt := x.isLt
            have heq := hginj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext hv)
            have hvv := congrArg Fin.val heq; dsimp [last] at hvv; omega
          · exfalso
            have hgl : (g last).val < b := by
              by_cases h0 : (g last).val < b
              · exact h0
              · exfalso
                have hxlt := x.isLt
                have heq := hginj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext (by omega))
                have hvv := congrArg Fin.val heq; dsimp [last] at hvv; omega
            simp only [hx, hy, hgl, ↓reduceDIte] at hv
            have hylt := y.isLt
            have heq := hginj last ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ (Fin.ext hv)
            have hvv := congrArg Fin.val heq; dsimp [last] at hvv; omega
          · have heq := hginj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ (Fin.ext (by omega))
            exact Fin.ext (by simpa using congrArg Fin.val heq)
        have := ih g' hginj'
        omega
  intro y
  by_cases hex : ∃ x : Fin n, f x = y
  · exact hex
  · exfalso
    cases n with
    | zero => exact Fin.elim0 y
    | succ n' =>
      let g : Fin (n' + 1) → Fin n' := fun x =>
        if hlt : (f x).val < y.val then ⟨(f x).val, by omega⟩
        else ⟨(f x).val - 1, by
          have hne : f x ≠ y := fun heq => hex ⟨x, heq⟩
          have hvne : (f x).val ≠ y.val := fun hv => hne (Fin.ext hv)
          have := (f x).isLt
          omega⟩
      have hginj : ∀ x₁ x₂, g x₁ = g x₂ → x₁ = x₂ := by
        intro x₁ x₂ h12
        have hv := congrArg Fin.val h12
        dsimp [g] at hv
        have hne1 : (f x₁).val ≠ y.val := fun h => hex ⟨x₁, Fin.ext h⟩
        have hne2 : (f x₂).val ≠ y.val := fun h => hex ⟨x₂, Fin.ext h⟩
        by_cases h1 : (f x₁).val < y.val <;> by_cases h2 : (f x₂).val < y.val
        · simp only [h1, h2, ↓reduceDIte] at hv; exact hinj x₁ x₂ (Fin.ext hv)
        · simp only [h1, h2, ↓reduceDIte] at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at hv; exact hinj x₁ x₂ (Fin.ext (by omega))
      have hbad := hle g hginj
      omega

theorem modInv_spec {p : Nat} (hp : IsOddPrime p) {c : Nat} (hc0 : 0 < c) (hcp : c < p) :
    modInv p c < p ∧ (c * modInv p c) % p = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  let f : Fin p → Fin p := fun x => ⟨(c * x.val) % p, Nat.mod_lt _ hp0⟩
  have hfinj : ∀ x y, f x = f y → x = y := fun x y hxy =>
    mod_mul_inj_of_prime hp hc0 hcp x y (congrArg Fin.val hxy)
  rcases surj_of_inj_fin f hfinj ⟨1, by have := hp.1; omega⟩ with ⟨b0, hb0⟩
  have hb0_eq : (c * b0.val) % p = 1 := congrArg Fin.val hb0
  unfold modInv
  cases hfind : (List.finRange p).find? (fun b => decide ((c * b.val) % p = 1)) with
  | some b =>
    have hmem := List.find?_some hfind
    simp only [decide_eq_true_eq] at hmem
    exact ⟨b.isLt, hmem⟩
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind b0 (List.mem_finRange b0)
    simp [hb0_eq] at hnone

/-- Primitive `p`-th root of unity in `Cx F = F[i]` with unit modulus `ζ * conj ζ = 1`. -/
structure IsPrimRoot (p : Nat) (ζ : Cx F) : Prop where
  pow_p : cxPow ζ p = cxOne
  unit : cxMul ζ (cxConj ζ) = cxOne
  sum_zero : cxSum (fun k : Fin p => cxPow ζ k.val) = cxZero

theorem cxPow_mod {p : Nat} {ζ : Cx F} (hζ : IsPrimRoot p ζ) (k : Nat) (_hp : 0 < p) :
    cxPow ζ (k % p) = cxPow ζ k := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  have h1 : cxPow ζ (p * (k / p)) = cxOne := by
    rw [cxPow_mul, hζ.pow_p]
    induction (k / p) with
    | zero => rfl
    | succ q ih => unfold cxPow; rw [ih, cxOne_mul]
  calc cxPow ζ (k % p)
      = cxMul cxOne (cxPow ζ (k % p)) := (cxOne_mul _).symm
    _ = cxMul (cxPow ζ (p * (k / p))) (cxPow ζ (k % p)) := by rw [h1]
    _ = cxPow ζ (p * (k / p) + k % p) := (cxPow_add _ _ _).symm
    _ = cxPow ζ k := by rw [← hdiv]

theorem cxConj_primRoot_pow {p : Nat} {ζ : Cx F} (hζ : IsPrimRoot p ζ) (hp : 0 < p) (k : Nat) :
    cxConj (cxPow ζ k) = cxPow ζ ((p - k % p) % p) := by
  have hmul : cxMul (cxPow ζ (k % p)) (cxPow ζ ((p - k % p) % p)) = cxOne := by
    rw [← cxPow_add, ← cxPow_mod hζ _ hp]
    have hlt := Nat.mod_lt k hp
    have hsum : (k % p + (p - k % p) % p) % p = 0 := by
      by_cases hz : k % p = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : p - k % p < p)]
        have : k % p + (p - k % p) = p := by omega
        rw [this, Nat.mod_self]
    rw [hsum]; rfl
  have hunit := cxPow_unit ζ hζ.unit k
  calc cxConj (cxPow ζ k)
      = cxMul cxOne (cxConj (cxPow ζ k)) := (cxOne_mul _).symm
    _ = cxMul (cxMul (cxPow ζ ((p - k % p) % p)) (cxPow ζ (k % p))) (cxConj (cxPow ζ k)) := by
          rw [cxMul_comm (cxPow ζ ((p - k % p) % p)), hmul]
    _ = cxMul (cxPow ζ ((p - k % p) % p)) (cxMul (cxPow ζ k) (cxConj (cxPow ζ k))) := by
          rw [cxMul_assoc, cxPow_mod hζ k hp]
    _ = cxPow ζ ((p - k % p) % p) := by rw [hunit, cxMul_one]

/-- Key character orthogonality: for odd prime `p` and `c % p ≠ 0`, `∑_{r : Fin p} ζ^(c * r) = 0`. -/
theorem cxSum_primRoot_mul_eq_zero {p : Nat} (hp : IsOddPrime p) {ζ : Cx F}
    (hζ : IsPrimRoot p ζ) (c : Nat) (hc : c % p ≠ 0) :
    cxSum (fun r : Fin p => cxPow ζ (c * r.val)) = cxZero := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hc0 : 0 < c % p := by omega
  have hcp : c % p < p := Nat.mod_lt c hp0
  rcases modInv_spec hp hc0 hcp with ⟨hinv_lt, hinv_mul⟩
  let e : Fin p → Fin p := fun r => ⟨((c % p) * r.val) % p, Nat.mod_lt _ hp0⟩
  let eInv : Fin p → Fin p := fun s => ⟨(modInv p (c % p) * s.val) % p, Nat.mod_lt _ hp0⟩
  have hl : ∀ r : Fin p, eInv (e r) = r := by
    intro r
    apply Fin.ext
    dsimp [e, eInv]
    calc (modInv p (c % p) * ((c % p) * r.val % p)) % p
        = (modInv p (c % p) * ((c % p) * r.val)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (((c % p) * modInv p (c % p)) * r.val) % p := by
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm (modInv p (c % p)) (c % p)]
      _ = (((c % p) * modInv p (c % p) % p) * r.val) % p := by
            rw [Nat.mul_mod ((c % p) * modInv p (c % p) % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = (1 * r.val) % p := by rw [hinv_mul]
      _ = r.val := by rw [Nat.one_mul, Nat.mod_eq_of_lt r.isLt]
  have hr : ∀ s : Fin p, e (eInv s) = s := by
    intro s
    apply Fin.ext
    dsimp [e, eInv]
    calc ((c % p) * (modInv p (c % p) * s.val % p)) % p
        = ((c % p) * (modInv p (c % p) * s.val)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod (modInv p (c % p) * s.val), ← Nat.mul_mod]
      _ = (((c % p) * modInv p (c % p)) * s.val) % p := by rw [← Nat.mul_assoc]
      _ = (((c % p) * modInv p (c % p) % p) * s.val) % p := by
            rw [Nat.mul_mod ((c % p) * modInv p (c % p) % p) s.val p, Nat.mod_mod,
                ← Nat.mul_mod ((c % p) * modInv p (c % p)) s.val p]
      _ = (1 * s.val) % p := by rw [hinv_mul]
      _ = s.val := by rw [Nat.one_mul, Nat.mod_eq_of_lt s.isLt]
  calc cxSum (fun r : Fin p => cxPow ζ (c * r.val))
      = cxSum (fun r : Fin p => cxPow ζ (e r).val) := by
          apply cxSum_congr; intro r
          dsimp [e]
          rw [← cxPow_mod hζ (c * r.val) hp0]
          congr 1
          rw [Nat.mul_mod c r.val p, Nat.mul_mod (c % p) r.val p, Nat.mod_mod]
    _ = cxSum (fun s : Fin p => cxPow ζ s.val) := cxSum_bijection (fun s => cxPow ζ s.val) e eInv hl hr
    _ = cxZero := hζ.sum_zero

/-! ## Section 3: Affine Plane AG(2, p), Stabilizer Polytope W_p, and Discrete Wigner Formalism -/

/-- A point in the finite affine plane `AG(2, p) = F_p × F_p`. -/
abbrev Pt (p : Nat) := Fin p × Fin p

/-- Affine lines in `AG(2, p)`: vertical lines `q = c` and sloped lines `r = a * q + b`. -/
inductive AffineLine (p : Nat) where
  | vert (c : Fin p) : AffineLine p
  | slope (a b : Fin p) : AffineLine p

def AffineLine.mem {p : Nat} (ℓ : AffineLine p) (u : Pt p) : Prop :=
  match ℓ with
  | .vert c => u.1 = c
  | .slope a b => u.2.val = (a.val * u.1.val + b.val) % p

/-- Parametrization of the `p` points on an affine line `ℓ`. -/
def AffineLine.pt {p : Nat} (hp : 0 < p) (ℓ : AffineLine p) (t : Fin p) : Pt p :=
  match ℓ with
  | .vert c => (c, t)
  | .slope a b => (t, ⟨(a.val * t.val + b.val) % p, Nat.mod_lt _ hp⟩)

/-- An affine blocking set in `AG(2, p)` intersects every affine line. -/
def IsBlockingSet (p : Nat) (B : Pt p → Bool) : Prop :=
  ∀ ℓ : AffineLine p, ∃ u : Pt p, ℓ.mem u ∧ B u = true

/-- Double sum over `AG(2, p) = Fin p × Fin p` in `F`. -/
def fSumAG {p : Nat} (w : Pt p → F) : F :=
  fSum (fun q : Fin p => fSum (fun r : Fin p => w (q, r)))

/-- Stabilizer dual polytope `W_p`: quasiprobabilities summing to 1 with all affine line sums ≥ 0. -/
def InStabPolytope (p : Nat) (hp : 0 < p) (w : Pt p → F) : Prop :=
  fSumAG w = fOne ∧ ∀ ℓ : AffineLine p, fLe fZero (fSum (fun t : Fin p => w (ℓ.pt hp t)))

/-- Exact cardinality of a Boolean subset of `AG(2, p)`. -/
def cardAG {p : Nat} (B : Pt p → Bool) : Nat :=
  ((List.finRange p).foldl (fun acc q =>
    acc + ((List.finRange p).filter fun r => B (q, r)).length) 0)

/-- Standard two-line Jamison minimal blocking set `{q = 0} ∪ {r = 0}` in `AG(2, p)`. -/
def twoLineSet (p : Nat) : Pt p → Bool :=
  fun u => decide (u.1.val = 0 ∨ u.2.val = 0)

private theorem cardAG_twoLineSet (p : Nat) (hp : 1 ≤ p) :
    cardAG (twoLineSet p) = 2 * p - 1 := by
  have hfold : ∀ (L : List (Fin p)) (acc : Nat),
      L.foldl (fun a q => a + ((List.finRange p).filter fun r => twoLineSet p (q, r)).length) acc =
      acc + (L.map (fun q => ((List.finRange p).filter fun r => twoLineSet p (q, r)).length)).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  unfold cardAG
  rw [hfold, Nat.zero_add]
  have hrow0 : ∀ q : Fin p, q.val = 0 →
      ((List.finRange p).filter fun r => twoLineSet p (q, r)).length = p := by
    intro q hq
    have : ((List.finRange p).filter fun r => twoLineSet p (q, r)) = List.finRange p := by
      rw [List.filter_eq_self]
      intro r _; simp [twoLineSet, hq]
    rw [this, List.length_finRange]
  have hrowN : ∀ q : Fin p, q.val ≠ 0 →
      ((List.finRange p).filter fun r => twoLineSet p (q, r)).length = 1 := by
    intro q hq
    have hfilt : ∀ (L : List (Fin p)),
        (L.filter fun r => twoLineSet p (q, r)) = (L.filter fun r => decide (r.val = 0)) := by
      intro L; congr 1; funext r; simp [twoLineSet, hq]
    rw [hfilt]
    have hrange : ∀ (m : Nat) (hm : m ≤ p),
        ((List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p))).filter
          (fun r => decide (r.val = 0)) =
        if 0 < m then [⟨0, by omega⟩] else [] := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.finRange_succ_last, List.map_append, List.filter_append]
        have hrec := ih (Nat.le_of_succ_le hm)
        have hmap : ((List.finRange m).map Fin.castSucc).map (fun x : Fin (m + 1) => (⟨x.val, by omega⟩ : Fin p)) =
            (List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p)) := by
          rw [List.map_map]; rfl
        rw [hmap, hrec]
        cases m with
        | zero => simp
        | succ m' => simp
    have hfull : (List.finRange p).map (fun x => (⟨x.val, x.isLt⟩ : Fin p)) = List.finRange p := by
      simp
    have h1 := hrange p (Nat.le_refl p)
    rw [hfull] at h1
    rw [h1]
    have hp0 : 0 < p := by omega
    simp only [hp0, ↓reduceIte, List.length_singleton]
  -- Now sum over `List.finRange p` (element 0 gives p, remaining p-1 elements give 1 each)
  have hsum : ∀ (m : Nat) (hm : m ≤ p),
      (((List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p))).map
        (fun q => ((List.finRange p).filter fun r => twoLineSet p (q, r)).length)).sum =
      if m = 0 then 0 else p + (m - 1) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.map_append, List.sum_append]
      have hmap : ((List.finRange m).map Fin.castSucc).map (fun x : Fin (m + 1) => (⟨x.val, by omega⟩ : Fin p)) =
          (List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p)) := by
        rw [List.map_map]; rfl
      rw [hmap, ih (Nat.le_of_succ_le hm)]
      cases m with
      | zero =>
        simp only [List.map_singleton, List.sum_singleton, ↓reduceIte, Nat.zero_add, Fin.val_last]
        rw [hrow0 ⟨0, hm⟩ rfl]
        simp
      | succ m' =>
        simp only [List.map_singleton, List.sum_singleton, Nat.succ_ne_zero, ↓reduceIte, Fin.val_last]
        rw [hrowN ⟨m' + 1, hm⟩ (Nat.succ_ne_zero m')]
        omega
  have hfull : (List.finRange p).map (fun x => (⟨x.val, x.isLt⟩ : Fin p)) = List.finRange p := by
    simp
  have hres := hsum p (Nat.le_refl p)
  rw [hfull] at hres
  rw [hres]
  have hne : p ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  omega

/-- **Theorem 1 (`stab_polytope_achieves_jamison_bound`)**:
    For EVERY odd prime `p` and EVERY `OrdField F`, the explicit rational quasiprobability
    `w(q, r) = 1/p` on `{q=0} ∪ {r=0}` and `-1/(p(p-1))` on the complement lies in
    `InStabPolytope p w`, has non-negative support `twoLineSet p` of exact size `2p - 1`,
    and strict negative support on the `(p-1)^2` complement points (`β_W(p) ≤ 2p - 1`). -/
theorem stab_polytope_achieves_jamison_bound (p : Nat) (hp : IsOddPrime p) :
    let hp0 : 0 < p := by have := hp.1; omega
    let w : Pt p → F := fun u =>
      if twoLineSet p u then fInv (fOfNat p)
      else fNeg (fInv (fMul (fOfNat p) (fOfNat (p - 1))))
    InStabPolytope p hp0 w ∧
    cardAG (twoLineSet p) = 2 * p - 1 ∧
    (∀ u : Pt p, twoLineSet p u = true → fLt fZero (w u)) ∧
    (∀ u : Pt p, twoLineSet p u = false → fLt (w u) fZero) := by
  have hp3 : 3 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hpm1_pos : 0 < p - 1 := by omega
  have hfp_pos : fLt (fZero : F) (fOfNat p) := fOfNat_pos hp0
  have hfpm1_pos : fLt (fZero : F) (fOfNat (p - 1)) := fOfNat_pos hpm1_pos
  have hfp_ne : (fOfNat p : F) ≠ fZero := (fNe_of_lt hfp_pos).symm
  have hfpm1_ne : (fOfNat (p - 1) : F) ≠ fZero := (fNe_of_lt hfpm1_pos).symm
  have hprod_pos : fLt (fZero : F) (fMul (fOfNat p) (fOfNat (p - 1))) :=
    fMul_pos hfp_pos hfpm1_pos
  have hprod_ne : fMul (fOfNat p : F) (fOfNat (p - 1)) ≠ fZero := (fNe_of_lt hprod_pos).symm
  let a : F := fInv (fOfNat p)
  let b : F := fNeg (fInv (fMul (fOfNat p) (fOfNat (p - 1))))
  let w : Pt p → F := fun u => if twoLineSet p u then a else b
  have ha_pos : fLt fZero a := fInv_pos hfp_pos
  have hb_neg : fLt b fZero := by
    have := fNeg_lt_neg (fInv_pos hprod_pos)
    rwa [fNeg_zero] at this
  have hp_a : fMul (fOfNat p) a = fOne := fMul_inv hfp_ne
  have hpm1_b : fMul (fOfNat (p - 1)) b = fNeg a := by
    have hmul : fMul (fOfNat p) (fMul (fOfNat (p - 1)) b) = fMul (fOfNat p) (fNeg a) := by
      rw [fMul_neg (fOfNat p) a, hp_a]
      simp only [b, fMul_neg]
      congr 1
      rw [← fMul_assoc]
      exact fMul_inv hprod_ne
    have hcancel : ∀ x y : F, fMul (fOfNat p) x = fMul (fOfNat p) y → x = y := by
      intro x y hxy
      have h1 := congrArg (fun t => fMul a t) hxy
      rw [← fMul_assoc, ← fMul_assoc] at h1
      have hap : fMul a (fOfNat p) = fOne := fInv_mul hfp_ne
      rw [hap, fOne_mul, fOne_mul] at h1
      exact h1
    exact hcancel _ _ hmul
  -- Helper: sum of `f : Fin p → F` that takes `val0` at a single index `t0` and `valRest` elsewhere
  have hsum_one_exc : ∀ (t0 : Fin p) (val0 valRest : F),
      fSum (fun t : Fin p => if t = t0 then val0 else valRest) =
      fAdd val0 (fMul (fOfNat (p - 1)) valRest) := by
    intro t0 val0 valRest
    have hsplit : (fun t : Fin p => if t = t0 then val0 else valRest) =
        (fun t => fAdd (if t = t0 then fSub val0 valRest else fZero) valRest) := by
      funext t
      by_cases h : t = t0
      · simp only [h, ↓reduceIte, fSub]
        rw [fAdd_assoc, fNeg_add, fAdd_zero]
      · simp only [h, ↓reduceIte, fZero_add]
    rw [hsplit, fSum_add, fSum_single, fSum_const]
    have hpm : (fOfNat p : F) = fAdd (fOfNat (p - 1)) fOne := by
      have : p = (p - 1) + 1 := by omega
      conv => lhs; rw [this]
      rfl
    rw [hpm, fRight_distrib, fOne_mul]
    simp only [fSub]
    rw [fAdd_assoc val0, ← fAdd_assoc (fNeg valRest),
        fAdd_comm (fNeg valRest) (fMul (fOfNat (p - 1)) valRest),
        fAdd_assoc (fMul (fOfNat (p - 1)) valRest), fNeg_add, fAdd_zero]
  refine ⟨⟨?_, ?_⟩, cardAG_twoLineSet p (by omega), ?_, ?_⟩
  · -- Total sum over AG(2, p) equals 1: row q=0 sums to p*a = 1; each row q≠0 sums to a + (p-1)*b = 0!
    unfold fSumAG
    have hrow : ∀ q : Fin p, fSum (fun r : Fin p => w (q, r)) = if q = ⟨0, hp0⟩ then fOne else fZero := by
      intro q
      by_cases hq : q = ⟨0, hp0⟩
      · subst hq
        simp only [↓reduceIte]
        have hall : (fun r : Fin p => w (⟨0, hp0⟩, r)) = (fun _ => a) := by
          funext r; simp [w, twoLineSet]
        rw [hall, fSum_const, hp_a]
      · simp only [hq, ↓reduceIte]
        have hq0 : q.val ≠ 0 := fun h => hq (Fin.ext h)
        have hrow' : (fun r : Fin p => w (q, r)) =
            (fun r : Fin p => if r = ⟨0, hp0⟩ then a else b) := by
          funext r
          by_cases hr : r = ⟨0, hp0⟩
          · subst hr; simp [w, twoLineSet]
          · have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
            simp [w, twoLineSet, hq0, hr0, hr]
        rw [hrow', hsum_one_exc ⟨0, hp0⟩ a b, hpm1_b]
        exact fAdd_neg a
    rw [fSum_congr hrow, fSum_single]
  · -- Every affine line sum ≥ 0
    intro ℓ
    cases ℓ with
    | vert c =>
      by_cases hc : c = ⟨0, hp0⟩
      · subst hc
        have hall : (fun t : Fin p => w ((AffineLine.vert ⟨0, hp0⟩).pt hp0 t)) = (fun _ => a) := by
          funext t; simp [w, AffineLine.pt, twoLineSet]
        rw [hall, fSum_const, hp_a]
        exact Or.inl fZero_lt_one
      · have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
        have hrow' : (fun t : Fin p => w ((AffineLine.vert c).pt hp0 t)) =
            (fun t : Fin p => if t = ⟨0, hp0⟩ then a else b) := by
          funext t
          by_cases ht : t = ⟨0, hp0⟩
          · subst ht; simp [w, AffineLine.pt, twoLineSet]
          · have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
            simp [w, AffineLine.pt, twoLineSet, hc0, ht0, ht]
        rw [hrow', hsum_one_exc ⟨0, hp0⟩ a b, hpm1_b, fAdd_neg]
        exact fLe_refl fZero
    | slope m c =>
      -- Every sloped line hits `q = 0` at `t = 0` (value `a`), and every other point has value `a` or `b ≥ b`
      have hge : ∀ t : Fin p, fLe (if t = ⟨0, hp0⟩ then a else b) (w ((AffineLine.slope m c).pt hp0 t)) := by
        intro t
        by_cases ht : t = ⟨0, hp0⟩
        · subst ht; simp [w, AffineLine.pt, twoLineSet]; exact fLe_refl a
        · simp only [ht, ↓reduceIte, w]
          cases twoLineSet p ((AffineLine.slope m c).pt hp0 t)
          · exact fLe_refl b
          · exact Or.inl (OrdField.lt_trans b fZero a hb_neg ha_pos)
      have hsum_le : fLe (fSum (fun t : Fin p => if t = ⟨0, hp0⟩ then a else b))
          (fSum (fun t : Fin p => w ((AffineLine.slope m c).pt hp0 t))) := by
        apply fSub_nonneg_iff.mp
        have hdiff : fSub (fSum (fun t => w ((AffineLine.slope m c).pt hp0 t)))
            (fSum (fun t => if t = ⟨0, hp0⟩ then a else b)) =
            fSum (fun t => fSub (w ((AffineLine.slope m c).pt hp0 t)) (if t = ⟨0, hp0⟩ then a else b)) := by
          have hneg : ∀ (g : Fin p → F), fNeg (fSum g) = fSum (fun t => fNeg (g t)) := by
            intro g; unfold fSum
            have h : ∀ (k : Nat) (hk : k ≤ p),
                fNeg (fSumAux g k hk) = fSumAux (fun t => fNeg (g t)) k hk := by
              intro k hk; induction k with
              | zero => exact fNeg_zero
              | succ k ihk => unfold fSumAux; rw [fNeg_add_distrib, ihk (Nat.le_of_succ_le hk)]
            exact h p (Nat.le_refl p)
          unfold fSub
          rw [hneg, ← fSum_add]
        rw [hdiff]
        exact fSum_nonneg _ (fun t => fSub_nonneg_iff.mpr (hge t))
      rw [hsum_one_exc ⟨0, hp0⟩ a b, hpm1_b, fAdd_neg] at hsum_le
      exact hsum_le
  · intro u hu; simp only [hu, ↓reduceIte]; exact ha_pos
  · intro u hu; simp only [hu, Bool.false_eq_true, ↓reduceIte]; exact hb_neg

/-! ## Section 4: Wootters–Gross Phase-Point Operators, Quantum States, and p = 3 Saturation -/

/-- `p × p` complex matrix over `Cx F = F[i]`. -/
abbrev Mat (p : Nat) (F : Type) := Fin p → Fin p → Cx F

/-- Wootters–Gross phase-point operator `A(q, r)_{i, j} = δ_{i + j ≡ 2q (mod p)} ζ^{r (i - j)}`. -/
def phasePointOp (p : Nat) (ζ : Cx F) (u : Pt p) : Mat p F :=
  fun i j =>
    if (i.val + j.val) % p = (2 * u.1.val) % p then
      cxPow ζ ((u.2.val * (i.val + p - j.val)) % p)
    else
      cxZero

/-- Quadratic form `v† M v = ∑_i ∑_j conj(v_i) M_{i,j} v_j`. -/
def quadForm {p : Nat} (M : Mat p F) (v : Fin p → Cx F) : Cx F :=
  cxSum (fun i : Fin p => cxSum (fun j : Fin p => cxMul (cxConj (v i)) (cxMul (M i j) (v j))))

/-- Matrix trace of product `Tr(M N) = ∑_i ∑_j M_{i, j} N_{j, i}`. -/
def trMul {p : Nat} (M N : Mat p F) : Cx F :=
  cxSum (fun i : Fin p => cxSum (fun j : Fin p => cxMul (M i j) (N j i)))

/-- Rank-1 outer product `|u⟩⟨u|` with `(i, j)` entry `u_i * conj(u_j)`. -/
def outerProd {p : Nat} (u : Fin p → Cx F) : Mat p F :=
  fun i j => cxMul (u i) (cxConj (u j))

/-- Fundamental trace identity: `Tr((|u⟩⟨u|) ρ) = u† ρ u` (zero spectral theorem!). -/
theorem trMul_outerProd {p : Nat} (u : Fin p → Cx F) (ρ : Mat p F) :
    trMul (outerProd u) ρ = quadForm ρ u := by
  unfold trMul outerProd quadForm
  rw [cxSum_swap]
  apply cxSum_congr; intro j
  apply cxSum_congr; intro i
  rw [cxMul_comm (u i) (cxConj (u j)), cxMul_assoc, cxMul_comm (u i) (ρ j i)]

/-- Hermitian matrix condition `ρ_{j, i} = conj(ρ_{i, j})`. -/
def IsHermitian {p : Nat} (ρ : Mat p F) : Prop :=
  ∀ i j : Fin p, ρ j i = cxConj (ρ i j)

/-- Positive semidefinite condition (textbook quadratic-form definition): `∀ v, 0 ≤ (v† ρ v).re`. -/
def IsPSD {p : Nat} (ρ : Mat p F) : Prop :=
  ∀ v : Fin p → Cx F, fLe fZero (quadForm ρ v).re

/-- A `p`-dimensional quantum state `ρ` (pure or mixed): Hermitian, PSD, with trace 1. -/
def IsQuantumState (p : Nat) (ρ : Mat p F) : Prop :=
  IsHermitian ρ ∧ IsPSD ρ ∧ cxSum (fun i : Fin p => ρ i i) = cxOne

/-- Discrete Wigner function `W_ρ(u) = (1 / p) * (Tr(A(u) ρ)).re`. -/
def wigner (p : Nat) (ζ : Cx F) (ρ : Mat p F) (u : Pt p) : F :=
  fMul (fInv (fOfNat p)) (trMul (phasePointOp p ζ u) ρ).re

/-- Any pure state `ρ = (1 / ‖v‖²) |v⟩⟨v|` (`v ≠ 0`) is a valid quantum state. -/
theorem pureState_isQuantumState {p : Nat} (v : Fin p → Cx F)
    (hnorm_pos : fLt fZero (fSum (fun i => cxNormSq (v i)))) :
    let norm := fSum (fun i => cxNormSq (v i))
    let ρ : Mat p F := fun i j => cxScale (fInv norm) (outerProd v i j)
    IsQuantumState p ρ := by
  have hnorm_ne : fSum (fun i => cxNormSq (v i)) ≠ fZero := (fNe_of_lt hnorm_pos).symm
  have hinv_pos : fLt fZero (fInv (fSum (fun i => cxNormSq (v i)))) := fInv_pos hnorm_pos
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [outerProd, cxScale_eq_mul, cxConj_mul, cxConj_conj]
    have hreal : cxConj (cxReal (fInv (fSum (fun i => cxNormSq (v i))))) =
        cxReal (fInv (fSum (fun i => cxNormSq (v i)))) := cxExt rfl fNeg_zero
    rw [hreal, cxMul_comm (cxConj (v i)) (v j)]
  · intro u
    -- u† (c |v⟩⟨v|) u = c * |⟨v, u⟩|² ≥ 0
    let ip := cxSum (fun i : Fin p => cxMul (cxConj (v i)) (u i))
    have hq : quadForm (fun i j => cxScale (fInv (fSum (fun i => cxNormSq (v i)))) (outerProd v i j)) u =
        cxMul (cxReal (fInv (fSum (fun i => cxNormSq (v i))))) (cxMul (cxConj ip) ip) := by
      unfold quadForm outerProd
      have h1 : ∀ i : Fin p,
          cxSum (fun j => cxMul (cxConj (u i))
            (cxMul (cxScale (fInv (fSum (fun i => cxNormSq (v i)))) (cxMul (v i) (cxConj (v j)))) (u j))) =
          cxMul (cxReal (fInv (fSum (fun i => cxNormSq (v i)))))
            (cxMul (cxMul (cxConj (u i)) (v i)) ip) := by
        intro i
        have h2 : ∀ j : Fin p,
            cxMul (cxConj (u i))
              (cxMul (cxScale (fInv (fSum (fun i => cxNormSq (v i)))) (cxMul (v i) (cxConj (v j)))) (u j)) =
            cxMul (cxMul (cxReal (fInv (fSum (fun i => cxNormSq (v i))))) (cxMul (cxConj (u i)) (v i)))
              (cxMul (cxConj (v j)) (u j)) := by
          intro j
          rw [cxScale_eq_mul]
          calc cxMul (cxConj (u i)) (cxMul (cxMul (cxReal _) (cxMul (v i) (cxConj (v j)))) (u j))
              = cxMul (cxConj (u i)) (cxMul (cxReal _) (cxMul (cxMul (v i) (cxConj (v j))) (u j))) := by rw [cxMul_assoc]
            _ = cxMul (cxMul (cxConj (u i)) (cxReal _)) (cxMul (v i) (cxMul (cxConj (v j)) (u j))) := by rw [← cxMul_assoc, cxMul_assoc (v i)]
            _ = cxMul (cxMul (cxReal _) (cxConj (u i))) (cxMul (v i) (cxMul (cxConj (v j)) (u j))) := by rw [cxMul_comm (cxConj (u i))]
            _ = cxMul (cxMul (cxReal _) (cxMul (cxConj (u i)) (v i))) (cxMul (cxConj (v j)) (u j)) := by
                  rw [← cxMul_assoc (cxMul (cxReal _) (cxConj (u i))) (v i), cxMul_assoc (cxReal _)]
        rw [cxSum_congr h2, cxSum_mul_left, cxMul_assoc]
      rw [cxSum_congr h1, cxSum_mul_left, cxSum_mul_right]
      congr 1; congr 1
      dsimp [ip]
      rw [cxSum_conj]
      apply cxSum_congr; intro i
      rw [cxConj_mul, cxConj_conj, cxMul_comm]
    rw [hq, cxMul_comm (cxConj ip), cxMul_conj, ← cxReal_mul]
    exact fMul_nonneg (Or.inl hinv_pos) (cxNormSq_nonneg ip)
  · have hdiag : ∀ i : Fin p,
        cxScale (fInv (fSum (fun i => cxNormSq (v i)))) (outerProd v i i) =
        cxMul (cxReal (fInv (fSum (fun i => cxNormSq (v i))))) (cxReal (cxNormSq (v i))) := by
      intro i
      rw [cxScale_eq_mul, outerProd, cxMul_conj]
    rw [cxSum_congr hdiag, cxSum_mul_left]
    have hsumR : cxSum (fun i : Fin p => cxReal (cxNormSq (v i))) =
        cxReal (fSum (fun i => cxNormSq (v i))) := by
      apply cxExt
      · exact cxSum_re _
      · have him : ∀ (m : Nat) (hm : m ≤ p),
            (cxSumAux (fun i : Fin p => cxReal (cxNormSq (v i))) m hm).im = fZero := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ih => unfold cxSumAux; change fAdd _ fZero = fZero; rw [ih (Nat.le_of_succ_le hm), fAdd_zero]
        exact him p (Nat.le_refl p)
    rw [hsumR, ← cxReal_mul, fInv_mul hnorm_ne]
    rfl

/-- Stabilizer line projector identity: for EVERY affine line `ℓ` in `AG(2, p)`,
    `∑_{t : Fin p} A(ℓ.pt t) = c * |ψ_ℓ⟩⟨ψ_ℓ|` for an explicit positive scalar `c > 0`
    (`c = p` for vertical lines, `c = 1` for sloped lines — zero `√p` needed!) and
    stabilizer vector `ψ_ℓ`. -/
theorem line_sum_phasePointOp_eq_outerProd {p : Nat} (hp : IsOddPrime p) {ζ : Cx F}
    (hζ : IsPrimRoot p ζ) (ℓ : AffineLine p) :
    let hp0 : 0 < p := by have := hp.1; omega
    ∃ (c : F) (ψ : Fin p → Cx F), fLt fZero c ∧
      ∀ i j : Fin p,
        cxSum (fun t : Fin p => phasePointOp p ζ (ℓ.pt hp0 t) i j) =
        cxMul (cxReal c) (outerProd ψ i j) := by
  have hp3 : 3 ≤ p := hp.1
  have hodd : p % 2 = 1 := hp.2.1
  have hp0 : 0 < p := by omega
  cases ℓ with
  | vert c =>
    refine ⟨fOfNat p, fun i => if i = c then cxOne else cxZero, fOfNat_pos hp0, fun i j => ?_⟩
    simp only [AffineLine.pt, phasePointOp, outerProd]
    by_cases hcond : (i.val + j.val) % p = (2 * c.val) % p
    · simp only [hcond, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have hic : i = c := by
          apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) i c
          have : 2 * i.val = i.val + i.val := by omega
          rwa [this]
        subst hic
        have hzero : ∀ t : Fin p, cxPow ζ ((t.val * (i.val + p - i.val)) % p) = cxOne := by
          intro t
          have : (t.val * (i.val + p - i.val)) % p = 0 := by
            have h1 : i.val + p - i.val = p := by omega
            rw [h1, Nat.mul_mod_left]
          rw [this]; rfl
        rw [cxSum_congr hzero, cxSum_const]
        have hconj1 : cxConj (cxOne : Cx F) = cxOne := cxExt rfl fNeg_zero
        simp only [↓reduceIte, hconj1, cxMul_one]
      · have hne : (i.val + p - j.val) % p ≠ 0 := by
          intro h0
          have hi := i.isLt; have hj := j.isLt
          have hveq : i.val = j.val := by
            by_cases hge : j.val ≤ i.val
            · have : i.val + p - j.val = (i.val - j.val) + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          exact hij (Fin.ext hveq)
        have hsum : cxSum (fun t : Fin p => cxPow ζ ((t.val * (i.val + p - j.val)) % p)) = cxZero := by
          have hrew : (fun t : Fin p => cxPow ζ ((t.val * (i.val + p - j.val)) % p)) =
              (fun t : Fin p => cxPow ζ ((i.val + p - j.val) * t.val)) := by
            funext t
            rw [cxPow_mod hζ _ hp0, Nat.mul_comm]
          rw [hrew]
          exact cxSum_primRoot_mul_eq_zero hp hζ (i.val + p - j.val) hne
        rw [hsum]
        by_cases hic : i = c
        · subst hic
          have hjc : j ≠ i := fun h => hij h.symm
          have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
          simp only [↓reduceIte, hjc, hconj0, cxMul_zero]
        · simp only [hic, ↓reduceIte, cxZero_mul, cxMul_zero]
    · simp only [hcond, ↓reduceIte, cxSum_zero]
      by_cases hic : i = c
      · subst hic
        by_cases hjc : j = i
        · subst hjc
          exfalso; apply hcond; congr 1; omega
        · have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
          simp only [↓reduceIte, hjc, hconj0, cxMul_zero]
      · simp only [hic, ↓reduceIte, cxZero_mul, cxMul_zero]
  | slope a b =>
    let ψ : Fin p → Cx F := fun i => cxPow ζ ((inv2 p * a.val * i.val * i.val + b.val * i.val) % p)
    refine ⟨fOne, ψ, fZero_lt_one, fun i j => ?_⟩
    rw [show cxReal fOne = cxOne from rfl, cxOne_mul]
    let t0 : Fin p := ⟨(inv2 p * (i.val + j.val)) % p, Nat.mod_lt _ hp0⟩
    have ht0_cond : (i.val + j.val) % p = (2 * t0.val) % p := by
      dsimp [t0]
      calc (i.val + j.val) % p
          = (1 * (i.val + j.val)) % p := by rw [Nat.one_mul]
        _ = (((2 * inv2 p) % p) * (i.val + j.val)) % p := by rw [two_mul_inv2_mod hp3 hodd]
        _ = (2 * (inv2 p * (i.val + j.val))) % p := by
              rw [Nat.mul_mod ((2 * inv2 p) % p) (i.val + j.val) p, Nat.mod_mod,
                  ← Nat.mul_mod (2 * inv2 p) (i.val + j.val) p, Nat.mul_assoc]
        _ = (2 * ((inv2 p * (i.val + j.val)) % p)) % p := by
              rw [Nat.mul_mod 2 ((inv2 p * (i.val + j.val)) % p) p, Nat.mod_mod,
                  ← Nat.mul_mod 2 (inv2 p * (i.val + j.val)) p]
    have huniq : ∀ t : Fin p, (i.val + j.val) % p = (2 * t.val) % p ↔ t = t0 := by
      intro t
      constructor
      · intro h
        apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) t t0
        rw [← h, ht0_cond]
      · intro h; subst h; exact ht0_cond
    have hterm : (fun t : Fin p => phasePointOp p ζ ((AffineLine.slope a b).pt hp0 t) i j) =
        (fun t : Fin p => if t = t0 then
          cxPow ζ ((((a.val * t0.val + b.val) % p) * (i.val + p - j.val)) % p) else cxZero) := by
      funext t
      simp only [AffineLine.pt, phasePointOp]
      by_cases ht : t = t0
      · subst ht; simp only [ht0_cond, ↓reduceIte]
      · have hnc : ¬ ((i.val + j.val) % p = (2 * t.val) % p) := fun hc => ht ((huniq t).mp hc)
        simp only [hnc, ht, ↓reduceIte]
    rw [hterm, cxSum_single]
    -- Show ζ^{((a*t0 + b)*(i + p - j)) % p} = ψ i * conj(ψ j)
    dsimp [outerProd, ψ]
    rw [cxPow_mod hζ _ hp0, cxPow_mod hζ _ hp0, cxConj_primRoot_pow hζ hp0, ← cxPow_add]
    rw [← cxPow_mod hζ _ hp0, Nat.mod_mod,
        ← cxPow_mod hζ (inv2 p * a.val * i.val * i.val + b.val * i.val +
          (p - (inv2 p * a.val * j.val * j.val + b.val * j.val) % p) % p) hp0]
    congr 1
    -- Modular arithmetic check: (a*t0 + b)*(i - j) ≡ inv2*a*(i^2 - j^2) + b*(i - j) (mod p)
    have hmod_eq : ∀ x y : Nat,
        (x + y) % p = 0 →
        (x % p) = ((p - y % p) % p) := by
      intro x y hxy
      have hx := Nat.mod_lt x hp0
      have hy := Nat.mod_lt y hp0
      have h1 : (x % p + y % p) % p = 0 := by rwa [← Nat.add_mod]
      by_cases hy0 : y % p = 0
      · rw [hy0, Nat.add_zero, Nat.mod_eq_of_lt hx] at h1
        rw [hy0, Nat.sub_zero, Nat.mod_self, h1]
      · rw [Nat.mod_eq_of_lt (by omega : p - y % p < p)]
        by_cases hlt : x % p + y % p < p
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : (x % p + y % p) % p = x % p + y % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [this] at h1; omega
    -- Even simpler: check LHS + (inv2*a*j^2 + b*j) ≡ (inv2*a*i^2 + b*i) (mod p)!
    have hcancel_mod : ∀ u v w : Nat, (u + w) % p = (v + w) % p → u % p = v % p := by
      intro u v w h
      have hu := Nat.mod_lt u hp0
      have hv := Nat.mod_lt v hp0
      have hw := Nat.mod_lt w hp0
      have h1 : (u % p + w % p) % p = (v % p + w % p) % p := by
        rw [← Nat.add_mod, ← Nat.add_mod]; exact h
      have hcase : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
        intro x hx
        by_cases hlt : x + w % p < p
        · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
        · simp only [hlt, ↓reduceIte]
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hcase (u % p) hu, hcase (v % p) hv] at h1
      by_cases h1lt : u % p + w % p < p <;> by_cases h2lt : v % p + w % p < p <;>
        simp only [h1lt, h2lt, ↓reduceIte] at h1 <;> omega
    apply hcancel_mod _ _ (inv2 p * a.val * j.val * j.val + b.val * j.val)
    -- Right side: (e_i + (p - e_j % p) % p + e_j) % p = e_i % p
    have hR : ((inv2 p * a.val * i.val * i.val + b.val * i.val) +
               (p - (inv2 p * a.val * j.val * j.val + b.val * j.val) % p) % p +
               (inv2 p * a.val * j.val * j.val + b.val * j.val)) % p =
              (inv2 p * a.val * i.val * i.val + b.val * i.val) % p := by
      let ej := inv2 p * a.val * j.val * j.val + b.val * j.val
      have hzero : ((p - ej % p) % p + ej) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod]
        have hlt := Nat.mod_lt ej hp0
        by_cases hz : ej % p = 0
        · simp [hz]
        · rw [Nat.mod_eq_of_lt (by omega : p - ej % p < p)]
          have : p - ej % p + ej % p = p := by omega
          rw [this, Nat.mod_self]
      rw [Nat.add_assoc, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
    rw [hR]
    -- Left side: ((a*t0 + b)*(i + p - j) + inv2*a*j^2 + b*j) % p
    have hL1 : (((a.val * t0.val + b.val) % p) * (i.val + p - j.val) +
                (inv2 p * a.val * j.val * j.val + b.val * j.val)) % p =
               ((a.val * (inv2 p * (i.val + j.val)) + b.val) * (i.val + p - j.val) +
                (inv2 p * a.val * j.val * j.val + b.val * j.val)) % p := by
      dsimp [t0]
      rw [Nat.add_mod, Nat.mul_mod ((a.val * ((inv2 p * (i.val + j.val)) % p) + b.val) % p),
          Nat.mod_mod]
      have hinner : (a.val * ((inv2 p * (i.val + j.val)) % p) + b.val) % p =
                    (a.val * (inv2 p * (i.val + j.val)) + b.val) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hinner, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hL1]
    -- Expand (a*inv2*(i+j) + b)*(i + p - j) + inv2*a*j^2 + b*j
    -- Notice: (i + j) * (i + p - j) + j * j = i * i + p * (i + j)!!
    have hdiff_sq : (i.val + j.val) * (i.val + p - j.val) + j.val * j.val =
                    i.val * i.val + p * (i.val + j.val) := by
      have hj := j.isLt
      have h1 : (i.val + j.val) * (i.val + p - j.val) + (i.val + j.val) * j.val =
                (i.val + j.val) * (i.val + p) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (i.val + j.val) * j.val = i.val * j.val + j.val * j.val := Nat.add_mul _ _ _
      have h3 : (i.val + j.val) * (i.val + p) =
                i.val * i.val + i.val * j.val + p * (i.val + j.val) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (i.val + j.val) p, Nat.mul_comm j.val i.val]
      omega
    have hdiff_lin : b.val * (i.val + p - j.val) + b.val * j.val = b.val * i.val + p * b.val := by
      have hj := j.isLt
      rw [← Nat.mul_add]
      have : i.val + p - j.val + j.val = i.val + p := by omega
      rw [this, Nat.mul_add, Nat.mul_comm b.val p]
    have hbig : (a.val * (inv2 p * (i.val + j.val)) + b.val) * (i.val + p - j.val) +
                (inv2 p * a.val * j.val * j.val + b.val * j.val) =
                (inv2 p * a.val * i.val * i.val + b.val * i.val) +
                p * (inv2 p * a.val * (i.val + j.val) + b.val) := by
      rw [Nat.add_mul]
      have hterm1 : a.val * (inv2 p * (i.val + j.val)) * (i.val + p - j.val) +
                    inv2 p * a.val * j.val * j.val =
                    inv2 p * a.val * (i.val * i.val + p * (i.val + j.val)) := by
        rw [← hdiff_sq, Nat.mul_add (inv2 p * a.val)]
        have ha1 : a.val * (inv2 p * (i.val + j.val)) * (i.val + p - j.val) =
                   inv2 p * a.val * ((i.val + j.val) * (i.val + p - j.val)) := by
          rw [Nat.mul_comm a.val (inv2 p * (i.val + j.val)),
              Nat.mul_assoc (inv2 p) (i.val + j.val) a.val,
              Nat.mul_comm (i.val + j.val) a.val, ← Nat.mul_assoc (inv2 p) a.val (i.val + j.val),
              Nat.mul_assoc]
        rw [ha1, Nat.mul_assoc (inv2 p * a.val) j.val j.val]
      have hA : inv2 p * a.val * (i.val * i.val + p * (i.val + j.val)) =
                inv2 p * a.val * i.val * i.val + p * (inv2 p * a.val * (i.val + j.val)) := by
        rw [Nat.mul_add, ← Nat.mul_assoc (inv2 p * a.val) i.val i.val,
            Nat.mul_comm (inv2 p * a.val) (p * (i.val + j.val)),
            Nat.mul_assoc p (i.val + j.val) (inv2 p * a.val),
            Nat.mul_comm (i.val + j.val) (inv2 p * a.val)]
      rw [Nat.mul_add p]
      omega
    rw [hbig, Nat.add_mul_mod_self_left]

/-- **Theorem 2 (`wigner_nonneg_support_is_blocking`)**:
    For EVERY odd prime `p`, EVERY `OrdField F` with primitive `p`-th root `ζ`, and EVERY
    quantum state `ρ` (pure or mixed):
      1. Every affine line sum of `W_ρ` is non-negative (`0 ≤ ∑_{t} W_ρ(ℓ.pt t)`);
      2. If `B` contains the non-negative Wigner support of `ρ` (`∀ u, B u = false → W_ρ(u) < 0`),
         then `B` MUST be an affine blocking set (`IsBlockingSet p B`). -/
theorem wigner_nonneg_support_is_blocking {p : Nat} (hp : IsOddPrime p) {ζ : Cx F}
    (hζ : IsPrimRoot p ζ) (ρ : Mat p F) (hρ : IsQuantumState p ρ) :
    let hp0 : 0 < p := by have := hp.1; omega
    (∀ ℓ : AffineLine p, fLe fZero (fSum (fun t : Fin p => wigner p ζ ρ (ℓ.pt hp0 t)))) ∧
    (∀ B : Pt p → Bool, (∀ u : Pt p, B u = false → fLt (wigner p ζ ρ u) fZero) →
      IsBlockingSet p B) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hline_nonneg : ∀ ℓ : AffineLine p,
      fLe fZero (fSum (fun t : Fin p => wigner p ζ ρ (ℓ.pt hp0 t))) := by
    intro ℓ
    rcases line_sum_phasePointOp_eq_outerProd hp hζ ℓ with ⟨c, ψ, hc_pos, hproj⟩
    unfold wigner
    rw [fSum_smul]
    apply fMul_nonneg (Or.inl (fInv_pos (fOfNat_pos hp0)))
    rw [← cxSum_re]
    -- ∑_t Tr(A(ℓ.pt t) ρ) = Tr((∑_t A(ℓ.pt t)) ρ) = c * Tr(|ψ⟩⟨ψ| ρ) = c * (ψ† ρ ψ)
    have htr : cxSum (fun t : Fin p => trMul (phasePointOp p ζ (ℓ.pt hp0 t)) ρ) =
        cxMul (cxReal c) (quadForm ρ ψ) := by
      unfold trMul
      rw [cxSum_swap]
      have h1 : ∀ i : Fin p,
          cxSum (fun t : Fin p => cxSum (fun j : Fin p =>
            cxMul (phasePointOp p ζ (ℓ.pt hp0 t) i j) (ρ j i))) =
          cxSum (fun j : Fin p =>
            cxMul (cxMul (cxReal c) (outerProd ψ i j)) (ρ j i)) := by
        intro i
        rw [cxSum_swap]
        apply cxSum_congr; intro j
        rw [cxSum_mul_right, hproj i j]
      rw [cxSum_congr h1]
      have h2 : cxSum (fun i : Fin p => cxSum (fun j : Fin p =>
            cxMul (cxMul (cxReal c) (outerProd ψ i j)) (ρ j i))) =
          cxMul (cxReal c) (trMul (outerProd ψ) ρ) := by
        unfold trMul
        rw [← cxSum_mul_left]
        apply cxSum_congr; intro i
        rw [← cxSum_mul_left]
        apply cxSum_congr; intro j
        rw [cxMul_assoc]
      rw [h2, trMul_outerProd]
    rw [htr, ← cxScale_eq_mul]
    exact fMul_nonneg (Or.inl hc_pos) (hρ.2.1 ψ)
  refine ⟨hline_nonneg, fun B hneg ℓ => ?_⟩
  by_cases hex : ∃ t : Fin p, B (ℓ.pt hp0 t) = true
  · rcases hex with ⟨t, ht⟩
    refine ⟨ℓ.pt hp0 t, ?_, ht⟩
    cases ℓ with
    | vert c => rfl
    | slope a b => rfl
  · exfalso
    have hall : ∀ t : Fin p, fLt (wigner p ζ ρ (ℓ.pt hp0 t)) fZero := by
      intro t
      apply hneg
      cases hB : B (ℓ.pt hp0 t)
      · rfl
      · exact (hex ⟨t, hB⟩).elim
    have hsum_neg : fLt (fSum (fun t : Fin p => wigner p ζ ρ (ℓ.pt hp0 t))) fZero :=
      fSum_lt_zero _ (fun t => Or.inl (hall t)) ⟨0, hp0⟩ (hall ⟨0, hp0⟩)
    exact fNot_lt_of_le (hline_nonneg ℓ) hsum_neg

/-- **Theorem 3 (`p3_quantum_saturates_jamison`)**:
    Qutrit upper-bound witness at `p = 3`: over EVERY `OrdField F` with primitive
    3rd root `ζ`, the pure state `ρ = (1/6) |v⟩⟨v|` (`v = (2, 1, 1)`) is a valid quantum
    state whose exact Wigner function is strictly positive on `twoLineSet 3` (size `5 = 2·3 - 1`)
    and strictly negative on the 4 complement points (`β_Q(3) ≤ 5`; paired with `ag23_jamison_lower_bound` in Section 10). -/
theorem p3_quantum_saturates_jamison {ζ : Cx F} (hζ : IsPrimRoot 3 ζ) :
    let v : Fin 3 → Cx F := fun i =>
      match i with | ⟨0, _⟩ => cxReal (fOfNat 2) | _ => cxOne
    let norm := fSum (fun i : Fin 3 => cxNormSq (v i))
    let ρ : Mat 3 F := fun i j => cxScale (fInv norm) (outerProd v i j)
    IsQuantumState 3 ρ ∧
    (∀ u : Pt 3, twoLineSet 3 u = true → fLt fZero (wigner 3 ζ ρ u)) ∧
    (∀ u : Pt 3, twoLineSet 3 u = false → fLt (wigner 3 ζ ρ u) fZero) := by
  let v : Fin 3 → Cx F := fun i =>
    match i with | ⟨0, _⟩ => cxReal (fOfNat 2) | _ => cxOne
  have hnorm_eq : fSum (fun i : Fin 3 => cxNormSq (v i)) = fOfNat 6 := by
    change fAdd (fAdd (fAdd fZero (cxNormSq (cxReal (fOfNat 2)))) (cxNormSq cxOne)) (cxNormSq cxOne) = fOfNat 6
    have h2sq : cxNormSq (cxReal (fOfNat 2 : F)) = fOfNat 4 := by
      simp only [cxNormSq, cxReal, fMul_zero, fAdd_zero, ← fOfNat_mul]
    have h1sq : cxNormSq (cxOne : Cx F) = fOne := by
      simp only [cxNormSq, cxOne, fMul_zero, fAdd_zero, fMul_one]
    rw [fZero_add, h2sq, h1sq]
    rfl
  have hnorm_pos : fLt fZero (fSum (fun i : Fin 3 => cxNormSq (v i))) := by
    rw [hnorm_eq]; exact fOfNat_pos (by omega)
  have hqs := pureState_isQuantumState v hnorm_pos
  -- Compute ζ.re + (ζ^2).re = -1 from 1 + ζ + ζ^2 = 0, and (ζ^2).re = ζ.re from ζ^2 = conj ζ!
  have hsum3 : cxAdd (cxAdd cxOne ζ) (cxPow ζ 2) = cxZero := by
    have hs := hζ.sum_zero
    change cxAdd (cxAdd (cxAdd cxZero cxOne) (cxMul cxOne ζ)) (cxPow ζ 2) = cxZero at hs
    rw [cxZero_add, cxOne_mul] at hs
    exact hs
  have hre_sum : fAdd (fAdd fOne ζ.re) (cxPow ζ 2).re = fZero := congrArg Cx.re hsum3
  have hconj2 : cxPow ζ 2 = cxConj ζ := by
    have h := cxConj_primRoot_pow hζ (by omega : 0 < 3) 1
    simpa [cxPow, cxOne_mul] using h.symm
  have hre2 : (cxPow ζ 2).re = ζ.re := by
    have h := congrArg Cx.re hconj2
    exact h
  have h2re : fAdd ζ.re ζ.re = fNeg fOne := by
    rw [hre2, fAdd_assoc] at hre_sum
    exact fNeg_eq_of_add hre_sum
  -- Helper for evaluating W_ρ(q, r): sign matches `(v† A(q, r) v).re` since `1 / (3 * 6) > 0`!
  have hwig_eq : ∀ u : Pt 3,
      wigner 3 ζ (fun i j => cxScale (fInv (fSum (fun i : Fin 3 => cxNormSq (v i)))) (outerProd v i j)) u =
      fMul (fInv (fOfNat 3)) (fMul (fInv (fOfNat 6)) (quadForm (phasePointOp 3 ζ u) v).re) := by
    intro u
    unfold wigner
    rw [hnorm_eq]
    congr 1
    -- Tr(A(u) ((1/6)|v⟩⟨v|)) = (1/6) Tr(A(u) |v⟩⟨v|) = (1/6) Tr(|v⟩⟨v| A(u)) = (1/6) (v† A(u) v)
    have htr : trMul (phasePointOp 3 ζ u) (fun i j => cxScale (fInv (fOfNat 6)) (outerProd v i j)) =
        cxScale (fInv (fOfNat 6)) (quadForm (phasePointOp 3 ζ u) v) := by
      rw [← trMul_outerProd]
      unfold trMul
      rw [cxSum_swap]
      rw [cxScale_eq_mul, ← cxSum_mul_left]
      apply cxSum_congr; intro j
      rw [← cxSum_mul_left]
      apply cxSum_congr; intro i
      dsimp only
      rw [cxScale_eq_mul, ← cxMul_assoc, cxMul_comm (phasePointOp 3 ζ u i j) (cxReal (fInv (fOfNat 6))),
          cxMul_assoc, cxMul_comm (phasePointOp 3 ζ u i j)]
    rw [htr]
    rfl
  have hc3_pos : fLt (fZero : F) (fInv (fOfNat 3)) := fInv_pos (fOfNat_pos (by omega))
  have hc6_pos : fLt (fZero : F) (fInv (fOfNat 6)) := fInv_pos (fOfNat_pos (by omega))
  -- Exact evaluation of `(v† A(q, r) v).re` for all 9 points `(q, r) : Fin 3 × Fin 3`!
  have hval : ∀ q r : Fin 3,
      (quadForm (phasePointOp 3 ζ (q, r)) v).re =
      match q.val, r.val with
      | 0, 0 => fOfNat 6
      | 0, 1 => fOfNat 3
      | 0, 2 => fOfNat 3
      | 1, 0 => fOfNat 5
      | 2, 0 => fOfNat 5
      | _, _ => fNeg fOne := by
    -- Explicit 3x3 expansion for v = (2, 1, 1) (all real!)
    have hquad_exp : ∀ q r : Fin 3,
        (quadForm (phasePointOp 3 ζ (q, r)) v).re =
        fAdd (fAdd
          (fAdd (fAdd (fMul (fOfNat 4) (phasePointOp 3 ζ (q, r) 0 0).re)
                      (fMul (fOfNat 2) (phasePointOp 3 ζ (q, r) 0 1).re))
                (fMul (fOfNat 2) (phasePointOp 3 ζ (q, r) 0 2).re))
          (fAdd (fAdd (fMul (fOfNat 2) (phasePointOp 3 ζ (q, r) 1 0).re)
                      (phasePointOp 3 ζ (q, r) 1 1).re)
                (phasePointOp 3 ζ (q, r) 1 2).re))
          (fAdd (fAdd (fMul (fOfNat 2) (phasePointOp 3 ζ (q, r) 2 0).re)
                      (phasePointOp 3 ζ (q, r) 2 1).re)
                (phasePointOp 3 ζ (q, r) 2 2).re) := by
      intro q r
      unfold quadForm
      rw [cxSum_re]
      have hre_inner : ∀ i : Fin 3,
          (cxSum (fun j : Fin 3 => cxMul (cxConj (v i)) (cxMul (phasePointOp 3 ζ (q, r) i j) (v j)))).re =
          fAdd (fAdd (cxMul (cxConj (v i)) (cxMul (phasePointOp 3 ζ (q, r) i 0) (v 0))).re
                     (cxMul (cxConj (v i)) (cxMul (phasePointOp 3 ζ (q, r) i 1) (v 1))).re)
               (cxMul (cxConj (v i)) (cxMul (phasePointOp 3 ζ (q, r) i 2) (v 2))).re := by
        intro i
        rw [cxSum_re]
        change fAdd (fAdd (fAdd fZero _) _) _ = _
        rw [fZero_add]
        rfl
      change fAdd (fAdd (fAdd fZero _) _) _ = _
      rw [fZero_add]
      dsimp only
      change fAdd (fAdd (cxSum (fun j : Fin 3 => cxMul (cxConj (v 0)) (cxMul (phasePointOp 3 ζ (q, r) 0 j) (v j)))).re
                        (cxSum (fun j : Fin 3 => cxMul (cxConj (v 1)) (cxMul (phasePointOp 3 ζ (q, r) 1 j) (v j)))).re)
                  (cxSum (fun j : Fin 3 => cxMul (cxConj (v 2)) (cxMul (phasePointOp 3 ζ (q, r) 2 j) (v j)))).re = _
      rw [hre_inner 0, hre_inner 1, hre_inner 2]
      have hrm : ∀ (a b : F) (z : Cx F),
          (cxMul (cxConj (cxReal a)) (cxMul z (cxReal b))).re = fMul (fMul a b) z.re := by
        intro a b z
        have hc : cxConj (cxReal a) = cxReal a := cxExt rfl fNeg_zero
        rw [hc, cxMul_comm z (cxReal b), ← cxMul_assoc, ← cxReal_mul, ← cxScale_eq_mul]
        rfl
      have h10 : (v 0) = cxReal (fOfNat 2) := rfl
      have h11 : (v 1) = cxReal fOne := rfl
      have h12 : (v 2) = cxReal fOne := rfl
      rw [h10, h11, h12]
      simp only [hrm, fMul_one, fOne_mul]
      rw [← fOfNat_mul 2 2]
    intro q r
    rw [hquad_exp q r]
    have h4m1 : fAdd (fOfNat 4 : F) (fNeg fOne) = fOfNat 3 := by
      have : (fOfNat 4 : F) = fAdd (fOfNat 3) fOne := rfl
      rw [this, fAdd_assoc, fAdd_neg, fAdd_zero]
    have h1m2 : fAdd (fMul (fOfNat 2 : F) (fNeg fOne)) fOne = fNeg fOne := by
      rw [fMul_neg, fMul_one]
      have h2 : (fOfNat 2 : F) = fAdd fOne fOne := by
        change fAdd (fAdd fZero fOne) fOne = _; rw [fZero_add]
      rw [h2, fNeg_add_distrib, fAdd_assoc, fNeg_add, fAdd_zero]
    have hpow0 : (cxPow ζ 0).re = fOne := rfl
    have hpow1 : (cxPow ζ 1).re = ζ.re := by
      change (cxMul cxOne ζ).re = ζ.re; rw [cxOne_mul]
    have hpow2 : (cxPow ζ 2).re = ζ.re := hre2
    match q, r with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0,
        fMul_zero, fMul_one, fAdd_zero, fZero_add]
      rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fMul_one, fAdd_zero, fZero_add]
      rw [fAdd_assoc, h2re]; exact h4m1
    | ⟨0, _⟩, ⟨2, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fMul_one, fAdd_zero, fZero_add]
      rw [fAdd_assoc, h2re]; exact h4m1
    | ⟨1, _⟩, ⟨0, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0,
        fMul_zero, fMul_one, fAdd_zero, fZero_add]
      rw [fAdd_comm (fOfNat 2) fOne, fAdd_assoc, fAdd_comm fOne, ← fOfNat_add (F := F) 2 2]
      rfl
    | ⟨2, _⟩, ⟨0, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0,
        fMul_zero, fMul_one, fAdd_zero, fZero_add]
      rw [← fOfNat_add (F := F) 2 2]; rfl
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fAdd_zero, fZero_add]
      rw [fAdd_comm (fMul (fOfNat 2) ζ.re) fOne, fAdd_assoc, ← fLeft_distrib, h2re, fAdd_comm]; exact h1m2
    | ⟨1, _⟩, ⟨2, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fAdd_zero, fZero_add]
      rw [fAdd_comm (fMul (fOfNat 2) ζ.re) fOne, fAdd_assoc, ← fLeft_distrib, h2re, fAdd_comm]; exact h1m2
    | ⟨2, _⟩, ⟨1, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fAdd_zero, fZero_add]
      rw [← fLeft_distrib, h2re]; exact h1m2
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [phasePointOp, Fin.val_zero, Fin.val_one, Fin.val_two]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod,
        Nat.reduceEqDiff, ↓reduceIte, cxZero, hpow0, hpow1, hpow2,
        fMul_zero, fAdd_zero, fZero_add]
      rw [← fLeft_distrib, h2re]; exact h1m2
  refine ⟨hqs, ?_, ?_⟩
  · rintro ⟨q, r⟩ hpos
    rw [hwig_eq (q, r), hval q r]
    match q, r with
    | ⟨0, _⟩, ⟨0, _⟩ => exact fMul_pos hc3_pos (fMul_pos hc6_pos (fOfNat_pos (by omega)))
    | ⟨0, _⟩, ⟨1, _⟩ => exact fMul_pos hc3_pos (fMul_pos hc6_pos (fOfNat_pos (by omega)))
    | ⟨0, _⟩, ⟨2, _⟩ => exact fMul_pos hc3_pos (fMul_pos hc6_pos (fOfNat_pos (by omega)))
    | ⟨1, _⟩, ⟨0, _⟩ => exact fMul_pos hc3_pos (fMul_pos hc6_pos (fOfNat_pos (by omega)))
    | ⟨2, _⟩, ⟨0, _⟩ => exact fMul_pos hc3_pos (fMul_pos hc6_pos (fOfNat_pos (by omega)))
    | ⟨1, _⟩, ⟨1, _⟩ => simp [twoLineSet] at hpos
    | ⟨1, _⟩, ⟨2, _⟩ => simp [twoLineSet] at hpos
    | ⟨2, _⟩, ⟨1, _⟩ => simp [twoLineSet] at hpos
    | ⟨2, _⟩, ⟨2, _⟩ => simp [twoLineSet] at hpos
  · rintro ⟨q, r⟩ hneg
    rw [hwig_eq (q, r), hval q r]
    have hm1_neg : fLt (fNeg fOne : F) fZero := by
      have := fNeg_lt_neg (fZero_lt_one (F := F)); rwa [fNeg_zero] at this
    match q, r with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [twoLineSet] at hneg
    | ⟨0, _⟩, ⟨1, _⟩ => simp [twoLineSet] at hneg
    | ⟨0, _⟩, ⟨2, _⟩ => simp [twoLineSet] at hneg
    | ⟨1, _⟩, ⟨0, _⟩ => simp [twoLineSet] at hneg
    | ⟨2, _⟩, ⟨0, _⟩ => simp [twoLineSet] at hneg
    | ⟨1, _⟩, ⟨1, _⟩ => exact fMul_lt_of_pos_of_neg hc3_pos (fMul_lt_of_pos_of_neg hc6_pos hm1_neg)
    | ⟨1, _⟩, ⟨2, _⟩ => exact fMul_lt_of_pos_of_neg hc3_pos (fMul_lt_of_pos_of_neg hc6_pos hm1_neg)
    | ⟨2, _⟩, ⟨1, _⟩ => exact fMul_lt_of_pos_of_neg hc3_pos (fMul_lt_of_pos_of_neg hc6_pos hm1_neg)
    | ⟨2, _⟩, ⟨2, _⟩ => exact fMul_lt_of_pos_of_neg hc3_pos (fMul_lt_of_pos_of_neg hc6_pos hm1_neg)

/-! ## Section 5: Universal SOS PSD Certificate for ALL Odd Primes p ≥ 5 and Clifford Covariance -/

/-- An explicit finite rank-1 Sum-of-Squares (SOS) PSD dual certificate forbidding any
    quantum state from having its non-negative Wigner support contained in `B`:
    strictly positive weights `w u > 0` on the complement `B u = false` such that
    `∑_{u ∉ B} w u • A(u) = ∑_{s : Fin m} α_s • |u_s⟩⟨u_s|` with all `α_s ≥ 0`. -/
def HasSOSCert (p : Nat) (ζ : Cx F) (B : Pt p → Bool) : Prop :=
  ∃ (w : Pt p → F) (m : Nat) (α : Fin m → F) (vecs : Fin m → Fin p → Cx F),
    (∀ u : Pt p, B u = false → fLt fZero (w u)) ∧
    (∀ s : Fin m, fLe fZero (α s)) ∧
    (∀ i j : Fin p,
      cxSum (fun q : Fin p => cxSum (fun r : Fin p =>
        if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero)) =
      cxSum (fun s : Fin m => cxScale (α s) (outerProd (vecs s) i j)))

/-- Master duality lemma: ANY `HasSOSCert p ζ B` on a proper subset `B` (`∃ u0, B u0 = false`)
    immediately forbids EVERY quantum state `ρ` (pure or mixed) from having `W_ρ < 0` outside `B`. -/
theorem no_quantum_state_of_sos_cert {p : Nat} (hp : IsOddPrime p) {ζ : Cx F}
    {B : Pt p → Bool} (hcert : HasSOSCert p ζ B)
    (u0 : Pt p) (hu0 : B u0 = false) (ρ : Mat p F) (hρ : IsQuantumState p ρ) :
    ∃ u : Pt p, B u = false ∧ fLe fZero (wigner p ζ ρ u) := by
  have hp0 : 0 < p := by have := hp.1; omega
  by_cases hex : ∃ u : Pt p, B u = false ∧ fLe fZero (wigner p ζ ρ u)
  · exact hex
  · exfalso
    have hall_neg : ∀ u : Pt p, B u = false → fLt (wigner p ζ ρ u) fZero := by
      intro u hu
      rcases OrdField.lt_total (wigner p ζ ρ u) fZero with hlt | heq | hgt
      · exact hlt
      · exact (hex ⟨u, hu, Or.inr heq.symm⟩).elim
      · exact (hex ⟨u, hu, Or.inl hgt⟩).elim
    rcases hcert with ⟨w, m, α, vecs, hw_pos, hα_nn, hmat⟩
    -- Evaluate ∑_{u ∉ B} w(u) * W_ρ(u) two ways:
    -- (1) Strictly negative since w(u) > 0, W_ρ(u) < 0, and u0 ∉ B!
    let term : Pt p → F := fun u => if B u = false then fMul (w u) (wigner p ζ ρ u) else fZero
    have hsum_neg : fLt (fSumAG term) fZero := by
      unfold fSumAG
      have hrow_le : ∀ q : Fin p, fLe (fSum (fun r : Fin p => term (q, r))) fZero := by
        intro q
        have hneg_nn : fLe fZero (fSum (fun r : Fin p => fNeg (term (q, r)))) := by
          apply fSum_nonneg; intro r
          dsimp [term]
          by_cases hB : B (q, r) = false
          · simp only [hB, ↓reduceIte]
            exact Or.inl (fNeg_pos_of_neg (fMul_lt_of_pos_of_neg (hw_pos _ hB) (hall_neg _ hB)))
          · simp [hB, fNeg_zero]; exact fLe_refl (fZero : F)
        have hsumNeg : ∀ (k : Nat) (hk : k ≤ p),
            fSumAux (fun r => fNeg (term (q, r))) k hk = fNeg (fSumAux (fun r => term (q, r)) k hk) := by
          intro k hk; induction k with
          | zero => exact fNeg_zero.symm
          | succ k ihk => unfold fSumAux; rw [ihk (Nat.le_of_succ_le hk), fNeg_add_distrib]
        unfold fSum at hneg_nn ⊢
        rw [hsumNeg] at hneg_nn
        have := fNeg_le_neg hneg_nn
        rwa [fNeg_neg, fNeg_zero] at this
      have hrow_u0 : fLt (fSum (fun r : Fin p => term (u0.1, r))) fZero := by
        apply fSum_lt_zero _ (fun r => by
          dsimp [term]
          by_cases hB : B (u0.1, r) = false
          · simp only [hB, ↓reduceIte]
            exact Or.inl (fMul_lt_of_pos_of_neg (hw_pos _ hB) (hall_neg _ hB))
          · simp [hB]; exact fLe_refl (fZero : F)) u0.2
        dsimp [term]
        simp only [hu0, ↓reduceIte]
        exact fMul_lt_of_pos_of_neg (hw_pos u0 hu0) (hall_neg u0 hu0)
      exact fSum_lt_zero _ hrow_le u0.1 hrow_u0
    -- (2) Non-negative since ∑_{u ∉ B} w(u) W_ρ(u) = (1/p) * ∑_s α_s (vecs s)† ρ (vecs s) ≥ 0!
    have hsum_nn : fLe fZero (fSumAG term) := by
      let C : Mat p F := fun i j =>
        cxSum (fun q : Fin p => cxSum (fun r : Fin p =>
          if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero))
      have hL : fSumAG term = fMul (fInv (fOfNat p)) (trMul C ρ).re := by
        unfold fSumAG term
        have hinner : ∀ q : Fin p,
            fSum (fun r : Fin p => if B (q, r) = false then fMul (w (q, r)) (wigner p ζ ρ (q, r)) else fZero) =
            fMul (fInv (fOfNat p))
              (cxSum (fun r : Fin p =>
                if B (q, r) = false then cxScale (w (q, r)) (trMul (phasePointOp p ζ (q, r)) ρ) else cxZero)).re := by
          intro q
          rw [cxSum_re, ← fSum_smul]
          apply fSum_congr; intro r
          by_cases hB : B (q, r) = false
          · simp only [hB, ↓reduceIte, wigner, cxScale]
            rw [← fMul_assoc, fMul_comm (w (q, r)), fMul_assoc]
          · simp [hB, cxZero, fMul_zero]
        rw [fSum_congr hinner, fSum_smul, ← cxSum_re]
        congr 1; congr 1
        -- Swap sums in trMul C ρ
        unfold trMul C
        calc cxSum (fun q => cxSum (fun r =>
                if B (q, r) = false then cxScale (w (q, r))
                  (cxSum (fun i => cxSum (fun j => cxMul (phasePointOp p ζ (q, r) i j) (ρ j i))))
                else cxZero))
            = cxSum (fun q => cxSum (fun r => cxSum (fun i => cxSum (fun j =>
                cxMul (if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero)
                      (ρ j i))))) := by
              apply cxSum_congr; intro q; apply cxSum_congr; intro r
              by_cases hB : B (q, r) = false
              · simp only [hB, ↓reduceIte, cxScale_eq_mul, ← cxSum_mul_left]
                apply cxSum_congr; intro i
                apply cxSum_congr; intro j
                rw [← cxMul_assoc]
              · simp [hB, cxZero_mul, cxSum_zero]
          _ = cxSum (fun i => cxSum (fun j => cxSum (fun q => cxSum (fun r =>
                cxMul (if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero)
                      (ρ j i))))) := by
              rw [cxSum_swap (fun q r => _)]
              -- Swap (r, q) past (i, j)
              have hswap2 : ∀ (g : Fin p → Fin p → Fin p → Fin p → Cx F),
                  cxSum (fun r => cxSum (fun q => cxSum (fun i => cxSum (fun j => g q r i j)))) =
                  cxSum (fun i => cxSum (fun j => cxSum (fun q => cxSum (fun r => g q r i j)))) := by
                intro g
                calc cxSum (fun r => cxSum (fun q => cxSum (fun i => cxSum (fun j => g q r i j))))
                    = cxSum (fun r => cxSum (fun i => cxSum (fun q => cxSum (fun j => g q r i j)))) := by
                        apply cxSum_congr; intro r; exact cxSum_swap _
                  _ = cxSum (fun i => cxSum (fun r => cxSum (fun q => cxSum (fun j => g q r i j)))) := cxSum_swap _
                  _ = cxSum (fun i => cxSum (fun r => cxSum (fun j => cxSum (fun q => g q r i j)))) := by
                        apply cxSum_congr; intro i; apply cxSum_congr; intro r; exact cxSum_swap _
                  _ = cxSum (fun i => cxSum (fun j => cxSum (fun r => cxSum (fun q => g q r i j)))) := by
                        apply cxSum_congr; intro i; exact cxSum_swap _
                  _ = cxSum (fun i => cxSum (fun j => cxSum (fun q => cxSum (fun r => g q r i j)))) := by
                        apply cxSum_congr; intro i; apply cxSum_congr; intro j; exact cxSum_swap _
              exact hswap2 _
          _ = cxSum (fun i => cxSum (fun j =>
                cxMul (cxSum (fun q => cxSum (fun r =>
                  if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero))) (ρ j i))) := by
              apply cxSum_congr; intro i; apply cxSum_congr; intro j
              rw [← cxSum_mul_right]
              apply cxSum_congr; intro q
              rw [← cxSum_mul_right]
      rw [hL]
      apply fMul_nonneg (Or.inl (fInv_pos (fOfNat_pos hp0)))
      have htr_rhs : trMul C ρ =
          cxSum (fun s : Fin m => cxScale (α s) (quadForm ρ (vecs s))) := by
        unfold trMul
        have hC : ∀ i j : Fin p, C i j = cxSum (fun s : Fin m => cxScale (α s) (outerProd (vecs s) i j)) := hmat
        calc cxSum (fun i => cxSum (fun j => cxMul (C i j) (ρ j i)))
            = cxSum (fun i => cxSum (fun j => cxSum (fun s =>
                cxMul (cxScale (α s) (outerProd (vecs s) i j)) (ρ j i)))) := by
              apply cxSum_congr; intro i; apply cxSum_congr; intro j
              rw [hC i j, cxSum_mul_right]
          _ = cxSum (fun s => cxSum (fun i => cxSum (fun j =>
                cxMul (cxScale (α s) (outerProd (vecs s) i j)) (ρ j i)))) := by
              calc cxSum (fun i => cxSum (fun j => cxSum (fun s => _)))
                  = cxSum (fun i => cxSum (fun s => cxSum (fun j => _))) := by
                      apply cxSum_congr; intro i; exact cxSum_swap _
                _ = cxSum (fun s => cxSum (fun i => cxSum (fun j => _))) := cxSum_swap _
          _ = cxSum (fun s => cxScale (α s) (quadForm ρ (vecs s))) := by
              apply cxSum_congr; intro s
              rw [← trMul_outerProd, cxScale_eq_mul]
              unfold trMul
              rw [← cxSum_mul_left]
              apply cxSum_congr; intro i
              rw [← cxSum_mul_left]
              apply cxSum_congr; intro j
              rw [cxScale_eq_mul, cxMul_assoc]
      rw [htr_rhs, cxSum_re]
      apply fSum_nonneg; intro s
      exact fMul_nonneg (hα_nn s) (hρ.2.1 (vecs s))
    exact fNot_lt_of_le hsum_nn hsum_neg

/-- Line-containing Jamison minimal blocking set `B_y = {q = 0} ∪ {(q, y q) : q ≠ 0}`. -/
def lineBlockingSet (p : Nat) (y : Fin p → Fin p) : Pt p → Bool :=
  fun u => decide (u.1.val = 0 ∨ u.2 = y u.1)

/-- Explicit positive cosine weight `w_y(q, r) = 1 + (2 / (p - 2)) * (ζ^(2 * q * (r - y q))).re`. -/
def lineWeight (p : Nat) (ζ : Cx F) (y : Fin p → Fin p) (u : Pt p) : F :=
  fAdd fOne (fMul (fMul (fOfNat 2) (fInv (fOfNat (p - 2))))
    (cxPow ζ ((2 * u.1.val * (u.2.val + p - (y u.1).val)) % p)).re)

/-- **Theorem 5 (`line_blocking_sos_identity_all_odd_primes`) — UNIVERSAL ALGEBRAIC SOS OBSTRUCTION**:
    For EVERY odd prime `p ≥ 5`, EVERY `OrdField F` with primitive `p`-th root `ζ`, and
    EVERY `y : Fin p → Fin p`:
      1. Every complement weight satisfies `(p - 4) / (p - 2) ≤ w_y(u)` and `0 < w_y(u)`;
      2. `HasSOSCert p ζ (lineBlockingSet p y)` holds via the exact rank-1 SOS matrix
         `(p / (p - 2)) ∑_{1 ≤ i < j < p, (i + j) % p ≠ 0} |u_{ij}⟩⟨u_{ij}|`! -/
theorem line_blocking_sos_identity_all_odd_primes {p : Nat} (hp : IsOddPrime p) (hp5 : 5 ≤ p)
    {ζ : Cx F} (hζ : IsPrimRoot p ζ) (y : Fin p → Fin p) :
    (∀ u : Pt p, fLe (fMul (fOfNat (p - 4)) (fInv (fOfNat (p - 2)))) (lineWeight p ζ y u) ∧
                 fLt fZero (lineWeight p ζ y u)) ∧
    HasSOSCert p ζ (lineBlockingSet p y) := by
  have hp0 : 0 < p := by omega
  have hodd : p % 2 = 1 := hp.2.1
  have hpm2_pos : fLt (fZero : F) (fOfNat (p - 2)) := fOfNat_pos (by omega)
  have hpm2_ne : (fOfNat (p - 2) : F) ≠ fZero := (fNe_of_lt hpm2_pos).symm
  have hinv_pm2_pos : fLt (fZero : F) (fInv (fOfNat (p - 2))) := fInv_pos hpm2_pos
  -- Part 1: Strict positivity `w_y(u) ≥ (p - 4) / (p - 2) > 0` via the ordered-field unit-circle bound!
  have hwt_pos : ∀ u : Pt p,
      fLe (fMul (fOfNat (p - 4)) (fInv (fOfNat (p - 2)))) (lineWeight p ζ y u) ∧
      fLt fZero (lineWeight p ζ y u) := by
    intro u
    have hre_ge := (re_pow_unit_bounds ζ hζ.unit ((2 * u.1.val * (u.2.val + p - (y u.1).val)) % p)).1
    have h2pos : fLt (fZero : F) (fMul (fOfNat 2) (fInv (fOfNat (p - 2)))) :=
      fMul_pos (fOfNat_pos (by omega)) hinv_pm2_pos
    have hmul_le := fMul_le_mul_of_nonneg_left (Or.inl h2pos) hre_ge
    have hadd_le := fAdd_le_add (fLe_refl (fOne : F)) hmul_le
    have hlhs_eq : fAdd (fOne : F) (fMul (fMul (fOfNat 2) (fInv (fOfNat (p - 2)))) (fNeg fOne)) =
        fMul (fOfNat (p - 4)) (fInv (fOfNat (p - 2))) := by
      have h1 : (fOne : F) = fMul (fOfNat (p - 2)) (fInv (fOfNat (p - 2))) :=
        (fMul_inv hpm2_ne).symm
      have hsplit : (fOfNat (p - 2) : F) = fAdd (fOfNat (p - 4)) (fOfNat 2) := by
        have : p - 2 = (p - 4) + 2 := by omega
        rw [this, fOfNat_add]
      rw [fMul_neg _ fOne, fMul_one, h1, hsplit, fRight_distrib, fAdd_assoc,
          fAdd_neg, fAdd_zero]
    rw [hlhs_eq] at hadd_le
    have hlb_pos : fLt (fZero : F) (fMul (fOfNat (p - 4)) (fInv (fOfNat (p - 2)))) :=
      fMul_pos (fOfNat_pos (by omega)) hinv_pm2_pos
    exact ⟨hadd_le, fLt_of_lt_of_le hlb_pos hadd_le⟩
  refine ⟨hwt_pos, ?_⟩
  -- Part 2: Exact rank-1 SOS identity over all ordered pairs (i, j) in Fin p × Fin p
  -- Index `s : Fin (p * p)` encodes `(a, b) = (s / p, s % p)`.
  -- For `1 ≤ a < b < p` with `(a + b) % p ≠ 0`, `α s = p / (p - 2)` and `u_{a,b} = e_a - ζ^{-y(q)(a - b)} e_b`;
  -- otherwise `α s = 0`.
  let validPair (a b : Fin p) : Bool :=
    decide (0 < a.val ∧ a.val < b.val ∧ (a.val + b.val) % p ≠ 0)
  let cCoeff : F := fMul (fOfNat p) (fInv (fOfNat (p - 2)))
  have hcCoeff_nn : fLe fZero cCoeff :=
    Or.inl (fMul_pos (fOfNat_pos hp0) hinv_pm2_pos)
  let pairVec (a b : Fin p) : Fin p → Cx F := fun k =>
    if k = a then cxOne
    else if k = b then
      let q : Fin p := ⟨(inv2 p * (a.val + b.val)) % p, Nat.mod_lt _ hp0⟩
      cxNeg (cxPow ζ (((y q).val * (b.val + p - a.val)) % p))
    else cxZero
  let α : Fin (p * p) → F := fun s =>
    let a : Fin p := ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
    let b : Fin p := ⟨s.val % p, Nat.mod_lt _ hp0⟩
    if validPair a b then cCoeff else fZero
  let vecs : Fin (p * p) → Fin p → Cx F := fun s =>
    let a : Fin p := ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
    let b : Fin p := ⟨s.val % p, Nat.mod_lt _ hp0⟩
    pairVec a b
  refine ⟨lineWeight p ζ y, p * p, α, vecs, fun u _ => (hwt_pos u).2, fun s => ?_, fun i j => ?_⟩
  · dsimp [α]
    cases validPair _ _
    · exact fLe_refl fZero
    · exact hcCoeff_nn
  · -- Prove LHS_{i,j} = RHS_{i,j} entrywise!
    -- First rewrite RHS as a double sum over `a : Fin p`, `b : Fin p`!
    have hrhs_double :
        cxSum (fun s : Fin (p * p) => cxScale (α s) (outerProd (vecs s) i j)) =
        cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
          if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero)) := by
      -- General flattening identity: `cxSum over Fin (p*p) = cxSum over a : Fin p, b : Fin p`
      have hflat : ∀ (g : Fin p → Fin p → Cx F),
          cxSum (fun s : Fin (p * p) =>
            g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
              ⟨s.val % p, Nat.mod_lt _ hp0⟩) =
          cxSum (fun a : Fin p => cxSum (fun b : Fin p => g a b)) := by
        intro g
        have hstep : ∀ (k : Nat) (hk : k ≤ p),
            cxSumAux (fun s : Fin (p * p) =>
              g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                ⟨s.val % p, Nat.mod_lt _ hp0⟩) (k * p) (Nat.mul_le_mul_right p hk) =
            cxSumAux (fun a : Fin p => cxSum (fun b : Fin p => g a b)) k hk := by
          intro k hk
          induction k with
          | zero =>
            have heq0 : ∀ (n : Nat) (h1 : n ≤ p * p), n = 0 →
                cxSumAux (fun s : Fin (p * p) =>
                  g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                    ⟨s.val % p, Nat.mod_lt _ hp0⟩) n h1 = cxZero := by
              rintro _ _ rfl; rfl
            exact heq0 (0 * p) _ (Nat.zero_mul p)
          | succ k ih =>
            have hrow : ∀ (m : Nat) (hm : m ≤ p),
                cxSumAux (fun s : Fin (p * p) =>
                  g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                    ⟨s.val % p, Nat.mod_lt _ hp0⟩) (k * p + m) (by
                  have : (k + 1) * p = k * p + p := Nat.succ_mul k p
                  have := Nat.mul_le_mul_right p hk; omega) =
                cxAdd (cxSumAux (fun s : Fin (p * p) =>
                  g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                    ⟨s.val % p, Nat.mod_lt _ hp0⟩) (k * p) (Nat.mul_le_mul_right p (Nat.le_of_succ_le hk)))
                  (cxSumAux (fun b : Fin p => g ⟨k, hk⟩ b) m hm) := by
              intro m hm
              induction m with
              | zero => simp [cxSumAux, cxAdd_zero]
              | succ m ihm =>
                change cxAdd (cxSumAux _ (k * p + m) _) _ = cxAdd _ (cxAdd (cxSumAux _ m _) _)
                rw [ihm (Nat.le_of_succ_le hm), cxAdd_assoc]
                congr 1; congr 1
                have hdiv : (k * p + m) / p = k := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
                have hmod : (k * p + m) % p = m := by
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                have hf1 : (⟨(k * p + m) / p, Nat.div_lt_of_lt_mul (by
                    have : (k + 1) * p = k * p + p := Nat.succ_mul k p
                    have := Nat.mul_le_mul_right p hk; omega)⟩ : Fin p) = ⟨k, hk⟩ := Fin.ext hdiv
                have hf2 : (⟨(k * p + m) % p, Nat.mod_lt _ hp0⟩ : Fin p) = ⟨m, by omega⟩ := Fin.ext hmod
                change g ⟨(k * p + m) / p, _⟩ ⟨(k * p + m) % p, _⟩ = g ⟨k, hk⟩ ⟨m, hm⟩
                rw [hf1, hf2]
            have hkp : (k + 1) * p = k * p + p := Nat.succ_mul k p
            have h1 := hrow p (Nat.le_refl p)
            have heq_aux : ∀ (n1 n2 : Nat) (h1 : n1 ≤ p * p) (h2 : n2 ≤ p * p) (hn : n1 = n2),
                cxSumAux (fun s : Fin (p * p) =>
                  g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                    ⟨s.val % p, Nat.mod_lt _ hp0⟩) n1 h1 =
                cxSumAux (fun s : Fin (p * p) =>
                  g ⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩
                    ⟨s.val % p, Nat.mod_lt _ hp0⟩) n2 h2 := by
              intro n1 n2 h1 h2 hn; subst hn; rfl
            rw [heq_aux ((k + 1) * p) (k * p + p) (Nat.mul_le_mul_right p hk)
                  (by rw [← hkp]; exact Nat.mul_le_mul_right p hk) hkp, h1, ih (Nat.le_of_succ_le hk)]
            rfl
        exact hstep p (Nat.le_refl p)
      have hbody : ∀ a b : Fin p,
          cxScale (if validPair a b then cCoeff else fZero) (outerProd (pairVec a b) i j) =
          if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero := by
        intro a b
        cases validPair a b
        · simp [cxScale, fZero_mul]; rfl
        · rfl
      calc cxSum (fun s : Fin (p * p) => cxScale (α s) (outerProd (vecs s) i j))
          = cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
              cxScale (if validPair a b then cCoeff else fZero) (outerProd (pairVec a b) i j))) :=
            hflat (fun a b => cxScale (if validPair a b then cCoeff else fZero) (outerProd (pairVec a b) i j))
        _ = cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
              if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero)) := by
            apply cxSum_congr; intro a; apply cxSum_congr; intro b; exact hbody a b
    rw [hrhs_double]
    -- Helper: `2 * (ζ^k).re = ζ^k + conj(ζ^k)` as a `Cx F` identity!
    have h2re_cx : ∀ k : Nat,
        cxReal (fMul (fOfNat 2) (cxPow ζ k).re) = cxAdd (cxPow ζ k) (cxConj (cxPow ζ k)) := by
      intro k
      apply cxExt
      · simp only [cxReal, cxAdd, cxConj]
        have h2 : (fOfNat 2 : F) = fAdd fOne fOne := by
          change fAdd (fAdd fZero fOne) fOne = _; rw [fZero_add]
        rw [h2, fRight_distrib, fOne_mul]
      · simp only [cxReal, cxAdd, cxConj]
        exact (fAdd_neg _).symm
    -- Helper: sum of `ζ^(c * r)` excluding `r = r0` when `c % p ≠ 0` equals `- ζ^(c * r0)`!
    have hsum_exc : ∀ (c : Nat) (hc : c % p ≠ 0) (r0 : Fin p),
        cxSum (fun r : Fin p => if r = r0 then cxZero else cxPow ζ (c * r.val)) =
        cxNeg (cxPow ζ (c * r0.val)) := by
      intro c hc r0
      have htot := cxSum_primRoot_mul_eq_zero hp hζ c hc
      rw [cxSum_split_one _ r0] at htot
      have hneg := congrArg (fun z => cxAdd (cxNeg (cxPow ζ (c * r0.val))) z) htot
      rw [← cxAdd_assoc, cxNeg_add, cxZero_add, cxAdd_zero] at hneg
      exact hneg
    -- Helper: simplify LHS to a single `q0 = inv2 * (i + j) mod p`!
    let q0 : Fin p := ⟨(inv2 p * (i.val + j.val)) % p, Nat.mod_lt _ hp0⟩
    have hq0_cond : (i.val + j.val) % p = (2 * q0.val) % p := by
      dsimp [q0]
      calc (i.val + j.val) % p
          = (1 * (i.val + j.val)) % p := by rw [Nat.one_mul]
        _ = (((2 * inv2 p) % p) * (i.val + j.val)) % p := by rw [two_mul_inv2_mod (by omega) hodd]
        _ = (2 * (inv2 p * (i.val + j.val))) % p := by
              rw [Nat.mul_mod ((2 * inv2 p) % p) (i.val + j.val) p, Nat.mod_mod,
                  ← Nat.mul_mod (2 * inv2 p) (i.val + j.val) p, Nat.mul_assoc]
        _ = (2 * ((inv2 p * (i.val + j.val)) % p)) % p := by
              rw [Nat.mul_mod 2 ((inv2 p * (i.val + j.val)) % p) p, Nat.mod_mod,
                  ← Nat.mul_mod 2 (inv2 p * (i.val + j.val)) p]
    have hq_uniq : ∀ q : Fin p, (i.val + j.val) % p = (2 * q.val) % p ↔ q = q0 := by
      intro q
      constructor
      · intro h
        apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) q q0
        rw [← h, hq0_cond]
      · intro h; subst h; exact hq0_cond
    have hlhs_q0 :
        cxSum (fun q : Fin p => cxSum (fun r : Fin p =>
          if lineBlockingSet p y (q, r) = false then
            cxScale (lineWeight p ζ y (q, r)) (phasePointOp p ζ (q, r) i j)
          else cxZero)) =
        if q0.val = 0 then cxZero
        else cxSum (fun r : Fin p =>
          if r = y q0 then cxZero
          else cxScale (lineWeight p ζ y (q0, r)) (cxPow ζ ((r.val * (i.val + p - j.val)) % p))) := by
      have hterm : ∀ q : Fin p,
          cxSum (fun r : Fin p =>
            if lineBlockingSet p y (q, r) = false then
              cxScale (lineWeight p ζ y (q, r)) (phasePointOp p ζ (q, r) i j)
            else cxZero) =
          if q = q0 then
            if q0.val = 0 then cxZero
            else cxSum (fun r : Fin p =>
              if r = y q0 then cxZero
              else cxScale (lineWeight p ζ y (q0, r)) (cxPow ζ ((r.val * (i.val + p - j.val)) % p)))
          else cxZero := by
        intro q
        by_cases hqq0 : q = q0
        · subst hqq0
          simp only [↓reduceIte]
          by_cases hq0z : q0.val = 0
          · simp only [hq0z, ↓reduceIte]
            have hall : ∀ r : Fin p,
                (if lineBlockingSet p y (q0, r) = false then
                  cxScale (lineWeight p ζ y (q0, r)) (phasePointOp p ζ (q0, r) i j) else cxZero) = cxZero := by
              intro r; simp [lineBlockingSet, hq0z]
            rw [cxSum_congr hall, cxSum_zero]
          · simp only [hq0z, ↓reduceIte]
            apply cxSum_congr; intro r
            by_cases hry : r = y q0
            · simp [lineBlockingSet, hq0z, hry]
            · simp only [lineBlockingSet, hq0z, hry, false_or, decide_false, ↓reduceIte,
                         phasePointOp, hq0_cond]
        · simp only [hqq0, ↓reduceIte]
          have hnc : ¬ ((i.val + j.val) % p = (2 * q.val) % p) := fun hc => hqq0 ((hq_uniq q).mp hc)
          have hall : ∀ r : Fin p,
              (if lineBlockingSet p y (q, r) = false then
                cxScale (lineWeight p ζ y (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero) = cxZero := by
            intro r
            by_cases hB : lineBlockingSet p y (q, r) = false
            · simp only [hB, ↓reduceIte, phasePointOp, hnc]
              exact cxExt (fMul_zero _) (fMul_zero _)
            · simp [hB]
          rw [cxSum_congr hall, cxSum_zero]
      rw [cxSum_congr hterm, cxSum_single]
    rw [hlhs_q0]
    -- Now split into the 4 clean mathematical cases!
    by_cases hsum0 : (i.val + j.val) % p = 0
    · -- CASE 1: `(i + j) % p = 0` → `q0 = 0`, LHS = 0, RHS = 0!
      have hq0z : q0.val = 0 := by
        dsimp [q0]
        rw [Nat.mul_mod, hsum0, Nat.mul_zero, Nat.zero_mod]
      simp only [hq0z, ↓reduceIte]
      symm
      have hrhs0 : ∀ a : Fin p, cxSum (fun b : Fin p =>
          if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
        intro a
        have hb0 : ∀ b : Fin p,
            (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
          intro b
          by_cases hv : validPair a b = true
          · simp only [hv, ↓reduceIte]
            simp only [validPair, decide_eq_true_eq] at hv
            have hne_ab : a ≠ b := fun h => by subst h; omega
            have hzero_op : outerProd (pairVec a b) i j = cxZero := by
              unfold outerProd
              dsimp [pairVec]
              by_cases hia : i = a
              · subst hia
                by_cases hja : j = i
                · subst hja
                  -- 2 * j ≡ 0 (mod p) → j = 0, contradicting 0 < a.val!
                  exfalso
                  have hj0 : j = ⟨0, hp0⟩ := by
                    apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) j ⟨0, hp0⟩
                    have : 2 * j.val = j.val + j.val := by omega
                    rw [this, hsum0]; simp
                  have : j.val = 0 := congrArg Fin.val hj0
                  omega
                · by_cases hjb : j = b
                  · subst hjb; exact (hv.2.2 hsum0).elim
                  · have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
                    simp only [↓reduceIte, hja, hjb, hconj0, cxMul_zero]
              · by_cases hib : i = b
                · subst hib
                  by_cases hja : j = a
                  · subst hja
                    exfalso; apply hv.2.2; rw [Nat.add_comm]; exact hsum0
                  · by_cases hjb : j = i
                    · subst hjb
                      exfalso
                      have hj0 : j = ⟨0, hp0⟩ := by
                        apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) j ⟨0, hp0⟩
                        have : 2 * j.val = j.val + j.val := by omega
                        rw [this, hsum0]; simp
                      have : j.val = 0 := congrArg Fin.val hj0
                      omega
                    · have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
                      simp only [hia, ↓reduceIte, hja, hjb, hconj0, cxMul_zero]
                · simp only [hia, hib, ↓reduceIte, cxZero_mul]
            rw [hzero_op]; exact cxExt (fMul_zero _) (fMul_zero _)
          · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        rw [cxSum_congr hb0, cxSum_zero]
      rw [cxSum_congr hrhs0, cxSum_zero]
    · -- `(i + j) % p ≠ 0`, so `q0.val ≠ 0`!
      have hq0_ne : q0.val ≠ 0 := by
        intro hz
        have : (i.val + j.val) % p = 0 := by rw [hq0_cond, hz, Nat.mul_zero, Nat.zero_mod]
        exact hsum0 this
      simp only [hq0_ne, ↓reduceIte]
      -- Expand `w_y(q0, r) * ζ^{r(i - j)}` into 3 clean character terms!
      have hsplit3 :
          cxSum (fun r : Fin p =>
            if r = y q0 then cxZero
            else cxScale (lineWeight p ζ y (q0, r)) (cxPow ζ ((r.val * (i.val + p - j.val)) % p))) =
          cxAdd (cxSum (fun r : Fin p =>
              if r = y q0 then cxZero else cxPow ζ ((i.val + p - j.val) * r.val)))
            (cxScale (fInv (fOfNat (p - 2)))
              (cxAdd
                (cxMul (cxPow ζ (((p - (2 * q0.val * (y q0).val) % p) % p)))
                  (cxSum (fun r : Fin p =>
                    if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val))))
                (cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
                  (cxSum (fun r : Fin p =>
                    if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val)))))) := by
        -- Prove termwise for every `r : Fin p`!
        let invpm2 : F := fInv (fOfNat (p - 2))
        have hterm : ∀ r : Fin p,
            (if r = y q0 then cxZero
             else cxScale (lineWeight p ζ y (q0, r)) (cxPow ζ ((r.val * (i.val + p - j.val)) % p))) =
            cxAdd
              (if r = y q0 then cxZero else cxPow ζ ((i.val + p - j.val) * r.val))
              (cxScale invpm2
                (cxAdd
                  (cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
                    (if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val)))
                  (cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
                    (if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val))))) := by
          intro r
          by_cases hry : r = y q0
          · simp only [hry, ↓reduceIte, cxMul_zero, cxAdd_zero, cxZero_add]
            exact (cxExt (fMul_zero _) (fMul_zero _)).symm
          · simp only [hry, ↓reduceIte, lineWeight]
            -- Rewrite `cxScale (1 + (2 * invpm2) * re(ζ^E)) Z = Z + invpm2 * ((ζ^E + conj(ζ^E)) * Z)`
            let E := (2 * q0.val * (r.val + p - (y q0).val)) % p
            let Z := cxPow ζ ((r.val * (i.val + p - j.val)) % p)
            have hscale : cxScale (fAdd fOne (fMul (fMul (fOfNat 2) invpm2) (cxPow ζ E).re)) Z =
                cxAdd Z (cxScale invpm2 (cxAdd (cxMul (cxPow ζ E) Z) (cxMul (cxConj (cxPow ζ E)) Z))) := by
              rw [cxScale_eq_mul, cxReal_add, cxRight_distrib,
                  show cxReal fOne = cxOne from rfl, cxOne_mul]
              congr 1
              rw [cxScale_eq_mul, ← cxRight_distrib, ← cxMul_assoc]
              congr 1
              have hre : fMul (fMul (fOfNat 2) invpm2) (cxPow ζ E).re =
                         fMul invpm2 (fMul (fOfNat 2) (cxPow ζ E).re) := by
                rw [fMul_comm (fOfNat 2) invpm2, fMul_assoc]
              rw [hre, cxReal_mul, h2re_cx E]
            rw [hscale]
            congr 1
            · dsimp [Z]; rw [cxPow_mod hζ _ hp0, Nat.mul_comm]
            · congr 1
              congr 1
              · -- Term +: ζ^E * Z = ζ^{-(2*q0*y)} * ζ^{2*i*r}
                dsimp [Z]
                rw [← cxPow_add, ← cxPow_add,
                    ← cxPow_mod hζ (E + (r.val * (i.val + p - j.val)) % p) hp0,
                    ← cxPow_mod hζ ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * i.val * r.val) hp0]
                congr 1
                have h2q : (2 * q0.val) % p = (i.val + j.val) % p := hq0_cond.symm
                -- Check: (2*q0*(r + p - y) + r*(i + p - j)) ≡ ((p - (2*q0*y)%p)%p + 2*i*r) (mod p)
                have hmod_cancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
                  intro x1 x2 w h
                  have h1 := Nat.mod_lt x1 hp0; have h2 := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
                  have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
                  have hc : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
                    intro x hx; by_cases hlt : x + w % p < p
                    · simp [hlt, Nat.mod_eq_of_lt hlt]
                    · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hc (x1 % p) h1, hc (x2 % p) h2] at h'
                  by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
                    simp only [c1, c2, ↓reduceIte] at h' <;> omega
                apply hmod_cancel _ _ (2 * q0.val * (y q0).val + r.val * j.val)
                have hL : (E + (r.val * (i.val + p - j.val)) % p + (2 * q0.val * (y q0).val + r.val * j.val)) % p =
                    ((i.val + j.val) * r.val + r.val * i.val) % p := by
                  dsimp [E]
                  have h1 : (2 * q0.val * (r.val + p - (y q0).val) + 2 * q0.val * (y q0).val) =
                            2 * q0.val * r.val + p * (2 * q0.val) := by
                    have hy := (y q0).isLt
                    rw [← Nat.mul_add]
                    have : r.val + p - (y q0).val + (y q0).val = r.val + p := by omega
                    rw [this, Nat.mul_add, Nat.mul_comm (2 * q0.val) p]
                  have h2 : (r.val * (i.val + p - j.val) + r.val * j.val) =
                            r.val * i.val + p * r.val := by
                    have hj := j.isLt
                    rw [← Nat.mul_add]
                    have : i.val + p - j.val + j.val = i.val + p := by omega
                    rw [this, Nat.mul_add, Nat.mul_comm r.val p]
                  have hdropL : (2 * q0.val * (r.val + p - (y q0).val) % p + r.val * (i.val + p - j.val) % p +
                                 (2 * q0.val * (y q0).val + r.val * j.val)) % p =
                                (2 * q0.val * (r.val + p - (y q0).val) + r.val * (i.val + p - j.val) +
                                 (2 * q0.val * (y q0).val + r.val * j.val)) % p := by
                    rw [Nat.add_mod (_ + _), Nat.add_mod (2 * q0.val * (r.val + p - (y q0).val) % p),
                        Nat.mod_mod, Nat.mod_mod,
                        ← Nat.add_mod (2 * q0.val * (r.val + p - (y q0).val)) (r.val * (i.val + p - j.val)) p,
                        ← Nat.add_mod]
                  rw [hdropL]
                  have hrearr : 2 * q0.val * (r.val + p - (y q0).val) + r.val * (i.val + p - j.val) +
                                (2 * q0.val * (y q0).val + r.val * j.val) =
                                (2 * q0.val * (r.val + p - (y q0).val) + 2 * q0.val * (y q0).val) +
                                (r.val * (i.val + p - j.val) + r.val * j.val) := by omega
                  rw [hrearr, h1, h2]
                  have h3 : (2 * q0.val * r.val + p * (2 * q0.val) + (r.val * i.val + p * r.val)) =
                            (2 * q0.val * r.val + r.val * i.val) + p * (2 * q0.val + r.val) := by
                    rw [Nat.mul_add]; omega
                  rw [h3, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mul_mod (2 * q0.val), h2q,
                      ← Nat.mul_mod, ← Nat.add_mod]
                have hR : ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * i.val * r.val +
                           (2 * q0.val * (y q0).val + r.val * j.val)) % p =
                          ((i.val + j.val) * r.val + r.val * i.val) % p := by
                  have hz : ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * q0.val * (y q0).val) % p = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod]
                    have hlt := Nat.mod_lt (2 * q0.val * (y q0).val) hp0
                    by_cases h0 : (2 * q0.val * (y q0).val) % p = 0
                    · simp [h0]
                    · rw [Nat.mod_eq_of_lt (by omega : p - (2 * q0.val * (y q0).val) % p < p)]
                      have : p - (2 * q0.val * (y q0).val) % p + (2 * q0.val * (y q0).val) % p = p := by omega
                      rw [this, Nat.mod_self]
                  have hrearr : (p - (2 * q0.val * (y q0).val) % p) % p + 2 * i.val * r.val +
                                (2 * q0.val * (y q0).val + r.val * j.val) =
                                ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * q0.val * (y q0).val) +
                                (2 * i.val * r.val + r.val * j.val) := by omega
                  rw [hrearr, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]
                  congr 1
                  rw [Nat.add_mul, Nat.mul_comm r.val i.val, Nat.mul_comm r.val j.val]
                  have : 2 * i.val * r.val = i.val * r.val + i.val * r.val := by
                    rw [show 2 * i.val = i.val + i.val by omega, Nat.add_mul]
                  omega
                rw [hL, hR]
              · -- Term -: conj(ζ^E) * Z = ζ^{2*q0*y} * ζ^{2*(p - j)*r}
                dsimp [Z]
                rw [cxConj_primRoot_pow hζ hp0, ← cxPow_add, ← cxPow_add,
                    ← cxPow_mod hζ ((p - E % p) % p + (r.val * (i.val + p - j.val)) % p) hp0,
                    ← cxPow_mod hζ ((2 * q0.val * (y q0).val) % p + 2 * (p - j.val) * r.val) hp0]
                congr 1
                have h2q : (2 * q0.val) % p = (i.val + j.val) % p := hq0_cond.symm
                have hmod_cancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
                  intro x1 x2 w h
                  have h1 := Nat.mod_lt x1 hp0; have h2 := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
                  have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
                  have hc : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
                    intro x hx; by_cases hlt : x + w % p < p
                    · simp [hlt, Nat.mod_eq_of_lt hlt]
                    · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hc (x1 % p) h1, hc (x2 % p) h2] at h'
                  by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
                    simp only [c1, c2, ↓reduceIte] at h' <;> omega
                apply hmod_cancel _ _ (E + r.val * j.val)
                have hL : ((p - E % p) % p + (r.val * (i.val + p - j.val)) % p + (E + r.val * j.val)) % p =
                          (r.val * i.val) % p := by
                  have hz : ((p - E % p) % p + E) % p = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod]
                    have hlt := Nat.mod_lt E hp0
                    by_cases h0 : E % p = 0
                    · simp [h0]
                    · rw [Nat.mod_eq_of_lt (by omega : p - E % p < p)]
                      have : p - E % p + E % p = p := by omega
                      rw [this, Nat.mod_self]
                  have h2 : (r.val * (i.val + p - j.val) + r.val * j.val) = r.val * i.val + p * r.val := by
                    have hj := j.isLt
                    rw [← Nat.mul_add]
                    have : i.val + p - j.val + j.val = i.val + p := by omega
                    rw [this, Nat.mul_add, Nat.mul_comm r.val p]
                  have hrearr : (p - E % p) % p + (r.val * (i.val + p - j.val)) % p + (E + r.val * j.val) =
                                ((p - E % p) % p + E) + ((r.val * (i.val + p - j.val)) % p + r.val * j.val) := by omega
                  rw [hrearr, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod,
                      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2, Nat.add_mul_mod_self_left]
                have hR : ((2 * q0.val * (y q0).val) % p + 2 * (p - j.val) * r.val + (E + r.val * j.val)) % p =
                          (r.val * i.val) % p := by
                  dsimp [E]
                  have h1 : 2 * q0.val * (y q0).val + 2 * q0.val * (r.val + p - (y q0).val) =
                            2 * q0.val * r.val + p * (2 * q0.val) := by
                    have hy := (y q0).isLt
                    rw [← Nat.mul_add]
                    have : (y q0).val + (r.val + p - (y q0).val) = r.val + p := by omega
                    rw [this, Nat.mul_add, Nat.mul_comm (2 * q0.val) p]
                  have h2 : 2 * (p - j.val) * r.val + 2 * j.val * r.val = p * (2 * r.val) := by
                    have hj := j.isLt
                    rw [← Nat.add_mul, ← Nat.mul_add]
                    have : p - j.val + j.val = p := by omega
                    rw [this, Nat.mul_comm 2 p, Nat.mul_assoc]
                  have hdropR : ((2 * q0.val * (y q0).val) % p + 2 * (p - j.val) * r.val +
                                 (2 * q0.val * (r.val + p - (y q0).val) % p + r.val * j.val)) % p =
                                (2 * q0.val * (y q0).val + 2 * (p - j.val) * r.val +
                                 (2 * q0.val * (r.val + p - (y q0).val) + r.val * j.val)) % p := by
                    rw [Nat.add_mod (_ + _), Nat.add_mod ((2 * q0.val * (y q0).val) % p), Nat.mod_mod,
                        Nat.add_mod (2 * q0.val * (r.val + p - (y q0).val) % p), Nat.mod_mod,
                        ← Nat.add_mod (2 * q0.val * (y q0).val) (2 * (p - j.val) * r.val) p,
                        ← Nat.add_mod (2 * q0.val * (r.val + p - (y q0).val)) (r.val * j.val) p,
                        ← Nat.add_mod]
                  rw [hdropR]
                  have hrearr : 2 * q0.val * (y q0).val + 2 * (p - j.val) * r.val +
                                (2 * q0.val * (r.val + p - (y q0).val) + r.val * j.val) =
                                (2 * q0.val * (y q0).val + 2 * q0.val * (r.val + p - (y q0).val)) +
                                (2 * (p - j.val) * r.val + r.val * j.val) := by omega
                  rw [hrearr, h1]
                  have h3 : 2 * q0.val * r.val + p * (2 * q0.val) + (2 * (p - j.val) * r.val + r.val * j.val) =
                            (2 * q0.val * r.val + 2 * (p - j.val) * r.val + r.val * j.val) + p * (2 * q0.val) := by omega
                  rw [h3, Nat.add_mul_mod_self_left, Nat.add_mod (2 * q0.val * r.val + _),
                      Nat.add_mod (2 * q0.val * r.val), Nat.mul_mod (2 * q0.val), h2q,
                      ← Nat.mul_mod (i.val + j.val),
                      ← Nat.add_mod ((i.val + j.val) * r.val) (2 * (p - j.val) * r.val) p,
                      ← Nat.add_mod]
                  have h4 : (i.val + j.val) * r.val + 2 * (p - j.val) * r.val + r.val * j.val =
                            r.val * i.val + (2 * (p - j.val) * r.val + 2 * j.val * r.val) := by
                    rw [Nat.add_mul, Nat.mul_comm r.val i.val, Nat.mul_comm r.val j.val]
                    have : 2 * j.val * r.val = j.val * r.val + j.val * r.val := by
                      rw [show 2 * j.val = j.val + j.val by omega, Nat.add_mul]
                    omega
                  rw [h4, h2, Nat.add_mul_mod_self_left]
                rw [hL, hR]
        rw [cxSum_congr hterm, cxSum_add]
        congr 1
        have hsc : ∀ g : Fin p → Cx F,
            cxSum (fun r => cxScale invpm2 (g r)) = cxScale invpm2 (cxSum g) := by
          intro g; simp only [cxScale_eq_mul, cxSum_mul_left]
        rw [hsc, cxSum_add, cxSum_mul_left, cxSum_mul_left]
      rw [hsplit3]
      -- Now split into Cases 2 (i = j), 3 (i = 0 or j = 0), and 4 (1 ≤ i, j < p, i ≠ j)!
      by_cases hij : i = j
      · -- CASE 2: Diagonal `i = j` (and `i ≠ 0` since `2*i ≢ 0`)!
        subst hij
        have hi0 : i.val ≠ 0 := by intro hz; apply hsum0; simp [hz]
        have h2i_ne : (2 * i.val) % p ≠ 0 := by
          have := mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < i.val) i.isLt
          exact this
        have h2pi_ne : (2 * (p - i.val)) % p ≠ 0 := by
          have := mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < p - i.val) (by omega : p - i.val < p)
          exact this
        -- Term 1: ∑_{r ≠ y} 1 = p - 1
        have hT1 : cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((i.val + p - i.val) * r.val)) =
            cxReal (fOfNat (p - 1)) := by
          have h1 : ∀ r : Fin p, (if r = y q0 then cxZero else cxPow ζ ((i.val + p - i.val) * r.val)) =
              (if r = y q0 then cxZero else cxOne) := by
            intro r
            by_cases hr : r = y q0
            · simp [hr]
            · simp only [hr, ↓reduceIte]
              rw [← cxPow_mod hζ _ hp0]
              have : ((i.val + p - i.val) * r.val) % p = 0 := by
                have : i.val + p - i.val = p := by omega
                rw [this, Nat.mul_mod_right]
              rw [this]; rfl
          rw [cxSum_congr h1]
          have hsp := cxSum_split_one (fun _ : Fin p => (cxOne : Cx F)) (y q0)
          rw [cxSum_const, cxMul_one] at hsp
          have hsub : cxReal (fOfNat p : F) = cxAdd cxOne (cxReal (fOfNat (p - 1))) := by
            have : p = 1 + (p - 1) := by omega
            conv => lhs; rw [this]
            rw [fOfNat_add, cxReal_add]; change cxAdd (cxReal (fAdd fZero fOne)) _ = _; rw [fZero_add]; rfl
          rw [hsub] at hsp
          have h2 := congrArg (fun z => cxAdd (cxNeg cxOne) z) hsp
          rw [← cxAdd_assoc, ← cxAdd_assoc, cxNeg_add, cxZero_add, cxZero_add] at h2
          exact h2.symm
        -- Term 2 & Term 3 each equal `-1` (since `q0 = i`!)
        have hq0_eq_i : q0 = i := by
          apply mod_mul_inj_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) q0 i
          rw [← hq0_cond]; congr 1; omega
        have hT2 : cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
            (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val))) =
            cxNeg cxOne := by
          rw [hsum_exc (2 * i.val) h2i_ne (y q0), cxMul_neg, ← cxPow_add, ← cxPow_mod hζ _ hp0, hq0_eq_i]
          have hz : ((p - (2 * i.val * (y i).val) % p) % p + 2 * i.val * (y i).val) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod]
            have hlt := Nat.mod_lt (2 * i.val * (y i).val) hp0
            by_cases h0 : (2 * i.val * (y i).val) % p = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - (2 * i.val * (y i).val) % p < p)]
              have : p - (2 * i.val * (y i).val) % p + (2 * i.val * (y i).val) % p = p := by omega
              rw [this, Nat.mod_self]
          rw [hz]; rfl
        have hT3 : cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
            (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * (p - i.val)) * r.val))) =
            cxNeg cxOne := by
          rw [hsum_exc (2 * (p - i.val)) h2pi_ne (y q0), cxMul_neg, ← cxPow_add, ← cxPow_mod hζ _ hp0, hq0_eq_i]
          have hz : ((2 * i.val * (y i).val) % p + 2 * (p - i.val) * (y i).val) % p = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_mul, ← Nat.mul_add]
            have hi := i.isLt
            have : i.val + (p - i.val) = p := by omega
            rw [this, Nat.mul_comm 2 p, Nat.mul_assoc, Nat.mul_mod_right]
          rw [hz]; rfl
        rw [hT1, hT2, hT3]
        -- LHS = (p - 1) + inv(p - 2) * (-2) = p * (p - 3) / (p - 2)
        have hLHS_diag : cxAdd (cxReal (fOfNat (p - 1)))
            (cxScale (fInv (fOfNat (p - 2))) (cxAdd (cxNeg cxOne) (cxNeg cxOne))) =
            cxReal (fMul (fOfNat (p - 3)) cCoeff) := by
          apply cxExt
          · simp only [cxAdd, cxReal, cxScale, cxNeg, cxOne]
            have hneg2 : fAdd (fNeg fOne : F) (fNeg fOne) = fNeg (fOfNat 2) := by
              rw [← fNeg_add_distrib]
              congr 1
              change _ = fAdd (fAdd fZero fOne) fOne
              rw [fZero_add]
            rw [hneg2, fMul_neg]
            -- Check `(p - 1) - 2 / (p - 2) = (p - 3) * p / (p - 2)` by multiplying by `p - 2`!
            have hcancel : ∀ x y : F, fMul (fOfNat (p - 2)) x = fMul (fOfNat (p - 2)) y → x = y := by
              intro x y hxy
              have h1 := congrArg (fun t => fMul (fInv (fOfNat (p - 2))) t) hxy
              rw [← fMul_assoc, ← fMul_assoc] at h1
              have hi' : fMul (fInv (fOfNat (p - 2))) (fOfNat (p - 2)) = fOne := fInv_mul hpm2_ne
              rw [hi', fOne_mul, fOne_mul] at h1
              exact h1
            apply hcancel
            rw [fLeft_distrib, fMul_neg, ← fMul_assoc, fMul_inv hpm2_ne, fOne_mul]
            -- RHS * (p - 2) = (p - 3) * p
            have hRmul : fMul (fOfNat (p - 2)) (fMul (fOfNat (p - 3)) cCoeff) =
                fMul (fOfNat (p - 3)) (fOfNat p) := by
              dsimp [cCoeff]
              rw [fMul_comm (fOfNat (p - 2)), fMul_assoc (fOfNat (p - 3)),
                  fMul_assoc (fOfNat p), fInv_mul hpm2_ne, fMul_one]
            rw [hRmul, ← fOfNat_mul, ← fOfNat_mul]
            have hnat : (p - 2) * (p - 1) = (p - 3) * p + 2 := by
              have h1 : (p - 2) * (p - 1) = (p - 3 + 1) * (p - 1) := by congr 1; omega
              have h2 : (p - 3) * p = (p - 3) * (p - 1 + 1) := by congr 1; omega
              rw [h1, h2, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
              omega
            rw [hnat, fOfNat_add, fAdd_assoc, fAdd_neg, fAdd_zero]
          · simp only [cxAdd, cxReal, cxScale, cxNeg, cxOne, fNeg_zero, fAdd_zero, fMul_zero]
        rw [hLHS_diag]
        -- Now compute RHS diagonal: exact number of valid pairs containing `i` is `p - 3`!
        have hrhs_diag :
            cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
              if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i i) else cxZero)) =
            cxReal (fMul (fOfNat (p - 3)) cCoeff) := by
          -- Every valid pair `(a, b)` with `a = i` or `b = i` contributes `cxReal cCoeff`; all others 0!
          have hcell : ∀ a b : Fin p,
              (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i i) else cxZero) =
              if (a = i ∧ validPair i b) ∨ (b = i ∧ validPair a i) then cxReal cCoeff else cxZero := by
            intro a b
            by_cases hv : validPair a b = true
            · simp only [hv, ↓reduceIte]
              have hne_ab : a ≠ b := by
                simp only [validPair, decide_eq_true_eq] at hv; intro h; subst h; omega
              by_cases hia : a = i
              · subst hia
                have hor : (a = a ∧ validPair a b = true) ∨ (b = a ∧ validPair a a = true) := Or.inl ⟨rfl, hv⟩
                have hconj1 : cxConj (cxOne : Cx F) = cxOne := cxExt rfl fNeg_zero
                rw [ite_eq_left_iff.mpr (fun h => (h hor).elim)]
                simp only [outerProd, pairVec, ↓reduceIte, hconj1, cxMul_one]
                exact cxExt (fMul_one _) (fMul_zero _)
              · by_cases hib : b = i
                · subst hib
                  have hor : (a = b ∧ validPair b b = true) ∨ (b = b ∧ validPair a b = true) := Or.inr ⟨rfl, hv⟩
                  have hne' : b ≠ a := fun h => hne_ab h.symm
                  have hnn : ∀ z : Cx F, cxNeg (cxNeg z) = z := fun z => cxExt (fNeg_neg _) (fNeg_neg _)
                  rw [ite_eq_left_iff.mpr (fun h => (h hor).elim)]
                  simp only [outerProd, pairVec, hne', ↓reduceIte]
                  rw [cxConj_neg, cxNeg_mul, cxMul_neg, hnn, cxPow_unit ζ hζ.unit]
                  exact cxExt (fMul_one _) (fMul_zero _)
                · have hne1 : i ≠ a := fun h => hia h.symm
                  have hne2 : i ≠ b := fun h => hib h.symm
                  have hnor : ¬ ((a = i ∧ validPair i b = true) ∨ (b = i ∧ validPair a i = true)) := by
                    rintro (⟨h, _⟩ | ⟨h, _⟩)
                    · exact hia h
                    · exact hib h
                  simp only [hnor, ↓reduceIte, outerProd, pairVec, hne1, hne2, cxZero_mul]
                  exact cxExt (fMul_zero _) (fMul_zero _)
            · have hnor : ¬ ((a = i ∧ validPair i b = true) ∨ (b = i ∧ validPair a i = true)) := by
                rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hv h
              simp only [hv, Bool.false_eq_true, hnor, ↓reduceIte]
          rw [cxSum_congr (fun a => cxSum_congr (fun b => hcell a b))]
          -- Split into `a = i` (b > i, i + b ≢ 0) + `b = i` (0 < a < i, a + i ≢ 0) = all `k ≠ 0, i, p - i`!
          have hsum_eq :
              cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
                if (a = i ∧ validPair i b = true) ∨ (b = i ∧ validPair a i = true) then cxReal cCoeff else cxZero)) =
              cxSum (fun k : Fin p =>
                if k.val ≠ 0 ∧ k ≠ i ∧ (k.val + i.val) % p ≠ 0 then cxReal cCoeff else cxZero) := by
            have hdisj : ∀ a b : Fin p,
                (if (a = i ∧ validPair i b = true) ∨ (b = i ∧ validPair a i = true) then cxReal cCoeff else cxZero) =
                cxAdd (if a = i ∧ validPair i b = true then cxReal cCoeff else cxZero)
                      (if b = i ∧ validPair a i = true then cxReal cCoeff else cxZero) := by
              intro a b
              by_cases h1 : a = i ∧ validPair i b = true
              · have h2 : ¬ (b = i ∧ validPair a i = true) := by
                  rintro ⟨rfl, h⟩; rw [h1.1] at h; simp [validPair] at h
                simp only [eq_true h1, eq_false h2, true_or, ↓reduceIte, cxAdd_zero]
              · by_cases h2 : b = i ∧ validPair a i = true
                · simp only [eq_false h1, eq_true h2, or_true, ↓reduceIte, cxZero_add]
                · simp only [eq_false h1, eq_false h2, or_self, ↓reduceIte, cxAdd_zero]
            rw [cxSum_congr (fun a => cxSum_congr (fun b => hdisj a b)),
                cxSum_congr (fun a => cxSum_add _ _), cxSum_add]
            have hP1 : cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
                if a = i ∧ validPair i b = true then cxReal cCoeff else cxZero)) =
                cxSum (fun k : Fin p => if validPair i k = true then cxReal cCoeff else cxZero) := by
              rw [cxSum_swap]
              apply cxSum_congr; intro k
              have : (fun a : Fin p => if a = i ∧ validPair i k = true then cxReal cCoeff else cxZero) =
                     (fun a : Fin p => if a = i then (if validPair i k = true then cxReal cCoeff else cxZero) else cxZero) := by
                funext a; by_cases ha : a = i <;> simp [ha]
              rw [this, cxSum_single]
            have hP2 : cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
                if b = i ∧ validPair a i = true then cxReal cCoeff else cxZero)) =
                cxSum (fun k : Fin p => if validPair k i = true then cxReal cCoeff else cxZero) := by
              apply cxSum_congr; intro k
              have : (fun b : Fin p => if b = i ∧ validPair k i = true then cxReal cCoeff else cxZero) =
                     (fun b : Fin p => if b = i then (if validPair k i = true then cxReal cCoeff else cxZero) else cxZero) := by
                funext b; by_cases hb : b = i <;> simp [hb]
              rw [this, cxSum_single]
            rw [hP1, hP2, ← cxSum_add]
            apply cxSum_congr; intro k
            by_cases hk : k.val ≠ 0 ∧ k ≠ i ∧ (k.val + i.val) % p ≠ 0
            · have hne_val : k.val ≠ i.val := fun h => hk.2.1 (Fin.ext h)
              by_cases hlt : i.val < k.val
              · have hv1 : validPair i k = true := by
                  simp only [validPair, decide_eq_true_eq]
                  refine ⟨by omega, hlt, by rw [Nat.add_comm]; exact hk.2.2⟩
                have hv2 : validPair k i = false := by simp only [validPair, decide_eq_false_iff_not]; omega
                simp [hk, hv1, hv2, cxAdd_zero]
              · have hv1 : validPair i k = false := by simp only [validPair, decide_eq_false_iff_not]; omega
                have hv2 : validPair k i = true := by
                  simp only [validPair, decide_eq_true_eq]
                  refine ⟨by omega, by omega, hk.2.2⟩
                simp [hk, hv1, hv2, cxZero_add]
            · have hv1 : validPair i k = false := by
                simp only [validPair, decide_eq_false_iff_not]
                rintro ⟨_, hlt, hsum'⟩
                apply hk; refine ⟨by omega, fun h => by subst h; omega, by rw [Nat.add_comm]; exact hsum'⟩
              have hv2 : validPair k i = false := by
                simp only [validPair, decide_eq_false_iff_not]
                rintro ⟨hk0, hlt, hsum'⟩
                apply hk; refine ⟨by omega, fun h => by subst h; omega, hsum'⟩
              simp [hk, hv1, hv2, cxAdd_zero]
          rw [hsum_eq]
          -- Subtract the 3 distinct excluded indices `{0, i, p - i}` from `p * cCoeff`!
          let k0 : Fin p := ⟨0, hp0⟩
          let k2 : Fin p := ⟨p - i.val, by omega⟩
          have hd0i : k0 ≠ i := fun h => hi0 (congrArg Fin.val h).symm
          have hd02 : k0 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k0, k2] at this; have := i.isLt; omega
          have hdi2 : i ≠ k2 := fun h => by
            have := congrArg Fin.val h; dsimp [k2] at this
            have : 2 * i.val = p := by omega
            omega
          have h3eq : cxAdd (cxAdd (cxAdd (cxReal cCoeff) (cxReal cCoeff)) (cxReal cCoeff))
              (cxSum (fun k : Fin p =>
                if k.val ≠ 0 ∧ k ≠ i ∧ (k.val + i.val) % p ≠ 0 then cxReal cCoeff else cxZero)) =
              cxReal (fMul (fOfNat p) cCoeff) := by
            have htot := cxSum_const (n := p) (cxReal cCoeff)
            rw [← cxReal_mul] at htot
            rw [← htot]
            conv => rhs; rw [cxSum_split_one _ k0, cxSum_split_one _ i, cxSum_split_one _ k2]
            have hki : (if i = k0 then cxZero else cxReal cCoeff) = cxReal cCoeff := by
              have : i ≠ k0 := fun h => hd0i h.symm; simp [this]
            have hk2 : (if k2 = i then cxZero else if k2 = k0 then cxZero else cxReal cCoeff) = cxReal cCoeff := by
              have h1 : k2 ≠ i := fun h => hdi2 h.symm
              have h2 : k2 ≠ k0 := fun h => hd02 h.symm
              simp [h1, h2]
            rw [hki, hk2]
            rw [cxAdd_assoc (cxAdd (cxReal cCoeff) (cxReal cCoeff)) (cxReal cCoeff), cxAdd_assoc (cxReal cCoeff)]
            congr 1; congr 1; congr 1
            apply cxSum_congr; intro k
            have hcond : (k.val ≠ 0 ∧ k ≠ i ∧ (k.val + i.val) % p ≠ 0) ↔ (k ≠ k2 ∧ k ≠ i ∧ k ≠ k0) := by
              constructor
              · rintro ⟨h1, h2, h3⟩
                refine ⟨fun h => ?_, h2, fun h => h1 (congrArg Fin.val h)⟩
                subst h; apply h3; dsimp [k2]
                have : p - i.val + i.val = p := by omega
                rw [this, Nat.mod_self]
              · rintro ⟨h2, hi', h0⟩
                refine ⟨fun h => h0 (Fin.ext h), hi', fun hsum' => h2 ?_⟩
                apply Fin.ext; dsimp [k2]
                have hklt := k.isLt; have hilt := i.isLt
                have hk0 : k.val ≠ 0 := fun h => h0 (Fin.ext h)
                by_cases hlt : k.val + i.val < p
                · rw [Nat.mod_eq_of_lt hlt] at hsum'; omega
                · have : (k.val + i.val) % p = k.val + i.val - p := by
                    rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                  rw [this] at hsum'; omega
            by_cases hc : k.val ≠ 0 ∧ k ≠ i ∧ (k.val + i.val) % p ≠ 0
            · have hc' := hcond.mp hc
              simp only [eq_true hc, eq_false hc'.1, eq_false hc'.2.1, eq_false hc'.2.2, ↓reduceIte]
            · simp only [eq_false hc, ↓reduceIte]
              by_cases h1 : k = k2
              · simp only [eq_true h1, ↓reduceIte]
              · by_cases h2 : k = i
                · simp only [eq_false h1, eq_true h2, ↓reduceIte]
                · by_cases h3 : k = k0
                  · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte]
                  · exact (hc (hcond.mpr ⟨h1, h2, h3⟩)).elim
          have h3c : cxAdd (cxAdd (cxReal cCoeff) (cxReal cCoeff)) (cxReal cCoeff) =
              cxReal (fMul (fOfNat 3) cCoeff) := by
            rw [← cxReal_add, ← cxReal_add]
            congr 1
            have h3 : (fOfNat 3 : F) = fAdd (fAdd fOne fOne) fOne := by
              change fAdd (fAdd (fAdd fZero fOne) fOne) fOne = _; rw [fZero_add]
            rw [h3, fRight_distrib, fRight_distrib, fOne_mul]
          rw [h3c] at h3eq
          have hpsplit : cxReal (fMul (fOfNat p) cCoeff) =
              cxAdd (cxReal (fMul (fOfNat 3) cCoeff)) (cxReal (fMul (fOfNat (p - 3)) cCoeff)) := by
            rw [← cxReal_add, ← fRight_distrib, ← fOfNat_add]
            congr 1; congr 1; congr 1; omega
          rw [hpsplit] at h3eq
          have hfin := congrArg (fun z => cxAdd (cxNeg (cxReal (fMul (fOfNat 3) cCoeff))) z) h3eq
          rw [← cxAdd_assoc, ← cxAdd_assoc, cxNeg_add, cxZero_add, cxZero_add] at hfin
          exact hfin
        exact hrhs_diag.symm
      · -- Off-diagonal `i ≠ j` (and `i + j ≢ 0`)!
        have hij_ne : (i.val + p - j.val) % p ≠ 0 := by
          intro h0
          have hi := i.isLt; have hj := j.isLt
          have : i.val = j.val := by
            by_cases hge : j.val ≤ i.val
            · have : i.val + p - j.val = (i.val - j.val) + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          exact hij (Fin.ext this)
        -- Term 1 always equals `- ζ^{y(q0) * (i - j)}`!
        have hT1 : cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((i.val + p - j.val) * r.val)) =
            cxNeg (cxPow ζ ((i.val + p - j.val) * (y q0).val)) :=
          hsum_exc (i.val + p - j.val) hij_ne (y q0)
        -- Helper: common phase `Φ := ζ^{(i + p - j) * y(q0)}`
        let Φ : Cx F := cxPow ζ ((i.val + p - j.val) * (y q0).val)
        -- Check phase matching for Term 2 & Term 3 when evaluated at `r = y q0`!
        have hph2 : cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
            (cxPow ζ ((2 * i.val) * (y q0).val)) = Φ := by
          dsimp [Φ]
          rw [← cxPow_add, ← cxPow_mod hζ _ hp0, ← cxPow_mod hζ ((i.val + p - j.val) * (y q0).val) hp0]
          congr 1
          have h2q : (2 * q0.val) % p = (i.val + j.val) % p := hq0_cond.symm
          have hmod_cancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
            intro x1 x2 w h
            have h1 := Nat.mod_lt x1 hp0; have h2 := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
            have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
            have hc : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
              intro x hx; by_cases hlt : x + w % p < p
              · simp [hlt, Nat.mod_eq_of_lt hlt]
              · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [hc (x1 % p) h1, hc (x2 % p) h2] at h'
            by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
              simp only [c1, c2, ↓reduceIte] at h' <;> omega
          apply hmod_cancel _ _ (2 * q0.val * (y q0).val + j.val * (y q0).val)
          have hL : ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * i.val * (y q0).val +
                     (2 * q0.val * (y q0).val + j.val * (y q0).val)) % p =
                    ((2 * i.val + j.val) * (y q0).val) % p := by
            have hz : ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * q0.val * (y q0).val) % p = 0 := by
              rw [Nat.add_mod, Nat.mod_mod]
              have hlt := Nat.mod_lt (2 * q0.val * (y q0).val) hp0
              by_cases h0 : (2 * q0.val * (y q0).val) % p = 0
              · simp [h0]
              · rw [Nat.mod_eq_of_lt (by omega : p - (2 * q0.val * (y q0).val) % p < p)]
                have : p - (2 * q0.val * (y q0).val) % p + (2 * q0.val * (y q0).val) % p = p := by omega
                rw [this, Nat.mod_self]
            have hre : (p - (2 * q0.val * (y q0).val) % p) % p + 2 * i.val * (y q0).val +
                       (2 * q0.val * (y q0).val + j.val * (y q0).val) =
                       ((p - (2 * q0.val * (y q0).val) % p) % p + 2 * q0.val * (y q0).val) +
                       (2 * i.val * (y q0).val + j.val * (y q0).val) := by omega
            rw [hre, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.add_mul]
          have hR : ((i.val + p - j.val) * (y q0).val + (2 * q0.val * (y q0).val + j.val * (y q0).val)) % p =
                    ((2 * i.val + j.val) * (y q0).val) % p := by
            have hj := j.isLt
            have h1 : (i.val + p - j.val) * (y q0).val + j.val * (y q0).val =
                      i.val * (y q0).val + p * (y q0).val := by
              rw [← Nat.add_mul]
              have : i.val + p - j.val + j.val = i.val + p := by omega
              rw [this, Nat.add_mul]
            have hre : (i.val + p - j.val) * (y q0).val + (2 * q0.val * (y q0).val + j.val * (y q0).val) =
                       2 * q0.val * (y q0).val + ((i.val + p - j.val) * (y q0).val + j.val * (y q0).val) := by omega
            rw [hre, h1]
            have hre2 : 2 * q0.val * (y q0).val + (i.val * (y q0).val + p * (y q0).val) =
                        (2 * q0.val * (y q0).val + i.val * (y q0).val) + p * (y q0).val := by omega
            rw [hre2, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mul_mod (2 * q0.val), h2q,
                ← Nat.mul_mod, ← Nat.add_mod, ← Nat.add_mul]
            congr 2; omega
          rw [hL, hR]
        have hph3 : cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
            (cxPow ζ ((2 * (p - j.val)) * (y q0).val)) = Φ := by
          dsimp [Φ]
          rw [← cxPow_add, ← cxPow_mod hζ _ hp0, ← cxPow_mod hζ ((i.val + p - j.val) * (y q0).val) hp0]
          congr 1
          have h2q : (2 * q0.val) % p = (i.val + j.val) % p := hq0_cond.symm
          have hmod_cancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
            intro x1 x2 w h
            have h1 := Nat.mod_lt x1 hp0; have h2 := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
            have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
            have hc : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
              intro x hx; by_cases hlt : x + w % p < p
              · simp [hlt, Nat.mod_eq_of_lt hlt]
              · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [hc (x1 % p) h1, hc (x2 % p) h2] at h'
            by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
              simp only [c1, c2, ↓reduceIte] at h' <;> omega
          apply hmod_cancel _ _ (2 * j.val * (y q0).val)
          have hL : ((2 * q0.val * (y q0).val) % p + 2 * (p - j.val) * (y q0).val + 2 * j.val * (y q0).val) % p =
                    ((i.val + j.val) * (y q0).val) % p := by
            have hj := j.isLt
            have h2 : 2 * (p - j.val) * (y q0).val + 2 * j.val * (y q0).val = p * (2 * (y q0).val) := by
              rw [← Nat.add_mul, ← Nat.mul_add]
              have : p - j.val + j.val = p := by omega
              rw [this, Nat.mul_comm 2 p, Nat.mul_assoc]
            rw [Nat.add_assoc, h2, Nat.add_mul_mod_self_left, Nat.mod_mod,
                Nat.mul_mod (2 * q0.val), h2q, ← Nat.mul_mod]
          have hR : ((i.val + p - j.val) * (y q0).val + 2 * j.val * (y q0).val) % p =
                    ((i.val + j.val) * (y q0).val) % p := by
            have hj := j.isLt
            rw [← Nat.add_mul]
            have : i.val + p - j.val + 2 * j.val = (i.val + j.val) + p := by omega
            rw [this, Nat.add_mul, Nat.add_mul_mod_self_left]
          rw [hL, hR]
        by_cases hi0 : i.val = 0
        · -- CASE 3a: `i = 0`, `j ≠ 0` → LHS = 0, RHS = 0!
          have hj0 : j.val ≠ 0 := by intro hz; apply hij; exact Fin.ext (by omega)
          have h2pj_ne : (2 * (p - j.val)) % p ≠ 0 :=
            mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < p - j.val) (by omega : p - j.val < p)
          -- Term 2 has `2 * i = 0`, so sum over `r ≠ y q0` is `(p - 1) * 1`, multiplied by `ζ^{-2*q0*y} = Φ`!
          have hT2 : cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
              (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val))) =
              cxScale (fOfNat (p - 1)) Φ := by
            have hconst : ∀ r : Fin p, (if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val)) =
                (if r = y q0 then cxZero else cxOne) := by
              intro r; by_cases hr : r = y q0 <;> simp [hr, hi0, cxPow]
            rw [cxSum_congr hconst]
            have hpm1 : cxSum (fun r : Fin p => if r = y q0 then cxZero else (cxOne : Cx F)) =
                cxReal (fOfNat (p - 1)) := by
              have hsp := cxSum_split_one (fun _ : Fin p => (cxOne : Cx F)) (y q0)
              rw [cxSum_const, cxMul_one] at hsp
              have hsub : cxReal (fOfNat p : F) = cxAdd cxOne (cxReal (fOfNat (p - 1))) := by
                have : p = 1 + (p - 1) := by omega
                conv => lhs; rw [this]
                rw [fOfNat_add, cxReal_add]; change cxAdd (cxReal (fAdd fZero fOne)) _ = _; rw [fZero_add]; rfl
              rw [hsub] at hsp
              have h2 := congrArg (fun z => cxAdd (cxNeg cxOne) z) hsp
              rw [← cxAdd_assoc, ← cxAdd_assoc, cxNeg_add, cxZero_add, cxZero_add] at h2
              exact h2.symm
            rw [hpm1, cxMul_comm, ← cxScale_eq_mul]
            congr 1
            have hph2' := hph2
            simp only [hi0, Nat.mul_zero, Nat.zero_mul, cxPow, cxMul_one] at hph2'
            exact hph2'
          have hT3 : cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
              (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val))) =
              cxNeg Φ := by
            rw [hsum_exc (2 * (p - j.val)) h2pj_ne (y q0), cxMul_neg, hph3]
          rw [hT1, hT2, hT3]
          -- LHS = -Φ + inv(p-2) * ((p-1)*Φ - Φ) = -Φ + Φ = 0!
          have hLHS0 : cxAdd (cxNeg Φ)
              (cxScale (fInv (fOfNat (p - 2))) (cxAdd (cxScale (fOfNat (p - 1)) Φ) (cxNeg Φ))) = cxZero := by
            have h1 : cxAdd (cxScale (fOfNat (p - 1)) Φ) (cxNeg Φ) = cxScale (fOfNat (p - 2)) Φ := by
              have hp1 : (fOfNat (p - 1) : F) = fAdd (fOfNat (p - 2)) fOne := by
                have : p - 1 = (p - 2) + 1 := by omega
                rw [this]; rfl
              rw [hp1, cxScale_eq_mul, cxReal_add, cxRight_distrib,
                  show cxReal fOne = cxOne from rfl, cxOne_mul,
                  cxAdd_assoc, cxAdd_neg, cxAdd_zero, ← cxScale_eq_mul]
            rw [h1, cxScale_eq_mul, cxScale_eq_mul, ← cxMul_assoc, ← cxReal_mul,
                fInv_mul hpm2_ne, show cxReal fOne = cxOne from rfl, cxOne_mul, cxNeg_add]
          rw [hLHS0]
          -- RHS = 0 since `i.val = 0` never matches `a` or `b` in any `validPair a b`!
          symm
          have hrhs0 : ∀ a : Fin p, cxSum (fun b : Fin p =>
              if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
            intro a
            have hb0 : ∀ b : Fin p,
                (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
              intro b
              by_cases hv : validPair a b = true
              · simp only [hv, ↓reduceIte]
                simp only [validPair, decide_eq_true_eq] at hv
                have hia : i ≠ a := fun h => by subst h; omega
                have hib : i ≠ b := fun h => by subst h; omega
                simp only [outerProd, pairVec, hia, hib, ↓reduceIte, cxZero_mul]
                exact cxExt (fMul_zero _) (fMul_zero _)
              · simp only [hv, Bool.false_eq_true, ↓reduceIte]
            rw [cxSum_congr hb0, cxSum_zero]
          rw [cxSum_congr hrhs0, cxSum_zero]
        · by_cases hj0 : j.val = 0
          · -- CASE 3b: `j = 0`, `i ≠ 0` → symmetric to Case 3a, LHS = 0, RHS = 0!
            have h2i_ne : (2 * i.val) % p ≠ 0 :=
              mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < i.val) i.isLt
            have hT2 : cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
                (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val))) =
                cxNeg Φ := by
              rw [hsum_exc (2 * i.val) h2i_ne (y q0), cxMul_neg, hph2]
            have hT3 : cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
                (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val))) =
                cxScale (fOfNat (p - 1)) Φ := by
              have hconst : ∀ r : Fin p, (if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val)) =
                  (if r = y q0 then cxZero else cxOne) := by
                intro r
                by_cases hr : r = y q0
                · simp [hr]
                · simp only [hr, ↓reduceIte, hj0, Nat.sub_zero]
                  rw [← cxPow_mod hζ _ hp0]
                  have : (2 * p * r.val) % p = 0 := by
                    rw [Nat.mul_comm 2 p, Nat.mul_assoc, Nat.mul_mod_right]
                  rw [this]; rfl
              rw [cxSum_congr hconst]
              have hpm1 : cxSum (fun r : Fin p => if r = y q0 then cxZero else (cxOne : Cx F)) =
                  cxReal (fOfNat (p - 1)) := by
                have hsp := cxSum_split_one (fun _ : Fin p => (cxOne : Cx F)) (y q0)
                rw [cxSum_const, cxMul_one] at hsp
                have hsub : cxReal (fOfNat p : F) = cxAdd cxOne (cxReal (fOfNat (p - 1))) := by
                  have : p = 1 + (p - 1) := by omega
                  conv => lhs; rw [this]
                  rw [fOfNat_add, cxReal_add]; change cxAdd (cxReal (fAdd fZero fOne)) _ = _; rw [fZero_add]; rfl
                rw [hsub] at hsp
                have h2 := congrArg (fun z => cxAdd (cxNeg cxOne) z) hsp
                rw [← cxAdd_assoc, ← cxAdd_assoc, cxNeg_add, cxZero_add, cxZero_add] at h2
                exact h2.symm
              rw [hpm1, cxMul_comm, ← cxScale_eq_mul]
              congr 1
              have hph3' := hph3
              have h1 : cxPow ζ (2 * (p - j.val) * (y q0).val) = cxOne := by
                rw [← cxPow_mod hζ _ hp0, hj0, Nat.sub_zero]
                have : (2 * p * (y q0).val) % p = 0 := by
                  rw [Nat.mul_comm 2 p, Nat.mul_assoc, Nat.mul_mod_right]
                rw [this]; rfl
              rw [h1, cxMul_one] at hph3'
              exact hph3'
            rw [hT1, hT2, hT3]
            have hLHS0 : cxAdd (cxNeg Φ)
                (cxScale (fInv (fOfNat (p - 2))) (cxAdd (cxNeg Φ) (cxScale (fOfNat (p - 1)) Φ))) = cxZero := by
              rw [cxAdd_comm (cxNeg Φ) (cxScale (fOfNat (p - 1)) Φ)]
              have h1 : cxAdd (cxScale (fOfNat (p - 1)) Φ) (cxNeg Φ) = cxScale (fOfNat (p - 2)) Φ := by
                have hp1 : (fOfNat (p - 1) : F) = fAdd (fOfNat (p - 2)) fOne := by
                  have : p - 1 = (p - 2) + 1 := by omega
                  rw [this]; rfl
                rw [hp1, cxScale_eq_mul, cxReal_add, cxRight_distrib,
                    show cxReal fOne = cxOne from rfl, cxOne_mul,
                    cxAdd_assoc, cxAdd_neg, cxAdd_zero, ← cxScale_eq_mul]
              rw [h1, cxScale_eq_mul, cxScale_eq_mul, ← cxMul_assoc, ← cxReal_mul,
                  fInv_mul hpm2_ne, show cxReal fOne = cxOne from rfl, cxOne_mul, cxNeg_add]
            rw [hLHS0]
            symm
            have hrhs0 : ∀ a : Fin p, cxSum (fun b : Fin p =>
                if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
              intro a
              have hb0 : ∀ b : Fin p,
                  (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) = cxZero := by
                intro b
                by_cases hv : validPair a b = true
                · simp only [hv, ↓reduceIte]
                  simp only [validPair, decide_eq_true_eq] at hv
                  have hja : j ≠ a := fun h => by subst h; omega
                  have hjb : j ≠ b := fun h => by subst h; omega
                  have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
                  simp only [outerProd, pairVec, hja, hjb, ↓reduceIte, hconj0, cxMul_zero]
                  exact cxExt (fMul_zero _) (fMul_zero _)
                · simp only [hv, Bool.false_eq_true, ↓reduceIte]
              rw [cxSum_congr hb0, cxSum_zero]
            rw [cxSum_congr hrhs0, cxSum_zero]
          · -- CASE 4: `1 ≤ i, j < p`, `i ≠ j`, `(i + j) % p ≠ 0` → both sides equal `-(p / (p - 2)) * Φ`!
            have h2i_ne : (2 * i.val) % p ≠ 0 :=
              mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < i.val) i.isLt
            have h2pj_ne : (2 * (p - j.val)) % p ≠ 0 :=
              mod_mul_eq_zero_of_prime hp (by omega : 0 < 2) (by omega : 2 < p) (by omega : 0 < p - j.val) (by omega : p - j.val < p)
            have hT2 : cxMul (cxPow ζ ((p - (2 * q0.val * (y q0).val) % p) % p))
                (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * i.val) * r.val))) =
                cxNeg Φ := by
              rw [hsum_exc (2 * i.val) h2i_ne (y q0), cxMul_neg, hph2]
            have hT3 : cxMul (cxPow ζ ((2 * q0.val * (y q0).val) % p))
                (cxSum (fun r : Fin p => if r = y q0 then cxZero else cxPow ζ ((2 * (p - j.val)) * r.val))) =
                cxNeg Φ := by
              rw [hsum_exc (2 * (p - j.val)) h2pj_ne (y q0), cxMul_neg, hph3]
            rw [hT1, hT2, hT3]
            have hLHS4 : cxAdd (cxNeg Φ) (cxScale (fInv (fOfNat (p - 2))) (cxAdd (cxNeg Φ) (cxNeg Φ))) =
                cxNeg (cxScale cCoeff Φ) := by
              have h1 : cxAdd (cxNeg Φ) (cxNeg Φ) = cxNeg (cxScale (fOfNat 2) Φ) := by
                rw [cxScale_eq_mul]
                have h2 : (fOfNat 2 : F) = fAdd fOne fOne := by
                  change fAdd (fAdd fZero fOne) fOne = _; rw [fZero_add]
                rw [h2, cxReal_add, cxRight_distrib, show cxReal fOne = cxOne from rfl, cxOne_mul]
                exact cxExt (fNeg_add_distrib _ _).symm (fNeg_add_distrib _ _).symm
              rw [h1, cxScale_eq_mul, cxMul_neg, cxScale_eq_mul, ← cxMul_assoc, ← cxReal_mul]
              have hadd : cxAdd (cxNeg Φ) (cxNeg (cxMul (cxReal (fMul (fInv (fOfNat (p - 2))) (fOfNat 2))) Φ)) =
                  cxNeg (cxMul (cxReal (fAdd fOne (fMul (fInv (fOfNat (p - 2))) (fOfNat 2)))) Φ) := by
                rw [cxReal_add, cxRight_distrib, show cxReal fOne = cxOne from rfl, cxOne_mul]
                exact cxExt (fNeg_add_distrib _ _).symm (fNeg_add_distrib _ _).symm
              rw [hadd, ← cxScale_eq_mul]
              congr 1; congr 1
              -- 1 + 2 / (p - 2) = p / (p - 2) = cCoeff
              have h1' : (fOne : F) = fMul (fOfNat (p - 2)) (fInv (fOfNat (p - 2))) :=
                (fMul_inv hpm2_ne).symm
              rw [h1', fMul_comm (fInv (fOfNat (p - 2))) (fOfNat 2),
                  ← fRight_distrib, ← fOfNat_add]
              congr 1; congr 1; omega
            rw [hLHS4]
            -- On RHS, ONLY the unique unordered pair `{i, j}` survives!
            symm
            by_cases hlt : i.val < j.val
            · -- `(a, b) = (i, j)` is the unique surviving validPair!
              have hv_ij : validPair i j = true := by
                simp only [validPair, decide_eq_true_eq]; exact ⟨by omega, hlt, hsum0⟩
              have huniq_pair : ∀ a b : Fin p,
                  (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) =
                  if a = i ∧ b = j then cxScale cCoeff (outerProd (pairVec i j) i j) else cxZero := by
                intro a b
                by_cases hab : a = i ∧ b = j
                · rcases hab with ⟨rfl, rfl⟩; simp [hv_ij]
                · simp only [hab, ↓reduceIte]
                  by_cases hv : validPair a b = true
                  · simp only [hv, ↓reduceIte]
                    simp only [validPair, decide_eq_true_eq] at hv
                    have hzero_op : outerProd (pairVec a b) i j = cxZero := by
                      unfold outerProd; dsimp [pairVec]
                      have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
                      by_cases hia : i = a
                      · subst hia
                        have hjb : j ≠ b := fun h => hab ⟨rfl, h.symm⟩
                        have hja : j ≠ i := fun h => hij h.symm
                        simp only [↓reduceIte, hja, hjb, hconj0, cxMul_zero]
                      · by_cases hib : i = b
                        · subst hib
                          have hja : j ≠ a := fun h => by subst h; omega
                          have hjb : j ≠ i := fun h => hij h.symm
                          simp only [hia, ↓reduceIte, hja, hjb, hconj0, cxMul_zero]
                        · simp only [hia, hib, ↓reduceIte, cxZero_mul]
                    rw [hzero_op]; exact cxExt (fMul_zero _) (fMul_zero _)
                  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
              rw [cxSum_congr (fun a => cxSum_congr (fun b => huniq_pair a b))]
              have hsingle2 :
                  cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
                    if a = i ∧ b = j then cxScale cCoeff (outerProd (pairVec i j) i j) else cxZero)) =
                  cxScale cCoeff (outerProd (pairVec i j) i j) := by
                have hinner : ∀ a : Fin p,
                    cxSum (fun b : Fin p => if a = i ∧ b = j then cxScale cCoeff (outerProd (pairVec i j) i j) else cxZero) =
                    if a = i then cxScale cCoeff (outerProd (pairVec i j) i j) else cxZero := by
                  intro a
                  by_cases ha : a = i
                  · subst ha; simp only [true_and, ↓reduceIte]; exact cxSum_single j _
                  · simp only [ha, false_and, ↓reduceIte, cxSum_zero]
                rw [cxSum_congr hinner, cxSum_single]
              rw [hsingle2]
              -- Compute `outerProd (pairVec i j) i j = - Φ`!
              have hop : outerProd (pairVec i j) i j = cxNeg Φ := by
                unfold outerProd; dsimp [pairVec]
                have hne : j ≠ i := fun h => hij h.symm
                simp only [hne, ↓reduceIte, cxOne_mul, cxConj_neg]
                congr 1
                dsimp [Φ]
                rw [cxConj_primRoot_pow hζ hp0, ← cxPow_mod hζ ((i.val + p - j.val) * (y q0).val) hp0]
                congr 1
                have hsum_zero : ((y q0).val * (j.val + p - i.val) + (i.val + p - j.val) * (y q0).val) % p = 0 := by
                  rw [Nat.mul_comm (y q0).val, ← Nat.add_mul]
                  have hi := i.isLt; have hj := j.isLt
                  have : j.val + p - i.val + (i.val + p - j.val) = p * 2 := by omega
                  rw [this, Nat.mul_assoc, Nat.mul_mod_right]
                have h1 := Nat.mod_lt ((y q0).val * (j.val + p - i.val)) hp0
                have h2 := Nat.mod_lt ((i.val + p - j.val) * (y q0).val) hp0
                rw [Nat.add_mod] at hsum_zero
                rw [Nat.mod_mod]
                by_cases hz : ((y q0).val * (j.val + p - i.val)) % p = 0
                · rw [hz, Nat.zero_add, Nat.mod_mod] at hsum_zero
                  rw [hz, Nat.sub_zero, Nat.mod_self, hsum_zero]
                · rw [Nat.mod_eq_of_lt (by omega : p - ((y q0).val * (j.val + p - i.val)) % p < p)]
                  by_cases hlt' : ((y q0).val * (j.val + p - i.val)) % p + ((i.val + p - j.val) * (y q0).val) % p < p
                  · rw [Nat.mod_eq_of_lt hlt'] at hsum_zero; omega
                  · have : (((y q0).val * (j.val + p - i.val)) % p + ((i.val + p - j.val) * (y q0).val) % p) % p =
                        ((y q0).val * (j.val + p - i.val)) % p + ((i.val + p - j.val) * (y q0).val) % p - p := by
                      rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
                    rw [this] at hsum_zero; omega
              rw [hop, cxScale_eq_mul, cxMul_neg, ← cxScale_eq_mul]
            · -- `(a, b) = (j, i)` is the unique surviving validPair!
              have hji_lt : j.val < i.val := by
                have hne : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
              have hv_ji : validPair j i = true := by
                simp only [validPair, decide_eq_true_eq]
                exact ⟨by omega, hji_lt, by rw [Nat.add_comm]; exact hsum0⟩
              have huniq_pair : ∀ a b : Fin p,
                  (if validPair a b then cxScale cCoeff (outerProd (pairVec a b) i j) else cxZero) =
                  if a = j ∧ b = i then cxScale cCoeff (outerProd (pairVec j i) i j) else cxZero := by
                intro a b
                by_cases hab : a = j ∧ b = i
                · rcases hab with ⟨rfl, rfl⟩; simp [hv_ji]
                · simp only [hab, ↓reduceIte]
                  by_cases hv : validPair a b = true
                  · simp only [hv, ↓reduceIte]
                    simp only [validPair, decide_eq_true_eq] at hv
                    have hzero_op : outerProd (pairVec a b) i j = cxZero := by
                      unfold outerProd; dsimp [pairVec]
                      have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
                      by_cases hia : i = a
                      · subst hia
                        have hjb : j ≠ b := fun h => by subst h; omega
                        have hja : j ≠ i := fun h => hij h.symm
                        simp only [↓reduceIte, hja, hjb, hconj0, cxMul_zero]
                      · by_cases hib : i = b
                        · subst hib
                          have hja : j ≠ a := fun h => hab ⟨h.symm, rfl⟩
                          have hjb : j ≠ i := fun h => hij h.symm
                          simp only [hia, ↓reduceIte, hja, hjb, hconj0, cxMul_zero]
                        · simp only [hia, hib, ↓reduceIte, cxZero_mul]
                    rw [hzero_op]; exact cxExt (fMul_zero _) (fMul_zero _)
                  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
              rw [cxSum_congr (fun a => cxSum_congr (fun b => huniq_pair a b))]
              have hsingle2 :
                  cxSum (fun a : Fin p => cxSum (fun b : Fin p =>
                    if a = j ∧ b = i then cxScale cCoeff (outerProd (pairVec j i) i j) else cxZero)) =
                  cxScale cCoeff (outerProd (pairVec j i) i j) := by
                have hinner : ∀ a : Fin p,
                    cxSum (fun b : Fin p => if a = j ∧ b = i then cxScale cCoeff (outerProd (pairVec j i) i j) else cxZero) =
                    if a = j then cxScale cCoeff (outerProd (pairVec j i) i j) else cxZero := by
                  intro a
                  by_cases ha : a = j
                  · subst ha; simp only [true_and, ↓reduceIte]; exact cxSum_single i _
                  · simp only [ha, false_and, ↓reduceIte, cxSum_zero]
                rw [cxSum_congr hinner, cxSum_single]
              rw [hsingle2]
              have hop : outerProd (pairVec j i) i j = cxNeg Φ := by
                unfold outerProd; dsimp [pairVec]
                simp only [hij, ↓reduceIte]
                have hc1 : cxConj (cxOne : Cx F) = cxOne := cxExt rfl fNeg_zero
                rw [hc1, cxMul_one]
                congr 1
                have hq_comm : (⟨(inv2 p * (j.val + i.val)) % p, Nat.mod_lt _ hp0⟩ : Fin p) = q0 := by
                  apply Fin.ext; dsimp [q0]; rw [Nat.add_comm]
                rw [hq_comm, cxPow_mod hζ _ hp0, Nat.mul_comm]
              rw [hop, cxScale_eq_mul, cxMul_neg, ← cxScale_eq_mul]

/-! ## Section 6: Full Symplectic-Affine + Conjugation Covariance (`SL^{±}_2(F_p) ⋉ F_p^2`) -/

/-- An element of `SL^{±}_2(F_p) ⋉ F_p^2` acting on `AG(2, p)`. -/
structure AffMap (p : Nat) where
  a : Fin p
  b : Fin p
  c : Fin p
  d : Fin p
  tq : Fin p
  tr : Fin p
  det_pm1 : (a.val * d.val + p * p - b.val * c.val) % p = 1 ∨
            (a.val * d.val + p * p - b.val * c.val) % p = p - 1

def AffMap.apply {p : Nat} (hp : 0 < p) (g : AffMap p) (u : Pt p) : Pt p :=
  (⟨(g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % p, Nat.mod_lt _ hp⟩)

/-- Pushforward of a Boolean subset `B` under an invertible affine map (via preimage `B (g⁻¹ u)`),
    or equivalently pullback `B ∘ g`: we prove covariance in the cleanest direction:
    if `HasSOSCert p ζ B`, then `HasSOSCert p ζ (fun u => B (g.apply hp0 u))`! -/
private theorem hasSOSCert_congr_set {p : Nat} {ζ : Cx F} {B₁ B₂ : Pt p → Bool}
    (heq : ∀ u, B₁ u = B₂ u) (h : HasSOSCert p ζ B₁) : HasSOSCert p ζ B₂ := by
  have hf : B₁ = B₂ := funext heq
  rwa [← hf]

/-- Matrix-conjugation covariance helper: if `g, gInv` are inverse bijections on `AG(2, p)` and
    there is a positive scalar `γ > 0` and matrix `U` such that `U A(g u) U† = γ A(u)` for all `u`,
    then `HasSOSCert p ζ B → HasSOSCert p ζ (B ∘ g)`! -/
private theorem hasSOSCert_of_mat_cov {p : Nat} {ζ : Cx F} {B : Pt p → Bool}
    (g gInv : Pt p → Pt p) (hl : ∀ u, gInv (g u) = u) (hr : ∀ u, g (gInv u) = u)
    (γ : F) (hγ : fLt fZero γ) (U : Mat p F)
    (hcov : ∀ (u : Pt p) (i j : Fin p),
      cxSum (fun k => cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g u) k l) (cxConj (U j l))))) =
      cxScale γ (phasePointOp p ζ u i j))
    (hcert : HasSOSCert p ζ B) :
    HasSOSCert p ζ (fun u => B (g u)) := by
  rcases hcert with ⟨w, m, α, vecs, hw_pos, hα_nn, hmat⟩
  let w' : Pt p → F := fun u => w (g u)
  let α' : Fin m → F := fun s => fMul (fInv γ) (α s)
  let vecs' : Fin m → Fin p → Cx F := fun s i => cxSum (fun k => cxMul (U i k) (vecs s k))
  refine ⟨w', m, α', vecs', fun u hu => hw_pos (g u) hu,
    fun s => fMul_nonneg (Or.inl (fInv_pos hγ)) (hα_nn s), fun i j => ?_⟩
  -- Compute ∑_{u: B(g u)=false} w(g u) A(u)_{i,j} = (1/γ) ∑_k ∑_l U_{ik} (∑_{v: B v=false} w(v) A(v)_{kl}) conj(U_{jl})
  have hγ_ne : γ ≠ fZero := (fNe_of_lt hγ).symm
  have h1 : ∀ q r : Fin p,
      (if B (g (q, r)) = false then cxScale (w' (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero) =
      cxScale (fInv γ) (cxSum (fun k => cxSum (fun l =>
        cxMul (U i k) (cxMul
          (if B (g (q, r)) = false then cxScale (w (g (q, r))) (phasePointOp p ζ (g (q, r)) k l) else cxZero)
          (cxConj (U j l)))))) := by
    intro q r
    by_cases hB : B (g (q, r)) = false
    · simp only [hB, ↓reduceIte, w']
      have hpull : cxSum (fun k => cxSum (fun l =>
          cxMul (U i k) (cxMul (cxScale (w (g (q, r))) (phasePointOp p ζ (g (q, r)) k l)) (cxConj (U j l))))) =
          cxScale (w (g (q, r))) (cxScale γ (phasePointOp p ζ (q, r) i j)) := by
        rw [← hcov (q, r) i j, cxScale_eq_mul, ← cxSum_mul_left]
        apply cxSum_congr; intro k
        rw [← cxSum_mul_left]
        apply cxSum_congr; intro l
        rw [cxScale_eq_mul]
        calc cxMul (U i k) (cxMul (cxMul (cxReal (w (g (q, r)))) (phasePointOp p ζ (g (q, r)) k l)) (cxConj (U j l)))
            = cxMul (U i k) (cxMul (cxReal (w (g (q, r)))) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) := by rw [cxMul_assoc]
          _ = cxMul (cxMul (U i k) (cxReal (w (g (q, r))))) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))) := by rw [← cxMul_assoc]
          _ = cxMul (cxMul (cxReal (w (g (q, r)))) (U i k)) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))) := by rw [cxMul_comm (U i k)]
          _ = cxMul (cxReal (w (g (q, r)))) (cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) := by rw [cxMul_assoc]
      rw [hpull, cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, ← cxMul_assoc, ← cxMul_assoc,
          ← cxReal_mul, ← cxReal_mul]
      congr 1; congr 1
      rw [fMul_comm (fInv γ), fMul_assoc, fInv_mul hγ_ne, fMul_one]
    · simp only [eq_false hB, ↓reduceIte, cxZero_mul, cxMul_zero, cxSum_zero]
      exact (cxExt (fMul_zero _) (fMul_zero _)).symm
  rw [cxSum_congr (fun q => cxSum_congr (fun r => h1 q r))]
  -- Pull `cxScale (fInv γ)` and `U_{ik}`, `conj(U_{jl})` outside the double sum over `(q, r)`!
  have hsc : ∀ (h : Fin p → Cx F), cxSum (fun q => cxScale (fInv γ) (h q)) = cxScale (fInv γ) (cxSum h) := by
    intro h; simp only [cxScale_eq_mul, cxSum_mul_left]
  rw [cxSum_congr (fun q => hsc _), hsc]
  -- Reindex `∑_q ∑_r f(g(q, r)) = ∑_q ∑_r f(q, r)` using `g, gInv`!
  have hbij_pt : ∀ (f : Pt p → Cx F),
      cxSum (fun q : Fin p => cxSum (fun r : Fin p => f (g (q, r)))) =
      cxSum (fun q : Fin p => cxSum (fun r : Fin p => f (q, r))) := by
    intro f
    have hp0 : 0 < p := by
      cases p with
      | zero => exact Fin.elim0 i
      | succ _ => exact Nat.zero_lt_succ _
    let enc : Pt p → Fin (p * p) := fun u => ⟨u.1.val * p + u.2.val, by
      have h1 := u.1.isLt; have h2 := u.2.isLt
      have : (u.1.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
    let dec : Fin (p * p) → Pt p := fun s =>
      (⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩,
       ⟨s.val % p, Nat.mod_lt _ hp0⟩)
    have hdec_enc : ∀ u : Pt p, dec (enc u) = u := by
      intro ⟨u1, u2⟩
      apply Prod.ext
      · apply Fin.ext; dsimp [dec, enc]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt u2.isLt, Nat.zero_add]
      · apply Fin.ext; dsimp [dec, enc]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u2.isLt]
    have henc_dec : ∀ s : Fin (p * p), enc (dec s) = s := by
      intro s; apply Fin.ext; dsimp [dec, enc]
      have := Nat.div_add_mod s.val p; rw [Nat.mul_comm] at this; exact this
    have hflat : ∀ (h : Pt p → Cx F),
        cxSum (fun q : Fin p => cxSum (fun r : Fin p => h (q, r))) =
        cxSum (fun s : Fin (p * p) => h (dec s)) := by
      intro h
      symm
      have hstep : ∀ (k : Nat) (hk : k ≤ p),
          cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p) (Nat.mul_le_mul_right p hk) =
          cxSumAux (fun a : Fin p => cxSum (fun b : Fin p => h (a, b))) k hk := by
        intro k hk
        induction k with
        | zero =>
          have heq0 : ∀ (n : Nat) (h1 : n ≤ p * p), n = 0 →
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n h1 = cxZero := by
            rintro _ _ rfl; rfl
          exact heq0 (0 * p) _ (Nat.zero_mul p)
        | succ k ih =>
          have hrow : ∀ (m : Nat) (hm : m ≤ p),
              cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p + m) (by
                have : (k + 1) * p = k * p + p := Nat.succ_mul k p
                have := Nat.mul_le_mul_right p hk; omega) =
              cxAdd (cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p) (Nat.mul_le_mul_right p (Nat.le_of_succ_le hk)))
                (cxSumAux (fun b : Fin p => h (⟨k, hk⟩, b)) m hm) := by
            intro m hm
            induction m with
            | zero => simp [cxSumAux, cxAdd_zero]
            | succ m ihm =>
              change cxAdd (cxSumAux _ (k * p + m) _) _ = cxAdd _ (cxAdd (cxSumAux _ m _) _)
              rw [ihm (Nat.le_of_succ_le hm), cxAdd_assoc]
              congr 1; congr 1
              have hdiv : (k * p + m) / p = k := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
              have hmod : (k * p + m) % p = m := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              change h (⟨(k * p + m) / p, _⟩, ⟨(k * p + m) % p, _⟩) = h (⟨k, hk⟩, ⟨m, hm⟩)
              congr 1
              exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          have hkp : (k + 1) * p = k * p + p := Nat.succ_mul k p
          have heq_aux : ∀ (n1 n2 : Nat) (h1 : n1 ≤ p * p) (h2 : n2 ≤ p * p) (hn : n1 = n2),
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n1 h1 =
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n2 h2 := by
            intro n1 n2 h1 h2 hn; subst hn; rfl
          rw [heq_aux ((k + 1) * p) (k * p + p) (Nat.mul_le_mul_right p hk)
                (by rw [← hkp]; exact Nat.mul_le_mul_right p hk) hkp,
              hrow p (Nat.le_refl p), ih (Nat.le_of_succ_le hk)]
          rfl
      exact hstep p (Nat.le_refl p)
    rw [hflat (fun u => f (g u)), hflat f]
    let e : Fin (p * p) → Fin (p * p) := fun s => enc (g (dec s))
    let eInv : Fin (p * p) → Fin (p * p) := fun s => enc (gInv (dec s))
    have h1 : ∀ s, f (g (dec s)) = f (dec (e s)) := fun s => by dsimp [e]; rw [hdec_enc]
    rw [cxSum_congr h1]
    exact cxSum_bijection (fun s => f (dec s)) e eInv
      (fun s => by dsimp [e, eInv]; rw [hdec_enc, hl, henc_dec])
      (fun s => by dsimp [e, eInv]; rw [hdec_enc, hr, henc_dec])
  rw [hbij_pt (fun v => cxSum (fun k => cxSum (fun l =>
    cxMul (U i k) (cxMul (if B v = false then cxScale (w v) (phasePointOp p ζ v k l) else cxZero) (cxConj (U j l))))))]
  -- Swap `(q, r)` inside `(k, l)` and substitute `hmat`!
  have hswap_kl :
      cxSum (fun q => cxSum (fun r => cxSum (fun k => cxSum (fun l =>
        cxMul (U i k) (cxMul (if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) k l) else cxZero) (cxConj (U j l))))))) =
      cxSum (fun k => cxSum (fun l =>
        cxMul (U i k) (cxMul
          (cxSum (fun q => cxSum (fun r => if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) k l) else cxZero)))
          (cxConj (U j l))))) := by
    have h4 : ∀ (F4 : Fin p → Fin p → Fin p → Fin p → Cx F),
        cxSum (fun q => cxSum (fun r => cxSum (fun k => cxSum (fun l => F4 q r k l)))) =
        cxSum (fun k => cxSum (fun l => cxSum (fun q => cxSum (fun r => F4 q r k l)))) := by
      intro F4
      calc cxSum (fun q => cxSum (fun r => cxSum (fun k => cxSum (fun l => F4 q r k l))))
          = cxSum (fun q => cxSum (fun k => cxSum (fun r => cxSum (fun l => F4 q r k l)))) := by
              apply cxSum_congr; intro q; exact cxSum_swap _
        _ = cxSum (fun k => cxSum (fun q => cxSum (fun r => cxSum (fun l => F4 q r k l)))) := cxSum_swap _
        _ = cxSum (fun k => cxSum (fun q => cxSum (fun l => cxSum (fun r => F4 q r k l)))) := by
              apply cxSum_congr; intro k; apply cxSum_congr; intro q; exact cxSum_swap _
        _ = cxSum (fun k => cxSum (fun l => cxSum (fun q => cxSum (fun r => F4 q r k l)))) := by
              apply cxSum_congr; intro k; exact cxSum_swap _
    rw [h4]
    apply cxSum_congr; intro k; apply cxSum_congr; intro l
    have hq : ∀ q : Fin p,
        cxSum (fun r => cxMul (U i k) (cxMul
          (if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) k l) else cxZero) (cxConj (U j l)))) =
        cxMul (U i k) (cxMul
          (cxSum (fun r => if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) k l) else cxZero))
          (cxConj (U j l))) := by
      intro q
      rw [cxSum_mul_left (U i k), cxSum_mul_right _ (cxConj (U j l))]
    rw [cxSum_congr hq, cxSum_mul_left (U i k), cxSum_mul_right _ (cxConj (U j l))]
  rw [hswap_kl]
  have hsub_mat : ∀ k l : Fin p,
      cxMul (U i k) (cxMul
        (cxSum (fun q => cxSum (fun r => if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) k l) else cxZero)))
        (cxConj (U j l))) =
      cxSum (fun s : Fin m => cxScale (α s) (cxMul (cxMul (U i k) (vecs s k)) (cxConj (cxMul (U j l) (vecs s l))))) := by
    intro k l
    rw [hmat k l, ← cxSum_mul_right, ← cxSum_mul_left]
    apply cxSum_congr; intro s
    rw [cxScale_eq_mul, cxScale_eq_mul, outerProd, cxConj_mul]
    calc cxMul (U i k) (cxMul (cxMul (cxReal (α s)) (cxMul (vecs s k) (cxConj (vecs s l)))) (cxConj (U j l)))
        = cxMul (U i k) (cxMul (cxReal (α s)) (cxMul (cxMul (vecs s k) (cxConj (vecs s l))) (cxConj (U j l)))) := by rw [cxMul_assoc]
      _ = cxMul (cxMul (cxReal (α s)) (U i k)) (cxMul (vecs s k) (cxMul (cxConj (vecs s l)) (cxConj (U j l)))) := by
            rw [← cxMul_assoc, cxMul_comm (U i k) (cxReal (α s)), cxMul_assoc (vecs s k)]
      _ = cxMul (cxReal (α s)) (cxMul (cxMul (U i k) (vecs s k)) (cxMul (cxConj (U j l)) (cxConj (vecs s l)))) := by
            rw [cxMul_assoc (cxReal (α s)), ← cxMul_assoc (U i k), cxMul_comm (cxConj (vecs s l)) (cxConj (U j l))]
  rw [cxSum_congr (fun k => cxSum_congr (fun l => hsub_mat k l))]
  -- Swap `s` outside `(k, l)` and factor `outerProd (vecs' s) i j`!
  calc cxScale (fInv γ) (cxSum (fun k => cxSum (fun l => cxSum (fun s =>
          cxScale (α s) (cxMul (cxMul (U i k) (vecs s k)) (cxConj (cxMul (U j l) (vecs s l))))))))
      = cxScale (fInv γ) (cxSum (fun s => cxScale (α s) (outerProd (vecs' s) i j))) := by
        congr 1
        calc cxSum (fun k => cxSum (fun l => cxSum (fun s => _)))
            = cxSum (fun k => cxSum (fun s => cxSum (fun l => _))) := by
                apply cxSum_congr; intro k; exact cxSum_swap _
          _ = cxSum (fun s => cxSum (fun k => cxSum (fun l => _))) := cxSum_swap _
          _ = cxSum (fun s => cxScale (α s) (outerProd (vecs' s) i j)) := by
              apply cxSum_congr; intro s
              unfold outerProd; dsimp [vecs']
              rw [cxSum_conj, ← cxSum_mul_right, cxScale_eq_mul, ← cxSum_mul_left]
              apply cxSum_congr; intro k
              rw [← cxSum_mul_left, ← cxSum_mul_left]
              apply cxSum_congr; intro l
              rw [cxScale_eq_mul]
    _ = cxSum (fun s => cxScale (α' s) (outerProd (vecs' s) i j)) := by
        rw [cxScale_eq_mul, ← cxSum_mul_left]
        apply cxSum_congr; intro s
        dsimp [α']
        rw [cxScale_eq_mul, cxScale_eq_mul, ← cxMul_assoc, ← cxReal_mul]

/-- Elementary generator 1: Shift `(q, r) ↦ (q + tq, r + tr)` preserves `HasSOSCert`. -/
theorem hasSOSCert_shift {p : Nat} (hp : IsOddPrime p) {ζ : Cx F} (hζ : IsPrimRoot p ζ)
    (tq tr : Fin p) {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    HasSOSCert p ζ (fun u => B (⟨(u.1.val + tq.val) % p, Nat.mod_lt _ hp0⟩,
                                ⟨(u.2.val + tr.val) % p, Nat.mod_lt _ hp0⟩)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  let g : Pt p → Pt p := fun u =>
    (⟨(u.1.val + tq.val) % p, Nat.mod_lt _ hp0⟩, ⟨(u.2.val + tr.val) % p, Nat.mod_lt _ hp0⟩)
  let gInv : Pt p → Pt p := fun u =>
    (⟨(u.1.val + p - tq.val) % p, Nat.mod_lt _ hp0⟩, ⟨(u.2.val + p - tr.val) % p, Nat.mod_lt _ hp0⟩)
  -- U_{i, k} = δ_{k, i + tq} * ζ^{-tr * i} satisfies U A(q+tq, r+tr) U† = A(q, r)!
  let U : Mat p F := fun i k =>
    if k.val = (i.val + tq.val) % p then cxConj (cxPow ζ ((tr.val * i.val) % p)) else cxZero
  apply hasSOSCert_of_mat_cov g gInv
  · intro ⟨q, r⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv]
    · have hq := q.isLt; have ht := tq.isLt
      by_cases h : q.val + tq.val < p
      · rw [Nat.mod_eq_of_lt h]; have : q.val + tq.val + p - tq.val = q.val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
      · have hm : (q.val + tq.val) % p = q.val + tq.val - p := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm]; have : q.val + tq.val - p + p - tq.val = q.val := by omega
        rw [this, Nat.mod_eq_of_lt hq]
    · have hr := r.isLt; have ht := tr.isLt
      by_cases h : r.val + tr.val < p
      · rw [Nat.mod_eq_of_lt h]; have : r.val + tr.val + p - tr.val = r.val + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      · have hm : (r.val + tr.val) % p = r.val + tr.val - p := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm]; have : r.val + tr.val - p + p - tr.val = r.val := by omega
        rw [this, Nat.mod_eq_of_lt hr]
  · intro ⟨q, r⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv]
    · have hq := q.isLt; have ht := tq.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : q.val + p - tq.val + tq.val = q.val + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · have hr := r.isLt; have ht := tr.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : r.val + p - tr.val + tr.val = r.val + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · exact fZero_lt_one (F := F)
  · intro ⟨q, r⟩ i j
    rw [show cxScale fOne _ = phasePointOp p ζ (q, r) i j by
      rw [cxScale_eq_mul]; exact cxOne_mul _]
    let k0 : Fin p := ⟨(i.val + tq.val) % p, Nat.mod_lt _ hp0⟩
    let l0 : Fin p := ⟨(j.val + tq.val) % p, Nat.mod_lt _ hp0⟩
    have hsum_kl :
        cxSum (fun k => cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))))) =
        cxMul (cxConj (cxPow ζ ((tr.val * i.val) % p)))
          (cxMul (phasePointOp p ζ (g (q, r)) k0 l0) (cxPow ζ ((tr.val * j.val) % p))) := by
      have hk : ∀ k : Fin p,
          cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) =
          if k = k0 then
            cxMul (cxConj (cxPow ζ ((tr.val * i.val) % p)))
              (cxMul (phasePointOp p ζ (g (q, r)) k0 l0) (cxPow ζ ((tr.val * j.val) % p)))
          else cxZero := by
        intro k
        by_cases hkk0 : k = k0
        · subst hkk0
          simp only [↓reduceIte]
          have hl' : ∀ l : Fin p,
              cxMul (U i k0) (cxMul (phasePointOp p ζ (g (q, r)) k0 l) (cxConj (U j l))) =
              if l = l0 then
                cxMul (cxConj (cxPow ζ ((tr.val * i.val) % p)))
                  (cxMul (phasePointOp p ζ (g (q, r)) k0 l0) (cxPow ζ ((tr.val * j.val) % p)))
              else cxZero := by
            intro l
            by_cases hll0 : l = l0
            · subst hll0
              simp only [↓reduceIte, U, k0, l0, cxConj_conj]
            · have hne : l.val ≠ (j.val + tq.val) % p := fun h => hll0 (Fin.ext h)
              have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
              simp only [hll0, ↓reduceIte, U, hne, hconj0, cxMul_zero]
          rw [cxSum_congr hl', cxSum_single]
        · have hne : k.val ≠ (i.val + tq.val) % p := fun h => hkk0 (Fin.ext h)
          simp only [hkk0, ↓reduceIte, U, hne, cxZero_mul, cxSum_zero]
      rw [cxSum_congr hk, cxSum_single]
    rw [hsum_kl]
    simp only [phasePointOp, g, k0, l0]
    have hcond_iff : (((i.val + tq.val) % p + (j.val + tq.val) % p) % p = (2 * ((q.val + tq.val) % p)) % p) ↔
        ((i.val + j.val) % p = (2 * q.val) % p) := by
      rw [← Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h1 : i.val + tq.val + (j.val + tq.val) = (i.val + j.val) + 2 * tq.val := by omega
      have h2 : 2 * (q.val + tq.val) = 2 * q.val + 2 * tq.val := by omega
      rw [h1, h2]
      constructor
      · intro h
        have h1' := Nat.mod_lt (i.val + j.val) hp0
        have h2' := Nat.mod_lt (2 * q.val) hp0
        have hw := Nat.mod_lt (2 * tq.val) hp0
        have h' : ((i.val + j.val) % p + (2 * tq.val) % p) % p = ((2 * q.val) % p + (2 * tq.val) % p) % p := by
          rwa [← Nat.add_mod, ← Nat.add_mod]
        have hc : ∀ x : Nat, x < p → (x + (2 * tq.val) % p) % p = if x + (2 * tq.val) % p < p then x + (2 * tq.val) % p else x + (2 * tq.val) % p - p := by
          intro x hx; by_cases hlt : x + (2 * tq.val) % p < p
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hc _ h1', hc _ h2'] at h'
        by_cases c1 : (i.val + j.val) % p + (2 * tq.val) % p < p <;>
        by_cases c2 : (2 * q.val) % p + (2 * tq.val) % p < p <;>
          simp only [c1, c2, ↓reduceIte] at h' <;> omega
      · intro h; rw [Nat.add_mod, h, ← Nat.add_mod]
    by_cases hc : (i.val + j.val) % p = (2 * q.val) % p
    · have hc' := hcond_iff.mpr hc
      simp only [hc, hc', ↓reduceIte]
      rw [cxConj_primRoot_pow hζ hp0, cxPow_mod hζ _ hp0, ← cxPow_add, ← cxPow_add,
          ← cxPow_mod hζ _ hp0, ← cxPow_mod hζ _ hp0]
      congr 1
      -- Show `(p - (tr*i)%p)%p + ((r + tr)%p * (k0 + p - l0))%p + tr*j ≡ r*(i + p - j) (mod p)`
      have hkl : (k0.val + p - l0.val) % p = (i.val + p - j.val) % p := by
        dsimp [k0, l0]
        have h1 := Nat.mod_lt (i.val + tq.val) hp0
        have h2 := Nat.mod_lt (j.val + tq.val) hp0
        have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
          intro x1 x2 w h
          have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
          have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
          have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
            intro x hx; by_cases hlt : x + w % p < p
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [hcf _ ha, hcf _ hb] at h'
          by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
            simp only [c1, c2, ↓reduceIte] at h' <;> omega
        apply hcancel _ _ (j.val + tq.val)
        have hL : ((i.val + tq.val) % p + p - (j.val + tq.val) % p + (j.val + tq.val)) % p = (i.val + tq.val) % p := by
          have h1' : ((i.val + tq.val) % p + p - (j.val + tq.val) % p + (j.val + tq.val)) % p =
                     ((i.val + tq.val) % p + p - (j.val + tq.val) % p + (j.val + tq.val) % p) % p := by
            rw [Nat.add_mod ((i.val + tq.val) % p + p - (j.val + tq.val) % p) (j.val + tq.val) p,
                Nat.add_mod ((i.val + tq.val) % p + p - (j.val + tq.val) % p) ((j.val + tq.val) % p) p,
                Nat.mod_mod]
          rw [h1']
          have : (i.val + tq.val) % p + p - (j.val + tq.val) % p + (j.val + tq.val) % p = (i.val + tq.val) % p + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
        have hR : (i.val + p - j.val + (j.val + tq.val)) % p = (i.val + tq.val) % p := by
          have hj := j.isLt
          have : i.val + p - j.val + (j.val + tq.val) = (i.val + tq.val) + p := by omega
          rw [this, Nat.add_mod_right]
        rw [hL, hR]
      have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
        intro x1 x2 w h
        have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
        have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
        have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
          intro x hx; by_cases hlt : x + w % p < p
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hcf _ ha, hcf _ hb] at h'
        by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
          simp only [c1, c2, ↓reduceIte] at h' <;> omega
      apply hcancel _ _ (tr.val * i.val)
      have hz : (p - (tr.val * i.val) % p + tr.val * i.val) % p = 0 := by
        have hlt := Nat.mod_lt (tr.val * i.val) hp0
        have h1 : (p - (tr.val * i.val) % p + tr.val * i.val) % p =
                  (p - (tr.val * i.val) % p + (tr.val * i.val) % p) % p := by
          rw [Nat.add_mod (p - (tr.val * i.val) % p) (tr.val * i.val) p,
              Nat.add_mod (p - (tr.val * i.val) % p) ((tr.val * i.val) % p) p, Nat.mod_mod]
        rw [h1, show p - (tr.val * i.val) % p + (tr.val * i.val) % p = p by omega, Nat.mod_self]
      have hprod : (((r.val + tr.val) % p) * ((i.val + tq.val) % p + p - (j.val + tq.val) % p)) % p =
                   ((r.val + tr.val) * (i.val + p - j.val)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, hkl, ← Nat.mul_mod]
      rw [Nat.mod_mod, Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
      have hre : p - (tr.val * i.val) % p +
                 (((r.val + tr.val) % p * ((i.val + tq.val) % p + p - (j.val + tq.val) % p)) % p + tr.val * j.val % p) +
                 tr.val * i.val =
                 (p - (tr.val * i.val) % p + tr.val * i.val) +
                 (((r.val + tr.val) % p * ((i.val + tq.val) % p + p - (j.val + tq.val) % p)) % p + tr.val * j.val % p) := by omega
      rw [hre, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.add_mod, hprod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul]
      have hj := j.isLt
      have htr_eq : tr.val * (i.val + p - j.val) + tr.val * j.val = tr.val * i.val + p * tr.val := by
        rw [← Nat.mul_add]
        have : i.val + p - j.val + j.val = i.val + p := by omega
        rw [this, Nat.mul_add, Nat.mul_comm tr.val p]
      rw [Nat.add_assoc, htr_eq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    · have hc' : ¬ (((i.val + tq.val) % p + (j.val + tq.val) % p) % p = (2 * ((q.val + tq.val) % p)) % p) :=
        fun h => hc (hcond_iff.mp h)
      simp only [hc, hc', ↓reduceIte, cxZero_mul, cxMul_zero]
  · exact hcert

/-- Elementary generator 2: Shear `(q, r) ↦ (q, r + s * q)` preserves `HasSOSCert`. -/
theorem hasSOSCert_shear {p : Nat} (hp : IsOddPrime p) {ζ : Cx F} (hζ : IsPrimRoot p ζ)
    (s : Fin p) {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    HasSOSCert p ζ (fun u => B (u.1, ⟨(u.2.val + s.val * u.1.val) % p, Nat.mod_lt _ hp0⟩)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hodd : p % 2 = 1 := hp.2.1
  let g : Pt p → Pt p := fun u => (u.1, ⟨(u.2.val + s.val * u.1.val) % p, Nat.mod_lt _ hp0⟩)
  let gInv : Pt p → Pt p := fun u =>
    (u.1, ⟨(u.2.val + (p - s.val) * u.1.val) % p, Nat.mod_lt _ hp0⟩)
  -- Diagonal unitary U_{i, k} = δ_{i, k} * conj(ζ^{inv2 * s * i^2}) satisfies U A(q, r + s*q) U† = A(q, r)!
  let U : Mat p F := fun i k =>
    if i = k then cxConj (cxPow ζ ((inv2 p * s.val * i.val * i.val) % p)) else cxZero
  apply hasSOSCert_of_mat_cov g gInv
  · intro ⟨q, r⟩; apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp [g, gInv]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul]
      have hs := s.isLt
      have : s.val + (p - s.val) = p := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  · intro ⟨q, r⟩; apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp [g, gInv]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, ← Nat.add_mul]
      have hs := s.isLt
      have : p - s.val + s.val = p := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  · exact fZero_lt_one (F := F)
  · intro ⟨q, r⟩ i j
    rw [show cxScale fOne _ = phasePointOp p ζ (q, r) i j by
      rw [cxScale_eq_mul]; exact cxOne_mul _]
    have hdiag :
        cxSum (fun k => cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))))) =
        cxMul (cxConj (cxPow ζ ((inv2 p * s.val * i.val * i.val) % p)))
          (cxMul (phasePointOp p ζ (g (q, r)) i j) (cxPow ζ ((inv2 p * s.val * j.val * j.val) % p))) := by
      have hk : ∀ k : Fin p,
          cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) =
          if k = i then
            cxMul (cxConj (cxPow ζ ((inv2 p * s.val * i.val * i.val) % p)))
              (cxMul (phasePointOp p ζ (g (q, r)) i j) (cxPow ζ ((inv2 p * s.val * j.val * j.val) % p)))
          else cxZero := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          have hl' : ∀ l : Fin p,
              cxMul (U k k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))) =
              if l = j then
                cxMul (cxConj (cxPow ζ ((inv2 p * s.val * k.val * k.val) % p)))
                  (cxMul (phasePointOp p ζ (g (q, r)) k j) (cxPow ζ ((inv2 p * s.val * j.val * j.val) % p)))
              else cxZero := by
            intro l
            by_cases hlj : l = j
            · subst hlj; simp only [↓reduceIte, U, cxConj_conj]
            · have hne : j ≠ l := fun h => hlj h.symm
              have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
              simp only [hlj, ↓reduceIte, U, hne, hconj0, cxMul_zero]
          rw [cxSum_congr hl', cxSum_single]
        · have hne : i ≠ k := fun h => hki h.symm
          simp only [hki, ↓reduceIte, U, hne, cxZero_mul, cxSum_zero]
      rw [cxSum_congr hk, cxSum_single]
    rw [hdiag]
    simp only [phasePointOp, g]
    by_cases hc : (i.val + j.val) % p = (2 * q.val) % p
    · simp only [hc, ↓reduceIte]
      rw [cxConj_primRoot_pow hζ hp0, cxPow_mod hζ _ hp0, ← cxPow_add, ← cxPow_add,
          ← cxPow_mod hζ _ hp0, ← cxPow_mod hζ _ hp0]
      congr 1
      -- Show: -inv2*s*i^2 + (r + s*q)*(i - j) + inv2*s*j^2 ≡ r*(i - j) (mod p)
      have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
        intro x1 x2 w h
        have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
        have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
        have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
          intro x hx; by_cases hlt : x + w % p < p
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hcf _ ha, hcf _ hb] at h'
        by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
          simp only [c1, c2, ↓reduceIte] at h' <;> omega
      apply hcancel _ _ (inv2 p * s.val * i.val * i.val)
      have hz : (p - (inv2 p * s.val * i.val * i.val) % p + inv2 p * s.val * i.val * i.val) % p = 0 := by
        have hlt := Nat.mod_lt (inv2 p * s.val * i.val * i.val) hp0
        have h1 : (p - (inv2 p * s.val * i.val * i.val) % p + inv2 p * s.val * i.val * i.val) % p =
                  (p - (inv2 p * s.val * i.val * i.val) % p + (inv2 p * s.val * i.val * i.val) % p) % p := by
          rw [Nat.add_mod (p - (inv2 p * s.val * i.val * i.val) % p) (inv2 p * s.val * i.val * i.val) p,
              Nat.add_mod (p - (inv2 p * s.val * i.val * i.val) % p) ((inv2 p * s.val * i.val * i.val) % p) p, Nat.mod_mod]
        rw [h1, show p - (inv2 p * s.val * i.val * i.val) % p + (inv2 p * s.val * i.val * i.val) % p = p by omega, Nat.mod_self]
      have hq_inv : (inv2 p * (i.val + j.val)) % p = q.val := by
        calc (inv2 p * (i.val + j.val)) % p
            = (inv2 p * ((i.val + j.val) % p)) % p := by
                rw [Nat.mul_mod (inv2 p) ((i.val + j.val) % p) p, Nat.mod_mod,
                    ← Nat.mul_mod (inv2 p) (i.val + j.val) p]
          _ = (inv2 p * ((2 * q.val) % p)) % p := by rw [hc]
          _ = ((2 * inv2 p) * q.val) % p := by
                rw [Nat.mul_mod (inv2 p) ((2 * q.val) % p) p, Nat.mod_mod,
                    ← Nat.mul_mod (inv2 p) (2 * q.val) p, ← Nat.mul_assoc, Nat.mul_comm (inv2 p) 2]
          _ = (((2 * inv2 p) % p) * q.val) % p := by
                rw [Nat.mul_mod ((2 * inv2 p) % p) q.val p, Nat.mod_mod,
                    ← Nat.mul_mod (2 * inv2 p) q.val p]
          _ = q.val := by rw [two_mul_inv2_mod hp.1 hodd, Nat.one_mul, Nat.mod_eq_of_lt q.isLt]
      have hdiff_sq : (i.val + j.val) * (i.val + p - j.val) + j.val * j.val =
                      i.val * i.val + p * (i.val + j.val) := by
        have hj := j.isLt
        have h1 : (i.val + j.val) * (i.val + p - j.val) + (i.val + j.val) * j.val =
                  (i.val + j.val) * (i.val + p) := by rw [← Nat.mul_add]; congr 1; omega
        have h2 : (i.val + j.val) * j.val = i.val * j.val + j.val * j.val := Nat.add_mul _ _ _
        have h3 : (i.val + j.val) * (i.val + p) =
                  i.val * i.val + i.val * j.val + p * (i.val + j.val) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (i.val + j.val) p, Nat.mul_comm j.val i.val]
        omega
      rw [Nat.mod_mod, Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
      have hre : p - (inv2 p * s.val * i.val * i.val) % p +
                 (((r.val + s.val * q.val) % p * (i.val + p - j.val)) % p + inv2 p * s.val * j.val * j.val % p) +
                 inv2 p * s.val * i.val * i.val =
                 (p - (inv2 p * s.val * i.val * i.val) % p + inv2 p * s.val * i.val * i.val) +
                 (((r.val + s.val * q.val) % p * (i.val + p - j.val)) % p + inv2 p * s.val * j.val * j.val % p) := by omega
      rw [hre, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
          Nat.mul_mod ((r.val + s.val * q.val) % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.add_mul]
      have hsq_term : (s.val * q.val * (i.val + p - j.val) + inv2 p * s.val * j.val * j.val) % p =
                      (inv2 p * s.val * i.val * i.val) % p := by
        have hsq1 : (s.val * q.val * (i.val + p - j.val)) % p =
                    (s.val * (inv2 p * (i.val + j.val)) * (i.val + p - j.val)) % p := by
          rw [Nat.mul_mod (s.val * q.val), Nat.mul_mod s.val q.val, ← hq_inv,
              Nat.mod_mod, ← Nat.mul_mod s.val (inv2 p * (i.val + j.val)) p, ← Nat.mul_mod]
        rw [Nat.add_mod, hsq1, ← Nat.add_mod]
        have halg : s.val * (inv2 p * (i.val + j.val)) * (i.val + p - j.val) + inv2 p * s.val * j.val * j.val =
                    inv2 p * s.val * i.val * i.val + p * (inv2 p * s.val * (i.val + j.val)) := by
          have ha1 : s.val * (inv2 p * (i.val + j.val)) * (i.val + p - j.val) =
                     inv2 p * s.val * ((i.val + j.val) * (i.val + p - j.val)) := by
            rw [Nat.mul_comm s.val (inv2 p * (i.val + j.val)), Nat.mul_assoc (inv2 p),
                Nat.mul_comm (i.val + j.val) s.val, ← Nat.mul_assoc (inv2 p), Nat.mul_assoc]
          have ha2 : inv2 p * s.val * j.val * j.val = inv2 p * s.val * (j.val * j.val) := by rw [Nat.mul_assoc]
          rw [ha1, ha2, ← Nat.mul_add, hdiff_sq, Nat.mul_add, ← Nat.mul_assoc (inv2 p * s.val) i.val i.val,
              Nat.mul_comm (inv2 p * s.val) (p * (i.val + j.val)),
              Nat.mul_assoc p (i.val + j.val), Nat.mul_comm (i.val + j.val)]
        rw [halg, Nat.add_mul_mod_self_left]
      rw [Nat.add_assoc, Nat.add_mod, hsq_term, ← Nat.add_mod]
    · simp only [hc, ↓reduceIte, cxZero_mul, cxMul_zero]
  · exact hcert

/-- Elementary generator 3: Unnormalized Fourier transform `(q, r) ↦ (-r, q)` preserves `HasSOSCert`
    with positive scale `γ = p > 0` (ZERO `√p` needed!). -/
theorem hasSOSCert_fourier {p : Nat} (hp : IsOddPrime p) {ζ : Cx F} (hζ : IsPrimRoot p ζ)
    {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    HasSOSCert p ζ (fun u => B (⟨(p - u.2.val) % p, Nat.mod_lt _ hp0⟩, u.1)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hodd : p % 2 = 1 := hp.2.1
  let g : Pt p → Pt p := fun u => (⟨(p - u.2.val) % p, Nat.mod_lt _ hp0⟩, u.1)
  let gInv : Pt p → Pt p := fun u => (u.2, ⟨(p - u.1.val) % p, Nat.mod_lt _ hp0⟩)
  -- Unnormalized Fourier `U_{i, k} = conj(ζ^{i * k})` satisfies `U A(-r, q) U† = p * A(q, r)`!
  -- Wait: let's check sign! Earlier we checked `F_{i, k} = ζ^{i * k}` satisfies `F A(q, r) F† = p * A(-r, q)`.
  -- So `F† A(-r, q) F = p * A(q, r)` where `(F†)_{i, k} = conj(ζ^{k * i}) = conj(ζ^{i * k})`!
  let U : Mat p F := fun i k => cxConj (cxPow ζ ((i.val * k.val) % p))
  apply hasSOSCert_of_mat_cov g gInv
  · intro ⟨q, r⟩; apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp [g, gInv]
      have hr := r.isLt
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
        have : p - (p - r.val) = r.val := by omega
        rw [this, Nat.mod_eq_of_lt hr]
  · intro ⟨q, r⟩; apply Prod.ext
    · apply Fin.ext; dsimp [g, gInv]
      have hq := q.isLt
      by_cases hq0 : q.val = 0
      · simp [hq0]
      · rw [Nat.mod_eq_of_lt (by omega : p - q.val < p)]
        have : p - (p - q.val) = q.val := by omega
        rw [this, Nat.mod_eq_of_lt hq]
    · rfl
  · exact fOfNat_pos hp0
  · intro ⟨q, r⟩ i j
    -- Compute ∑_k ∑_l conj(ζ^{i*k}) A(-r, q)_{k,l} ζ^{j*l}
    -- For each `k`, unique `l(k) = (2*(p - r) + p - k) % p` satisfies `k + l ≡ -2r (mod p)`.
    let lOf (k : Fin p) : Fin p := ⟨(2 * (p - r.val) + p - k.val) % p, Nat.mod_lt _ hp0⟩
    have hl_cond : ∀ k l : Fin p,
        ((k.val + l.val) % p = (2 * ((p - r.val) % p)) % p) ↔ l = lOf k := by
      intro k l
      have h2r : (2 * ((p - r.val) % p)) % p = (2 * (p - r.val)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h2r]
      constructor
      · intro h
        apply Fin.ext; dsimp [lOf]
        have hk := k.isLt; have hl := l.isLt
        have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
          intro x1 x2 w hh
          have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
          have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
          have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
            intro x hx; by_cases hlt : x + w % p < p
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [hcf _ ha, hcf _ hb] at h'
          by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
            simp only [c1, c2, ↓reduceIte] at h' <;> omega
        rw [← Nat.mod_eq_of_lt hl]
        apply hcancel _ _ k.val
        rw [Nat.add_comm l.val k.val, h]
        have : 2 * (p - r.val) + p - k.val + k.val = 2 * (p - r.val) + p := by omega
        rw [this, Nat.add_mod_right]
      · intro h; subst h; dsimp [lOf]
        have hk := k.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : k.val + (2 * (p - r.val) + p - k.val) = 2 * (p - r.val) + p := by omega
        rw [this, Nat.add_mod_right]
    have hinner : ∀ k : Fin p,
        cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) =
        cxMul (cxPow ζ ((2 * r.val * (q.val + p - j.val)) % p))
              (cxPow ζ ((2 * q.val + p - i.val + p - j.val) * k.val)) := by
      intro k
      have hl' : ∀ l : Fin p,
          cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))) =
          if l = lOf k then
            cxMul (cxConj (cxPow ζ ((i.val * k.val) % p)))
              (cxMul (cxPow ζ ((q.val * (k.val + p - (lOf k).val)) % p))
                     (cxPow ζ ((j.val * (lOf k).val) % p)))
          else cxZero := by
        intro l
        by_cases hll : l = lOf k
        · subst hll
          have hc' := (hl_cond k (lOf k)).mpr rfl
          simp only [↓reduceIte, U, phasePointOp, g, hc', cxConj_conj]
        · have hnc : ¬ ((k.val + l.val) % p = (2 * ((p - r.val) % p)) % p) := fun h => hll ((hl_cond k l).mp h)
          simp only [hll, ↓reduceIte, phasePointOp, g, hnc, cxZero_mul, cxMul_zero]
      rw [cxSum_congr hl', cxSum_single]
      rw [cxConj_primRoot_pow hζ hp0, cxPow_mod hζ _ hp0, ← cxPow_add, ← cxPow_add, ← cxPow_add,
          ← cxPow_mod hζ (p - (i.val * k.val) % p % p + ((q.val * (k.val + p - (lOf k).val)) % p + j.val * (lOf k).val % p)) hp0,
          ← cxPow_mod hζ ((2 * r.val * (q.val + p - j.val)) % p + (2 * q.val + p - i.val + p - j.val) * k.val) hp0]
      congr 1
      have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
        intro x1 x2 w hh
        have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
        have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
        have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
          intro x hx; by_cases hlt : x + w % p < p
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [hcf _ ha, hcf _ hb] at h'
        by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
          simp only [c1, c2, ↓reduceIte] at h' <;> omega
      apply hcancel _ _ (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)
      have hzi : (p - (i.val * k.val) % p + i.val * k.val) % p = 0 := by
        have hlt := Nat.mod_lt (i.val * k.val) hp0
        have h1 : (p - (i.val * k.val) % p + i.val * k.val) % p =
                  (p - (i.val * k.val) % p + (i.val * k.val) % p) % p := by
          rw [Nat.add_mod (p - (i.val * k.val) % p) (i.val * k.val) p,
              Nat.add_mod (p - (i.val * k.val) % p) ((i.val * k.val) % p) p, Nat.mod_mod]
        rw [h1, show p - (i.val * k.val) % p + (i.val * k.val) % p = p by omega, Nat.mod_self]
      have hl_sum : ((lOf k).val + k.val + 2 * r.val) % p = 0 := by
        dsimp [lOf]
        have hdrop0 : ((2 * (p - r.val) + p - k.val) % p + k.val + 2 * r.val) % p =
                      (2 * (p - r.val) + p - k.val + k.val + 2 * r.val) % p := by
          rw [Nat.add_mod ((2 * (p - r.val) + p - k.val) % p + k.val),
              Nat.add_mod ((2 * (p - r.val) + p - k.val) % p), Nat.mod_mod,
              ← Nat.add_mod (2 * (p - r.val) + p - k.val), ← Nat.add_mod]
        rw [hdrop0]
        have hk := k.isLt; have hr := r.isLt
        have : 2 * (p - r.val) + p - k.val + k.val + 2 * r.val = p * 3 := by omega
        rw [this, Nat.mul_mod_right]
      -- Both sides reduce to `(q * k) % p`!
      have hL : (p - (i.val * k.val) % p % p +
                 ((q.val * (k.val + p - (lOf k).val)) % p + j.val * (lOf k).val % p) +
                 (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p =
                (q.val * k.val) % p := by
        rw [Nat.mod_mod]
        have hdrop : (p - (i.val * k.val) % p +
                      ((q.val * (k.val + p - (lOf k).val)) % p + j.val * (lOf k).val % p) +
                      (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p =
                     (p - (i.val * k.val) % p +
                      ((q.val * (k.val + p - (lOf k).val)) % p + j.val * (lOf k).val) +
                      (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p := by
          rw [Nat.add_mod, Nat.add_mod (p - (i.val * k.val) % p),
              Nat.add_mod ((q.val * (k.val + p - (lOf k).val)) % p), Nat.mod_mod (j.val * (lOf k).val),
              ← Nat.add_mod ((q.val * (k.val + p - (lOf k).val)) % p),
              ← Nat.add_mod (p - (i.val * k.val) % p), ← Nat.add_mod]
        rw [hdrop]
        have hre : p - (i.val * k.val) % p +
                   ((q.val * (k.val + p - (lOf k).val)) % p + j.val * (lOf k).val) +
                   (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val) =
                   (p - (i.val * k.val) % p + i.val * k.val) +
                   (((q.val * (k.val + p - (lOf k).val)) % p + q.val * (lOf k).val) +
                    j.val * ((lOf k).val + k.val + 2 * r.val)) := by
          rw [Nat.mul_add j.val, Nat.mul_add j.val, Nat.mul_comm j.val (2 * r.val)]; omega
        rw [hre, Nat.add_mod, hzi, Nat.zero_add, Nat.mod_mod]
        have hj0 : (j.val * ((lOf k).val + k.val + 2 * r.val)) % p = 0 := by
          rw [Nat.mul_mod, hl_sum, Nat.mul_zero, Nat.zero_mod]
        rw [Nat.add_mod, hj0, Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hl := (lOf k).isLt
        have hq_add : q.val * (k.val + p - (lOf k).val) + q.val * (lOf k).val = q.val * k.val + p * q.val := by
          rw [← Nat.mul_add]
          have : k.val + p - (lOf k).val + (lOf k).val = k.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm q.val p]
        rw [hq_add, Nat.add_mul_mod_self_left]
      have hR : ((2 * r.val * (q.val + p - j.val)) % p + (2 * q.val + p - i.val + p - j.val) * k.val +
                 (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p =
                (q.val * k.val) % p := by
        have hdropR : ((2 * r.val * (q.val + p - j.val)) % p + (2 * q.val + p - i.val + p - j.val) * k.val +
                       (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p =
                      (2 * r.val * (q.val + p - j.val) + (2 * q.val + p - i.val + p - j.val) * k.val +
                       (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val)) % p := by
          rw [Nat.add_mod ((2 * r.val * (q.val + p - j.val)) % p + _),
              Nat.add_mod ((2 * r.val * (q.val + p - j.val)) % p), Nat.mod_mod,
              ← Nat.add_mod (2 * r.val * (q.val + p - j.val)), ← Nat.add_mod]
        rw [hdropR]
        have hj := j.isLt; have hi := i.isLt
        have h1 : 2 * r.val * (q.val + p - j.val) + 2 * r.val * j.val = 2 * r.val * q.val + p * (2 * r.val) := by
          rw [← Nat.mul_add]
          have : q.val + p - j.val + j.val = q.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm (2 * r.val) p]
        have h2 : (2 * q.val + p - i.val + p - j.val) * k.val + i.val * k.val + j.val * k.val =
                  2 * q.val * k.val + p * (2 * k.val) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          have : 2 * q.val + p - i.val + p - j.val + i.val + j.val = 2 * q.val + 2 * p := by omega
          rw [this, Nat.add_mul, Nat.mul_comm 2 p, Nat.mul_assoc p 2 k.val]
        have hre : 2 * r.val * (q.val + p - j.val) + (2 * q.val + p - i.val + p - j.val) * k.val +
                   (i.val * k.val + 2 * r.val * j.val + q.val * (lOf k).val + j.val * k.val) =
                   (2 * r.val * (q.val + p - j.val) + 2 * r.val * j.val) +
                   ((2 * q.val + p - i.val + p - j.val) * k.val + i.val * k.val + j.val * k.val) +
                   q.val * (lOf k).val := by omega
        rw [hre, h1, h2]
        have hre2 : 2 * r.val * q.val + p * (2 * r.val) + (2 * q.val * k.val + p * (2 * k.val)) + q.val * (lOf k).val =
                    (q.val * k.val + q.val * ((lOf k).val + k.val + 2 * r.val)) + p * (2 * r.val + 2 * k.val) := by
          rw [Nat.mul_add q.val, Nat.mul_add q.val, Nat.mul_comm q.val (2 * r.val), Nat.mul_add p]
          have : 2 * q.val * k.val = q.val * k.val + q.val * k.val := by
            rw [show 2 * q.val = q.val + q.val by omega, Nat.add_mul]
          omega
        rw [hre2, Nat.add_mul_mod_self_left, Nat.add_mod]
        have hq0 : (q.val * ((lOf k).val + k.val + 2 * r.val)) % p = 0 := by
          rw [Nat.mul_mod, hl_sum, Nat.mul_zero, Nat.zero_mod]
        rw [hq0, Nat.add_zero, Nat.mod_mod]
      rw [hL, hR]
    rw [cxSum_congr hinner, cxSum_mul_left]
    simp only [phasePointOp]
    have hcoeff_iff : ((2 * q.val + p - i.val + p - j.val) % p = 0) ↔ ((i.val + j.val) % p = (2 * q.val) % p) := by
      have hi := i.isLt; have hj := j.isLt
      constructor
      · intro h0
        have hadd : (2 * q.val + p - i.val + p - j.val + (i.val + j.val)) = 2 * q.val + p * 2 := by omega
        have h1 : ((2 * q.val + p - i.val + p - j.val) + (i.val + j.val)) % p = (2 * q.val) % p := by
          rw [hadd, Nat.add_mul_mod_self_left]
        rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at h1
        exact h1
      · intro hEq
        have hadd : (2 * q.val + p - i.val + p - j.val + (i.val + j.val)) = 2 * q.val + p * 2 := by omega
        have h1 : ((2 * q.val + p - i.val + p - j.val) % p + (i.val + j.val) % p) % p = (i.val + j.val) % p := by
          rw [← Nat.add_mod, hadd, Nat.add_mul_mod_self_left, ← hEq]
        have ha := Nat.mod_lt (2 * q.val + p - i.val + p - j.val) hp0
        have hb := Nat.mod_lt (i.val + j.val) hp0
        by_cases hlt : (2 * q.val + p - i.val + p - j.val) % p + (i.val + j.val) % p < p
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have : ((2 * q.val + p - i.val + p - j.val) % p + (i.val + j.val) % p) % p =
              (2 * q.val + p - i.val + p - j.val) % p + (i.val + j.val) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [this] at h1; omega
    by_cases hc : (i.val + j.val) % p = (2 * q.val) % p
    · have hc0 := hcoeff_iff.mpr hc
      simp only [hc, ↓reduceIte]
      have hall1 : ∀ k : Fin p, cxPow ζ ((2 * q.val + p - i.val + p - j.val) * k.val) = cxOne := by
        intro k
        rw [← cxPow_mod hζ _ hp0, Nat.mul_mod, hc0, Nat.zero_mul, Nat.zero_mod]; rfl
      rw [cxSum_congr hall1, cxSum_const, cxMul_one, cxMul_comm, ← cxScale_eq_mul]
      congr 1
      -- Show `(2 * r * (q + p - j)) % p = (r * (i + p - j)) % p` using `2 * q ≡ i + j`!
      congr 1
      have h1 : (2 * r.val * (q.val + p - j.val)) % p = (r.val * (2 * q.val + p * 2 - 2 * j.val)) % p := by
        have hj := j.isLt
        congr 1
        have : 2 * r.val * (q.val + p - j.val) = r.val * (2 * (q.val + p - j.val)) := by
          rw [Nat.mul_comm 2 r.val, Nat.mul_assoc]
        rw [this]; congr 1; omega
      rw [h1]
      have h2 : (2 * q.val + p * 2 - 2 * j.val) % p = (i.val + p - j.val) % p := by
        have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
          intro x1 x2 w hh
          have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
          have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
          have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
            intro x hx; by_cases hlt : x + w % p < p
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [hcf _ ha, hcf _ hb] at h'
          by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
            simp only [c1, c2, ↓reduceIte] at h' <;> omega
        apply hcancel _ _ (2 * j.val)
        have hj := j.isLt
        have hL' : 2 * q.val + p * 2 - 2 * j.val + 2 * j.val = 2 * q.val + p * 2 := by omega
        have hR' : i.val + p - j.val + 2 * j.val = (i.val + j.val) + p := by omega
        rw [hL', hR', Nat.add_mul_mod_self_left, Nat.add_mod_right, hc]
      rw [Nat.mul_mod, h2, ← Nat.mul_mod]
    · have hcne : (2 * q.val + p - i.val + p - j.val) % p ≠ 0 := fun h => hc (hcoeff_iff.mp h)
      simp only [hc, ↓reduceIte]
      rw [cxSum_primRoot_mul_eq_zero hp hζ _ hcne, cxMul_zero]
      exact (cxExt (fMul_zero _) (fMul_zero _)).symm
  · exact hcert

/-- Elementary generator 4: Symplectic scaling `(q, r) ↦ (α * q, α⁻¹ * r)` (`0 < α < p`)
    preserves `HasSOSCert` via permutation matrix `U_{i, k} = δ_{k, α * i}`. -/
theorem hasSOSCert_scale {p : Nat} (hp : IsOddPrime p) {ζ : Cx F} (_hζ : IsPrimRoot p ζ)
    (α : Fin p) (hα : 0 < α.val) {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    let inva := modInv p α.val
    HasSOSCert p ζ (fun u => B (⟨(α.val * u.1.val) % p, Nat.mod_lt _ hp0⟩,
                                ⟨(inva * u.2.val) % p, Nat.mod_lt _ hp0⟩)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hinv := modInv_spec hp hα α.isLt
  let inva := modInv p α.val
  let g : Pt p → Pt p := fun u =>
    (⟨(α.val * u.1.val) % p, Nat.mod_lt _ hp0⟩, ⟨(inva * u.2.val) % p, Nat.mod_lt _ hp0⟩)
  let gInv : Pt p → Pt p := fun u =>
    (⟨(inva * u.1.val) % p, Nat.mod_lt _ hp0⟩, ⟨(α.val * u.2.val) % p, Nat.mod_lt _ hp0⟩)
  let U : Mat p F := fun i k => if k.val = (α.val * i.val) % p then cxOne else cxZero
  have hmul_inv : ∀ x : Fin p, (inva * ((α.val * x.val) % p)) % p = x.val := by
    intro x
    calc (inva * ((α.val * x.val) % p)) % p
        = (inva * (α.val * x.val)) % p := by
            rw [Nat.mul_mod inva ((α.val * x.val) % p) p, Nat.mod_mod, ← Nat.mul_mod inva (α.val * x.val) p]
      _ = ((α.val * inva) * x.val) % p := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm inva α.val]
      _ = (((α.val * inva) % p) * x.val) % p := by
            rw [Nat.mul_mod ((α.val * inva) % p) x.val p, Nat.mod_mod, ← Nat.mul_mod (α.val * inva) x.val p]
      _ = x.val := by rw [hinv.2, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  have hinv_mul : ∀ x : Fin p, (α.val * ((inva * x.val) % p)) % p = x.val := by
    intro x
    calc (α.val * ((inva * x.val) % p)) % p
        = (α.val * (inva * x.val)) % p := by
            rw [Nat.mul_mod α.val ((inva * x.val) % p) p, Nat.mod_mod, ← Nat.mul_mod α.val (inva * x.val) p]
      _ = ((α.val * inva) * x.val) % p := by rw [← Nat.mul_assoc]
      _ = (((α.val * inva) % p) * x.val) % p := by
            rw [Nat.mul_mod ((α.val * inva) % p) x.val p, Nat.mod_mod, ← Nat.mul_mod (α.val * inva) x.val p]
      _ = x.val := by rw [hinv.2, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  apply hasSOSCert_of_mat_cov g gInv
  · intro ⟨q, r⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv]
    · exact hmul_inv q
    · exact hinv_mul r
  · intro ⟨q, r⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv]
    · exact hinv_mul q
    · exact hmul_inv r
  · exact fZero_lt_one (F := F)
  · intro ⟨q, r⟩ i j
    rw [show cxScale fOne _ = phasePointOp p ζ (q, r) i j by rw [cxScale_eq_mul]; exact cxOne_mul _]
    let k0 : Fin p := ⟨(α.val * i.val) % p, Nat.mod_lt _ hp0⟩
    let l0 : Fin p := ⟨(α.val * j.val) % p, Nat.mod_lt _ hp0⟩
    have hperm :
        cxSum (fun k => cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l))))) =
        phasePointOp p ζ (g (q, r)) k0 l0 := by
      have hk : ∀ k : Fin p,
          cxSum (fun l => cxMul (U i k) (cxMul (phasePointOp p ζ (g (q, r)) k l) (cxConj (U j l)))) =
          if k = k0 then phasePointOp p ζ (g (q, r)) k0 l0 else cxZero := by
        intro k
        by_cases hkk0 : k = k0
        · subst hkk0
          simp only [↓reduceIte]
          have hl' : ∀ l : Fin p,
              cxMul (U i k0) (cxMul (phasePointOp p ζ (g (q, r)) k0 l) (cxConj (U j l))) =
              if l = l0 then phasePointOp p ζ (g (q, r)) k0 l0 else cxZero := by
            intro l
            by_cases hll0 : l = l0
            · subst hll0
              have hconj1 : cxConj (cxOne : Cx F) = cxOne := cxExt rfl fNeg_zero
              simp only [↓reduceIte, U, k0, l0, cxOne_mul, hconj1, cxMul_one]
            · have hne : l.val ≠ (α.val * j.val) % p := fun h => hll0 (Fin.ext h)
              have hconj0 : cxConj (cxZero : Cx F) = cxZero := cxExt rfl fNeg_zero
              simp only [hll0, ↓reduceIte, U, hne, hconj0, cxMul_zero]
          rw [cxSum_congr hl', cxSum_single]
        · have hne : k.val ≠ (α.val * i.val) % p := fun h => hkk0 (Fin.ext h)
          simp only [hkk0, ↓reduceIte, U, hne, cxZero_mul, cxSum_zero]
      rw [cxSum_congr hk, cxSum_single]
    rw [hperm]
    simp only [phasePointOp, g, k0, l0]
    have hcond_iff : (((α.val * i.val) % p + (α.val * j.val) % p) % p = (2 * ((α.val * q.val) % p)) % p) ↔
        ((i.val + j.val) % p = (2 * q.val) % p) := by
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod,
          ← Nat.mul_assoc, Nat.mul_comm 2 α.val, Nat.mul_assoc]
      constructor
      · intro h
        have h1 : (α.val * ((i.val + j.val) % p)) % p = (α.val * ((2 * q.val) % p)) % p := by
          rw [Nat.mul_mod α.val ((i.val + j.val) % p) p, Nat.mod_mod, ← Nat.mul_mod α.val (i.val + j.val) p,
              h, Nat.mul_mod α.val ((2 * q.val) % p) p, Nat.mod_mod, ← Nat.mul_mod α.val (2 * q.val) p]
        have hinj := mod_mul_inj_of_prime hp hα α.isLt
          ⟨(i.val + j.val) % p, Nat.mod_lt _ hp0⟩ ⟨(2 * q.val) % p, Nat.mod_lt _ hp0⟩ h1
        exact congrArg Fin.val hinj
      · intro h
        rw [Nat.mul_mod α.val (i.val + j.val), h, ← Nat.mul_mod]
    by_cases hc : (i.val + j.val) % p = (2 * q.val) % p
    · have hc' := hcond_iff.mpr hc
      simp only [hc, hc', ↓reduceIte]
      congr 1
      -- Show `(inva * r % p) * (k0 + p - l0) ≡ r * (i + p - j) (mod p)`
      have hkl : (k0.val + p - l0.val) % p = (α.val * (i.val + p - j.val)) % p := by
        dsimp [k0, l0]
        have hcancel : ∀ x1 x2 w : Nat, (x1 + w) % p = (x2 + w) % p → x1 % p = x2 % p := by
          intro x1 x2 w hh
          have ha := Nat.mod_lt x1 hp0; have hb := Nat.mod_lt x2 hp0; have hw := Nat.mod_lt w hp0
          have h' : (x1 % p + w % p) % p = (x2 % p + w % p) % p := by rwa [← Nat.add_mod, ← Nat.add_mod]
          have hcf : ∀ x : Nat, x < p → (x + w % p) % p = if x + w % p < p then x + w % p else x + w % p - p := by
            intro x hx; by_cases hlt : x + w % p < p
            · simp [hlt, Nat.mod_eq_of_lt hlt]
            · simp only [hlt, ↓reduceIte]; rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [hcf _ ha, hcf _ hb] at h'
          by_cases c1 : x1 % p + w % p < p <;> by_cases c2 : x2 % p + w % p < p <;>
            simp only [c1, c2, ↓reduceIte] at h' <;> omega
        apply hcancel _ _ (α.val * j.val)
        have h1 : ((α.val * i.val) % p + p - (α.val * j.val) % p + α.val * j.val) % p = (α.val * i.val) % p := by
          have hlt := Nat.mod_lt (α.val * j.val) hp0
          have hstep : ((α.val * i.val) % p + p - (α.val * j.val) % p + α.val * j.val) % p =
                       ((α.val * i.val) % p + p - (α.val * j.val) % p + (α.val * j.val) % p) % p := by
            rw [Nat.add_mod ((α.val * i.val) % p + p - (α.val * j.val) % p) (α.val * j.val) p,
                Nat.add_mod ((α.val * i.val) % p + p - (α.val * j.val) % p) ((α.val * j.val) % p) p,
                Nat.mod_mod]
          rw [hstep]
          have : (α.val * i.val) % p + p - (α.val * j.val) % p + (α.val * j.val) % p = (α.val * i.val) % p + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_mod]
        have h2 : (α.val * (i.val + p - j.val) + α.val * j.val) % p = (α.val * i.val) % p := by
          have hj := j.isLt
          rw [← Nat.mul_add]
          have : i.val + p - j.val + j.val = i.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm α.val p, Nat.add_mul_mod_self_left]
        rw [h1, h2]
      calc (((inva * r.val) % p) * ((α.val * i.val) % p + p - (α.val * j.val) % p)) % p
          = (((inva * r.val) % p) * (((α.val * i.val) % p + p - (α.val * j.val) % p) % p)) % p := by
              rw [Nat.mul_mod ((inva * r.val) % p) ((α.val * i.val) % p + p - (α.val * j.val) % p) p,
                  Nat.mul_mod ((inva * r.val) % p) (((α.val * i.val) % p + p - (α.val * j.val) % p) % p) p,
                  Nat.mod_mod ((α.val * i.val) % p + p - (α.val * j.val) % p)]
        _ = ((inva * r.val) * (α.val * (i.val + p - j.val))) % p := by
              rw [hkl, Nat.mul_mod ((inva * r.val) % p) _ p, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((α.val * inva) * (r.val * (i.val + p - j.val))) % p := by
              congr 1
              calc inva * r.val * (α.val * (i.val + p - j.val))
                  = inva * (r.val * (α.val * (i.val + p - j.val))) := Nat.mul_assoc _ _ _
                _ = inva * (α.val * (r.val * (i.val + p - j.val))) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm r.val α.val, Nat.mul_assoc]
                _ = (α.val * inva) * (r.val * (i.val + p - j.val)) := by rw [← Nat.mul_assoc, Nat.mul_comm inva α.val]
        _ = (((α.val * inva) % p) * (r.val * (i.val + p - j.val))) % p := by
              rw [Nat.mul_mod ((α.val * inva) % p) _ p, Nat.mod_mod, ← Nat.mul_mod (α.val * inva) _ p]
        _ = (r.val * (i.val + p - j.val)) % p := by rw [hinv.2, Nat.one_mul]
    · have hc' : ¬ (((α.val * i.val) % p + (α.val * j.val) % p) % p = (2 * ((α.val * q.val) % p)) % p) :=
        fun h => hc (hcond_iff.mp h)
      simp only [hc, hc', ↓reduceIte]
  · exact hcert

/-- Elementary generator 5: Reflection / Complex conjugation `(q, r) ↦ (q, -r)` preserves `HasSOSCert`
    since `conj(A(q, r)) = A(q, -r)` entrywise! -/
theorem hasSOSCert_conj {p : Nat} (hp : IsOddPrime p) {ζ : Cx F} (hζ : IsPrimRoot p ζ)
    {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    HasSOSCert p ζ (fun u => B (u.1, ⟨(p - u.2.val) % p, Nat.mod_lt _ hp0⟩)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases hcert with ⟨w, m, α, vecs, hw_pos, hα_nn, hmat⟩
  let g : Fin p → Fin p := fun r => ⟨(p - r.val) % p, Nat.mod_lt _ hp0⟩
  have hg_inv : ∀ r : Fin p, g (g r) = r := by
    intro r; apply Fin.ext; dsimp [g]
    have hr := r.isLt
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
      have : p - (p - r.val) = r.val := by omega
      rw [this, Nat.mod_eq_of_lt hr]
  refine ⟨fun u => w (u.1, g u.2), m, α, fun s i => cxConj (vecs s i),
    fun u hu => hw_pos (u.1, g u.2) hu, hα_nn, fun i j => ?_⟩
  -- Take complex conjugate of `hmat i j`!
  have hA_conj : ∀ q r : Fin p,
      phasePointOp p ζ (q, r) i j = cxConj (phasePointOp p ζ (q, g r) i j) := by
    intro q r
    simp only [phasePointOp, g]
    by_cases hc : (i.val + j.val) % p = (2 * q.val) % p
    · simp only [hc, ↓reduceIte]
      rw [cxConj_primRoot_pow hζ hp0]
      congr 1
      have hsum : (((p - r.val) % p * (i.val + p - j.val)) % p + (r.val * (i.val + p - j.val)) % p) % p = 0 := by
        rw [← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hr := r.isLt
        have : p - r.val + r.val = p := by omega
        rw [this, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
      have h1 := Nat.mod_lt ((p - r.val) % p * (i.val + p - j.val)) hp0
      have h2 := Nat.mod_lt (r.val * (i.val + p - j.val)) hp0
      rw [Nat.mod_mod]
      by_cases hz : ((p - r.val) % p * (i.val + p - j.val)) % p = 0
      · rw [hz, Nat.zero_add, Nat.mod_mod] at hsum
        rw [hz, Nat.sub_zero, Nat.mod_self, hsum]
      · rw [Nat.mod_eq_of_lt (by omega : p - ((p - r.val) % p * (i.val + p - j.val)) % p < p)]
        by_cases hlt : ((p - r.val) % p * (i.val + p - j.val)) % p + (r.val * (i.val + p - j.val)) % p < p
        · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
        · have : (((p - r.val) % p * (i.val + p - j.val)) % p + (r.val * (i.val + p - j.val)) % p) % p =
              ((p - r.val) % p * (i.val + p - j.val)) % p + (r.val * (i.val + p - j.val)) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          rw [this] at hsum; omega
    · simp only [hc, ↓reduceIte]
      exact cxExt rfl fNeg_zero.symm
  have h1 : cxSum (fun q : Fin p => cxSum (fun r : Fin p =>
      if B (q, g r) = false then cxScale (w (q, g r)) (phasePointOp p ζ (q, r) i j) else cxZero)) =
      cxConj (cxSum (fun q : Fin p => cxSum (fun r : Fin p =>
        if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero))) := by
    rw [cxSum_conj]
    apply cxSum_congr; intro q
    rw [cxSum_conj]
    rw [← cxSum_bijection (fun r => cxConj (if B (q, r) = false then cxScale (w (q, r)) (phasePointOp p ζ (q, r) i j) else cxZero)) g g hg_inv hg_inv]
    apply cxSum_congr; intro r
    by_cases hB : B (q, g r) = false
    · simp only [hB, ↓reduceIte]
      rw [hA_conj q r, cxScale_eq_mul, cxScale_eq_mul, cxConj_mul]
      have hr' : cxConj (cxReal (w (q, g r))) = cxReal (w (q, g r)) := cxExt rfl fNeg_zero
      rw [hr']
    · simp only [eq_false hB, ↓reduceIte]
      exact cxExt rfl fNeg_zero.symm
  rw [h1, hmat i j, cxSum_conj]
  apply cxSum_congr; intro s
  rw [cxScale_eq_mul, cxScale_eq_mul, cxConj_mul, outerProd, outerProd, cxConj_mul]
  have hr' : cxConj (cxReal (α s)) = cxReal (α s) := cxExt rfl fNeg_zero
  rw [hr']

/-- **Theorem 6 (`clifford_conj_preserves_sos_cert`) — FULL `SL^{±}_2(F_p) ⋉ F_p^2` COVARIANCE**:
    For EVERY odd prime `p`, EVERY `OrdField F` with primitive `p`-th root `ζ`, and EVERY
    affine map `g ∈ SL^{±}_2(F_p) ⋉ F_p^2`, `HasSOSCert p ζ B → HasSOSCert p ζ (B ∘ g)`.
    Proved by explicit Gaussian factorization of `SL^{±}_2(F_p)` into our 5 elementary
    zero-`√p` generators (`shift`, `shear`, `Fourier`, `scale`, `conj`)! -/
theorem clifford_conj_preserves_sos_cert {p : Nat} (hp : IsOddPrime p) {ζ : Cx F}
    (hζ : IsPrimRoot p ζ) (g : AffMap p) {B : Pt p → Bool} (hcert : HasSOSCert p ζ B) :
    let hp0 : 0 < p := by have := hp.1; omega
    HasSOSCert p ζ (fun u => B (g.apply hp0 u)) := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Step 1: First peel off the translation `(tq, tr)` via `hasSOSCert_shift`!
  have hshifted : HasSOSCert p ζ (fun u => B (⟨(u.1.val + g.tq.val) % p, Nat.mod_lt _ hp0⟩,
                                               ⟨(u.2.val + g.tr.val) % p, Nat.mod_lt _ hp0⟩)) :=
    hasSOSCert_shift hp hζ g.tq g.tr hcert
  -- Now we only need linear maps `L(q, r) = (a*q + b*r, c*q + d*r)` with `det ≡ ±1 (mod p)`!
  have hlin_det1 : ∀ (a b c d : Fin p)
      (hdet : (a.val * d.val + p * p - b.val * c.val) % p = 1)
      (B0 : Pt p → Bool), HasSOSCert p ζ B0 →
      HasSOSCert p ζ (fun u => B0 (⟨(a.val * u.1.val + b.val * u.2.val) % p, Nat.mod_lt _ hp0⟩,
                                   ⟨(c.val * u.1.val + d.val * u.2.val) % p, Nat.mod_lt _ hp0⟩)) := by
    -- Helper: upper shear `(q, r) ↦ (q + u * r, r)` = `F⁻¹ ∘ shear(-u) ∘ F`!
    have hupper : ∀ (s : Fin p) (B1 : Pt p → Bool), HasSOSCert p ζ B1 →
        HasSOSCert p ζ (fun u => B1 (⟨(u.1.val + s.val * u.2.val) % p, Nat.mod_lt _ hp0⟩, u.2)) := by
      intro s B1 h1
      -- Compose: F (maps (q, r) -> (-r, q)), then shear(p - s) (maps (q, r) -> (q, r + (p-s)*q)),
      -- then F^3 (maps (q, r) -> (r, -q))!
      -- Check: (q, r) --F^3--> (r, -q) --shear(p-s)--> (r, -q - s*r) --F--> (q + s*r, r)!!
      have hF1 := hasSOSCert_fourier hp hζ h1
      have hSh := hasSOSCert_shear hp hζ ⟨(p - s.val) % p, Nat.mod_lt _ hp0⟩ hF1
      have hF2 := hasSOSCert_fourier hp hζ (hasSOSCert_fourier hp hζ (hasSOSCert_fourier hp hζ hSh))
      apply hasSOSCert_congr_set _ hF2
      intro ⟨q, r⟩
      congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp
      · -- Check `(p - ((p - q) % p + (p - s) % p * r) % p) % p = (q + s * r) % p`
        have hq := q.isLt; have hs := s.isLt; have hr := r.isLt
        have hr_inv : (p - (p - r.val) % p) % p = r.val := by
          by_cases h0 : r.val = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
            have : p - (p - r.val) = r.val := by omega
            rw [this, Nat.mod_eq_of_lt hr]
        rw [hr_inv]
        have hsum : (((p - q.val) % p + (p - s.val) % p * r.val) % p + (q.val + s.val * r.val)) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hre : (p - q.val) % p + (p - s.val) % p * r.val + (q.val + s.val * r.val) =
                     ((p - q.val) % p + q.val) + ((p - s.val) % p + s.val) * r.val := by
            rw [Nat.add_mul]; omega
          rw [hre, Nat.add_mod]
          have hz1 : ((p - q.val) % p + q.val) % p = 0 := by
            by_cases h0 : q.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - q.val < p)]
              have : p - q.val + q.val = p := by omega
              rw [this, Nat.mod_self]
          have hz2 : (((p - s.val) % p + s.val) * r.val) % p = 0 := by
            rw [Nat.mul_mod]
            have hz2' : ((p - s.val) % p + s.val) % p = 0 := by
              by_cases h0 : s.val = 0
              · simp [h0]
              · rw [Nat.mod_eq_of_lt (by omega : p - s.val < p)]
                have : p - s.val + s.val = p := by omega
                rw [this, Nat.mod_self]
            rw [hz2', Nat.zero_mul, Nat.zero_mod]
          rw [hz1, hz2]; simp
        have h1lt := Nat.mod_lt ((p - q.val) % p + (p - s.val) % p * r.val) hp0
        have h2lt := Nat.mod_lt (q.val + s.val * r.val) hp0
        rw [Nat.add_mod, Nat.mod_mod] at hsum
        by_cases hz : ((p - q.val) % p + (p - s.val) % p * r.val) % p = 0
        · rw [hz, Nat.zero_add, Nat.mod_mod] at hsum
          rw [hz, Nat.sub_zero, Nat.mod_self, hsum]
        · rw [Nat.mod_eq_of_lt (by omega : p - ((p - q.val) % p + (p - s.val) % p * r.val) % p < p)]
          by_cases hlt : ((p - q.val) % p + (p - s.val) % p * r.val) % p + (q.val + s.val * r.val) % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
          · have : (((p - q.val) % p + (p - s.val) % p * r.val) % p + (q.val + s.val * r.val) % p) % p =
                ((p - q.val) % p + (p - s.val) % p * r.val) % p + (q.val + s.val * r.val) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [this] at hsum; omega
      · -- Check `(p - (p - r) % p) % p = r`
        have hr := r.isLt
        by_cases h0 : r.val = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
          have : p - (p - r.val) = r.val := by omega
          rw [this, Nat.mod_eq_of_lt hr]
    -- Case `a ≠ 0`: Gaussian factorization `[[a, b], [c, d]] = shear(c*a⁻¹) ∘ scale(a) ∘ upper(a⁻¹*b)`!
    have hlin_a_ne0 : ∀ (a b c d : Fin p) (ha : 0 < a.val)
        (hdet : (a.val * d.val + p * p - b.val * c.val) % p = 1)
        (B0 : Pt p → Bool), HasSOSCert p ζ B0 →
        HasSOSCert p ζ (fun u => B0 (⟨(a.val * u.1.val + b.val * u.2.val) % p, Nat.mod_lt _ hp0⟩,
                                     ⟨(c.val * u.1.val + d.val * u.2.val) % p, Nat.mod_lt _ hp0⟩)) := by
      intro a b c d ha hdet B0 h0
      have hinv := modInv_spec hp ha a.isLt
      let inva := modInv p a.val
      let s1 : Fin p := ⟨(c.val * inva) % p, Nat.mod_lt _ hp0⟩
      let s2 : Fin p := ⟨(inva * b.val) % p, Nat.mod_lt _ hp0⟩
      have h1 := hasSOSCert_shear hp hζ s1 h0
      have h2 := hasSOSCert_scale hp hζ a ha h1
      have h3 := hupper s2 _ h2
      apply hasSOSCert_congr_set _ h3
      intro ⟨q, r⟩
      congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp [s1, s2]
      · -- Top coordinate: `(a * ((q + (inva*b % p)*r) % p)) % p = (a*q + b*r) % p`
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
        have hba : (a.val * ((inva * b.val) % p * r.val)) % p = (b.val * r.val) % p := by
          rw [Nat.mul_mod a.val ((inva * b.val) % p * r.val) p,
              Nat.mul_mod ((inva * b.val) % p) r.val p, Nat.mod_mod,
              ← Nat.mul_mod (inva * b.val) r.val p, ← Nat.mul_mod a.val (inva * b.val * r.val) p]
          have : a.val * (inva * b.val * r.val) = (a.val * inva) * (b.val * r.val) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc (a.val * inva)]
          rw [this, Nat.mul_mod, hinv.2, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod, hba, ← Nat.add_mod]
      · -- Bottom coordinate: `((inva*r) % p + (c*inva % p) * ((a * ((q + (inva*b % p)*r) % p)) % p)) % p = (c*q + d*r) % p`
        have htop : (a.val * ((q.val + (inva * b.val) % p * r.val) % p)) % p = (a.val * q.val + b.val * r.val) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
          have hba : (a.val * ((inva * b.val) % p * r.val)) % p = (b.val * r.val) % p := by
            rw [Nat.mul_mod a.val ((inva * b.val) % p * r.val) p,
                Nat.mul_mod ((inva * b.val) % p) r.val p, Nat.mod_mod,
                ← Nat.mul_mod (inva * b.val) r.val p, ← Nat.mul_mod a.val (inva * b.val * r.val) p]
            have : a.val * (inva * b.val * r.val) = (a.val * inva) * (b.val * r.val) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc (a.val * inva)]
            rw [this, Nat.mul_mod, hinv.2, Nat.one_mul, Nat.mod_mod]
          rw [Nat.add_mod, hba, ← Nat.add_mod]
        rw [htop]
        -- Simplify LHS to `(inva * (r + c * (a*q + b*r))) % p = (inva * (a*c*q + (1 + b*c)*r)) % p = (c*q + d*r) % p`!
        have hstep1 : ((inva * r.val) % p + (c.val * inva) % p * ((a.val * q.val + b.val * r.val) % p)) % p =
            (inva * ((a.val * c.val) * q.val + (1 + b.val * c.val) * r.val)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod ((c.val * inva) % p), Nat.mod_mod, Nat.mod_mod,
              ← Nat.mul_mod, ← Nat.add_mod]
          congr 1
          rw [Nat.mul_add (c.val * inva), Nat.mul_add inva, Nat.add_mul 1 (b.val * c.val), Nat.one_mul]
          have h1' : c.val * inva * (a.val * q.val) = inva * (a.val * c.val * q.val) := by
            calc c.val * inva * (a.val * q.val) = inva * c.val * (a.val * q.val) := by rw [Nat.mul_comm c.val inva]
              _ = inva * (c.val * (a.val * q.val)) := Nat.mul_assoc _ _ _
              _ = inva * (a.val * c.val * q.val) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm c.val a.val]
          have h2' : c.val * inva * (b.val * r.val) = inva * (b.val * c.val * r.val) := by
            calc c.val * inva * (b.val * r.val) = inva * c.val * (b.val * r.val) := by rw [Nat.mul_comm c.val inva]
              _ = inva * (c.val * (b.val * r.val)) := Nat.mul_assoc _ _ _
              _ = inva * (b.val * c.val * r.val) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm c.val b.val]
          rw [h1', h2', Nat.mul_add inva]; omega
        rw [hstep1]
        -- Use `1 + b*c ≡ a*d (mod p)` from `hdet`!
        have h1bc : (1 + b.val * c.val) % p = (a.val * d.val) % p := by
          have hbc_lt : b.val * c.val ≤ p * p := Nat.mul_le_mul (Nat.le_of_lt b.isLt) (Nat.le_of_lt c.isLt)
          have hadd : (a.val * d.val + p * p - b.val * c.val) + b.val * c.val = a.val * d.val + p * p := by omega
          have h1' : ((a.val * d.val + p * p - b.val * c.val) + b.val * c.val) % p = (a.val * d.val) % p := by
            rw [hadd, Nat.add_mul_mod_self_left]
          rw [Nat.add_mod, hdet] at h1'
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := hp.1; omega : 1 < p)]
          exact h1'
        rw [Nat.mul_mod inva, Nat.add_mod (a.val * c.val * q.val), Nat.mul_mod (1 + b.val * c.val),
            h1bc, ← Nat.mul_mod (a.val * d.val), ← Nat.add_mod, ← Nat.mul_mod inva]
        have hfact : inva * (a.val * c.val * q.val + a.val * d.val * r.val) =
            (a.val * inva) * (c.val * q.val + d.val * r.val) := by
          rw [Nat.mul_add inva, Nat.mul_add (a.val * inva)]
          congr 1
          · calc inva * (a.val * c.val * q.val) = inva * (a.val * (c.val * q.val)) := by rw [Nat.mul_assoc a.val]
              _ = (a.val * inva) * (c.val * q.val) := by rw [← Nat.mul_assoc, Nat.mul_comm inva a.val]
          · calc inva * (a.val * d.val * r.val) = inva * (a.val * (d.val * r.val)) := by rw [Nat.mul_assoc a.val]
              _ = (a.val * inva) * (d.val * r.val) := by rw [← Nat.mul_assoc, Nat.mul_comm inva a.val]
        rw [hfact, Nat.mul_mod, hinv.2, Nat.one_mul, Nat.mod_mod]
    -- Now handle both `a ≠ 0` and `a = 0` (by precomposing with Fourier `(q, r) ↦ (-r, q)`!)
    intro a b c d hdet B0 h0
    by_cases ha : 0 < a.val
    · exact hlin_a_ne0 a b c d ha hdet B0 h0
    · -- `a = 0`: then `-b*c ≡ 1 (mod p)` so `b ≠ 0`. Precompose with `F⁻¹ = F^3`!
      -- Notice `M = M' ∘ F` where `M' = [[b, -a], [d, -c]] = [[b, 0], [d, -c]]` has `M'(F(q,r)) = M'(-r, q) = (-b*r, -d*r - c*q)`!
      -- Better: `M(q, r) = (b*r, c*q + d*r) = M'(r, -q) = M'(F^3(q, r))` where `M' = [[b, 0], [d, p - c]]`!
      -- Check `det(M') = b*(p - c) ≡ -b*c ≡ 1 (mod p)` and top-left `b ≠ 0`!!
      have ha0 : a.val = 0 := by omega
      have hb_pos : 0 < b.val := by
        by_cases hb0 : b.val = 0
        · exfalso
          rw [ha0, hb0, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.sub_zero, Nat.mul_mod_right] at hdet
          omega
        · omega
      let c' : Fin p := ⟨(p - c.val) % p, Nat.mod_lt _ hp0⟩
      have hdet' : (b.val * c'.val + p * p - 0 * d.val) % p = 1 := by
        dsimp [c']
        rw [Nat.zero_mul, Nat.sub_zero, Nat.add_mul_mod_self_left, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hc := c.isLt
        have h1 : (b.val * (p - c.val)) % p = (p * p - b.val * c.val) % p := by
          have hb := b.isLt
          have hbc : b.val * c.val ≤ p * b.val := by
            rw [Nat.mul_comm p b.val]; exact Nat.mul_le_mul_left b.val (Nat.le_of_lt hc)
          have hbp : p * b.val ≤ p * p := Nat.mul_le_mul_left p (Nat.le_of_lt hb)
          have heq : b.val * (p - c.val) + p * (p - b.val) = p * p - b.val * c.val := by
            rw [Nat.mul_sub, Nat.mul_sub]
            have : b.val * p = p * b.val := Nat.mul_comm _ _
            omega
          rw [← heq, Nat.add_mul_mod_self_left]
        rw [h1]
        simpa [ha0] using hdet
      have hM' := hlin_a_ne0 b ⟨0, hp0⟩ d c' hb_pos hdet' B0 h0
      have hF3 := hasSOSCert_fourier hp hζ (hasSOSCert_fourier hp hζ (hasSOSCert_fourier hp hζ hM'))
      apply hasSOSCert_congr_set _ hF3
      intro ⟨q, r⟩
      congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp [c']
      · rw [ha0, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have hr := r.isLt
        have hr_inv : (p - (p - r.val) % p) % p = r.val := by
          by_cases h0 : r.val = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
            have : p - (p - r.val) = r.val := by omega
            rw [this, Nat.mod_eq_of_lt hr]
        rw [Nat.mul_mod, hr_inv, ← Nat.mul_mod]
      · have hq := q.isLt; have hr := r.isLt; have hc := c.isLt
        have hr_inv : (p - (p - r.val) % p) % p = r.val := by
          by_cases h0 : r.val = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : p - r.val < p)]
            have : p - (p - r.val) = r.val := by omega
            rw [this, Nat.mod_eq_of_lt hr]
        rw [Nat.add_mod, Nat.mul_mod d.val, hr_inv, ← Nat.mul_mod d.val]
        have hneg2 : ((p - c.val) % p * ((p - q.val) % p)) % p = (c.val * q.val) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hprod : (p - c.val) * (p - q.val) + p * (c.val + q.val) = c.val * q.val + p * p := by
            have h1 : (p - c.val) * (p - q.val) + (p - c.val) * q.val = (p - c.val) * p := by
              rw [← Nat.mul_add]; congr 1; omega
            have h2 : (p - c.val) * q.val + c.val * q.val = p * q.val := by
              rw [← Nat.add_mul]; congr 1; omega
            have h3 : (p - c.val) * p + c.val * p = p * p := by
              rw [← Nat.add_mul]; congr 1; omega
            have h4 : p * (c.val + q.val) = c.val * p + p * q.val := by
              rw [Nat.mul_add, Nat.mul_comm p c.val]
            omega
          have hmod : ((p - c.val) * (p - q.val) + p * (c.val + q.val)) % p = (c.val * q.val + p * p) % p :=
            congrArg (· % p) hprod
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
          exact hmod
        rw [hneg2, ← Nat.add_mod, Nat.add_comm]
  -- Step 2: Handle both `det = 1` and `det = p - 1` (using `hasSOSCert_conj` for `det = -1`)!
  rcases g.det_pm1 with hdet1 | hdetm1
  · have hres := hlin_det1 g.a g.b g.c g.d hdet1 _ hshifted
    apply hasSOSCert_congr_set _ hres
    intro ⟨q, r⟩
    congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp [AffMap.apply]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · -- `det ≡ p - 1`: replace `(c, d)` with `(-c, -d)` (which has `det ≡ 1`!), apply `hlin_det1`, then `hasSOSCert_conj`?
    -- Wait: `(a*q + b*r, c*q + d*r)` = `conj(a*q + b*r, -c*q - d*r)`! So apply `hasSOSCert_conj` BEFORE `hlin_det1`!
    have hconj := hasSOSCert_conj hp hζ hshifted
    let c' : Fin p := ⟨(p - g.c.val) % p, Nat.mod_lt _ hp0⟩
    let d' : Fin p := ⟨(p - g.d.val) % p, Nat.mod_lt _ hp0⟩
    have hdet1' : (g.a.val * d'.val + p * p - g.b.val * c'.val) % p = 1 := by
      dsimp [c', d']
      have ha := g.a.isLt; have hb := g.b.isLt; have hc := g.c.isLt; have hd := g.d.isLt
      have hbc : g.b.val * g.c.val ≤ p * p := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hc)
      have hbc' : g.b.val * ((p - g.c.val) % p) ≤ p * p := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt (Nat.mod_lt _ hp0))
      have hsum : ((g.a.val * ((p - g.d.val) % p) + p * p - g.b.val * ((p - g.c.val) % p)) +
                   (g.a.val * g.d.val + p * p - g.b.val * g.c.val)) % p = 0 := by
        have hcancel_add : ∀ x1 x2 y1 y2 : Nat, y1 ≤ x1 → y2 ≤ x2 →
            (x1 - y1) + (x2 - y2) = (x1 + x2) - (y1 + y2) := by intro x1 x2 y1 y2 h1 h2; omega
        rw [hcancel_add _ _ _ _ (by omega) (by omega)]
        have h1 : (g.a.val * ((p - g.d.val) % p) + p * p + (g.a.val * g.d.val + p * p)) % p = 0 := by
          have hre : g.a.val * ((p - g.d.val) % p) + p * p + (g.a.val * g.d.val + p * p) =
                     g.a.val * ((p - g.d.val) % p + g.d.val) + p * (2 * p) := by
            have h2p : p * (2 * p) = p * p + p * p := by
              rw [Nat.mul_comm 2 p, ← Nat.mul_assoc, show p * p * 2 = p * p + p * p by omega]
            rw [Nat.mul_add g.a.val, h2p]; omega
          rw [hre, Nat.add_mul_mod_self_left, Nat.mul_mod]
          have hzd : ((p - g.d.val) % p + g.d.val) % p = 0 := by
            by_cases h0 : g.d.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - g.d.val < p)]
              have : p - g.d.val + g.d.val = p := by omega
              rw [this, Nat.mod_self]
          rw [hzd, Nat.mul_zero, Nat.zero_mod]
        have h2 : (g.b.val * ((p - g.c.val) % p) + g.b.val * g.c.val) % p = 0 := by
          rw [← Nat.mul_add, Nat.mul_mod]
          have hzc : ((p - g.c.val) % p + g.c.val) % p = 0 := by
            by_cases h0 : g.c.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - g.c.val < p)]
              have : p - g.c.val + g.c.val = p := by omega
              rw [this, Nat.mod_self]
          rw [hzc, Nat.mul_zero, Nat.zero_mod]
        -- If `X % p = 0`, `Y % p = 0`, and `Y ≤ X`, then `(X - Y) % p = 0`!
        have hsub0 : ∀ X Y : Nat, Y ≤ X → X % p = 0 → Y % p = 0 → (X - Y) % p = 0 := by
          intro X Y hle hX hY
          have hXY : (X - Y) + Y = X := by omega
          have := congrArg (· % p) hXY
          rw [Nat.add_mod, hY, Nat.add_zero, Nat.mod_mod, hX] at this
          exact this
        exact hsub0 _ _ (by omega) h1 h2
      rw [Nat.add_mod, hdetm1] at hsum
      have hlt := Nat.mod_lt (g.a.val * ((p - g.d.val) % p) + p * p - g.b.val * ((p - g.c.val) % p)) hp0
      have hp3 : 3 ≤ p := hp.1
      by_cases hlt' : (g.a.val * ((p - g.d.val) % p) + p * p - g.b.val * ((p - g.c.val) % p)) % p + (p - 1) < p
      · rw [Nat.mod_eq_of_lt hlt'] at hsum; omega
      · have : ((g.a.val * ((p - g.d.val) % p) + p * p - g.b.val * ((p - g.c.val) % p)) % p + (p - 1)) % p =
            (g.a.val * ((p - g.d.val) % p) + p * p - g.b.val * ((p - g.c.val) % p)) % p + (p - 1) - p := by
          rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
        rw [this] at hsum; omega
    have hres := hlin_det1 g.a g.b c' d' hdet1' _ hconj
    apply hasSOSCert_congr_set _ hres
    intro ⟨q, r⟩
    congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp [AffMap.apply, c', d']
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · -- Check `((p - ((p - c)%p * q + (p - d)%p * r) % p) % p + tr) % p = (c*q + d*r + tr) % p`
      have hneg : (p - ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p) % p =
                  (g.c.val * q.val + g.d.val * r.val) % p := by
        have hsum : (((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p +
                     (g.c.val * q.val + g.d.val * r.val)) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hre : (p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val + (g.c.val * q.val + g.d.val * r.val) =
                     ((p - g.c.val) % p + g.c.val) * q.val + ((p - g.d.val) % p + g.d.val) * r.val := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          rw [hre, Nat.add_mod, Nat.mul_mod, Nat.mul_mod ((p - g.d.val) % p + g.d.val)]
          have hzc : ((p - g.c.val) % p + g.c.val) % p = 0 := by
            have := g.c.isLt
            by_cases h0 : g.c.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - g.c.val < p)]
              have : p - g.c.val + g.c.val = p := by omega
              rw [this, Nat.mod_self]
          have hzd : ((p - g.d.val) % p + g.d.val) % p = 0 := by
            have := g.d.isLt
            by_cases h0 : g.d.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : p - g.d.val < p)]
              have : p - g.d.val + g.d.val = p := by omega
              rw [this, Nat.mod_self]
          rw [hzc, hzd]; simp
        have h1lt := Nat.mod_lt ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) hp0
        have h2lt := Nat.mod_lt (g.c.val * q.val + g.d.val * r.val) hp0
        rw [Nat.add_mod, Nat.mod_mod] at hsum
        by_cases hz : ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p = 0
        · rw [hz, Nat.zero_add, Nat.mod_mod] at hsum
          rw [hz, Nat.sub_zero, Nat.mod_self, hsum]
        · rw [Nat.mod_eq_of_lt (by omega : p - ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p < p)]
          by_cases hlt : ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p + (g.c.val * q.val + g.d.val * r.val) % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
          · have : (((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p + (g.c.val * q.val + g.d.val * r.val) % p) % p =
                ((p - g.c.val) % p * q.val + (p - g.d.val) % p * r.val) % p + (g.c.val * q.val + g.d.val * r.val) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
            rw [this] at hsum; omega
      rw [Nat.add_mod _ g.tr.val p, hneg, Nat.mod_mod, ← Nat.add_mod (g.c.val * q.val + g.d.val * r.val) g.tr.val p]

/-- **Theorem 7 (`no_line_minimal_blocking_all_odd_primes`) — UNIVERSAL LINE-BLOCKING OBSTRUCTION**:
    For EVERY odd prime `p ≥ 5`, EVERY `OrdField F` with primitive `p`-th root `ζ`,
    EVERY affine blocking set `B` in `AG(2, p)` of exact size `2p - 1` containing ANY full
    affine line `ℓ` (vertical or sloped), and EVERY quantum state `ρ` (pure or mixed):
    `∃ u, B u = false ∧ 0 ≤ W_ρ(u)` — NO quantum state can have its non-negative Wigner
    support contained in `B`! -/
theorem no_line_minimal_blocking_all_odd_primes {p : Nat} (hp : IsOddPrime p) (hp5 : 5 ≤ p)
    {ζ : Cx F} (hζ : IsPrimRoot p ζ) (B : Pt p → Bool)
    (hblock : IsBlockingSet p B) (hcard : cardAG B = 2 * p - 1)
    (ℓ : AffineLine p) (hℓ : ∀ u : Pt p, ℓ.mem u → B u = true)
    (ρ : Mat p F) (hρ : IsQuantumState p ρ) :
    ∃ u : Pt p, B u = false ∧ fLe fZero (wigner p ζ ρ u) := by
  have hp0 : 0 < p := by omega
  -- Construct an explicit `AffMap p` mapping `{q = 0}` onto `ℓ`!
  -- (Then `B'(u) := B (g.apply u)` contains `{q = 0}`, is a blocking set of size `2p - 1`,
  --  so each vertical line `q = c ≠ 0` has ≥ 1 point, and total points = p + (p - 1) forces
  --  EXACTLY 1 point per vertical line `q ≠ 0`, i.e., `B' = lineBlockingSet p y`!)
  let gInv : AffMap p :=
    match ℓ with
    | .vert c =>
      ⟨⟨1, by omega⟩, ⟨0, hp0⟩, ⟨0, hp0⟩, ⟨1, by omega⟩, c, ⟨0, hp0⟩,
        Or.inl (by simp; rw [Nat.mod_eq_of_lt (by omega)])⟩
    | .slope a b =>
      -- Map `q = 0` to `r = a*q + b`: `(u1, u2) ↦ (u2, a*u2 + b - u1)` has `det = -1` (since `0*(-1) - 1*a`? No: `a'=0, b'=1, c'=p-1, d'=a` has `det = 0 - (p-1) ≡ 1`!!)!
      -- Check: `u1 = 0 ↦ (u2, (p-1)*0 + a*u2 + b) = (u2, a*u2 + b) ∈ ℓ`! And `det = 0*a + p*p - 1*(p-1) ≡ 1 (mod p)`!!
      ⟨⟨0, hp0⟩, ⟨1, by omega⟩, ⟨p - 1, by omega⟩, a, ⟨0, hp0⟩, b,
        Or.inl (by
          simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
          have : p * p - (p - 1) = (p - 1) * p + 1 := by
            have hle : p ≤ p * p := Nat.le_mul_of_pos_left p hp0
            rw [Nat.sub_mul, Nat.one_mul]; omega
          rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])⟩
  let g : AffMap p :=
    match ℓ with
    | .vert c =>
      ⟨⟨1, by omega⟩, ⟨0, hp0⟩, ⟨0, hp0⟩, ⟨1, by omega⟩, ⟨(p - c.val) % p, Nat.mod_lt _ hp0⟩, ⟨0, hp0⟩,
        Or.inl (by simp; rw [Nat.mod_eq_of_lt (by omega)])⟩
    | .slope a b =>
      -- Inverse of `(u1, u2) ↦ (u2, (p-1)*u1 + a*u2 + b)` is `(q, r) ↦ (a*q - r + b, q)` = `(a*q + (p-1)*r + b, q)`!
      ⟨a, ⟨p - 1, by omega⟩, ⟨1, by omega⟩, ⟨0, hp0⟩, b, ⟨0, hp0⟩,
        Or.inl (by
          simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          have : p * p - (p - 1) = (p - 1) * p + 1 := by
            have hle : p ≤ p * p := Nat.le_mul_of_pos_left p hp0
            rw [Nat.sub_mul, Nat.one_mul]; omega
          rw [this, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])⟩
  have hggInv : ∀ u : Pt p, g.apply hp0 (gInv.apply hp0 u) = u := by
    intro ⟨u1, u2⟩
    cases ℓ with
    | vert c =>
      apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv, AffMap.apply]
      · simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod]
        have hc : (c.val + (p - c.val) % p) % p = 0 := by
          have := c.isLt
          by_cases h0 : c.val = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : p - c.val < p)]
            have : c.val + (p - c.val) = p := by omega
            rw [this, Nat.mod_self]
        rw [hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt u1.isLt]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt u2.isLt]
    | slope a b =>
      apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv, AffMap.apply]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add]
        rw [Nat.mod_eq_of_lt u2.isLt]
        have hdrop : (a.val * u2.val + (p - 1) * (((p - 1) * u1.val + a.val * u2.val + b.val) % p) + b.val) % p =
                     (a.val * u2.val + (p - 1) * ((p - 1) * u1.val + a.val * u2.val + b.val) + b.val) % p := by
          rw [Nat.add_mod (a.val * u2.val + _), Nat.add_mod (a.val * u2.val),
              Nat.mul_mod (p - 1) (((p - 1) * u1.val + a.val * u2.val + b.val) % p) p, Nat.mod_mod,
              ← Nat.mul_mod (p - 1) ((p - 1) * u1.val + a.val * u2.val + b.val) p,
              ← Nat.add_mod (a.val * u2.val), ← Nat.add_mod]
        rw [hdrop]
        have h1 : a.val * u2.val + (p - 1) * ((p - 1) * u1.val + a.val * u2.val + b.val) + b.val =
                  u1.val + p * ((p - 2) * u1.val + a.val * u2.val + b.val) := by
          rw [Nat.mul_add (p - 1), Nat.mul_add (p - 1), Nat.mul_add p, Nat.mul_add p]
          have hpp : (p - 1) * ((p - 1) * u1.val) = u1.val + p * ((p - 2) * u1.val) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
            have hsq : (p - 1) * (p - 1) = 1 + p * (p - 2) := by
              have hA : (p - 1) * (p - 1) + (p - 1) = (p - 1) * p := by
                have : (p - 1) * (p - 1) + (p - 1) * 1 = (p - 1) * ((p - 1) + 1) := (Nat.mul_add _ _ _).symm
                rw [Nat.mul_one] at this; rw [this]; congr 1; omega
              have hB : (p - 2) * p + p = (p - 1) * p := by
                have : (p - 2) * p + 1 * p = ((p - 2) + 1) * p := (Nat.add_mul _ _ _).symm
                rw [Nat.one_mul] at this; rw [this]; congr 1; omega
              rw [Nat.mul_comm p (p - 2)]; omega
            rw [hsq, Nat.add_mul, Nat.one_mul]
          have ha2 : a.val * u2.val + (p - 1) * (a.val * u2.val) = p * (a.val * u2.val) := by
            have : a.val * u2.val = 1 * (a.val * u2.val) := (Nat.one_mul _).symm
            conv => lhs; arg 1; rw [this]
            rw [← Nat.add_mul]; congr 1; omega
          have hb2 : (p - 1) * b.val + b.val = p * b.val := by
            have : b.val = 1 * b.val := (Nat.one_mul _).symm
            conv => lhs; arg 2; rw [this]
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u1.isLt]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt u2.isLt]
  have hgInvg : ∀ u : Pt p, gInv.apply hp0 (g.apply hp0 u) = u := by
    intro ⟨q, r⟩
    cases ℓ with
    | vert c =>
      apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv, AffMap.apply]
      · simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_mod]
        have hc : ((p - c.val) % p + c.val) % p = 0 := by
          have := c.isLt
          by_cases h0 : c.val = 0
          · simp [h0]
          · rw [Nat.mod_eq_of_lt (by omega : p - c.val < p)]
            have : p - c.val + c.val = p := by omega
            rw [this, Nat.mod_self]
        rw [hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q.isLt]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]
    | slope a b =>
      apply Prod.ext <;> apply Fin.ext <;> dsimp [g, gInv, AffMap.apply]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt q.isLt]
      · simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
        rw [Nat.mod_eq_of_lt q.isLt]
        have hdrop : ((p - 1) * ((a.val * q.val + (p - 1) * r.val + b.val) % p) + a.val * q.val + b.val) % p =
                     ((p - 1) * (a.val * q.val + (p - 1) * r.val + b.val) + a.val * q.val + b.val) % p := by
          rw [Nat.add_mod ((p - 1) * _ + _), Nat.add_mod ((p - 1) * _),
              Nat.mul_mod (p - 1) ((a.val * q.val + (p - 1) * r.val + b.val) % p) p, Nat.mod_mod,
              ← Nat.mul_mod (p - 1) (a.val * q.val + (p - 1) * r.val + b.val) p,
              ← Nat.add_mod ((p - 1) * _), ← Nat.add_mod]
        rw [hdrop]
        have h1 : (p - 1) * (a.val * q.val + (p - 1) * r.val + b.val) + a.val * q.val + b.val =
                  r.val + p * ((p - 2) * r.val + a.val * q.val + b.val) := by
          rw [Nat.mul_add (p - 1), Nat.mul_add (p - 1), Nat.mul_add p, Nat.mul_add p]
          have hpp : (p - 1) * ((p - 1) * r.val) = r.val + p * ((p - 2) * r.val) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
            have hsq : (p - 1) * (p - 1) = 1 + p * (p - 2) := by
              have hA : (p - 1) * (p - 1) + (p - 1) = (p - 1) * p := by
                have : (p - 1) * (p - 1) + (p - 1) * 1 = (p - 1) * ((p - 1) + 1) := (Nat.mul_add _ _ _).symm
                rw [Nat.mul_one] at this; rw [this]; congr 1; omega
              have hB : (p - 2) * p + p = (p - 1) * p := by
                have : (p - 2) * p + 1 * p = ((p - 2) + 1) * p := (Nat.add_mul _ _ _).symm
                rw [Nat.one_mul] at this; rw [this]; congr 1; omega
              rw [Nat.mul_comm p (p - 2)]; omega
            rw [hsq, Nat.add_mul, Nat.one_mul]
          have ha2 : (p - 1) * (a.val * q.val) + a.val * q.val = p * (a.val * q.val) := by
            have : a.val * q.val = 1 * (a.val * q.val) := (Nat.one_mul _).symm
            conv => lhs; arg 2; rw [this]
            rw [← Nat.add_mul]; congr 1; omega
          have hb2 : (p - 1) * b.val + b.val = p * b.val := by
            have : b.val = 1 * b.val := (Nat.one_mul _).symm
            conv => lhs; arg 2; rw [this]
            rw [← Nat.add_mul]; congr 1; omega
          omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  -- Define `B' u := B (gInv.apply hp0 u)`. Then `B' (g.apply hp0 u) = B u`!
  let B' : Pt p → Bool := fun u => B (gInv.apply hp0 u)
  -- `B'` contains `{q = 0}`!
  have hB'_row0 : ∀ r : Fin p, B' (⟨0, hp0⟩, r) = true := by
    intro r
    apply hℓ
    cases ℓ with
    | vert c =>
      dsimp [gInv, AffMap.apply, AffineLine.mem]
      apply Fin.ext; simp [Nat.mod_eq_of_lt c.isLt]
    | slope a b =>
      dsimp [gInv, AffMap.apply, AffineLine.mem]
      simp only [Nat.one_mul, Nat.zero_add, Nat.mod_eq_of_lt r.isLt]
  -- Every vertical line `q = c` in `B'` is hit (because `gInv` maps vertical lines to affine lines!).
  have hB'_vert : ∀ c : Fin p, ∃ r : Fin p, B' (c, r) = true := by
    intro c
    cases ℓ with
    | vert c0 =>
      rcases hblock (AffineLine.vert ⟨(c.val + c0.val) % p, Nat.mod_lt _ hp0⟩) with ⟨u, hu, hBu⟩
      refine ⟨u.2, ?_⟩
      dsimp [B', gInv, AffMap.apply]
      have hEq : (⟨(1 * c.val + 0 * u.2.val + c0.val) % p, Nat.mod_lt _ hp0⟩,
                  ⟨(0 * c.val + 1 * u.2.val) % p, Nat.mod_lt _ hp0⟩) = u := by
        apply Prod.ext
        · simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]; exact hu.symm
        · apply Fin.ext; simp [Nat.mod_eq_of_lt u.2.isLt]
      rwa [hEq]
    | slope a b =>
      -- Image of `{u1 = c}` under `gInv` is `{(u2, (p-1)*c + a*u2 + b)}`, which is `AffineLine.slope a ((p-1)*c + b)`!
      let b' : Fin p := ⟨((p - 1) * c.val + b.val) % p, Nat.mod_lt _ hp0⟩
      rcases hblock (AffineLine.slope a b') with ⟨u, hu, hBu⟩
      refine ⟨u.1, ?_⟩
      dsimp [B', gInv, AffMap.apply]
      have hEq : (⟨(0 * c.val + 1 * u.1.val) % p, Nat.mod_lt _ hp0⟩,
                  ⟨((p - 1) * c.val + a.val * u.1.val + b.val) % p, Nat.mod_lt _ hp0⟩) = u := by
        apply Prod.ext
        · apply Fin.ext; simp [Nat.mod_eq_of_lt u.1.isLt]
        · apply Fin.ext
          dsimp only
          dsimp [AffineLine.mem, b'] at hu
          rw [hu, Nat.add_mod (a.val * u.1.val) (((p - 1) * c.val + b.val) % p) p,
              Nat.mod_mod, ← Nat.add_mod (a.val * u.1.val) ((p - 1) * c.val + b.val) p]
          congr 1; omega
      rwa [hEq]
  -- `cardAG B' = cardAG B = 2 * p - 1` (since `g, gInv` are inverse bijections on `AG(2, p)`!)
  have hcard_B' : cardAG B' = 2 * p - 1 := by
    -- Express `cardAG S` as `((List.finRange (p*p)).filter ...).length` or directly via `fSum` over `OrdField`?
    -- Even simpler: prove `cardAG B' = cardAG B` by counting in `Nat` via bijection on `Fin (p * p)`!
    let enc : Pt p → Fin (p * p) := fun u => ⟨u.1.val * p + u.2.val, by
      have h1 := u.1.isLt; have h2 := u.2.isLt
      have : (u.1.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p h1
      rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
    let dec : Fin (p * p) → Pt p := fun s =>
      (⟨s.val / p, Nat.div_lt_of_lt_mul (by have := s.isLt; omega)⟩,
       ⟨s.val % p, Nat.mod_lt _ hp0⟩)
    have hdec_enc : ∀ u : Pt p, dec (enc u) = u := by
      intro ⟨u1, u2⟩; apply Prod.ext <;> apply Fin.ext <;> dsimp [dec, enc]
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt u2.isLt, Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u2.isLt]
    have henc_dec : ∀ s : Fin (p * p), enc (dec s) = s := by
      intro s; apply Fin.ext; dsimp [dec, enc]
      have := Nat.div_add_mod s.val p; rw [Nat.mul_comm] at this; exact this
    -- Use `fOfNat (cardAG S) = fSumAG (fun u => if S u then fOne else fZero)` (injective since `fOfNat` is strictly monotone in `OrdField F`!)
    have hfOfNat_inj : ∀ n1 n2 : Nat, (fOfNat n1 : F) = fOfNat n2 → n1 = n2 := by
      have hlt_mono : ∀ a b : Nat, a < b → fLt (fOfNat a : F) (fOfNat b) := by
        intro a b hab
        have : b = a + (b - a) := by omega
        rw [this, fOfNat_add]
        have hpos := fOfNat_pos (F := F) (by omega : 0 < b - a)
        have := fAdd_lt_add_left fZero (fOfNat (b - a)) (fOfNat a) hpos
        rwa [fAdd_zero] at this
      intro n1 n2 heq
      by_cases h1 : n1 < n2
      · exact (fNe_of_lt (hlt_mono n1 n2 h1) heq).elim
      · by_cases h2 : n2 < n1
        · exact (fNe_of_lt (hlt_mono n2 n1 h2) heq.symm).elim
        · omega
    have hcard_eq_cx : ∀ S : Pt p → Bool,
        cxReal (fOfNat (cardAG S) : F) =
        cxSum (fun q : Fin p => cxSum (fun r : Fin p => if S (q, r) then (cxOne : Cx F) else cxZero)) := by
      intro S
      have hrow_len : ∀ q : Fin p,
          cxReal (fOfNat (((List.finRange p).filter fun r => S (q, r)).length) : F) =
          cxSum (fun r : Fin p => if S (q, r) then (cxOne : Cx F) else cxZero) := by
        intro q
        have hstep : ∀ (m : Nat) (hm : m ≤ p),
            cxReal (fOfNat (((List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p))).filter fun r => S (q, r)).length : F) =
            cxSumAux (fun r : Fin p => if S (q, r) then (cxOne : Cx F) else cxZero) m hm := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [List.finRange_succ_last, List.map_append, List.filter_append, List.length_append]
            have hmap : ((List.finRange m).map Fin.castSucc).map (fun x : Fin (m + 1) => (⟨x.val, by omega⟩ : Fin p)) =
                (List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p)) := by
              rw [List.map_map]; rfl
            rw [hmap, fOfNat_add, cxReal_add, ih (Nat.le_of_succ_le hm)]
            change cxAdd (cxSumAux _ m _) _ = cxAdd (cxSumAux _ m _) _
            congr 1
            simp only [List.map_singleton, List.filter_cons, List.filter_nil, Fin.val_last]
            cases S (q, ⟨m, hm⟩)
            · rfl
            · change cxReal (fAdd fZero fOne) = cxOne
              rw [fZero_add]; rfl
        have hfull : (List.finRange p).map (fun x => (⟨x.val, x.isLt⟩ : Fin p)) = List.finRange p := by simp
        have h1 := hstep p (Nat.le_refl p)
        rwa [hfull] at h1
      have hfold : ∀ (L : List (Fin p)) (acc : Nat),
          L.foldl (fun a q => a + ((List.finRange p).filter fun r => S (q, r)).length) acc =
          acc + (L.map (fun q => ((List.finRange p).filter fun r => S (q, r)).length)).sum := by
        intro L; induction L with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
      unfold cardAG
      rw [hfold, Nat.zero_add]
      have hstep : ∀ (m : Nat) (hm : m ≤ p),
          cxReal (fOfNat ((((List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p))).map
            (fun q => ((List.finRange p).filter fun r => S (q, r)).length)).sum) : F) =
          cxSumAux (fun q : Fin p => cxSum (fun r : Fin p => if S (q, r) then (cxOne : Cx F) else cxZero)) m hm := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.finRange_succ_last, List.map_append, List.map_append, List.sum_append]
          have hmap : ((List.finRange m).map Fin.castSucc).map (fun x : Fin (m + 1) => (⟨x.val, by omega⟩ : Fin p)) =
              (List.finRange m).map (fun x => (⟨x.val, by omega⟩ : Fin p)) := by
            rw [List.map_map]; rfl
          rw [hmap, fOfNat_add, cxReal_add, ih (Nat.le_of_succ_le hm)]
          change cxAdd (cxSumAux _ m _) _ = cxAdd (cxSumAux _ m _) _
          congr 1
          simp only [List.map_singleton, List.sum_singleton, Fin.val_last]
          rw [hrow_len ⟨m, hm⟩]
      have hfull : (List.finRange p).map (fun x => (⟨x.val, x.isLt⟩ : Fin p)) = List.finRange p := by simp
      have h1 := hstep p (Nat.le_refl p)
      rwa [hfull] at h1
    apply hfOfNat_inj
    rw [← hcard]
    change (cxReal (fOfNat (cardAG B') : F)).re = (cxReal (fOfNat (cardAG B) : F)).re
    apply congrArg Cx.re
    rw [hcard_eq_cx B', hcard_eq_cx B]
    -- Reindex double sum via `gInv` / `g`!
    have hflat : ∀ (h : Pt p → Cx F),
        cxSum (fun q : Fin p => cxSum (fun r : Fin p => h (q, r))) =
        cxSum (fun s : Fin (p * p) => h (dec s)) := by
      intro h; symm
      have hstep : ∀ (k : Nat) (hk : k ≤ p),
          cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p) (Nat.mul_le_mul_right p hk) =
          cxSumAux (fun a : Fin p => cxSum (fun b : Fin p => h (a, b))) k hk := by
        intro k hk; induction k with
        | zero =>
          have heq0 : ∀ (n : Nat) (h1 : n ≤ p * p), n = 0 →
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n h1 = cxZero := by
            rintro _ _ rfl; rfl
          exact heq0 (0 * p) _ (Nat.zero_mul p)
        | succ k ih =>
          have hrow : ∀ (m : Nat) (hm : m ≤ p),
              cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p + m) (by
                have : (k + 1) * p = k * p + p := Nat.succ_mul k p
                have := Nat.mul_le_mul_right p hk; omega) =
              cxAdd (cxSumAux (fun s : Fin (p * p) => h (dec s)) (k * p) (Nat.mul_le_mul_right p (Nat.le_of_succ_le hk)))
                (cxSumAux (fun b : Fin p => h (⟨k, hk⟩, b)) m hm) := by
            intro m hm; induction m with
            | zero => simp [cxSumAux, cxAdd_zero]
            | succ m ihm =>
              change cxAdd (cxSumAux _ (k * p + m) _) _ = cxAdd _ (cxAdd (cxSumAux _ m _) _)
              rw [ihm (Nat.le_of_succ_le hm), cxAdd_assoc]
              congr 1; congr 1
              have hdiv : (k * p + m) / p = k := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
              have hmod : (k * p + m) % p = m := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              change h (⟨(k * p + m) / p, _⟩, ⟨(k * p + m) % p, _⟩) = h (⟨k, hk⟩, ⟨m, hm⟩)
              congr 1
              exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          have hkp : (k + 1) * p = k * p + p := Nat.succ_mul k p
          have heq_aux : ∀ (n1 n2 : Nat) (h1 : n1 ≤ p * p) (h2 : n2 ≤ p * p) (hn : n1 = n2),
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n1 h1 =
              cxSumAux (fun s : Fin (p * p) => h (dec s)) n2 h2 := by
            intro n1 n2 h1 h2 hn; subst hn; rfl
          rw [heq_aux ((k + 1) * p) (k * p + p) (Nat.mul_le_mul_right p hk)
                (by rw [← hkp]; exact Nat.mul_le_mul_right p hk) hkp,
              hrow p (Nat.le_refl p), ih (Nat.le_of_succ_le hk)]
          rfl
      exact hstep p (Nat.le_refl p)
    rw [hflat (fun u => if B' u then cxOne else cxZero), hflat (fun u => if B u then cxOne else cxZero)]
    let e : Fin (p * p) → Fin (p * p) := fun s => enc (gInv.apply hp0 (dec s))
    let eInv : Fin (p * p) → Fin (p * p) := fun s => enc (g.apply hp0 (dec s))
    have hrew : ∀ s, (if B' (dec s) then (cxOne : Cx F) else cxZero) =
        (if B (dec (e s)) then cxOne else cxZero) := fun s => by dsimp [B', e]; rw [hdec_enc]
    rw [cxSum_congr hrew]
    exact cxSum_bijection (fun s => if B (dec s) then cxOne else cxZero) e eInv
      (fun s => by dsimp [e, eInv]; rw [hdec_enc, hggInv, henc_dec])
      (fun s => by dsimp [e, eInv]; rw [hdec_enc, hgInvg, henc_dec])
  -- Now deduce that every row `q ≠ 0` of `B'` has EXACTLY 1 `true` entry, so `B' = lineBlockingSet p y`!
  let rowCnt (q : Fin p) : Nat := ((List.finRange p).filter fun r => B' (q, r)).length
  have hrow0_eq : rowCnt ⟨0, hp0⟩ = p := by
    dsimp [rowCnt]
    have : ((List.finRange p).filter fun r => B' (⟨0, hp0⟩, r)) = List.finRange p := by
      rw [List.filter_eq_self]; intro r _; exact hB'_row0 r
    rw [this, List.length_finRange]
  have hrow_ge1 : ∀ q : Fin p, 1 ≤ rowCnt q := by
    intro q
    rcases hB'_vert q with ⟨r, hr⟩
    dsimp [rowCnt]
    have hmem : r ∈ (List.finRange p).filter fun r => B' (q, r) :=
      List.mem_filter.mpr ⟨List.mem_finRange r, hr⟩
    cases hf : ((List.finRange p).filter fun r => B' (q, r)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons _ _ => simp
  have hrow_eq1 : ∀ q : Fin p, q.val ≠ 0 → rowCnt q = 1 := by
    intro q0 hq0
    -- Sum of `rowCnt q` over all `q : Fin p` equals `cardAG B' = 2*p - 1`
    have hfold : ∀ (L : List (Fin p)) (acc : Nat),
        L.foldl (fun a q => a + rowCnt q) acc = acc + (L.map rowCnt).sum := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    have hsum_eq : ((List.finRange p).map rowCnt).sum = 2 * p - 1 := by
      have h := hcard_B'
      unfold cardAG at h
      rw [hfold, Nat.zero_add] at h
      exact h
    -- Prove `∀ L : List (Fin p), L.Nodup → (L.map rowCnt).sum ≥ L.length + (if ⟨0, hp0⟩ ∈ L then p - 1 else 0) + (if q0 ∈ L then rowCnt q0 - 1 else 0)`!
    have hlb : ∀ (L : List (Fin p)), L.Nodup →
        L.length + (if ⟨0, hp0⟩ ∈ L then p - 1 else 0) + (if q0 ∈ L then rowCnt q0 - 1 else 0) ≤
        (L.map rowCnt).sum := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        have hih := ih hnd.2
        simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons]
        have hge := hrow_ge1 x
        by_cases hx0 : x = ⟨0, hp0⟩
        · subst hx0
          have hxnot : ⟨0, hp0⟩ ∉ xs := hnd.1
          have hqne : q0 ≠ ⟨0, hp0⟩ := fun h => hq0 (congrArg Fin.val h)
          simp only [true_or, ↓reduceIte, hxnot, hqne, false_or] at hih ⊢
          rw [hrow0_eq]; omega
        · by_cases hxq : x = q0
          · subst hxq
            have hqnot : x ∉ xs := hnd.1
            have h0ne : ⟨0, hp0⟩ ≠ x := fun h => hq0 (congrArg Fin.val h).symm
            simp only [h0ne, false_or, true_or, ↓reduceIte, hqnot] at hih ⊢
            omega
          · have h0ne : ⟨0, hp0⟩ ≠ x := fun h => hx0 h.symm
            have hqne : q0 ≠ x := fun h => hxq h.symm
            simp only [h0ne, hqne, false_or] at hih ⊢
            omega
    have hbound := hlb (List.finRange p) (List.nodup_finRange p)
    rw [List.length_finRange, hsum_eq] at hbound
    have hm0 : (⟨0, hp0⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
    have hmq : q0 ∈ List.finRange p := List.mem_finRange _
    simp only [hm0, hmq, ↓reduceIte] at hbound
    have hge := hrow_ge1 q0
    omega
  -- Extract the unique function `y : Fin p → Fin p` such that `B' = lineBlockingSet p y`!
  let y : Fin p → Fin p := fun q =>
    match ((List.finRange p).filter fun r => B' (q, r)) with
    | r :: _ => r
    | [] => ⟨0, hp0⟩
  have hB'_eq_line : ∀ u : Pt p, B' u = lineBlockingSet p y u := by
    intro ⟨q, r⟩
    by_cases hq0 : q.val = 0
    · have hqEq : q = ⟨0, hp0⟩ := Fin.ext hq0
      subst hqEq
      simp [lineBlockingSet, hB'_row0 r]
    · simp only [lineBlockingSet, hq0, false_or]
      have hcnt1 := hrow_eq1 q hq0
      dsimp [rowCnt] at hcnt1
      cases hfilt : ((List.finRange p).filter fun r' => B' (q, r')) with
      | nil => rw [hfilt] at hcnt1; simp at hcnt1
      | cons r0 rs =>
        rw [hfilt] at hcnt1
        cases rs with
        | cons _ _ => simp at hcnt1
        | nil =>
          have hyq : y q = r0 := by dsimp [y]; rw [hfilt]
          rw [hyq]
          by_cases hr : r = r0
          · subst hr
            simp only [decide_true]
            have hmem : r ∈ (List.finRange p).filter fun r' => B' (q, r') := by rw [hfilt]; exact List.mem_cons_self
            exact (List.mem_filter.mp hmem).2
          · simp only [hr, decide_false]
            cases hBr : B' (q, r)
            · rfl
            · exfalso
              have hmem : r ∈ (List.finRange p).filter fun r' => B' (q, r') :=
                List.mem_filter.mpr ⟨List.mem_finRange r, hBr⟩
              rw [hfilt] at hmem
              simp only [List.mem_singleton] at hmem
              exact hr hmem
  -- Pull back the universal SOS certificate from `lineBlockingSet p y` via `g`!
  have hcert_line : HasSOSCert p ζ (lineBlockingSet p y) :=
    (line_blocking_sos_identity_all_odd_primes hp hp5 hζ y).2
  have hcert_B' : HasSOSCert p ζ B' :=
    hasSOSCert_congr_set (fun u => (hB'_eq_line u).symm) hcert_line
  have hcert_B : HasSOSCert p ζ B := by
    have hcov := clifford_conj_preserves_sos_cert hp hζ g hcert_B'
    apply hasSOSCert_congr_set _ hcov
    intro u
    dsimp [B']; rw [hgInvg u]
  -- Pick an explicit complement point `u0` with `B u0 = false`!
  have hu0_exists : ∃ u0 : Pt p, B u0 = false := by
    let q1 : Fin p := ⟨1, by omega⟩
    let r1 : Fin p := ⟨((y q1).val + 1) % p, Nat.mod_lt _ hp0⟩
    have hr1_ne : r1 ≠ y q1 := by
      intro h; have hv := congrArg Fin.val h; dsimp [r1] at hv
      have := (y q1).isLt
      by_cases hlt : (y q1).val + 1 < p
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hEq : (y q1).val + 1 = p := by omega
        rw [hEq, Nat.mod_self] at hv; omega
    refine ⟨gInv.apply hp0 (q1, r1), ?_⟩
    change B' (q1, r1) = false
    rw [hB'_eq_line (q1, r1)]
    simp [lineBlockingSet, q1, hr1_ne]
  rcases hu0_exists with ⟨u0, hu0⟩
  exact no_quantum_state_of_sos_cert hp hcert_B u0 hu0 ρ hρ

end OrdFieldProps

/-! ## Section 7: Complete In-Lean Classification of 9-Point Blocking Sets in `AG(2, 5)` -/

section AG25Classification

/-- The 4 `SL^{±}_2(F_5) ⋉ F_5^2`-orbit representatives of 9-point blocking sets in `AG(2, 5)`
    containing no full affine line (Case B4: max line intersection `= 4`). -/
def caseB4Rep (idx : Fin 4) (u : Pt 5) : Bool :=
  match idx.val, u.1.val, u.2.val with
  | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4 | 0, 1, 0 | 0, 1, 1 | 0, 2, 4 | 0, 3, 4 | 0, 4, 1 => true
  | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 0, 4 | 1, 1, 0 | 1, 1, 1 | 1, 2, 4 | 1, 3, 2 | 1, 4, 2 => true
  | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 0, 4 | 2, 1, 0 | 2, 1, 3 | 2, 2, 2 | 2, 3, 1 | 2, 4, 1 => true
  | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 0, 4 | 3, 1, 0 | 3, 2, 2 | 3, 2, 3 | 3, 3, 1 | 3, 4, 2 => true
  | _, _, _ => false

/-- Number of points of `B : Pt 5 → Bool` lying on an affine line `ℓ` in `AG(2, 5)`. -/
def lineCard5 (B : Pt 5 → Bool) (ℓ : AffineLine 5) : Nat :=
  ((List.finRange 5).filter fun t => B (ℓ.pt (by omega) t)).length

private def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Direct 25-point sum formula for `cardAG B` on `AG(2, 5)`. -/
private theorem cardAG5_eq_sum25 (B : Pt 5 → Bool) :
    cardAG B =
      (boolNat (B (0, 0)) + boolNat (B (0, 1)) + boolNat (B (0, 2)) + boolNat (B (0, 3)) + boolNat (B (0, 4))) +
      (boolNat (B (1, 0)) + boolNat (B (1, 1)) + boolNat (B (1, 2)) + boolNat (B (1, 3)) + boolNat (B (1, 4))) +
      (boolNat (B (2, 0)) + boolNat (B (2, 1)) + boolNat (B (2, 2)) + boolNat (B (2, 3)) + boolNat (B (2, 4))) +
      (boolNat (B (3, 0)) + boolNat (B (3, 1)) + boolNat (B (3, 2)) + boolNat (B (3, 3)) + boolNat (B (3, 4))) +
      (boolNat (B (4, 0)) + boolNat (B (4, 1)) + boolNat (B (4, 2)) + boolNat (B (4, 3)) + boolNat (B (4, 4))) := by
  have hrow : ∀ q : Fin 5, ((List.finRange 5).filter fun r => B (q, r)).length =
      boolNat (B (q, 0)) + boolNat (B (q, 1)) + boolNat (B (q, 2)) + boolNat (B (q, 3)) + boolNat (B (q, 4)) := by
    intro q
    change (List.filter (fun r => B (q, r)) [0, 1, 2, 3, 4]).length = _
    simp only [List.filter_cons, List.filter_nil, boolNat]
    cases B (q, 0) <;> cases B (q, 1) <;> cases B (q, 2) <;> cases B (q, 3) <;> cases B (q, 4) <;> rfl
  unfold cardAG
  change List.foldl (fun acc q => acc + ((List.finRange 5).filter fun r => B (q, r)).length) 0 [0, 1, 2, 3, 4] = _
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hrow]

/-- Direct 5-point sum formula for `lineCard5 B ℓ`. -/
private theorem lineCard5_eq_sum5 (B : Pt 5 → Bool) (ℓ : AffineLine 5) :
    lineCard5 B ℓ =
      boolNat (B (ℓ.pt (by omega) 0)) + boolNat (B (ℓ.pt (by omega) 1)) +
      boolNat (B (ℓ.pt (by omega) 2)) + boolNat (B (ℓ.pt (by omega) 3)) +
      boolNat (B (ℓ.pt (by omega) 4)) := by
  unfold lineCard5
  change (List.filter (fun t => B (ℓ.pt (by omega) t)) [0, 1, 2, 3, 4]).length = _
  simp only [List.filter_cons, List.filter_nil, boolNat]
  cases B (ℓ.pt (by omega) 0) <;> cases B (ℓ.pt (by omega) 1) <;>
    cases B (ℓ.pt (by omega) 2) <;> cases B (ℓ.pt (by omega) 3) <;>
    cases B (ℓ.pt (by omega) 4) <;> rfl

/-- Fundamental partition of `AG(2, 5)` by the 6 affine lines through `(0, 0)`:
    `cardAG B + 5 * boolNat (B (0, 0)) = lineCard5 B (vert 0) + ∑_{m=0}^4 lineCard5 B (slope m 0)`. -/
private theorem cardAG5_partition_origin (B : Pt 5 → Bool) :
    cardAG B + 5 * boolNat (B (0, 0)) =
      lineCard5 B (AffineLine.vert 0) +
      lineCard5 B (AffineLine.slope 0 0) + lineCard5 B (AffineLine.slope 1 0) +
      lineCard5 B (AffineLine.slope 2 0) + lineCard5 B (AffineLine.slope 3 0) +
      lineCard5 B (AffineLine.slope 4 0) := by
  rw [cardAG5_eq_sum25, lineCard5_eq_sum5, lineCard5_eq_sum5, lineCard5_eq_sum5,
      lineCard5_eq_sum5, lineCard5_eq_sum5, lineCard5_eq_sum5]
  dsimp only [AffineLine.pt]
  have h00 : (⟨(0 * 0 + 0) % 5, by omega⟩ : Fin 5) = 0 := rfl
  have h10 : (⟨(1 * 0 + 0) % 5, by omega⟩ : Fin 5) = 0 := rfl
  have h20 : (⟨(2 * 0 + 0) % 5, by omega⟩ : Fin 5) = 0 := rfl
  have h30 : (⟨(3 * 0 + 0) % 5, by omega⟩ : Fin 5) = 0 := rfl
  have h40 : (⟨(4 * 0 + 0) % 5, by omega⟩ : Fin 5) = 0 := rfl
  -- Reduce every `(m * t + 0) % 5` to concrete `Fin 5` literals
  change _ =
    (boolNat (B (0, 0)) + boolNat (B (0, 1)) + boolNat (B (0, 2)) + boolNat (B (0, 3)) + boolNat (B (0, 4))) +
    (boolNat (B (0, 0)) + boolNat (B (1, 0)) + boolNat (B (2, 0)) + boolNat (B (3, 0)) + boolNat (B (4, 0))) +
    (boolNat (B (0, 0)) + boolNat (B (1, 1)) + boolNat (B (2, 2)) + boolNat (B (3, 3)) + boolNat (B (4, 4))) +
    (boolNat (B (0, 0)) + boolNat (B (1, 2)) + boolNat (B (2, 4)) + boolNat (B (3, 1)) + boolNat (B (4, 3))) +
    (boolNat (B (0, 0)) + boolNat (B (1, 3)) + boolNat (B (2, 1)) + boolNat (B (3, 4)) + boolNat (B (4, 2))) +
    (boolNat (B (0, 0)) + boolNat (B (1, 4)) + boolNat (B (2, 3)) + boolNat (B (3, 2)) + boolNat (B (4, 1)))
  omega

/-- Composition of two elements of `SL^{±}_2(F_5) ⋉ F_5^2`. -/
theorem det_mul_pm1_5 (a1 b1 c1 d1 a2 b2 c2 d2 : Fin 5)
    (h1 : (a1.val * d1.val + 25 - b1.val * c1.val) % 5 = 1 ∨
          (a1.val * d1.val + 25 - b1.val * c1.val) % 5 = 4)
    (h2 : (a2.val * d2.val + 25 - b2.val * c2.val) % 5 = 1 ∨
          (a2.val * d2.val + 25 - b2.val * c2.val) % 5 = 4) :
    let a := (a2.val * a1.val + b2.val * c1.val) % 5
    let b := (a2.val * b1.val + b2.val * d1.val) % 5
    let c := (c2.val * a1.val + d2.val * c1.val) % 5
    let d := (c2.val * b1.val + d2.val * d1.val) % 5
    (a * d + 25 - b * c) % 5 = 1 ∨ (a * d + 25 - b * c) % 5 = 4 := by
  -- Work in `Int` mod 5 using the exact Cauchy–Binet 2×2 determinant identity!
  have hmod : ∀ x y : Nat, y ≤ 25 →
      (((x + 25 - y) % 5 : Nat) : Int) = ((x : Int) - (y : Int)) % 5 := by
    intro x y hy
    have h1' : ((x + 25 - y : Nat) : Int) = (x : Int) - (y : Int) + 5 * 5 := by omega
    rw [Int.natCast_emod]
    change ((x + 25 - y : Nat) : Int) % 5 = _
    rw [h1', Int.add_mul_emod_self_left]
  have h1z : (((a1.val : Int) * d1.val - b1.val * c1.val) % 5 = 1) ∨
             (((a1.val : Int) * d1.val - b1.val * c1.val) % 5 = 4) := by
    have hbc : b1.val * c1.val ≤ 25 := by
      change b1.val * c1.val ≤ 5 * 5
      exact Nat.mul_le_mul (Nat.le_of_lt b1.isLt) (Nat.le_of_lt c1.isLt)
    rcases h1 with h | h
    · left; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod _ _ hbc, h]; rfl
    · right; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod _ _ hbc, h]; rfl
  have h2z : (((a2.val : Int) * d2.val - b2.val * c2.val) % 5 = 1) ∨
             (((a2.val : Int) * d2.val - b2.val * c2.val) % 5 = 4) := by
    have hbc : b2.val * c2.val ≤ 25 := by
      change b2.val * c2.val ≤ 5 * 5
      exact Nat.mul_le_mul (Nat.le_of_lt b2.isLt) (Nat.le_of_lt c2.isLt)
    rcases h2 with h | h
    · left; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod _ _ hbc, h]; rfl
    · right; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod _ _ hbc, h]; rfl
  dsimp only
  let a := (a2.val * a1.val + b2.val * c1.val) % 5
  let b := (a2.val * b1.val + b2.val * d1.val) % 5
  let c := (c2.val * a1.val + d2.val * c1.val) % 5
  let d := (c2.val * b1.val + d2.val * d1.val) % 5
  change (a * d + 25 - b * c) % 5 = 1 ∨ (a * d + 25 - b * c) % 5 = 4
  have hbc : b * c ≤ 25 := by
    change b * c ≤ 5 * 5
    exact Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
  have hdet_eq : (((a : Int) * d - b * c) % 5) =
      ((((a2.val : Int) * d2.val - b2.val * c2.val) % 5) *
       (((a1.val : Int) * d1.val - b1.val * c1.val) % 5)) % 5 := by
    have ha : (a : Int) = ((a2.val : Int) * a1.val + b2.val * c1.val) % 5 := rfl
    have hb : (b : Int) = ((a2.val : Int) * b1.val + b2.val * d1.val) % 5 := rfl
    have hc : (c : Int) = ((c2.val : Int) * a1.val + d2.val * c1.val) % 5 := rfl
    have hd : (d : Int) = ((c2.val : Int) * b1.val + d2.val * d1.val) % 5 := rfl
    have hcb : ((a2.val : Int) * a1.val + b2.val * c1.val) * ((c2.val : Int) * b1.val + d2.val * d1.val) -
               ((a2.val : Int) * b1.val + b2.val * d1.val) * ((c2.val : Int) * a1.val + d2.val * c1.val) =
               ((a2.val : Int) * d2.val - b2.val * c2.val) * ((a1.val : Int) * d1.val - b1.val * c1.val) := by
      let A1 : Int := a1.val; let B1 : Int := b1.val; let C1 : Int := c1.val; let D1 : Int := d1.val
      let A2 : Int := a2.val; let B2 : Int := b2.val; let C2 : Int := c2.val; let D2 : Int := d2.val
      change (A2 * A1 + B2 * C1) * (C2 * B1 + D2 * D1) - (A2 * B1 + B2 * D1) * (C2 * A1 + D2 * C1) =
             (A2 * D2 - B2 * C2) * (A1 * D1 - B1 * C1)
      have e1 : (A2 * A1 + B2 * C1) * (C2 * B1 + D2 * D1) =
          A2 * C2 * (A1 * B1) + A2 * D2 * (A1 * D1) + B2 * C2 * (C1 * B1) + B2 * D2 * (C1 * D1) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have t1 : A2 * A1 * (C2 * B1) = A2 * C2 * (A1 * B1) := by
          rw [Int.mul_assoc A2, ← Int.mul_assoc A1 C2 B1, Int.mul_comm A1 C2, Int.mul_assoc C2 A1 B1, ← Int.mul_assoc]
        have t2 : A2 * A1 * (D2 * D1) = A2 * D2 * (A1 * D1) := by
          rw [Int.mul_assoc A2, ← Int.mul_assoc A1 D2 D1, Int.mul_comm A1 D2, Int.mul_assoc D2 A1 D1, ← Int.mul_assoc]
        have t3 : B2 * C1 * (C2 * B1) = B2 * C2 * (C1 * B1) := by
          rw [Int.mul_assoc B2, ← Int.mul_assoc C1 C2 B1, Int.mul_comm C1 C2, Int.mul_assoc C2 C1 B1, ← Int.mul_assoc]
        have t4 : B2 * C1 * (D2 * D1) = B2 * D2 * (C1 * D1) := by
          rw [Int.mul_assoc B2, ← Int.mul_assoc C1 D2 D1, Int.mul_comm C1 D2, Int.mul_assoc D2 C1 D1, ← Int.mul_assoc]
        rw [t1, t2, t3, t4]; omega
      have e2 : (A2 * B1 + B2 * D1) * (C2 * A1 + D2 * C1) =
          A2 * C2 * (A1 * B1) + A2 * D2 * (C1 * B1) + B2 * C2 * (A1 * D1) + B2 * D2 * (C1 * D1) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have t1 : A2 * B1 * (C2 * A1) = A2 * C2 * (A1 * B1) := by
          rw [Int.mul_assoc A2, ← Int.mul_assoc B1 C2 A1, Int.mul_comm B1 C2, Int.mul_assoc C2 B1 A1, Int.mul_comm B1 A1, ← Int.mul_assoc]
        have t2 : A2 * B1 * (D2 * C1) = A2 * D2 * (C1 * B1) := by
          rw [Int.mul_assoc A2, ← Int.mul_assoc B1 D2 C1, Int.mul_comm B1 D2, Int.mul_assoc D2 B1 C1, Int.mul_comm B1 C1, ← Int.mul_assoc]
        have t3 : B2 * D1 * (C2 * A1) = B2 * C2 * (A1 * D1) := by
          rw [Int.mul_assoc B2, ← Int.mul_assoc D1 C2 A1, Int.mul_comm D1 C2, Int.mul_assoc C2 D1 A1, Int.mul_comm D1 A1, ← Int.mul_assoc]
        have t4 : B2 * D1 * (D2 * C1) = B2 * D2 * (C1 * D1) := by
          rw [Int.mul_assoc B2, ← Int.mul_assoc D1 D2 C1, Int.mul_comm D1 D2, Int.mul_assoc D2 D1 C1, Int.mul_comm D1 C1, ← Int.mul_assoc]
        rw [t1, t2, t3, t4]; omega
      have e3 : (A2 * D2 - B2 * C2) * (A1 * D1 - B1 * C1) =
          A2 * D2 * (A1 * D1) - A2 * D2 * (C1 * B1) - B2 * C2 * (A1 * D1) + B2 * C2 * (C1 * B1) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B1 C1]; omega
      rw [e1, e2, e3]; omega
    rw [ha, hb, hc, hd, Int.sub_emod, Int.mul_emod (_ % 5), Int.emod_emod, Int.emod_emod, ← Int.mul_emod,
        Int.mul_emod (_ % 5), Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod, hcb, Int.mul_emod]
  have hz : (((a * d + 25 - b * c) % 5 : Nat) : Int) =
      ((((a2.val : Int) * d2.val - b2.val * c2.val) % 5) *
       (((a1.val : Int) * d1.val - b1.val * c1.val) % 5)) % 5 := by
    rw [hmod (a * d) (b * c) hbc, Int.natCast_mul, Int.natCast_mul]; exact hdet_eq
  rcases h1z with h1' | h1' <;> rcases h2z with h2' | h2' <;> rw [h1', h2'] at hz
  · left; omega
  · right; omega
  · right; omega
  · left; omega

def affMap5_comp (g2 g1 : AffMap 5) : AffMap 5 where
  a := ⟨(g2.a.val * g1.a.val + g2.b.val * g1.c.val) % 5, Nat.mod_lt _ (by omega)⟩
  b := ⟨(g2.a.val * g1.b.val + g2.b.val * g1.d.val) % 5, Nat.mod_lt _ (by omega)⟩
  c := ⟨(g2.c.val * g1.a.val + g2.d.val * g1.c.val) % 5, Nat.mod_lt _ (by omega)⟩
  d := ⟨(g2.c.val * g1.b.val + g2.d.val * g1.d.val) % 5, Nat.mod_lt _ (by omega)⟩
  tq := ⟨(g2.a.val * g1.tq.val + g2.b.val * g1.tr.val + g2.tq.val) % 5, Nat.mod_lt _ (by omega)⟩
  tr := ⟨(g2.c.val * g1.tq.val + g2.d.val * g1.tr.val + g2.tr.val) % 5, Nat.mod_lt _ (by omega)⟩
  det_pm1 := det_mul_pm1_5 g1.a g1.b g1.c g1.d g2.a g2.b g2.c g2.d g1.det_pm1 g2.det_pm1

theorem affMap5_comp_apply (g2 g1 : AffMap 5) (u : Pt 5) :
    (affMap5_comp g2 g1).apply (by omega) u = g2.apply (by omega) (g1.apply (by omega) u) := by
  have hlin : ∀ (A B T a1 b1 t1 c1 d1 t2 q r : Nat),
      (((A * a1 + B * c1) % 5) * q + ((A * b1 + B * d1) % 5) * r + (A * t1 + B * t2 + T) % 5) % 5 =
      (A * ((a1 * q + b1 * r + t1) % 5) + B * ((c1 * q + d1 * r + t2) % 5) + T) % 5 := by
    intro A B T a1 b1 t1 c1 d1 t2 q r
    have hL : (((A * a1 + B * c1) % 5) * q + ((A * b1 + B * d1) % 5) * r + (A * t1 + B * t2 + T) % 5) % 5 =
              ((A * a1 + B * c1) * q + (A * b1 + B * d1) * r + (A * t1 + B * t2 + T)) % 5 := by
      rw [Nat.add_mod (_ + _), Nat.add_mod (_ * q), Nat.mul_mod ((A * a1 + B * c1) % 5), Nat.mod_mod,
          ← Nat.mul_mod (A * a1 + B * c1), Nat.mul_mod ((A * b1 + B * d1) % 5), Nat.mod_mod,
          ← Nat.mul_mod (A * b1 + B * d1), ← Nat.add_mod ((A * a1 + B * c1) * q), Nat.mod_mod, ← Nat.add_mod]
    have hR : (A * ((a1 * q + b1 * r + t1) % 5) + B * ((c1 * q + d1 * r + t2) % 5) + T) % 5 =
              (A * (a1 * q + b1 * r + t1) + B * (c1 * q + d1 * r + t2) + T) % 5 := by
      rw [Nat.add_mod (_ + _), Nat.add_mod (A * _), Nat.mul_mod A ((a1 * q + b1 * r + t1) % 5), Nat.mod_mod,
          ← Nat.mul_mod A (a1 * q + b1 * r + t1), Nat.mul_mod B ((c1 * q + d1 * r + t2) % 5), Nat.mod_mod,
          ← Nat.mul_mod B (c1 * q + d1 * r + t2), ← Nat.add_mod (A * _), ← Nat.add_mod]
    rw [hL, hR]
    congr 1
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add A, Nat.mul_add A, Nat.mul_add B, Nat.mul_add B,
        Nat.mul_assoc A a1 q, Nat.mul_assoc B c1 q, Nat.mul_assoc A b1 r, Nat.mul_assoc B d1 r]
    omega
  apply Prod.ext <;> apply Fin.ext <;> dsimp [affMap5_comp, AffMap.apply]
  · exact hlin _ _ _ _ _ _ _ _ _ _ _
  · exact hlin _ _ _ _ _ _ _ _ _ _ _

/-- Inverse of any `g : AffMap 5` (explicit adjugate formula over `F_5`). -/
def affMap5_inv (g : AffMap 5) : AffMap 5 :=
  let s : Nat := if (g.a.val * g.d.val + 25 - g.b.val * g.c.val) % 5 = 1 then 1 else 4
  let a' : Fin 5 := ⟨(s * g.d.val) % 5, Nat.mod_lt _ (by omega)⟩
  let b' : Fin 5 := ⟨(s * (5 - g.b.val)) % 5, Nat.mod_lt _ (by omega)⟩
  let c' : Fin 5 := ⟨(s * (5 - g.c.val)) % 5, Nat.mod_lt _ (by omega)⟩
  let d' : Fin 5 := ⟨(s * g.a.val) % 5, Nat.mod_lt _ (by omega)⟩
  let tq' : Fin 5 := ⟨(4 * (a'.val * g.tq.val + b'.val * g.tr.val)) % 5, Nat.mod_lt _ (by omega)⟩
  let tr' : Fin 5 := ⟨(4 * (c'.val * g.tq.val + d'.val * g.tr.val)) % 5, Nat.mod_lt _ (by omega)⟩
  { a := a', b := b', c := c', d := d', tq := tq', tr := tr',
    det_pm1 := by
      have hdet : ∀ a b c d : Fin 5,
          ((a.val * d.val + 25 - b.val * c.val) % 5 = 1 ∨ (a.val * d.val + 25 - b.val * c.val) % 5 = 4) →
          let s := if (a.val * d.val + 25 - b.val * c.val) % 5 = 1 then 1 else 4
          let a' := (s * d.val) % 5
          let b' := (s * (5 - b.val)) % 5
          let c' := (s * (5 - c.val)) % 5
          let d' := (s * a.val) % 5
          (a' * d' + 25 - b' * c') % 5 = 1 ∨ (a' * d' + 25 - b' * c') % 5 = 4 := by
        decide
      exact hdet g.a g.b g.c g.d g.det_pm1 }

theorem affMap5_inv_left (g : AffMap 5) (u : Pt 5) :
    (affMap5_inv g).apply (by omega) (g.apply (by omega) u) = u := by
  have hchk : ∀ a b c d tq tr q r : Fin 5,
      ((a.val * d.val + 25 - b.val * c.val) % 5 = 1 ∨ (a.val * d.val + 25 - b.val * c.val) % 5 = 4) →
      let s := if (a.val * d.val + 25 - b.val * c.val) % 5 = 1 then 1 else 4
      let a' := (s * d.val) % 5
      let b' := (s * (5 - b.val)) % 5
      let c' := (s * (5 - c.val)) % 5
      let d' := (s * a.val) % 5
      let tq' := (4 * (a' * tq.val + b' * tr.val)) % 5
      let tr' := (4 * (c' * tq.val + d' * tr.val)) % 5
      let q1 := (a.val * q.val + b.val * r.val + tq.val) % 5
      let r1 := (c.val * q.val + d.val * r.val + tr.val) % 5
      (a' * q1 + b' * r1 + tq') % 5 = q.val ∧ (c' * q1 + d' * r1 + tr') % 5 = r.val := by
    -- Algebraic proof in `Int` mod 5 (instant, zero case split!)
    intro a b c d tq tr q r hdet
    have hmod : ∀ x y : Nat, y ≤ 25 →
        (((x + 25 - y) % 5 : Nat) : Int) = ((x : Int) - (y : Int)) % 5 := by
      intro x y hy
      have h1' : ((x + 25 - y : Nat) : Int) = (x : Int) - (y : Int) + 5 * 5 := by omega
      rw [Int.natCast_emod]; change ((x + 25 - y : Nat) : Int) % 5 = _
      rw [h1', Int.add_mul_emod_self_left]
    have hbc : b.val * c.val ≤ 25 := by
      change b.val * c.val ≤ 5 * 5
      exact Nat.mul_le_mul (Nat.le_of_lt b.isLt) (Nat.le_of_lt c.isLt)
    dsimp only
    let s := if (a.val * d.val + 25 - b.val * c.val) % 5 = 1 then 1 else 4
    have hsdet : ((s : Int) * ((a.val : Int) * d.val - b.val * c.val)) % 5 = 1 := by
      have hz := hmod (a.val * d.val) (b.val * c.val) hbc
      rw [Int.mul_emod]
      rcases hdet with h1 | h4
      · have hs1 : s = 1 := by dsimp [s]; simp [h1]
        rw [hs1, show ((a.val : Int) * d.val - b.val * c.val) % 5 = 1 by rw [← Int.natCast_mul, ← Int.natCast_mul, ← hz, h1]; rfl]; rfl
      · have hne : (a.val * d.val + 25 - b.val * c.val) % 5 ≠ 1 := by omega
        have hs4 : s = 4 := by dsimp [s]; simp [hne]
        rw [hs4, show ((a.val : Int) * d.val - b.val * c.val) % 5 = 4 by rw [← Int.natCast_mul, ← Int.natCast_mul, ← hz, h4]; rfl]; rfl
    have hneg5 : ∀ x : Fin 5, ((5 - x.val : Nat) : Int) % 5 = (-(x.val : Int)) % 5 := by
      intro x; have hx := x.isLt
      have : ((5 - x.val : Nat) : Int) = -(x.val : Int) + 5 * 1 := by omega
      rw [this, Int.add_mul_emod_self_left]
    have hlin : ∀ (X1 X2 : Int),
        ((s * d.val % 5 : Nat) * ((a.val * q.val + b.val * r.val + tq.val) % 5) +
         (s * (5 - b.val) % 5 : Nat) * ((c.val * q.val + d.val * r.val + tr.val) % 5) +
         4 * ((s * d.val % 5) * tq.val + (s * (5 - b.val) % 5) * tr.val) % 5) % 5 = q.val ∧
        ((s * (5 - c.val) % 5 : Nat) * ((a.val * q.val + b.val * r.val + tq.val) % 5) +
         (s * a.val % 5 : Nat) * ((c.val * q.val + d.val * r.val + tr.val) % 5) +
         4 * ((s * (5 - c.val) % 5) * tq.val + (s * a.val % 5) * tr.val) % 5) % 5 = r.val := by
      intro _ _
      have hcoord : ∀ (P Q_ R_ : Int) (target : Fin 5) (N : Nat),
          ((N : Int) % 5 = ((target.val : Int)) % 5) → N % 5 = target.val := by
        intro _ _ _ target N h
        have hlt := target.isLt
        have h1 : (((N % 5 : Nat) : Int)) = (((target.val % 5 : Nat) : Int)) := by
          rw [Int.natCast_emod, Int.natCast_emod]; exact h
        rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      have hdrop : ∀ (a' b' q1 r1 tq1 tr1 : Nat),
          (((a' * ((q1 + tq1) % 5) + b' * ((r1 + tr1) % 5) + 4 * (a' * tq1 + b' * tr1) % 5 : Nat) : Int)) % 5 =
          ((a' : Int) * q1 + (b' : Int) * r1) % 5 := by
        intro a' b' q1 r1 tq1 tr1
        have h1 : (((a' * ((q1 + tq1) % 5) + b' * ((r1 + tr1) % 5) + 4 * (a' * tq1 + b' * tr1) % 5 : Nat) : Int)) % 5 =
                  (((a' : Int) * (q1 + tq1) + (b' : Int) * (r1 + tr1) + 4 * ((a' : Int) * tq1 + (b' : Int) * tr1))) % 5 := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod]
          change (((a' : Int) * (((q1 : Int) + tq1) % 5) + (b' : Int) * (((r1 : Int) + tr1) % 5) +
                   (4 : Int) * ((a' : Int) * tq1 + (b' : Int) * tr1) % 5) % 5) = _
          rw [Int.add_emod (_ + _), Int.add_emod ((a' : Int) * _),
              Int.mul_emod (a' : Int) (_ % 5), Int.emod_emod, ← Int.mul_emod (a' : Int),
              Int.mul_emod (b' : Int) (_ % 5), Int.emod_emod, ← Int.mul_emod (b' : Int),
              ← Int.add_emod ((a' : Int) * _), Int.emod_emod, ← Int.add_emod]
        rw [h1]
        have h2 : (a' : Int) * (q1 + tq1) + (b' : Int) * (r1 + tr1) + 4 * ((a' : Int) * tq1 + (b' : Int) * tr1) =
                  ((a' : Int) * q1 + (b' : Int) * r1) + 5 * ((a' : Int) * tq1 + (b' : Int) * tr1) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
        rw [h2, Int.add_mul_emod_self_left]
      constructor
      · apply hcoord 0 0 0 q _
        rw [hdrop]
        have hsub : (((s * d.val % 5 : Nat) : Int) * (a.val * q.val + b.val * r.val : Nat) +
                     ((s * (5 - b.val) % 5 : Nat) : Int) * (c.val * q.val + d.val * r.val : Nat)) % 5 =
                    ((s : Int) * ((a.val : Int) * d.val - b.val * c.val) * q.val) % 5 := by
          have hb' : ((s * (5 - b.val) % 5 : Nat) : Int) % 5 = ((s : Int) * (-(b.val : Int))) % 5 := by
            rw [Int.natCast_emod, Int.natCast_mul]
            change (((s : Int) * ((5 - b.val : Nat) : Int)) % 5) % 5 = _
            rw [Int.emod_emod, Int.mul_emod, hneg5 b, ← Int.mul_emod]
          have ha' : ((s * d.val % 5 : Nat) : Int) % 5 = ((s : Int) * d.val) % 5 := by
            rw [Int.natCast_emod, Int.natCast_mul]
            change (((s : Int) * (d.val : Int)) % 5) % 5 = _
            rw [Int.emod_emod]
          rw [Int.add_emod, Int.mul_emod ((s * d.val % 5 : Nat) : Int), ha', ← Int.mul_emod ((s : Int) * d.val),
              Int.mul_emod ((s * (5 - b.val) % 5 : Nat) : Int), hb', ← Int.mul_emod ((s : Int) * (-(b.val : Int))),
              ← Int.add_emod]
          congr 1; simp only [Int.natCast_add, Int.natCast_mul]
          let S : Int := s; let A : Int := a.val; let B : Int := b.val; let C : Int := c.val
          let D : Int := d.val; let Q : Int := q.val; let R : Int := r.val
          change S * D * (A * Q + B * R) + S * -B * (C * Q + D * R) = S * (A * D - B * C) * Q
          rw [Int.mul_add (S * D), Int.mul_add (S * -B), Int.mul_sub S, Int.sub_mul]
          simp only [Int.mul_neg, Int.neg_mul]
          have t1 : S * D * (A * Q) = S * (A * D) * Q := by
            rw [Int.mul_assoc S D, ← Int.mul_assoc D A Q, Int.mul_comm D A, Int.mul_assoc A D Q,
                ← Int.mul_assoc A D Q, ← Int.mul_assoc S (A * D) Q]
          have t2 : S * D * (B * R) = S * B * (D * R) := by
            rw [Int.mul_assoc S D, ← Int.mul_assoc D B R, Int.mul_comm D B, Int.mul_assoc B D R, ← Int.mul_assoc]
          have t3 : S * B * (C * Q) = S * (B * C) * Q := by
            rw [Int.mul_assoc S B, ← Int.mul_assoc B C Q, ← Int.mul_assoc]
          rw [t1, t2, t3]; omega
        rw [hsub, Int.mul_emod, hsdet, Int.one_mul, Int.emod_emod]
      · apply hcoord 0 0 0 r _
        rw [hdrop]
        have hsub : (((s * (5 - c.val) % 5 : Nat) : Int) * (a.val * q.val + b.val * r.val : Nat) +
                     ((s * a.val % 5 : Nat) : Int) * (c.val * q.val + d.val * r.val : Nat)) % 5 =
                    ((s : Int) * ((a.val : Int) * d.val - b.val * c.val) * r.val) % 5 := by
          have hc' : ((s * (5 - c.val) % 5 : Nat) : Int) % 5 = ((s : Int) * (-(c.val : Int))) % 5 := by
            rw [Int.natCast_emod, Int.natCast_mul]
            change (((s : Int) * ((5 - c.val : Nat) : Int)) % 5) % 5 = _
            rw [Int.emod_emod, Int.mul_emod, hneg5 c, ← Int.mul_emod]
          have hd' : ((s * a.val % 5 : Nat) : Int) % 5 = ((s : Int) * a.val) % 5 := by
            rw [Int.natCast_emod, Int.natCast_mul]
            change (((s : Int) * (a.val : Int)) % 5) % 5 = _
            rw [Int.emod_emod]
          rw [Int.add_emod, Int.mul_emod ((s * (5 - c.val) % 5 : Nat) : Int), hc', ← Int.mul_emod ((s : Int) * (-(c.val : Int))),
              Int.mul_emod ((s * a.val % 5 : Nat) : Int), hd', ← Int.mul_emod ((s : Int) * a.val),
              ← Int.add_emod]
          congr 1; simp only [Int.natCast_add, Int.natCast_mul]
          let S : Int := s; let A : Int := a.val; let B : Int := b.val; let C : Int := c.val
          let D : Int := d.val; let Q : Int := q.val; let R : Int := r.val
          change S * -C * (A * Q + B * R) + S * A * (C * Q + D * R) = S * (A * D - B * C) * R
          rw [Int.mul_add (S * -C), Int.mul_add (S * A), Int.mul_sub S, Int.sub_mul]
          simp only [Int.mul_neg, Int.neg_mul]
          have t1 : S * C * (A * Q) = S * A * (C * Q) := by
            rw [Int.mul_assoc S C, ← Int.mul_assoc C A Q, Int.mul_comm C A, Int.mul_assoc A C Q, ← Int.mul_assoc]
          have t2 : S * C * (B * R) = S * (B * C) * R := by
            rw [Int.mul_assoc S C, ← Int.mul_assoc C B R, Int.mul_comm C B, ← Int.mul_assoc S (B * C) R]
          have t3 : S * A * (D * R) = S * (A * D) * R := by
            rw [Int.mul_assoc S A, ← Int.mul_assoc A D R, ← Int.mul_assoc]
          rw [t1, t2, t3]; omega
        rw [hsub, Int.mul_emod, hsdet, Int.one_mul, Int.emod_emod]
    exact hlin 0 0
  have h := hchk g.a g.b g.c g.d g.tq g.tr u.1 u.2 g.det_pm1
  apply Prod.ext <;> apply Fin.ext <;> dsimp [affMap5_inv, AffMap.apply]
  · exact h.1
  · exact h.2

theorem affMap5_inv_right (g : AffMap 5) (u : Pt 5) :
    g.apply (by omega) ((affMap5_inv g).apply (by omega) u) = u := by
  -- Since `g.apply` is left-invertible on a finite type `Fin 5 × Fin 5`, it is bijective,
  -- or directly: `affMap5_inv (affMap5_inv g) = g`!
  have hinv_inv : ∀ v : Pt 5, (affMap5_inv (affMap5_inv g)).apply (by omega) v = g.apply (by omega) v := by
    intro v
    have hchk : ∀ a b c d tq tr q r : Fin 5,
        ((a.val * d.val + 25 - b.val * c.val) % 5 = 1 ∨ (a.val * d.val + 25 - b.val * c.val) % 5 = 4) →
        let s := if (a.val * d.val + 25 - b.val * c.val) % 5 = 1 then 1 else 4
        let a1 := (s * d.val) % 5
        let b1 := (s * (5 - b.val)) % 5
        let c1 := (s * (5 - c.val)) % 5
        let d1 := (s * a.val) % 5
        let tq1 := (4 * (a1 * tq.val + b1 * tr.val)) % 5
        let tr1 := (4 * (c1 * tq.val + d1 * tr.val)) % 5
        let s2 := if (a1 * d1 + 25 - b1 * c1) % 5 = 1 then 1 else 4
        let a2 := (s2 * d1) % 5
        let b2 := (s2 * (5 - b1)) % 5
        let c2 := (s2 * (5 - c1)) % 5
        let d2 := (s2 * a1) % 5
        let tq2 := (4 * (a2 * tq1 + b2 * tr1)) % 5
        let tr2 := (4 * (c2 * tq1 + d2 * tr1)) % 5
        a2 = a.val ∧ b2 = b.val ∧ c2 = c.val ∧ d2 = d.val ∧ tq2 = tq.val ∧ tr2 = tr.val := by
      -- Check linear part by decide (only 5^4 = 625 cases!), then translation by algebra!
      intro a b c d tq tr _ _ hdet
      have hlin : ∀ a b c d : Fin 5,
          ((a.val * d.val + 25 - b.val * c.val) % 5 = 1 ∨ (a.val * d.val + 25 - b.val * c.val) % 5 = 4) →
          let s := if (a.val * d.val + 25 - b.val * c.val) % 5 = 1 then 1 else 4
          let a1 := (s * d.val) % 5
          let b1 := (s * (5 - b.val)) % 5
          let c1 := (s * (5 - c.val)) % 5
          let d1 := (s * a.val) % 5
          let s2 := if (a1 * d1 + 25 - b1 * c1) % 5 = 1 then 1 else 4
          (s2 * d1) % 5 = a.val ∧ (s2 * (5 - b1)) % 5 = b.val ∧
          (s2 * (5 - c1)) % 5 = c.val ∧ (s2 * a1) % 5 = d.val ∧
          (a.val * a1 + b.val * c1) % 5 = 1 ∧ (a.val * b1 + b.val * d1) % 5 = 0 ∧
          (c.val * a1 + d.val * c1) % 5 = 0 ∧ (c.val * b1 + d.val * d1) % 5 = 1 := by
        decide
      have hl := hlin a b c d hdet
      rcases hl with ⟨ha2, hb2, hc2, hd2, hM11, hM12, hM21, hM22⟩
      have hdropGen : ∀ (x y A1 B1 C1 D1 u1 u2 : Nat),
          (4 * (x * (4 * (A1 * u1 + B1 * u2) % 5) + y * (4 * (C1 * u1 + D1 * u2) % 5))) % 5 =
          (16 * ((x * A1 + y * C1) * u1 + (x * B1 + y * D1) * u2)) % 5 := by
        intro x y A1 B1 C1 D1 u1 u2
        have h1 : (4 * (x * (4 * (A1 * u1 + B1 * u2) % 5) + y * (4 * (C1 * u1 + D1 * u2) % 5))) % 5 =
                  (4 * (x * (4 * (A1 * u1 + B1 * u2)) + y * (4 * (C1 * u1 + D1 * u2)))) % 5 := by
          rw [Nat.mul_mod 4, Nat.add_mod (x * _), Nat.mul_mod x (_ % 5), Nat.mod_mod,
              ← Nat.mul_mod x, Nat.mul_mod y (_ % 5), Nat.mod_mod, ← Nat.mul_mod y,
              ← Nat.add_mod (x * _), ← Nat.mul_mod 4]
        rw [h1]; congr 1
        have hmul4 : ∀ p q r : Nat, 4 * (p * (4 * (q * r))) = 16 * (p * q * r) := by
          intro p q r
          calc 4 * (p * (4 * (q * r))) = (4 * p) * (4 * (q * r)) := (Nat.mul_assoc 4 p _).symm
            _ = (p * 4) * (4 * (q * r)) := by rw [Nat.mul_comm 4 p]
            _ = p * (4 * (4 * (q * r))) := Nat.mul_assoc p 4 _
            _ = p * ((4 * 4) * (q * r)) := by rw [Nat.mul_assoc 4 4]
            _ = 16 * (p * (q * r)) := by rw [Nat.mul_comm p (16 * (q * r)), Nat.mul_assoc 16, Nat.mul_comm (q * r) p]
            _ = 16 * (p * q * r) := by rw [Nat.mul_assoc p q r]
        rw [Nat.mul_add 4, Nat.mul_add 4 (A1 * u1), Nat.mul_add 4 (C1 * u1),
            Nat.mul_add x, Nat.mul_add y, Nat.mul_add 4, Nat.mul_add 4,
            Nat.mul_add 16, Nat.add_mul, Nat.add_mul, Nat.mul_add 16, Nat.mul_add 16,
            hmul4 x A1 u1, hmul4 x B1 u2, hmul4 y C1 u1, hmul4 y D1 u2]
        omega
      refine ⟨ha2, hb2, hc2, hd2, ?_, ?_⟩
      · rw [ha2, hb2, hdropGen, Nat.mul_mod 16, Nat.add_mod, Nat.mul_mod (a.val * _ + _), hM11,
            Nat.mul_mod (a.val * _ + _), hM12]
        simp [Nat.mod_eq_of_lt tq.isLt]
      · rw [hc2, hd2, hdropGen, Nat.mul_mod 16, Nat.add_mod, Nat.mul_mod (c.val * _ + _), hM21,
            Nat.mul_mod (c.val * _ + _), hM22]
        simp [Nat.mod_eq_of_lt tr.isLt]
    have h := hchk g.a g.b g.c g.d g.tq g.tr v.1 v.2 g.det_pm1
    rcases h with ⟨ha2, hb2, hc2, hd2, htq2, htr2⟩
    have ha' : (affMap5_inv (affMap5_inv g)).a.val = g.a.val := ha2
    have hb' : (affMap5_inv (affMap5_inv g)).b.val = g.b.val := hb2
    have hc' : (affMap5_inv (affMap5_inv g)).c.val = g.c.val := hc2
    have hd' : (affMap5_inv (affMap5_inv g)).d.val = g.d.val := hd2
    have htq' : (affMap5_inv (affMap5_inv g)).tq.val = g.tq.val := htq2
    have htr' : (affMap5_inv (affMap5_inv g)).tr.val = g.tr.val := htr2
    apply Prod.ext <;> apply Fin.ext <;> dsimp only [AffMap.apply]
    · rw [ha', hb', htq']
    · rw [hc', hd', htr']
  rw [← hinv_inv ((affMap5_inv g).apply (by omega) u)]
  exact affMap5_inv_left (affMap5_inv g) u

/-- Any `g : AffMap 5` preserves `cardAG` of subsets of `AG(2, 5)`. -/
private theorem affMap5_cardAG (g : AffMap 5) (B : Pt 5 → Bool) :
    cardAG (fun u => B (g.apply (by omega) u)) = cardAG B := by
  let gInv := affMap5_inv g
  let allPts : List (Pt 5) :=
    (List.finRange 5).flatMap (fun q => (List.finRange 5).map (fun r => (q, r)))
  have hcard_eq : ∀ S : Pt 5 → Bool,
      cardAG S = (allPts.filter S).length := by
    intro S
    have hlen : ∀ (L : List (Fin 5)),
        L.foldl (fun a q => a + ((List.finRange 5).filter fun r => S (q, r)).length) 0 =
        ((L.flatMap (fun q => (List.finRange 5).map (fun r => (q, r)))).filter S).length := by
      intro L
      have hacc : ∀ (acc : Nat),
          L.foldl (fun a q => a + ((List.finRange 5).filter fun r => S (q, r)).length) acc =
          acc + ((L.flatMap (fun q => (List.finRange 5).map (fun r => (q, r)))).filter S).length := by
        induction L with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons, List.flatMap_cons, List.filter_append, List.length_append, ih]
          have hmap : (((List.finRange 5).map (fun r => (x, r))).filter S).length =
              ((List.finRange 5).filter fun r => S (x, r)).length := by
            rw [List.filter_map, List.length_map]; rfl
          rw [hmap]; omega
      simpa using hacc 0
    exact hlen (List.finRange 5)
  rw [hcard_eq, hcard_eq]
  -- Bijection on `allPts`: `(allPts.filter (B ∘ g)).length = (allPts.filter B).length` via `Nodup` subset!
  have hall_mem : ∀ u : Pt 5, u ∈ allPts := by
    intro ⟨q, r⟩
    exact List.mem_flatMap.mpr ⟨q, List.mem_finRange q, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩
  have hall_nodup : allPts.Nodup := by decide
  have hle : ∀ (f fInv : Pt 5 → Pt 5) (S1 S2 : Pt 5 → Bool),
      (∀ u, fInv (f u) = u) → (∀ u, S1 u = S2 (f u)) →
      (allPts.filter S1).length ≤ (allPts.filter S2).length := by
    intro f fInv S1 S2 hfi hS
    have hnd1 : (allPts.filter S1).Nodup := hall_nodup.filter S1
    have hnd_map : ((allPts.filter S1).map f).Nodup := by
      have hnodup_map : ∀ (L : List (Pt 5)), L.Nodup → (L.map f).Nodup := by
        intro L
        induction L with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
          have : y = x := by have := congrArg fInv hyx; rwa [hfi, hfi] at this
          exact hnd.1 (this ▸ hy)
      exact hnodup_map _ hnd1
    have hsub : ∀ v ∈ (allPts.filter S1).map f, v ∈ allPts.filter S2 := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      rw [List.mem_filter] at hu ⊢
      exact ⟨hall_mem (f u), by rw [← hS u]; exact hu.2⟩
    -- Standard pigeonhole: `L1.Nodup → L1 ⊆ L2 → L1.length ≤ L2.length`
    have hlen_le : ∀ (L1 L2 : List (Pt 5)), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
      intro L1
      induction L1 with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro L2 hnd hsub'
        rw [List.nodup_cons] at hnd
        have ha : a ∈ L2 := hsub' a List.mem_cons_self
        have hsub2 : ∀ x ∈ as, x ∈ L2.erase a := by
          intro x hx
          have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub' x (List.mem_cons_of_mem a hx))
        have hle' := ih (L2.erase a) hnd.2 hsub2
        have herase : (L2.erase a).length + 1 = L2.length := by
          rw [List.length_erase_of_mem ha]
          have : 0 < L2.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]; omega
    calc (allPts.filter S1).length = ((allPts.filter S1).map f).length := (List.length_map _).symm
      _ ≤ (allPts.filter S2).length := hlen_le _ _ hnd_map hsub
  have h1 := hle (g.apply (by omega)) (gInv.apply (by omega)) (fun u => B (g.apply (by omega) u)) B
    (affMap5_inv_left g) (fun _ => rfl)
  have h2 := hle (gInv.apply (by omega)) (g.apply (by omega)) B (fun u => B (g.apply (by omega) u))
    (affMap5_inv_right g) (fun u => by dsimp [gInv]; rw [affMap5_inv_right g u])
  omega

/-- Image of an affine line `ℓ` in `AG(2, 5)` under `g : AffMap 5` is again an affine line. -/
private def affMap5_image_line (g : AffMap 5) (ℓ : AffineLine 5) : AffineLine 5 :=
  match ℓ with
  | .vert x0 =>
    if g.b.val = 0 then
      AffineLine.vert ⟨(g.a.val * x0.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩
    else
      let invb := modInv 5 g.b.val
      let m := (g.d.val * invb) % 5
      let q0 := (g.a.val * x0.val + g.tq.val) % 5
      let r0 := (g.c.val * x0.val + g.tr.val) % 5
      AffineLine.slope ⟨m, Nat.mod_lt _ (by omega)⟩
        ⟨(r0 + 25 - m * q0) % 5, Nat.mod_lt _ (by omega)⟩
  | .slope a0 b0 =>
    let dx := (g.a.val + g.b.val * a0.val) % 5
    let dy := (g.c.val + g.d.val * a0.val) % 5
    let q0 := (g.b.val * b0.val + g.tq.val) % 5
    let r0 := (g.d.val * b0.val + g.tr.val) % 5
    if dx = 0 then
      AffineLine.vert ⟨q0, Nat.mod_lt _ (by omega)⟩
    else
      let invdx := modInv 5 dx
      let m := (dy * invdx) % 5
      AffineLine.slope ⟨m, Nat.mod_lt _ (by omega)⟩
        ⟨(r0 + 25 - m * q0) % 5, Nat.mod_lt _ (by omega)⟩

private theorem affMap5_image_line_mem (g : AffMap 5) (ℓ : AffineLine 5) (u : Pt 5) :
    (affMap5_image_line g ℓ).mem (g.apply (by omega) u) ↔ ℓ.mem u := by
  -- Check linear invariance over `F_5` by decoupling shift `(tq, tr)`!
  -- Actually `g` has only 625 linear parts and `ℓ` has 6 directions, wait: check for `(a,b,c,d)` and `dir`!
  -- Even simpler: prove directly in `Int` mod 5 (zero case split)!
  have hinv5 : ∀ x : Nat, 0 < x → x < 5 → (x * modInv 5 x) % 5 = 1 :=
    fun x hx0 hx5 => (modInv_spec oddPrime_five hx0 hx5).2
  have hmod25 : ∀ x y : Nat, y ≤ 25 →
      (((x + 25 - y) % 5 : Nat) : Int) = ((x : Int) - (y : Int)) % 5 := by
    intro x y hy
    have : ((x + 25 - y : Nat) : Int) = (x : Int) - (y : Int) + 5 * 5 := by omega
    rw [Int.natCast_emod]; change ((x + 25 - y : Nat) : Int) % 5 = _
    rw [this, Int.add_mul_emod_self_left]
  cases ℓ with
  | vert x0 =>
    dsimp [affMap5_image_line, AffineLine.mem, AffMap.apply]
    by_cases hb0 : g.b.val = 0
    · simp only [hb0, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      have ha_pos : 0 < g.a.val := by
        have hdet := g.det_pm1
        by_cases ha0 : g.a.val = 0
        · rw [ha0, hb0] at hdet; simp at hdet
        · omega
      constructor
      · intro h
        have h1 : (g.a.val * u.1.val + g.tq.val) % 5 = (g.a.val * x0.val + g.tq.val) % 5 := congrArg Fin.val h
        have h2 : (g.a.val * u.1.val) % 5 = (g.a.val * x0.val) % 5 := by
          have hz : ((g.a.val * u.1.val + g.tq.val : Nat) : Int) % 5 = ((g.a.val * x0.val + g.tq.val : Nat) : Int) % 5 := by
            have := congrArg (fun n : Nat => (n : Int)) h1
            rw [Int.natCast_emod, Int.natCast_emod] at this; exact this
          have hsub : (((g.a.val * u.1.val : Nat) : Int) - ((g.a.val * x0.val : Nat) : Int)) % 5 = 0 := by omega
          have hlt1 := Nat.mod_lt (g.a.val * u.1.val) (by omega : 0 < 5)
          have hlt2 := Nat.mod_lt (g.a.val * x0.val) (by omega : 0 < 5)
          omega
        exact mod_mul_inj_of_prime oddPrime_five ha_pos g.a.isLt u.1 x0 h2
      · intro h; subst h; rfl
    · simp only [hb0, ↓reduceIte]
      have hb_pos : 0 < g.b.val := by omega
      have hbi := hinv5 g.b.val hb_pos g.b.isLt
      let invb := modInv 5 g.b.val
      let m := (g.d.val * invb) % 5
      let q0 := (g.a.val * x0.val + g.tq.val) % 5
      let r0 := (g.c.val * x0.val + g.tr.val) % 5
      have hmq_le : m * q0 ≤ 25 := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
      have hdiff_z :
          ((((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 : Nat) : Int) -
           (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 : Nat) : Int)) % 5 =
          ((-(invb : Int)) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val) * ((u.1.val : Int) - x0.val)) % 5 := by
        rw [Int.sub_emod, Int.natCast_emod, Int.natCast_emod]
        change ((((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val : Nat) : Int) % 5) % 5 -
                (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5 : Nat) : Int) % 5) % 5) % 5 = _
        rw [Int.emod_emod, Int.emod_emod]
        have hR : (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5 : Nat) : Int)) % 5 =
                  (((g.d.val : Int) * invb) * ((g.a.val : Int) * u.1.val + g.b.val * u.2.val - g.a.val * x0.val) +
                   ((g.c.val : Int) * x0.val + g.tr.val)) % 5 := by
          rw [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, hmod25 r0 (m * q0) hmq_le]
          simp only [Int.natCast_mul]
          change (((m : Int) * (((g.a.val : Int) * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) +
                   ((r0 : Int) - (m : Int) * q0) % 5) % 5) = _
          rw [Int.add_emod, Int.mul_emod (m : Int), Int.emod_emod, Int.emod_emod]
          have hm : (m : Int) = ((g.d.val : Int) * invb) % 5 := rfl
          have hq0 : (q0 : Int) = ((g.a.val : Int) * x0.val + g.tq.val) % 5 := rfl
          have hr0 : (r0 : Int) = ((g.c.val : Int) * x0.val + g.tr.val) % 5 := rfl
          rw [hm, hq0, hr0, Int.emod_emod, ← Int.mul_emod ((g.d.val : Int) * invb),
              Int.sub_emod (_ % 5), Int.emod_emod, Int.mul_emod (_ % 5), Int.emod_emod, Int.emod_emod,
              ← Int.mul_emod ((g.d.val : Int) * invb), ← Int.sub_emod, ← Int.add_emod]
          congr 1
          rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]; omega
        rw [hR, ← Int.sub_emod]
        have hbi_z : ((g.b.val : Int) * invb) % 5 = 1 := by
          have := congrArg (fun n : Nat => (n : Int)) hbi
          rw [Int.natCast_emod, Int.natCast_mul] at this; exact this
        have halg : ((g.c.val : Int) * u.1.val + g.d.val * u.2.val + g.tr.val) -
                    ((g.d.val : Int) * invb * ((g.a.val : Int) * u.1.val + g.b.val * u.2.val - g.a.val * x0.val) +
                     ((g.c.val : Int) * x0.val + g.tr.val)) =
                    ((g.c.val : Int) - (g.d.val : Int) * invb * g.a.val) * ((u.1.val : Int) - x0.val) +
                    (g.d.val : Int) * u.2.val * (1 - (g.b.val : Int) * invb) := by
          let A : Int := g.a.val; let B : Int := g.b.val; let C : Int := g.c.val; let D : Int := g.d.val
          let I : Int := invb; let Q : Int := u.1.val; let R : Int := u.2.val; let X : Int := x0.val
          change (C * Q + D * R + g.tr.val) - (D * I * (A * Q + B * R - A * X) + (C * X + g.tr.val)) =
                 (C - D * I * A) * (Q - X) + D * R * (1 - B * I)
          rw [Int.mul_sub (D * I), Int.mul_add (D * I), Int.sub_mul, Int.mul_sub C, Int.mul_sub (D * I * A),
              Int.mul_sub (D * R), Int.mul_one]
          have t1 : D * I * (B * R) = D * R * (B * I) := by
            rw [Int.mul_assoc D I, ← Int.mul_assoc I B R, Int.mul_comm I B,
                Int.mul_comm (B * I) R, ← Int.mul_assoc D R (B * I)]
          have t2 : D * I * (A * Q) = D * I * A * Q := (Int.mul_assoc _ _ _).symm
          have t3 : D * I * (A * X) = D * I * A * X := (Int.mul_assoc _ _ _).symm
          rw [t1, t2, t3]; omega
        simp only [Int.natCast_add, Int.natCast_mul]
        change (((g.c.val : Int) * u.1.val + g.d.val * u.2.val + g.tr.val) -
                ((g.d.val : Int) * invb * ((g.a.val : Int) * u.1.val + g.b.val * u.2.val - g.a.val * x0.val) +
                 ((g.c.val : Int) * x0.val + g.tr.val))) % 5 = _
        rw [halg, Int.add_emod, Int.mul_emod ((g.d.val : Int) * u.2.val),
            Int.sub_emod (1 : Int), hbi_z, show (1 % 5 - 1 : Int) % 5 = 0 by rfl, Int.mul_zero, Int.zero_emod,
            Int.add_zero, Int.emod_emod]
        have hcoeff : ((g.c.val : Int) - (g.d.val : Int) * invb * g.a.val) % 5 =
                      ((-(invb : Int)) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val)) % 5 := by
          have : (g.c.val : Int) - (g.d.val : Int) * invb * g.a.val -
                 (-(invb : Int)) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val) =
                 (g.c.val : Int) * (1 - (g.b.val : Int) * invb) := by
            rw [Int.neg_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
            have t1 : (g.d.val : Int) * invb * g.a.val = invb * (g.a.val * g.d.val) := by
              rw [Int.mul_comm (g.d.val : Int) invb, Int.mul_assoc, Int.mul_comm (g.d.val : Int) g.a.val]
            have t2 : (invb : Int) * (g.b.val * g.c.val) = g.c.val * (g.b.val * invb) := by
              rw [Int.mul_comm (g.b.val : Int) g.c.val, ← Int.mul_assoc, Int.mul_comm (invb : Int) g.c.val,
                  Int.mul_assoc, Int.mul_comm (invb : Int) g.b.val]
            rw [t1, t2]; omega
          have h0 : ((g.c.val : Int) * (1 - (g.b.val : Int) * invb)) % 5 = 0 := by
            rw [Int.mul_emod, Int.sub_emod, hbi_z]; rfl
          omega
        rw [Int.mul_emod, hcoeff, ← Int.mul_emod]
      have hdet_nz : (((g.a.val : Int) * g.d.val - g.b.val * g.c.val) % 5 = 1) ∨
                     (((g.a.val : Int) * g.d.val - g.b.val * g.c.val) % 5 = 4) := by
        have hbc : g.b.val * g.c.val ≤ 25 := Nat.mul_le_mul (Nat.le_of_lt g.b.isLt) (Nat.le_of_lt g.c.isLt)
        rcases g.det_pm1 with h | h
        · left; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod25 _ _ hbc, h]; rfl
        · right; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod25 _ _ hbc, h]; rfl
      have hinvb_lt : 0 < invb ∧ invb < 5 := by
        have hsp := modInv_spec oddPrime_five hb_pos g.b.isLt
        refine ⟨?_, hsp.1⟩
        by_cases h0 : invb = 0
        · change (g.b.val * invb) % 5 = 1 at hbi; rw [h0] at hbi; simp at hbi
        · omega
      constructor
      · intro h
        have hz : (((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 : Nat) : Int) -
                  (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 : Nat) : Int) = 0 := by
          have h' : (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 =
                    (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 := h
          rw [h']; omega
        rw [hz, Int.zero_emod] at hdiff_z
        have hnz : ((-(invb : Int)) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val)) % 5 ≠ 0 := by
          rw [Int.mul_emod]
          rcases hdet_nz with h1 | h1 <;> rw [h1] <;> omega
        have hu1 : ((u.1.val : Int) - x0.val) % 5 = 0 := by
          have hprime5 : ∀ (k y : Int), k % 5 ≠ 0 → 0 ≤ y → y < 5 → (k * y) % 5 = 0 → y = 0 := by
            intro k y hk0 hy0 hy5 hky
            rw [Int.mul_emod] at hky
            have : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
            rcases this with h | h | h | h <;> rw [h] at hky <;> omega
          exact hprime5 ((-(invb : Int)) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val))
            (((u.1.val : Int) - x0.val) % 5) hnz (by omega) (by omega)
            (by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; exact hdiff_z.symm)
        apply Fin.ext
        have hu_lt := u.1.isLt; have hx_lt := x0.isLt; omega
      · intro h; subst h
        have h0 : ((u.1.val : Int) - u.1.val) = 0 := by omega
        rw [h0, Int.mul_zero, Int.zero_emod] at hdiff_z
        have hlt1 := Nat.mod_lt (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) (by omega : 0 < 5)
        have hlt2 := Nat.mod_lt (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) (by omega : 0 < 5)
        change (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 =
               (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5
        omega
  | slope a0 b0 =>
    dsimp [affMap5_image_line, AffineLine.mem, AffMap.apply]
    let dx := (g.a.val + g.b.val * a0.val) % 5
    let dy := (g.c.val + g.d.val * a0.val) % 5
    let q0 := (g.b.val * b0.val + g.tq.val) % 5
    let r0 := (g.d.val * b0.val + g.tr.val) % 5
    have hdet_nz : (((g.a.val : Int) * g.d.val - g.b.val * g.c.val) % 5 = 1) ∨
                   (((g.a.val : Int) * g.d.val - g.b.val * g.c.val) % 5 = 4) := by
      have hbc : g.b.val * g.c.val ≤ 25 := Nat.mul_le_mul (Nat.le_of_lt g.b.isLt) (Nat.le_of_lt g.c.isLt)
      rcases g.det_pm1 with h | h
      · left; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod25 _ _ hbc, h]; rfl
      · right; rw [← Int.natCast_mul, ← Int.natCast_mul, ← hmod25 _ _ hbc, h]; rfl
    have hprime5 : ∀ (k : Int) (y : Int), k % 5 ≠ 0 → 0 ≤ y → y < 5 → (k * y) % 5 = 0 → y = 0 := by
      intro k y hk0 hy0 hy5 hky
      rw [Int.mul_emod] at hky
      have : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      rcases this with h | h | h | h <;> rw [h] at hky <;> omega
    by_cases hdx0 : dx = 0
    · have hdx0' : (g.a.val + g.b.val * a0.val) % 5 = 0 := hdx0
      simp only [hdx0', ↓reduceIte]
      have hb_nz : (g.b.val : Int) % 5 ≠ 0 := by
        intro hb0
        have hb0' : g.b.val = 0 := by have := g.b.isLt; omega
        have ha0' : g.a.val = 0 := by rw [hb0'] at hdx0'; have := g.a.isLt; omega
        rw [ha0', hb0'] at hdet_nz; simp at hdet_nz
      have hdx_z : ((g.a.val : Int) + g.b.val * a0.val) % 5 = 0 := by
        have := congrArg (fun n : Nat => (n : Int)) hdx0'
        rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at this; exact this
      have hdiff : ((((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5 : Nat) : Int) - (q0 : Int)) % 5 =
                   ((g.b.val : Int) * ((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat))) % 5 := by
        have hq0z : (q0 : Int) = ((g.b.val : Int) * b0.val + g.tq.val) % 5 := rfl
        rw [hq0z, Int.sub_emod, Int.natCast_emod]
        change ((((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val : Nat) : Int) % 5) % 5 -
                (((g.b.val : Int) * b0.val + g.tq.val) % 5) % 5) % 5 = _
        rw [Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
        simp only [Int.natCast_add, Int.natCast_mul]
        have hsub : ((g.a.val : Int) * u.1.val + g.b.val * u.2.val + g.tq.val) -
                    ((g.b.val : Int) * b0.val + g.tq.val) =
                    ((g.a.val : Int) + g.b.val * a0.val) * u.1.val +
                    (g.b.val : Int) * ((u.2.val : Int) - (a0.val * u.1.val + b0.val)) := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
        change (((g.a.val : Int) * u.1.val + g.b.val * u.2.val + g.tq.val) -
                ((g.b.val : Int) * b0.val + g.tq.val)) % 5 = _
        rw [hsub, Int.add_emod, Int.mul_emod ((g.a.val : Int) + _), hdx_z, Int.zero_mul, Int.zero_emod,
            Int.zero_add, Int.emod_emod]
        rw [Int.mul_emod (g.b.val : Int), Int.sub_emod (u.2.val : Int),
            Int.mul_emod (g.b.val : Int) ((u.2.val : Int) - _), Int.sub_emod (u.2.val : Int),
            Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
        change _ = ((g.b.val : Int) % 5 * (((u.2.val : Int) % 5 - (((a0.val : Int) * u.1.val + b0.val) % 5) % 5) % 5)) % 5
        rw [Int.emod_emod]
      constructor
      · intro h
        have hv : (g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5 = q0 := congrArg Fin.val h
        have hz : ((((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5 : Nat) : Int) - (q0 : Int)) % 5 = 0 := by
          rw [hv]; simp
        rw [hz] at hdiff
        have h0 := hprime5 (g.b.val : Int) (((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat)) % 5)
          hb_nz (by omega) (by omega) (by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; exact hdiff.symm)
        have hu2 := u.2.isLt; have hm5 := Nat.mod_lt (a0.val * u.1.val + b0.val) (by omega : 0 < 5)
        omega
      · intro hu
        apply Fin.ext; dsimp only
        have hz : ((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat)) = 0 := by omega
        rw [hz, Int.mul_zero, Int.zero_emod] at hdiff
        have hlt1 := Nat.mod_lt (g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) (by omega : 0 < 5)
        have hlt2 : q0 < 5 := Nat.mod_lt _ (by omega)
        change (g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5 = q0
        omega
    · have hdx0' : (g.a.val + g.b.val * a0.val) % 5 ≠ 0 := hdx0
      simp only [hdx0', ↓reduceIte]
      have hdx_pos : 0 < dx := by omega
      have hdx_lt : dx < 5 := Nat.mod_lt _ (by omega)
      have hdxi := hinv5 dx hdx_pos hdx_lt
      let invdx := modInv 5 dx
      let m := (dy * invdx) % 5
      have hmq_le : m * q0 ≤ 25 := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by omega))) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
      have hdxi_z : (((g.a.val : Int) + g.b.val * a0.val) * invdx) % 5 = 1 := by
        have hdxz : (dx : Int) = ((g.a.val : Int) + g.b.val * a0.val) % 5 := rfl
        have : ((dx : Int) * invdx) % 5 = 1 := by
          have h := congrArg (fun n : Nat => (n : Int)) hdxi
          rw [Int.natCast_emod, Int.natCast_mul] at h; exact h
        rw [hdxz, Int.mul_emod (_ % 5), Int.emod_emod, ← Int.mul_emod] at this
        exact this
      have hdiff_z :
          ((((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 : Nat) : Int) -
           (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 : Nat) : Int)) % 5 =
          ((invdx : Int) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val) *
            ((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat))) % 5 := by
        rw [Int.sub_emod, Int.natCast_emod, Int.natCast_emod]
        change ((((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val : Nat) : Int) % 5) % 5 -
                (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5 : Nat) : Int) % 5) % 5) % 5 = _
        rw [Int.emod_emod, Int.emod_emod]
        have hR : (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5 : Nat) : Int)) % 5 =
                  ((((g.c.val : Int) + g.d.val * a0.val) * invdx) *
                    ((g.a.val : Int) * u.1.val + g.b.val * u.2.val - g.b.val * b0.val) +
                   ((g.d.val : Int) * b0.val + g.tr.val)) % 5 := by
          rw [Int.natCast_add, Int.natCast_mul, Int.natCast_emod, hmod25 r0 (m * q0) hmq_le]
          simp only [Int.natCast_mul]
          change (((m : Int) * (((g.a.val : Int) * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) +
                   ((r0 : Int) - (m : Int) * q0) % 5) % 5) = _
          rw [Int.add_emod, Int.mul_emod (m : Int), Int.emod_emod, Int.emod_emod]
          have hm : (m : Int) = (((g.c.val : Int) + g.d.val * a0.val) * invdx) % 5 := by
            change ((((g.c.val : Int) + g.d.val * a0.val) % 5) * invdx) % 5 = _
            rw [Int.mul_emod (_ % 5), Int.emod_emod, ← Int.mul_emod]
          have hq0z : (q0 : Int) = ((g.b.val : Int) * b0.val + g.tq.val) % 5 := rfl
          have hr0z : (r0 : Int) = ((g.d.val : Int) * b0.val + g.tr.val) % 5 := rfl
          rw [hm, hq0z, hr0z, Int.emod_emod, ← Int.mul_emod (((g.c.val : Int) + g.d.val * a0.val) * invdx),
              Int.sub_emod (_ % 5), Int.emod_emod, Int.mul_emod (_ % 5), Int.emod_emod, Int.emod_emod,
              ← Int.mul_emod (((g.c.val : Int) + g.d.val * a0.val) * invdx), ← Int.sub_emod, ← Int.add_emod]
          congr 1
          rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]; omega
        rw [hR, ← Int.sub_emod]
        simp only [Int.natCast_add, Int.natCast_mul]
        let A : Int := g.a.val; let B : Int := g.b.val; let C : Int := g.c.val; let D : Int := g.d.val
        let I : Int := invdx; let A0 : Int := a0.val; let B0 : Int := b0.val
        let Q : Int := u.1.val; let R : Int := u.2.val
        let δ : Int := R - (A0 * Q + B0)
        change ((C * Q + D * R + g.tr.val) - (((C + D * A0) * I) * (A * Q + B * R - B * B0) + (D * B0 + g.tr.val))) % 5 = _
        have hsplit : (C * Q + D * R + g.tr.val) - (((C + D * A0) * I) * (A * Q + B * R - B * B0) + (D * B0 + g.tr.val)) =
                      ((C + D * A0) * Q + D * δ) * (1 - (A + B * A0) * I) + I * (A * D - B * C) * δ := by
          have h1 : A * Q + B * R - B * B0 = (A + B * A0) * Q + B * δ := by
            dsimp [δ]; rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
          have h2 : (C * Q + D * R + g.tr.val) - (D * B0 + g.tr.val) = (C + D * A0) * Q + D * δ := by
            dsimp [δ]; rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
          have h3 : (C + D * A0) * I * ((A + B * A0) * Q + B * δ) =
                    (C + D * A0) * Q * ((A + B * A0) * I) + D * δ * ((A + B * A0) * I) - I * (A * D - B * C) * δ := by
            rw [Int.mul_add ((C + D * A0) * I)]
            have t1 : (C + D * A0) * I * ((A + B * A0) * Q) = (C + D * A0) * Q * ((A + B * A0) * I) := by
              rw [Int.mul_assoc (C + D * A0) I, ← Int.mul_assoc I (A + B * A0) Q, Int.mul_comm I (A + B * A0),
                  Int.mul_comm ((A + B * A0) * I) Q, ← Int.mul_assoc]
            have t2 : (C + D * A0) * I * (B * δ) = D * δ * ((A + B * A0) * I) - I * (A * D - B * C) * δ := by
              have eA : (C + D * A0) * I * (B * δ) = (C * B + D * A0 * B) * (I * δ) := by
                rw [Int.mul_assoc (C + D * A0) I (B * δ), ← Int.mul_assoc I B δ, Int.mul_comm I B,
                    Int.mul_assoc B I δ, ← Int.mul_assoc (C + D * A0) B (I * δ), Int.add_mul]
              have eB : D * δ * ((A + B * A0) * I) = (D * A + D * B * A0) * (I * δ) := by
                rw [Int.mul_comm D δ, Int.mul_assoc δ D, ← Int.mul_assoc D (A + B * A0) I,
                    Int.mul_comm δ, Int.mul_assoc (D * (A + B * A0)) I δ, Int.mul_add, Int.mul_assoc D B A0]
              have eC : I * (A * D - B * C) * δ = (A * D - B * C) * (I * δ) := by
                rw [Int.mul_comm I, Int.mul_assoc]
              rw [eA, eB, eC, ← Int.sub_mul]
              congr 1
              rw [Int.mul_comm C B, Int.mul_comm A D, Int.mul_assoc D A0 B, Int.mul_comm A0 B, ← Int.mul_assoc D B A0]
              omega
            rw [t1, t2]; omega
          have hsub0 : (C * Q + D * R + g.tr.val) - (((C + D * A0) * I) * (A * Q + B * R - B * B0) + (D * B0 + g.tr.val)) =
                       ((C * Q + D * R + g.tr.val) - (D * B0 + g.tr.val)) - ((C + D * A0) * I) * (A * Q + B * R - B * B0) := by omega
          rw [hsub0, h1, h2, h3, Int.mul_sub ((C + D * A0) * Q + D * δ), Int.mul_one,
              Int.add_mul ((C + D * A0) * Q) (D * δ) ((A + B * A0) * I)]
          omega
        rw [hsplit, Int.add_emod, Int.mul_emod ((C + D * A0) * Q + D * δ), Int.sub_emod (1 : Int), hdxi_z,
            show (1 % 5 - 1 : Int) % 5 = 0 by rfl, Int.mul_zero, Int.zero_emod, Int.zero_add, Int.emod_emod]
        dsimp [δ]
        rw [Int.mul_emod (I * (A * D - B * C)), Int.sub_emod R,
            Int.mul_emod (I * (A * D - B * C)) (R - _), Int.sub_emod R]
        change _ = (((I * (A * D - B * C)) % 5) * ((R % 5 - (((A0 * Q + B0) % 5) % 5)) % 5)) % 5
        rw [Int.emod_emod]
      have hinvdx_lt : 0 < invdx ∧ invdx < 5 := by
        have hsp := modInv_spec oddPrime_five hdx_pos hdx_lt
        refine ⟨?_, hsp.1⟩
        by_cases h0 : invdx = 0
        · change (dx * invdx) % 5 = 1 at hdxi; rw [h0] at hdxi; simp at hdxi
        · omega
      have hnz : ((invdx : Int) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val)) % 5 ≠ 0 := by
        rw [Int.mul_emod]
        rcases hdet_nz with h1 | h1 <;> rw [h1] <;> omega
      constructor
      · intro h
        have hz : (((g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 : Nat) : Int) -
                  (((m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 : Nat) : Int) = 0 := by
          have h' : (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 =
                    (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5 := h
          rw [h']; omega
        rw [hz, Int.zero_emod] at hdiff_z
        have h0 := hprime5 ((invdx : Int) * ((g.a.val : Int) * g.d.val - g.b.val * g.c.val))
          (((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat)) % 5)
          hnz (by omega) (by omega)
          (by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; exact hdiff_z.symm)
        have hu2 := u.2.isLt; have hm5 := Nat.mod_lt (a0.val * u.1.val + b0.val) (by omega : 0 < 5)
        omega
      · intro hu
        have hz : ((u.2.val : Int) - ((a0.val * u.1.val + b0.val) % 5 : Nat)) = 0 := by omega
        rw [hz, Int.mul_zero, Int.zero_emod] at hdiff_z
        have hlt1 := Nat.mod_lt (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) (by omega : 0 < 5)
        have hlt2 := Nat.mod_lt (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) (by omega : 0 < 5)
        change (g.c.val * u.1.val + g.d.val * u.2.val + g.tr.val) % 5 =
               (m * ((g.a.val * u.1.val + g.b.val * u.2.val + g.tq.val) % 5) + (r0 + 25 - m * q0) % 5) % 5
        omega

/-- Pullback under `g : AffMap 5` preserves `IsBlockingSet 5`. -/
private theorem affMap5_isBlocking (g : AffMap 5) (B : Pt 5 → Bool) (hB : IsBlockingSet 5 B) :
    IsBlockingSet 5 (fun u => B (g.apply (by omega) u)) := by
  intro ℓ
  rcases hB (affMap5_image_line g ℓ) with ⟨v, hv, hBv⟩
  let u := (affMap5_inv g).apply (by omega) v
  refine ⟨u, ?_, ?_⟩
  · have hgu : g.apply (by omega) u = v := affMap5_inv_right g v
    exact (affMap5_image_line_mem g ℓ u).mp (hgu.symm ▸ hv)
  · have hgu : g.apply (by omega) u = v := affMap5_inv_right g v
    change B (g.apply (by omega) u) = true
    rw [hgu]; exact hBv

/-- Pullback under `g : AffMap 5` preserves absence of full 5-point lines. -/
private theorem affMap5_noFullLine (g : AffMap 5) (B : Pt 5 → Bool)
    (hno : ∀ ℓ : AffineLine 5, ¬ ∀ u : Pt 5, ℓ.mem u → B u = true) :
    ∀ ℓ : AffineLine 5, ¬ ∀ u : Pt 5, ℓ.mem u → B (g.apply (by omega) u) = true := by
  intro ℓ hfull
  apply hno (affMap5_image_line g ℓ)
  intro v hv
  let u := (affMap5_inv g).apply (by omega) v
  have hgu : g.apply (by omega) u = v := affMap5_inv_right g v
  have hu : ℓ.mem u := (affMap5_image_line_mem g ℓ u).mp (hgu.symm ▸ hv)
  have := hfull u hu
  rwa [hgu] at this

private def lineMemBool5 (L : AffineLine 5) (u : Pt 5) : Bool :=
  match L with
  | .vert c => u.1.val == c.val
  | .slope a b => u.2.val == (a.val * u.1.val + b.val) % 5

private theorem lineMemBool5_iff (L : AffineLine 5) (u : Pt 5) :
    lineMemBool5 L u = true ↔ L.mem u := by
  cases L with
  | vert c =>
    simp only [lineMemBool5, AffineLine.mem, beq_iff_eq]
    exact ⟨Fin.ext, congrArg Fin.val⟩
  | slope a b =>
    simp only [lineMemBool5, AffineLine.mem, beq_iff_eq]

/-- Pullback preserves `lineCard5`: `lineCard5 (B ∘ g) ℓ = lineCard5 B (affMap5_image_line g ℓ)`. -/
private theorem affMap5_lineCard5 (g : AffMap 5) (B : Pt 5 → Bool) (ℓ : AffineLine 5) :
    lineCard5 (fun u => B (g.apply (by omega) u)) ℓ = lineCard5 B (affMap5_image_line g ℓ) := by
  have hline_card_eq : ∀ (S : Pt 5 → Bool) (L : AffineLine 5),
      lineCard5 S L = cardAG (fun u => S u && lineMemBool5 L u) := by
    intro S L
    rw [lineCard5_eq_sum5, cardAG5_eq_sum25]
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    cases L with
    | vert c =>
      have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
        rcases c with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        (simp [AffineLine.pt, lineMemBool5]; simp [boolNat])
    | slope a b =>
      have hrow : ∀ q : Fin 5,
          boolNat (S (q, 0) && ((0 : Fin 5).val == (a.val * q.val + b.val) % 5)) +
          boolNat (S (q, 1) && ((1 : Fin 5).val == (a.val * q.val + b.val) % 5)) +
          boolNat (S (q, 2) && ((2 : Fin 5).val == (a.val * q.val + b.val) % 5)) +
          boolNat (S (q, 3) && ((3 : Fin 5).val == (a.val * q.val + b.val) % 5)) +
          boolNat (S (q, 4) && ((4 : Fin 5).val == (a.val * q.val + b.val) % 5)) =
          boolNat (S (q, ⟨(a.val * q.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩)) := by
        intro q
        let y : Fin 5 := ⟨(a.val * q.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
        change boolNat (S (q, 0) && ((0 : Fin 5).val == y.val)) +
               boolNat (S (q, 1) && ((1 : Fin 5).val == y.val)) +
               boolNat (S (q, 2) && ((2 : Fin 5).val == y.val)) +
               boolNat (S (q, 3) && ((3 : Fin 5).val == y.val)) +
               boolNat (S (q, 4) && ((4 : Fin 5).val == y.val)) =
               boolNat (S (q, y))
        match y with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
          simp [boolNat]
      dsimp only [lineMemBool5, AffineLine.pt]
      rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
  rw [hline_card_eq, hline_card_eq]
  have heq : (fun u => B (g.apply (by omega) u) && lineMemBool5 ℓ u) =
             (fun u => (fun v => B v && lineMemBool5 (affMap5_image_line g ℓ) v) (g.apply (by omega) u)) := by
    funext u; congr 1
    exact Bool.eq_iff_iff.mpr (by rw [lineMemBool5_iff, lineMemBool5_iff]; exact (affMap5_image_line_mem g ℓ u).symm)
  rw [heq]
  exact affMap5_cardAG g (fun v => B v && lineMemBool5 (affMap5_image_line g ℓ) v)

/-- Explicit `AffMap 5` (with `det = 1`) mapping `P0 ∈ ℓ` to `(0, 0)` and `ℓ` to `{q = 0}`. -/
private def ag25_norm_line_map (ℓ : AffineLine 5) (P0 : Pt 5) : AffMap 5 :=
  match ℓ with
  | .vert c =>
    ⟨1, 0, 0, 1, ⟨(5 - c.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(5 - P0.2.val) % 5, Nat.mod_lt _ (by omega)⟩,
      Or.inl (by decide)⟩
  | .slope a b =>
    ⟨a, 4, 1, 0, b, ⟨(5 - P0.1.val) % 5, Nat.mod_lt _ (by omega)⟩,
      Or.inl (by
        have h : ∀ a : Fin 5, (a.val * 0 + 25 - 4 * 1) % 5 = 1 := by decide
        exact h a)⟩

private theorem ag25_norm_line_map_spec (ℓ : AffineLine 5) (P0 : Pt 5) (hP0 : ℓ.mem P0) :
    let g := ag25_norm_line_map ℓ P0
    g.apply (by omega) P0 = (0, 0) ∧ affMap5_image_line g ℓ = AffineLine.vert 0 := by
  have h10 : ∀ q r : Fin 5, (1 * q.val + 0 * r.val + (5 - q.val) % 5) % 5 = 0 := by decide
  have h01 : ∀ q r : Fin 5, (0 * q.val + 1 * r.val + (5 - r.val) % 5) % 5 = 0 := by decide
  have h1q : ∀ q : Fin 5, (1 * q.val + (5 - q.val) % 5) % 5 = 0 := by decide
  cases ℓ with
  | vert c =>
    dsimp [AffineLine.mem] at hP0
    subst hP0
    dsimp [ag25_norm_line_map, AffMap.apply, affMap5_image_line]
    constructor
    · apply Prod.ext <;> apply Fin.ext <;> dsimp
      · exact h10 P0.1 P0.2
      · exact h01 P0.1 P0.2
    · congr 1; apply Fin.ext; exact h1q P0.1
  | slope a b =>
    dsimp [AffineLine.mem] at hP0
    dsimp [ag25_norm_line_map, AffMap.apply, affMap5_image_line]
    have hdx0 : (a.val + 4 * a.val) % 5 = 0 := by
      have : a.val + 4 * a.val = 5 * a.val := by omega
      rw [this, Nat.mul_mod_right]
    constructor
    · apply Prod.ext <;> apply Fin.ext <;> dsimp
      · rw [hP0, Nat.add_mod (_ + _), Nat.add_mod (a.val * P0.1.val),
            Nat.mul_mod 4 ((a.val * P0.1.val + b.val) % 5), Nat.mod_mod,
            ← Nat.mul_mod 4 (a.val * P0.1.val + b.val), ← Nat.add_mod (a.val * P0.1.val), ← Nat.add_mod]
        have : a.val * P0.1.val + 4 * (a.val * P0.1.val + b.val) + b.val = 5 * (a.val * P0.1.val + b.val) := by omega
        rw [this, Nat.mul_mod_right]
      · exact h10 P0.1 P0.2
    · change (if (a.val + 4 * a.val) % 5 = 0 then AffineLine.vert ⟨(4 * b.val + b.val) % 5, _⟩ else _) = AffineLine.vert 0
      simp only [hdx0, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp
      have : 4 * b.val + b.val = 5 * b.val := by omega
      rw [this, Nat.mul_mod_right]

/-- Pure-kernel `decide` verification: ALL `6 × 4^4 = 1,536` canonical Case B3 configurations
    in `AG(2, 5)` fail `IsBlockingSet 5 ∧ maxLineInter ≤ 3` (each has a line with `0` or `≥ 4` points). -/
private def b3Mem (a b q1 q2 q3 q4 q r : Nat) : Bool :=
  if q == 0 then decide (2 ≤ r)
  else
    (r == 0 && (q == a || q == b)) ||
    (q == q1 && r == q1) ||
    (q == q2 && r == (2 * q2) % 5) ||
    (q == q3 && r == (3 * q3) % 5) ||
    (q == q4 && r == (4 * q4) % 5)

private def lineCount5Aux (mem : Nat → Nat → Bool) (isVert : Bool) (a b : Nat) : Nat :=
  let pt (t : Nat) : Bool := if isVert then mem a t else mem t ((a * t + b) % 5)
  boolNat (pt 0) + boolNat (pt 1) + boolNat (pt 2) + boolNat (pt 3) + boolNat (pt 4)

private def hasBadLineB3 (mem : Nat → Nat → Bool) : Bool :=
  let rec checkVert (c : Nat) : Bool :=
    match c with
    | 0 => false
    | c' + 1 =>
      let k := lineCount5Aux mem true c' 0
      if k == 0 || 4 ≤ k then true else checkVert c'
  if checkVert 5 then true
  else
    let rec checkSlopeA (a : Nat) : Bool :=
      match a with
      | 0 => false
      | a' + 1 =>
        let rec checkB (b : Nat) : Bool :=
          match b with
          | 0 => false
          | b' + 1 =>
            let k := lineCount5Aux mem false a' b'
            if k == 0 || 4 ≤ k then true else checkB b'
        if checkB 5 then true else checkSlopeA a'
    checkSlopeA 5

private theorem allB3Bad_decide :
    ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (Nat × Nat)).all (fun (a, b) =>
      [1,2,3,4].all fun q1 =>
        [1,2,3,4].all fun q2 =>
          [1,2,3,4].all fun q3 =>
            [1,2,3,4].all fun q4 =>
              hasBadLineB3 (b3Mem a b q1 q2 q3 q4)) = true := by decide

/-- Link `lineCount5Aux` back to `lineCard5` so `hasBadLineB3` yields a genuine `AffineLine 5`. -/
private theorem lineCount5Aux_eq_lineCard5 (B : Pt 5 → Bool) (mem : Nat → Nat → Bool)
    (hmem : ∀ q r : Fin 5, B (q, r) = mem q.val r.val) :
    (∀ c : Fin 5, lineCount5Aux mem true c.val 0 = lineCard5 B (AffineLine.vert c)) ∧
    (∀ a b : Fin 5, lineCount5Aux mem false a.val b.val = lineCard5 B (AffineLine.slope a b)) := by
  constructor
  · intro c
    rw [lineCard5_eq_sum5]
    dsimp [lineCount5Aux, AffineLine.pt]
    rw [hmem c 0, hmem c 1, hmem c 2, hmem c 3, hmem c 4]
    rfl
  · intro a b
    rw [lineCard5_eq_sum5]
    dsimp only [lineCount5Aux, AffineLine.pt]
    rw [hmem, hmem, hmem, hmem, hmem]
    rfl

private theorem exists_bad_line_of_hasBadLineB3 (B : Pt 5 → Bool) (mem : Nat → Nat → Bool)
    (hmem : ∀ q r : Fin 5, B (q, r) = mem q.val r.val)
    (hbad : hasBadLineB3 mem = true) :
    ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 0 ∨ 4 ≤ lineCard5 B ℓ := by
  have hlink := lineCount5Aux_eq_lineCard5 B mem hmem
  have hcv : ∀ n (hn : n ≤ 5), hasBadLineB3.checkVert mem n = true →
      ∃ c : Fin 5, lineCard5 B (AffineLine.vert c) = 0 ∨ 4 ≤ lineCard5 B (AffineLine.vert c) := by
    intro n; induction n with
    | zero => intro _ h; simp [hasBadLineB3.checkVert] at h
    | succ n ih =>
      intro hn h
      unfold hasBadLineB3.checkVert at h
      dsimp only at h
      split at h
      · rename_i hcond
        refine ⟨⟨n, hn⟩, ?_⟩
        rw [← hlink.1 ⟨n, hn⟩]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact hcond
      · exact ih (by omega) h
  have hcb : ∀ (a : Fin 5) (n : Nat) (hn : n ≤ 5),
      hasBadLineB3.checkSlopeA.checkB mem a.val n = true →
      ∃ b : Fin 5, lineCard5 B (AffineLine.slope a b) = 0 ∨ 4 ≤ lineCard5 B (AffineLine.slope a b) := by
    intro a n; induction n with
    | zero => intro _ h; simp [hasBadLineB3.checkSlopeA.checkB] at h
    | succ n ih =>
      intro hn h
      unfold hasBadLineB3.checkSlopeA.checkB at h
      dsimp only at h
      split at h
      · rename_i hcond
        refine ⟨⟨n, hn⟩, ?_⟩
        rw [← hlink.2 a ⟨n, hn⟩]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        exact hcond
      · exact ih (by omega) h
  have hca : ∀ n (hn : n ≤ 5), hasBadLineB3.checkSlopeA mem n = true →
      ∃ a b : Fin 5, lineCard5 B (AffineLine.slope a b) = 0 ∨ 4 ≤ lineCard5 B (AffineLine.slope a b) := by
    intro n; induction n with
    | zero => intro _ h; simp [hasBadLineB3.checkSlopeA] at h
    | succ n ih =>
      intro hn h
      unfold hasBadLineB3.checkSlopeA at h
      split at h
      · rename_i hb
        rcases hcb ⟨n, hn⟩ 5 (Nat.le_refl 5) hb with ⟨b, hbb⟩
        exact ⟨⟨n, hn⟩, b, hbb⟩
      · exact ih (by omega) h
  unfold hasBadLineB3 at hbad
  split at hbad
  · rename_i hv
    rcases hcv 5 (Nat.le_refl 5) hv with ⟨c, hc⟩
    exact ⟨AffineLine.vert c, hc⟩
  · rcases hca 5 (Nat.le_refl 5) hbad with ⟨a, b, hab⟩
    exact ⟨AffineLine.slope a b, hab⟩

/-- Canonical Case B4 membership function and exact 40-entry `SL^{±}_2(F_5) ⋉ F_5^2` witness table. -/
private def b4Mem (q1 q2 q3 q4 q r : Nat) : Bool :=
  if q == 0 then decide (r ≠ 0)
  else
    (q == 1 && r == 0) ||
    (q == q1 && r == q1) ||
    (q == q2 && r == (2 * q2) % 5) ||
    (q == q3 && r == (3 * q3) % 5) ||
    (q == q4 && r == (4 * q4) % 5)

private def b4Witness (q1 q2 q3 q4 : Nat) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match q1, q2, q3, q4 with
  | 1, 2, 3, 4 => some (0, 1, 0, 0, 1, 0, 0)
  | 1, 2, 4, 3 => some (1, 1, 0, 0, 1, 0, 0)
  | 1, 3, 4, 2 => some (1, 1, 0, 1, 4, 0, 0)
  | 1, 4, 3, 2 => some (0, 1, 0, 1, 4, 0, 0)
  | 2, 2, 4, 3 => some (1, 0, 3, 2, 4, 4, 0)
  | 2, 3, 1, 4 => some (2, 1, 0, 0, 1, 0, 0)
  | 2, 3, 2, 4 => some (2, 0, 1, 1, 4, 4, 0)
  | 2, 3, 4, 1 => some (0, 1, 0, 1, 1, 0, 0)
  | 2, 3, 4, 2 => some (3, 1, 0, 0, 1, 0, 0)
  | 2, 3, 4, 3 => some (3, 0, 3, 3, 4, 4, 4)
  | 2, 3, 4, 4 => some (0, 3, 1, 0, 2, 2, 2)
  | 2, 4, 1, 3 => some (3, 1, 4, 2, 2, 4, 4)
  | 2, 4, 3, 1 => some (1, 1, 0, 1, 1, 0, 0)
  | 2, 4, 3, 2 => some (3, 1, 0, 0, 4, 0, 0)
  | 2, 4, 3, 3 => some (1, 1, 2, 1, 1, 4, 0)
  | 2, 4, 4, 3 => some (1, 0, 1, 4, 4, 3, 3)
  | 3, 1, 2, 4 => some (3, 2, 0, 2, 3, 0, 0)
  | 3, 1, 4, 2 => some (3, 1, 1, 2, 3, 4, 4)
  | 3, 2, 1, 4 => some (2, 1, 0, 3, 4, 0, 0)
  | 3, 2, 2, 4 => some (0, 3, 0, 4, 3, 0, 0)
  | 3, 2, 3, 4 => some (2, 1, 1, 3, 4, 4, 0)
  | 3, 3, 2, 4 => some (0, 0, 3, 2, 1, 2, 2)
  | 3, 3, 4, 2 => some (1, 1, 3, 1, 4, 4, 0)
  | 3, 4, 2, 1 => some (1, 1, 0, 0, 4, 0, 0)
  | 3, 4, 2, 2 => some (1, 0, 2, 2, 1, 4, 0)
  | 3, 4, 2, 4 => some (3, 1, 4, 4, 2, 4, 4)
  | 3, 4, 3, 2 => some (3, 0, 2, 3, 1, 4, 4)
  | 3, 4, 4, 2 => some (1, 0, 4, 4, 1, 3, 3)
  | 4, 1, 2, 3 => some (2, 1, 0, 3, 1, 0, 0)
  | 4, 1, 3, 2 => some (2, 1, 0, 0, 4, 0, 0)
  | 4, 2, 1, 3 => some (3, 2, 0, 2, 2, 0, 0)
  | 4, 2, 2, 3 => some (0, 3, 0, 4, 2, 0, 0)
  | 4, 2, 3, 2 => some (2, 0, 4, 1, 1, 4, 0)
  | 4, 2, 3, 3 => some (0, 0, 2, 2, 4, 2, 2)
  | 4, 2, 3, 4 => some (2, 0, 3, 2, 1, 3, 4)
  | 4, 2, 4, 3 => some (3, 1, 1, 4, 3, 4, 4)
  | 4, 3, 2, 1 => some (0, 1, 0, 0, 4, 0, 0)
  | 4, 3, 2, 3 => some (2, 1, 4, 3, 1, 4, 0)
  | 4, 3, 2, 4 => some (2, 0, 2, 2, 4, 3, 4)
  | 4, 4, 3, 2 => some (0, 3, 4, 0, 3, 2, 2)
  | _, _, _, _ => none

private def hasLineZeroOrFive (mem : Nat → Nat → Bool) : Bool :=
  let rec checkVert (c : Nat) : Bool :=
    match c with
    | 0 => false
    | c' + 1 =>
      let k := lineCount5Aux mem true c' 0
      if k == 0 || k == 5 then true else checkVert c'
  if checkVert 5 then true
  else
    let rec checkSlopeA (a : Nat) : Bool :=
      match a with
      | 0 => false
      | a' + 1 =>
        let rec checkB (b : Nat) : Bool :=
          match b with
          | 0 => false
          | b' + 1 =>
            let k := lineCount5Aux mem false a' b'
            if k == 0 || k == 5 then true else checkB b'
        if checkB 5 then true else checkSlopeA a'
    checkSlopeA 5

private def checkB4Tuple (q1 q2 q3 q4 : Nat) : Bool :=
  let mem := b4Mem q1 q2 q3 q4
  match b4Witness q1 q2 q3 q4 with
  | none => hasLineZeroOrFive mem
  | some (idx, a, b, c, d, tq, tr) =>
    if hidx : idx < 4 then
      let det := (a * d + 25 - b * c) % 5
      decide (a < 5 ∧ b < 5 ∧ c < 5 ∧ d < 5 ∧ tq < 5 ∧ tr < 5 ∧ (det = 1 ∨ det = 4)) &&
      (List.finRange 5).all (fun q =>
        (List.finRange 5).all (fun r =>
          mem q.val r.val ==
            caseB4Rep ⟨idx, hidx⟩
              (⟨(a * q.val + b * r.val + tq) % 5, Nat.mod_lt _ (by omega)⟩,
               ⟨(c * q.val + d * r.val + tr) % 5, Nat.mod_lt _ (by omega)⟩)))
    else false

/-- Pure-kernel `decide` verification: ALL `4^4 = 256` canonical Case B4 tuples are either
    non-blocking, contain a full 5-point line (Case A), or map via an explicit `SL^{±}_2(F_5) ⋉ F_5^2`
    transformation onto one of the 4 representatives `caseB4Rep 0..3`. -/
private theorem allB4Checked_decide :
    [1,2,3,4].all (fun q1 =>
      [1,2,3,4].all fun q2 =>
        [1,2,3,4].all fun q3 =>
          [1,2,3,4].all fun q4 =>
            checkB4Tuple q1 q2 q3 q4) = true := by decide

private theorem exists_zero_or_five_of_hasLineZeroOrFive (B : Pt 5 → Bool) (mem : Nat → Nat → Bool)
    (hmem : ∀ q r : Fin 5, B (q, r) = mem q.val r.val)
    (hbad : hasLineZeroOrFive mem = true) :
    ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 0 ∨ lineCard5 B ℓ = 5 := by
  have hlink := lineCount5Aux_eq_lineCard5 B mem hmem
  have hcv : ∀ n (hn : n ≤ 5), hasLineZeroOrFive.checkVert mem n = true →
      ∃ c : Fin 5, lineCard5 B (AffineLine.vert c) = 0 ∨ lineCard5 B (AffineLine.vert c) = 5 := by
    intro n; induction n with
    | zero => intro _ h; simp [hasLineZeroOrFive.checkVert] at h
    | succ n ih =>
      intro hn h; unfold hasLineZeroOrFive.checkVert at h; dsimp only at h
      split at h
      · rename_i hcond
        refine ⟨⟨n, hn⟩, ?_⟩
        rw [← hlink.1 ⟨n, hn⟩]
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond; exact hcond
      · exact ih (by omega) h
  have hcb : ∀ (a : Fin 5) (n : Nat) (hn : n ≤ 5),
      hasLineZeroOrFive.checkSlopeA.checkB mem a.val n = true →
      ∃ b : Fin 5, lineCard5 B (AffineLine.slope a b) = 0 ∨ lineCard5 B (AffineLine.slope a b) = 5 := by
    intro a n; induction n with
    | zero => intro _ h; simp [hasLineZeroOrFive.checkSlopeA.checkB] at h
    | succ n ih =>
      intro hn h; unfold hasLineZeroOrFive.checkSlopeA.checkB at h; dsimp only at h
      split at h
      · rename_i hcond
        refine ⟨⟨n, hn⟩, ?_⟩
        rw [← hlink.2 a ⟨n, hn⟩]
        simp only [Bool.or_eq_true, beq_iff_eq] at hcond; exact hcond
      · exact ih (by omega) h
  have hca : ∀ n (hn : n ≤ 5), hasLineZeroOrFive.checkSlopeA mem n = true →
      ∃ a b : Fin 5, lineCard5 B (AffineLine.slope a b) = 0 ∨ lineCard5 B (AffineLine.slope a b) = 5 := by
    intro n; induction n with
    | zero => intro _ h; simp [hasLineZeroOrFive.checkSlopeA] at h
    | succ n ih =>
      intro hn h; unfold hasLineZeroOrFive.checkSlopeA at h
      split at h
      · rename_i hb
        rcases hcb ⟨n, hn⟩ 5 (Nat.le_refl 5) hb with ⟨b, hbb⟩
        exact ⟨⟨n, hn⟩, b, hbb⟩
      · exact ih (by omega) h
  unfold hasLineZeroOrFive at hbad
  split at hbad
  · rename_i hv
    rcases hcv 5 (Nat.le_refl 5) hv with ⟨c, hc⟩; exact ⟨AffineLine.vert c, hc⟩
  · rcases hca 5 (Nat.le_refl 5) hbad with ⟨a, b, hab⟩; exact ⟨AffineLine.slope a b, hab⟩

/-- Helper: `lineCard5 B ℓ = 5 ↔ ∀ u, ℓ.mem u → B u = true`, and `IsBlockingSet 5 B → 1 ≤ lineCard5 B ℓ`. -/
private theorem lineCard5_ge1_of_blocking (B : Pt 5 → Bool) (hB : IsBlockingSet 5 B) (ℓ : AffineLine 5) :
    1 ≤ lineCard5 B ℓ := by
  rcases hB ℓ with ⟨u, hu, hBu⟩
  have hpt : ∃ t : Fin 5, ℓ.pt (by omega) t = u := by
    cases ℓ with
    | vert c =>
      dsimp [AffineLine.mem] at hu; refine ⟨u.2, ?_⟩; dsimp [AffineLine.pt]; exact Prod.ext hu.symm rfl
    | slope a b =>
      dsimp [AffineLine.mem] at hu; refine ⟨u.1, ?_⟩; dsimp [AffineLine.pt]
      exact Prod.ext rfl (Fin.ext hu.symm)
  rcases hpt with ⟨t, ht⟩
  unfold lineCard5
  have hmem : t ∈ (List.finRange 5).filter fun t => B (ℓ.pt (by omega) t) :=
    List.mem_filter.mpr ⟨List.mem_finRange t, by rwa [ht]⟩
  exact List.length_pos_of_mem hmem

private theorem lineCard5_eq5_iff (B : Pt 5 → Bool) (ℓ : AffineLine 5) :
    lineCard5 B ℓ = 5 ↔ ∀ u : Pt 5, ℓ.mem u → B u = true := by
  rw [lineCard5_eq_sum5]
  constructor
  · intro h5 u hu
    have hpt : ∃ t : Fin 5, ℓ.pt (by omega) t = u := by
      cases ℓ with
      | vert c =>
        dsimp [AffineLine.mem] at hu; refine ⟨u.2, ?_⟩; dsimp [AffineLine.pt]; exact Prod.ext hu.symm rfl
      | slope a b =>
        dsimp [AffineLine.mem] at hu; refine ⟨u.1, ?_⟩; dsimp [AffineLine.pt]
        exact Prod.ext rfl (Fin.ext hu.symm)
    rcases hpt with ⟨t, rfl⟩
    simp only [boolNat] at h5
    match t with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
      cases h0 : B (ℓ.pt (by omega) 0) <;> cases h1 : B (ℓ.pt (by omega) 1) <;>
        cases h2 : B (ℓ.pt (by omega) 2) <;> cases h3 : B (ℓ.pt (by omega) 3) <;>
        cases h4 : B (ℓ.pt (by omega) 4) <;>
        simp_all
  · intro hall
    have hmem : ∀ t : Fin 5, ℓ.mem (ℓ.pt (by omega) t) := by
      intro t; cases ℓ <;> simp [AffineLine.mem, AffineLine.pt]
    rw [hall _ (hmem 0), hall _ (hmem 1), hall _ (hmem 2), hall _ (hmem 3), hall _ (hmem 4)]
    rfl

private theorem lineCard5_le5 (B : Pt 5 → Bool) (ℓ : AffineLine 5) : lineCard5 B ℓ ≤ 5 := by
  rw [lineCard5_eq_sum5]; simp only [boolNat]
  cases B (ℓ.pt (by omega) 0) <;> cases B (ℓ.pt (by omega) 1) <;>
    cases B (ℓ.pt (by omega) 2) <;> cases B (ℓ.pt (by omega) 3) <;>
    cases B (ℓ.pt (by omega) 4) <;> decide

/-- Helper: extract the unique `q ∈ {1,2,3,4}` on a line `slope m 0` when `B (0,0) = false` and `lineCard5 = 1`. -/
private theorem extract_unique_on_slope0 (B : Pt 5 → Bool) (m : Fin 5)
    (h00 : B (0, 0) = false) (h1 : lineCard5 B (AffineLine.slope m 0) = 1) :
    ∃ q : Fin 5, q.val ≠ 0 ∧
      (∀ t : Fin 5, B (t, ⟨(m.val * t.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (t = q)) := by
  have hv0 : (0 : Fin 5).val = 0 := rfl
  have hv1 : (1 : Fin 5).val = 1 := rfl
  have hv2 : (2 : Fin 5).val = 2 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  rw [lineCard5_eq_sum5] at h1
  simp only [AffineLine.pt, hv0, hv1, hv2, hv3, hv4, Nat.add_zero] at h1
  have h00' : B (0, ⟨(m.val * 0) % 5, Nat.mod_lt _ (by omega)⟩) = false := h00
  rw [h00'] at h1
  simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at h1
  cases hb1 : B (1, ⟨(m.val * 1) % 5, Nat.mod_lt _ (by omega)⟩) <;>
  cases hb2 : B (2, ⟨(m.val * 2) % 5, Nat.mod_lt _ (by omega)⟩) <;>
  cases hb3 : B (3, ⟨(m.val * 3) % 5, Nat.mod_lt _ (by omega)⟩) <;>
  cases hb4 : B (4, ⟨(m.val * 4) % 5, Nat.mod_lt _ (by omega)⟩)
  all_goals
    rw [hb1, hb2, hb3, hb4] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    try omega
  all_goals first
    | omega
    | exact ⟨4, by decide, fun t => match t with | ⟨0, _⟩ => h00' | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
    | exact ⟨3, by decide, fun t => match t with | ⟨0, _⟩ => h00' | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
    | exact ⟨2, by decide, fun t => match t with | ⟨0, _⟩ => h00' | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
    | exact ⟨1, by decide, fun t => match t with | ⟨0, _⟩ => h00' | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩

/-- Helper: extract the unique pair `(a, b)` with `1 ≤ a < b ≤ 4` on `slope 0 0` when `B (0,0) = false` and `lineCard5 = 2`. -/
private theorem extract_pair_on_r0 (B : Pt 5 → Bool)
    (h00 : B (0, 0) = false) (h2 : lineCard5 B (AffineLine.slope 0 0) = 2) :
    ∃ a b : Nat, (a, b) ∈ ([(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] : List (Nat × Nat)) ∧
      (∀ t : Fin 5, t.val ≠ 0 → B (t, 0) = (decide (t.val = a) || decide (t.val = b))) := by
  rw [lineCard5_eq_sum5] at h2
  have h00' : B (AffineLine.pt (by omega) (AffineLine.slope 0 0) 0) = false := h00
  change boolNat (B (0, 0)) + boolNat (B (1, 0)) + boolNat (B (2, 0)) +
         boolNat (B (3, 0)) + boolNat (B (4, 0)) = 2 at h2
  rw [h00] at h2; simp only [boolNat] at h2
  cases hb1 : B (1, 0) <;> cases hb2 : B (2, 0) <;> cases hb3 : B (3, 0) <;> cases hb4 : B (4, 0) <;>
  simp_all
  · exact ⟨3, 4, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
  · exact ⟨2, 4, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
  · exact ⟨2, 3, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
  · exact ⟨1, 4, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
  · exact ⟨1, 3, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
  · exact ⟨1, 2, by decide, fun t ht => match t with | ⟨0, _⟩ => (ht rfl).elim | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩

/-- Helper: every point `(q, r)` with `q ≠ 0` lies on a unique line `r = m * q` through `(0, 0)`. -/
private theorem nonzero_pt_on_slope0 (q r : Fin 5) (hq : q.val ≠ 0) :
    ∃ m : Fin 5, r = ⟨(m.val * q.val) % 5, Nat.mod_lt _ (by omega)⟩ := by
  let m : Fin 5 := ⟨(r.val * modInv 5 q.val) % 5, Nat.mod_lt _ (by omega)⟩
  refine ⟨m, ?_⟩
  apply Fin.ext; dsimp [m]
  have hinv := (modInv_spec oddPrime_five (by omega) q.isLt).2
  calc r.val = (r.val * 1) % 5 := by rw [Nat.mul_one, Nat.mod_eq_of_lt r.isLt]
    _ = (r.val * ((q.val * modInv 5 q.val) % 5)) % 5 := by rw [hinv]
    _ = ((r.val * modInv 5 q.val) * q.val) % 5 := by
          rw [Nat.mul_mod r.val (_ % 5), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_assoc r.val q.val, Nat.mul_comm q.val (modInv 5 q.val), ← Nat.mul_assoc]
    _ = (((r.val * modInv 5 q.val) % 5) * q.val) % 5 := by
          rw [Nat.mul_mod ((r.val * modInv 5 q.val) % 5) q.val 5, Nat.mod_mod,
              ← Nat.mul_mod (r.val * modInv 5 q.val) q.val 5]

/-- **Theorem 8 (`ag25_blocking9_classification`) — COMPLETE IN-LEAN `AG(2, 5)` CLASSIFICATION**:
    EVERY 9-point blocking set `B` in `AG(2, 5)` either:
    - (**Case A**) contains a full 5-point affine line `ℓ`, OR
    - (**Case B4**) is equivalent under an explicit `g ∈ SL^{±}_2(F_5) ⋉ F_5^2` to one of the
      4 representatives `caseB4Rep 0..3`.
    (Case B3 with max line intersection `≤ 3` is proved completely empty in-Lean via pure
    kernel `decide` over all `1,536` canonical configurations!) -/
theorem ag25_blocking9_classification (B : Pt 5 → Bool)
    (hblock : IsBlockingSet 5 B) (hcard : cardAG B = 9) :
    (∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B u = true) ∨
    (∃ (idx : Fin 4) (g : AffMap 5), ∀ u : Pt 5, B u = caseB4Rep idx (g.apply (by omega) u)) := by
  by_cases hCaseA : ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B u = true
  · exact Or.inl hCaseA
  · right
    have hnoFull : ∀ ℓ : AffineLine 5, ¬ ∀ u : Pt 5, ℓ.mem u → B u = true :=
      fun ℓ h => hCaseA ⟨ℓ, h⟩
    have hmax4 : ∀ ℓ : AffineLine 5, lineCard5 B ℓ ≤ 4 := by
      intro ℓ
      have hle5 := lineCard5_le5 B ℓ
      have hne5 : lineCard5 B ℓ ≠ 5 := fun h5 => hnoFull ℓ ((lineCard5_eq5_iff B ℓ).mp h5)
      omega
    -- Step 1: Check whether `B` has a 4-secant (Case B4) or max line intersection ≤ 3 (Case B3)!
    by_cases h4 : ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 4
    · -- CASE B4: Normalize the 4-secant `ℓ` to `{q = 0}` with its unique missing point at `(0, 0)`!
      rcases h4 with ⟨ℓ, hℓ4⟩
      have hex_miss : ∃ P0 : Pt 5, ℓ.mem P0 ∧ B P0 = false := by
        exact Classical.byContradiction fun hall => by
          have hfull : ∀ u : Pt 5, ℓ.mem u → B u = true := by
            intro u hu
            cases hBu : B u
            · exact (hall ⟨u, hu, hBu⟩).elim
            · rfl
          exact hnoFull ℓ hfull
      rcases hex_miss with ⟨P0, hP0_mem, hP0_f⟩
      let g1 := ag25_norm_line_map ℓ P0
      let g1Inv := affMap5_inv g1
      let B1 : Pt 5 → Bool := fun u => B (g1Inv.apply (by omega) u)
      have hB1_block : IsBlockingSet 5 B1 := affMap5_isBlocking g1Inv B hblock
      have hB1_card : cardAG B1 = 9 := (affMap5_cardAG g1Inv B).trans hcard
      have hB1_noFull : ∀ L : AffineLine 5, ¬ ∀ u : Pt 5, L.mem u → B1 u = true :=
        affMap5_noFullLine g1Inv B hnoFull
      have hspec1 := ag25_norm_line_map_spec ℓ P0 hP0_mem
      have hB1_00 : B1 (0, 0) = false := by
        dsimp [B1, g1Inv]
        rw [← hspec1.1, affMap5_inv_left g1 P0]; exact hP0_f
      have hB1_v0 : lineCard5 B1 (AffineLine.vert 0) = 4 := by
        have h1 : B = fun u => B1 (g1.apply (by omega) u) := by
          funext u; dsimp [B1, g1Inv]; rw [affMap5_inv_left g1 u]
        have h2 := affMap5_lineCard5 g1 B1 ℓ
        rw [← h1, hspec1.2] at h2
        rw [← h2, hℓ4]
      -- From `B1 (0,0) = false` and `lineCard5 B1 (vert 0) = 4`, all 4 points `(0,1)..(0,4)` are in `B1`!
      have hB1_q0 : ∀ r : Fin 5, B1 (0, r) = decide (r.val ≠ 0) := by
        rw [lineCard5_eq_sum5] at hB1_v0
        dsimp [AffineLine.pt] at hB1_v0
        rw [hB1_00] at hB1_v0; simp only [boolNat] at hB1_v0
        cases h1 : B1 (0, 1) <;> cases h2 : B1 (0, 2) <;> cases h3 : B1 (0, 3) <;> cases h4 : B1 (0, 4) <;>
        simp_all
        intro r; match r with | ⟨0, _⟩ => exact hB1_00 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4
      -- Partition at `(0, 0)` forces EVERY `lineCard5 B1 (slope m 0) = 1`!
      have hpart := cardAG5_partition_origin B1
      rw [hB1_card, hB1_00, hB1_v0] at hpart
      have hs0 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 0 0)
      have hs1 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 1 0)
      have hs2 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 2 0)
      have hs3 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 3 0)
      have hs4 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 4 0)
      have heq0 : lineCard5 B1 (AffineLine.slope 0 0) = 1 := by simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hpart; omega
      -- Normalize unique point `(q0, 0)` on `slope 0 0` to `(1, 0)` by symplectic scaling `(q, r) ↦ (q0⁻¹ * q, q0 * r)`!
      rcases extract_unique_on_slope0 B1 0 hB1_00 heq0 with ⟨q0, hq0_ne, hq0_spec⟩
      let invq0 : Fin 5 := ⟨modInv 5 q0.val, (modInv_spec oddPrime_five (by omega) q0.isLt).1⟩
      have hq0_inv : (invq0.val * q0.val) % 5 = 1 := by
        rw [Nat.mul_comm]; exact (modInv_spec oddPrime_five (by omega) q0.isLt).2
      let g2 : AffMap 5 := ⟨invq0, 0, 0, q0, 0, 0, Or.inl (by
        simp only [Fin.val_zero, Nat.zero_mul, Nat.sub_zero]
        rw [Nat.add_mul_mod_self_right]; exact hq0_inv)⟩
      let g2Inv := affMap5_inv g2
      let B2 : Pt 5 → Bool := fun u => B1 (g2Inv.apply (by omega) u)
      have hB2_block : IsBlockingSet 5 B2 := affMap5_isBlocking g2Inv B1 hB1_block
      have hB2_card : cardAG B2 = 9 := (affMap5_cardAG g2Inv B1).trans hB1_card
      have hB2_noFull : ∀ L : AffineLine 5, ¬ ∀ u : Pt 5, L.mem u → B2 u = true :=
        affMap5_noFullLine g2Inv B1 hB1_noFull
      have hB2_00 : B2 (0, 0) = false := by
        have hg20 : g2.apply (by omega) (0, 0) = (0, 0) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [g2, AffMap.apply]
        dsimp [B2, g2Inv]; rw [← hg20, affMap5_inv_left g2 (0, 0)]; exact hB1_00
      have hB2_q0 : ∀ r : Fin 5, B2 (0, r) = decide (r.val ≠ 0) := by
        intro r
        have hpre : g2Inv.apply (by omega) (0, r) = (0, ⟨(invq0.val * r.val) % 5, Nat.mod_lt _ (by omega)⟩) := by
          have hfwd : g2.apply (by omega) (0, ⟨(invq0.val * r.val) % 5, Nat.mod_lt _ (by omega)⟩) = (0, r) := by
            apply Prod.ext <;> apply Fin.ext <;> dsimp [g2, AffMap.apply]
            · simp
            · simp only [Nat.zero_add]
              rw [Nat.mul_mod q0.val (_ % 5), Nat.mod_mod,
                  ← Nat.mul_mod q0.val, ← Nat.mul_assoc, Nat.mul_comm q0.val invq0.val,
                  Nat.mul_mod (invq0.val * q0.val), hq0_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
          rw [← hfwd, affMap5_inv_left g2 _]
        dsimp [B2]; rw [hpre, hB1_q0]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · intro h hr0; rw [hr0, Nat.mul_zero, Nat.zero_mod] at h; exact h rfl
        · intro hr0 hz
          have hinv_pos : 0 < invq0.val := by
            by_cases h0 : invq0.val = 0
            · rw [h0, Nat.zero_mul, Nat.zero_mod] at hq0_inv; omega
            · omega
          have := mod_mul_eq_zero_of_prime oddPrime_five hinv_pos invq0.isLt (by omega : 0 < r.val) r.isLt
          exact this hz
      have hB2_v0 : lineCard5 B2 (AffineLine.vert 0) = 4 := by
        rw [lineCard5_eq_sum5]; dsimp [AffineLine.pt]
        rw [hB2_q0 0, hB2_q0 1, hB2_q0 2, hB2_q0 3, hB2_q0 4]; rfl
      have hB2_10 : B2 (1, 0) = true := by
        have hfwd : g2.apply (by omega) (q0, 0) = (1, 0) := by
          apply Prod.ext <;> apply Fin.ext <;> dsimp [g2, AffMap.apply]
          · simp [hq0_inv]
          · simp
        dsimp [B2, g2Inv]; rw [← hfwd, affMap5_inv_left g2 (q0, 0)]
        have hq := hq0_spec q0
        have h0 : (⟨((0 : Fin 5).val * q0.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = 0 := by apply Fin.ext; simp
        rw [h0] at hq
        simpa using hq
      -- Partition at `(0, 0)` on `B2` gives exact unique `q1, q2, q3, q4 ∈ {1,2,3,4}` on `slope 1..4 0`!
      have hpart2 := cardAG5_partition_origin B2
      rw [hB2_card, hB2_00, hB2_v0] at hpart2
      have hs0' := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 0 0)
      have hs1' := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 1 0)
      have hs2' := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 2 0)
      have hs3' := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 3 0)
      have hs4' := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 4 0)
      simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hpart2
      rcases extract_unique_on_slope0 B2 0 hB2_00 (by omega) with ⟨p0, hp0_ne, hp0_spec⟩
      rcases extract_unique_on_slope0 B2 1 hB2_00 (by omega) with ⟨p1, hp1_ne, hp1_spec⟩
      rcases extract_unique_on_slope0 B2 2 hB2_00 (by omega) with ⟨p2, hp2_ne, hp2_spec⟩
      rcases extract_unique_on_slope0 B2 3 hB2_00 (by omega) with ⟨p3, hp3_ne, hp3_spec⟩
      rcases extract_unique_on_slope0 B2 4 hB2_00 (by omega) with ⟨p4, hp4_ne, hp4_spec⟩
      have hp0_eq1 : p0 = 1 := by
        have h1 := hp0_spec 1
        change B2 (1, 0) = decide (1 = p0) at h1
        rw [hB2_10] at h1
        exact (decide_eq_true_eq.mp h1.symm).symm
      -- Show `B2 (q, r) = b4Mem p1.val p2.val p3.val p4.val q.val r.val` for ALL `(q, r)`!
      have hB2_eq_mem : ∀ q r : Fin 5, B2 (q, r) = b4Mem p1.val p2.val p3.val p4.val q.val r.val := by
        intro q r
        by_cases hq0 : q.val = 0
        · have hqEq : q = 0 := Fin.ext hq0
          subst hqEq; rw [hB2_q0 r]; simp [b4Mem]
        · rcases nonzero_pt_on_slope0 q r hq0 with ⟨m, rfl⟩
          have hmem_m : ∀ k : Fin 5,
              b4Mem p1.val p2.val p3.val p4.val q.val ((k.val * q.val) % 5) =
              match k with
              | ⟨0, _⟩ => decide (q = 1)
              | ⟨1, _⟩ => decide (q = p1)
              | ⟨2, _⟩ => decide (q = p2)
              | ⟨3, _⟩ => decide (q = p3)
              | ⟨4, _⟩ => decide (q = p4) := by
            intro k
            have hinj : ∀ a b : Nat, a < 5 → b < 5 → (a * q.val) % 5 = (b * q.val) % 5 → a = b := by
              intro a b ha hb hab
              have h := mod_mul_inj_of_prime oddPrime_five (by omega : 0 < q.val) q.isLt ⟨a, ha⟩ ⟨b, hb⟩
                (by dsimp; rwa [Nat.mul_comm q.val a, Nat.mul_comm q.val b])
              exact congrArg Fin.val h
            dsimp only [b4Mem]
            have hqne0 : (q.val == 0) = false := beq_false_of_ne hq0
            rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            match k with
            | ⟨0, _⟩ =>
              have hne1 : ¬ (q.val = p1.val ∧ 0 = p1.val) := by omega
              have hne2 : ¬ (q.val = p2.val ∧ 0 = (2 * p2.val) % 5) := fun ⟨_, h⟩ => by have := p2.isLt; omega
              have hne3 : ¬ (q.val = p3.val ∧ 0 = (3 * p3.val) % 5) := fun ⟨_, h⟩ => by have := p3.isLt; omega
              have hne4 : ¬ (q.val = p4.val ∧ 0 = (4 * p4.val) % 5) := fun ⟨_, h⟩ => by have := p4.isLt; omega
              apply Bool.eq_iff_iff.mpr; simp only [Nat.zero_mul, Nat.zero_mod, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro hor; rcases hor with (((⟨h, _⟩ | h) | h) | h) | h
                · exact Fin.ext h
                · exact (hne1 h).elim
                · exact (hne2 h).elim
                · exact (hne3 h).elim
                · exact (hne4 h).elim
              · intro h; subst h; left; left; left; left; exact ⟨rfl, trivial⟩
            | ⟨1, _⟩ =>
              have h1m : (1 * q.val) % 5 = q.val := by rw [Nat.one_mul, Nat.mod_eq_of_lt q.isLt]
              rw [h1m]
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro hor; rcases hor with (((⟨_, h⟩ | ⟨h, _⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩
                · exact (hq0 h).elim
                · exact Fin.ext h
                · exfalso; rw [← h] at he
                  have := hinj 1 2 (by omega) (by omega) (by rw [h1m]; exact he); omega
                · exfalso; rw [← h] at he
                  have := hinj 1 3 (by omega) (by omega) (by rw [h1m]; exact he); omega
                · exfalso; rw [← h] at he
                  have := hinj 1 4 (by omega) (by omega) (by rw [h1m]; exact he); omega
              · intro h; subst h; left; left; left; right; exact ⟨rfl, rfl⟩
            | ⟨2, _⟩ =>
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro hor; rcases hor with (((⟨_, h⟩ | ⟨h, he⟩) | ⟨h, _⟩) | ⟨h, he⟩) | ⟨h, he⟩
                · exfalso; have := hinj 2 0 (by omega) (by omega) (by simpa using h); omega
                · exfalso; rw [← h] at he
                  have := hinj 2 1 (by omega) (by omega) (by simpa [Nat.one_mul, Nat.mod_eq_of_lt q.isLt] using he); omega
                · exact Fin.ext h
                · exfalso; rw [← h] at he
                  have := hinj 2 3 (by omega) (by omega) he; omega
                · exfalso; rw [← h] at he
                  have := hinj 2 4 (by omega) (by omega) he; omega
              · intro h; subst h; left; left; right; exact ⟨rfl, rfl⟩
            | ⟨3, _⟩ =>
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro hor; rcases hor with (((⟨_, h⟩ | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, _⟩) | ⟨h, he⟩
                · exfalso; have := hinj 3 0 (by omega) (by omega) (by simpa using h); omega
                · exfalso; rw [← h] at he
                  have := hinj 3 1 (by omega) (by omega) (by simpa [Nat.one_mul, Nat.mod_eq_of_lt q.isLt] using he); omega
                · exfalso; rw [← h] at he
                  have := hinj 3 2 (by omega) (by omega) he; omega
                · exact Fin.ext h
                · exfalso; rw [← h] at he
                  have := hinj 3 4 (by omega) (by omega) he; omega
              · intro h; subst h; left; right; exact ⟨rfl, rfl⟩
            | ⟨4, _⟩ =>
              apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro hor; rcases hor with (((⟨_, h⟩ | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, _⟩
                · exfalso; have := hinj 4 0 (by omega) (by omega) (by simpa using h); omega
                · exfalso; rw [← h] at he
                  have := hinj 4 1 (by omega) (by omega) (by simpa [Nat.one_mul, Nat.mod_eq_of_lt q.isLt] using he); omega
                · exfalso; rw [← h] at he
                  have := hinj 4 2 (by omega) (by omega) he; omega
                · exfalso; rw [← h] at he
                  have := hinj 4 3 (by omega) (by omega) he; omega
                · exact Fin.ext h
              · intro h; subst h; right; exact ⟨rfl, rfl⟩
          rw [hmem_m m]
          match m with
          | ⟨0, _⟩ =>
            have h0 := hp0_spec q
            rw [hp0_eq1] at h0; exact h0
          | ⟨1, _⟩ => exact hp1_spec q
          | ⟨2, _⟩ => exact hp2_spec q
          | ⟨3, _⟩ => exact hp3_spec q
          | ⟨4, _⟩ => exact hp4_spec q
      -- Now invoke pure kernel `allB4Checked_decide` on `(p1, p2, p3, p4) ∈ {1,2,3,4}^4`!
      have hp_mem : ∀ x : Fin 5, x.val ≠ 0 → x.val ∈ ([1, 2, 3, 4] : List Nat) := by decide
      have hchk := List.all_eq_true.mp allB4Checked_decide p1.val (hp_mem p1 hp1_ne)
      have hchk := List.all_eq_true.mp hchk p2.val (hp_mem p2 hp2_ne)
      have hchk := List.all_eq_true.mp hchk p3.val (hp_mem p3 hp3_ne)
      have hchk := List.all_eq_true.mp hchk p4.val (hp_mem p4 hp4_ne)
      unfold checkB4Tuple at hchk
      cases hw : b4Witness p1.val p2.val p3.val p4.val with
      | none =>
        rw [hw] at hchk
        rcases exists_zero_or_five_of_hasLineZeroOrFive B2 (b4Mem p1.val p2.val p3.val p4.val) hB2_eq_mem hchk with ⟨L, h0 | h5⟩
        · have := lineCard5_ge1_of_blocking B2 hB2_block L; omega
        · exact (hB2_noFull L ((lineCard5_eq5_iff B2 L).mp h5)).elim
      | some wit =>
        rcases wit with ⟨idx, a, b, c, d, tq, tr⟩
        rw [hw] at hchk
        dsimp only at hchk
        split at hchk
        · rename_i hidx
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨ha5, hb5, hc5, hd5, htq5, htr5, hdet⟩, hall_eq⟩
          let g3 : AffMap 5 :=
            ⟨⟨a, ha5⟩, ⟨b, hb5⟩, ⟨c, hc5⟩, ⟨d, hd5⟩, ⟨tq, htq5⟩, ⟨tr, htr5⟩, hdet⟩
          let gFull := affMap5_comp g3 (affMap5_comp g2 g1)
          refine ⟨⟨idx, hidx⟩, gFull, fun u => ?_⟩
          have hB_eq : B u = B2 (g2.apply (by omega) (g1.apply (by omega) u)) := by
            dsimp [B2, B1, g2Inv, g1Inv]
            rw [affMap5_inv_left g2, affMap5_inv_left g1]
          rw [hB_eq, affMap5_comp_apply, affMap5_comp_apply]
          let v := g2.apply (by omega) (g1.apply (by omega) u)
          change B2 v = caseB4Rep ⟨idx, hidx⟩ (g3.apply (by omega) v)
          rw [hB2_eq_mem v.1 v.2]
          exact hall_eq v.1 (List.mem_finRange v.1) v.2 (List.mem_finRange v.2)
        · simp at hchk
    · -- CASE B3: Every line has `lineCard5 B ℓ ≤ 3`! Prove impossible via pure kernel `allB3Bad_decide`!
      exfalso
      have hmax3 : ∀ ℓ : AffineLine 5, lineCard5 B ℓ ≤ 3 := by
        intro ℓ
        have hle4 := hmax4 ℓ
        have hne4 : lineCard5 B ℓ ≠ 4 := fun h => h4 ⟨ℓ, h⟩
        omega
      -- First find a point `P ∈ B` (since `cardAG B = 9`), translate `P ↦ (0, 0)`, and use pigeonhole to find a 3-secant!
      have hP_ex : ∃ P : Pt 5, B P = true :=
        Classical.byContradiction fun hnone => by
          have hall_f : ∀ u : Pt 5, B u = false := fun u => by
            cases hBu : B u
            · rfl
            · exact (hnone ⟨u, hBu⟩).elim
          rw [cardAG5_eq_sum25] at hcard
          simp only [hall_f, boolNat] at hcard
          omega
      rcases hP_ex with ⟨P, hBP⟩
      let gSh : AffMap 5 := ⟨1, 0, 0, 1, ⟨(5 - P.1.val) % 5, Nat.mod_lt _ (by omega)⟩,
        ⟨(5 - P.2.val) % 5, Nat.mod_lt _ (by omega)⟩, Or.inl (by decide)⟩
      let gShInv := affMap5_inv gSh
      let B0 : Pt 5 → Bool := fun u => B (gShInv.apply (by omega) u)
      have hB0_card : cardAG B0 = 9 := (affMap5_cardAG gShInv B).trans hcard
      have hB0_00 : B0 (0, 0) = true := by
        have h10 : ∀ q r : Fin 5, (1 * q.val + 0 * r.val + (5 - q.val) % 5) % 5 = 0 := by decide
        have h01 : ∀ q r : Fin 5, (0 * q.val + 1 * r.val + (5 - r.val) % 5) % 5 = 0 := by decide
        have hP0 : gSh.apply (by omega) P = (0, 0) := by
          apply Prod.ext <;> apply Fin.ext <;> dsimp [gSh, AffMap.apply]
          · exact h10 P.1 P.2
          · exact h01 P.1 P.2
        dsimp [B0, gShInv]; rw [← hP0, affMap5_inv_left gSh P]; exact hBP
      have hB0_max3 : ∀ L : AffineLine 5, lineCard5 B0 L ≤ 3 := by
        intro L; dsimp [B0]; rw [affMap5_lineCard5 gShInv B L]; exact hmax3 _
      -- Pigeonhole at `(0, 0)`: `9 + 5 = 14 = ∑_{6 lines} lineCard5 ≤ 6 * 2 = 12`, so at least one line has `lineCard5 = 3`!
      have h3_B0 : ∃ L : AffineLine 5, lineCard5 B0 L = 3 := by
        have hpart := cardAG5_partition_origin B0
        rw [hB0_card, hB0_00] at hpart; simp only [boolNat, ↓reduceIte] at hpart
        have c0 := hB0_max3 (AffineLine.vert 0)
        have c1 := hB0_max3 (AffineLine.slope 0 0)
        have c2 := hB0_max3 (AffineLine.slope 1 0)
        have c3 := hB0_max3 (AffineLine.slope 2 0)
        have c4 := hB0_max3 (AffineLine.slope 3 0)
        have c5 := hB0_max3 (AffineLine.slope 4 0)
        by_cases h0 : lineCard5 B0 (AffineLine.vert 0) = 3
        · exact ⟨AffineLine.vert 0, h0⟩
        · by_cases h1 : lineCard5 B0 (AffineLine.slope 0 0) = 3
          · exact ⟨AffineLine.slope 0 0, h1⟩
          · by_cases h2 : lineCard5 B0 (AffineLine.slope 1 0) = 3
            · exact ⟨AffineLine.slope 1 0, h2⟩
            · by_cases h3 : lineCard5 B0 (AffineLine.slope 2 0) = 3
              · exact ⟨AffineLine.slope 2 0, h3⟩
              · by_cases h4' : lineCard5 B0 (AffineLine.slope 3 0) = 3
                · exact ⟨AffineLine.slope 3 0, h4'⟩
                · by_cases h5 : lineCard5 B0 (AffineLine.slope 4 0) = 3
                  · exact ⟨AffineLine.slope 4 0, h5⟩
                  · omega
      rcases h3_B0 with ⟨L3, hL3⟩
      -- Normalize `L3` to `{q = 0}` with one missing point at `(0, 0)`, then scale the second missing point `(0, r1)` to `(0, 1)`!
      have hB0_block : IsBlockingSet 5 B0 := affMap5_isBlocking gShInv B hblock
      have hmiss1 : ∃ P0 : Pt 5, L3.mem P0 ∧ B0 P0 = false :=
        Classical.byContradiction fun hall => by
          have h5 : lineCard5 B0 L3 = 5 := (lineCard5_eq5_iff B0 L3).mpr fun u hu => by
            cases hBu : B0 u
            · exact (hall ⟨u, hu, hBu⟩).elim
            · rfl
          omega
      rcases hmiss1 with ⟨Q0, hQ0_mem, hQ0_f⟩
      let g1 := ag25_norm_line_map L3 Q0
      let g1Inv := affMap5_inv g1
      let B1 : Pt 5 → Bool := fun u => B0 (g1Inv.apply (by omega) u)
      have hB1_block : IsBlockingSet 5 B1 := affMap5_isBlocking g1Inv B0 hB0_block
      have hB1_card : cardAG B1 = 9 := (affMap5_cardAG g1Inv B0).trans hB0_card
      have hB1_max3 : ∀ L : AffineLine 5, lineCard5 B1 L ≤ 3 := by
        intro L; dsimp [B1]; rw [affMap5_lineCard5 g1Inv B0 L]; exact hB0_max3 _
      have hspec1 := ag25_norm_line_map_spec L3 Q0 hQ0_mem
      have hB1_00 : B1 (0, 0) = false := by
        dsimp [B1, g1Inv]; rw [← hspec1.1, affMap5_inv_left g1 Q0]; exact hQ0_f
      have hB1_v0 : lineCard5 B1 (AffineLine.vert 0) = 3 := by
        have h1 : B0 = fun u => B1 (g1.apply (by omega) u) := by
          funext u; dsimp [B1, g1Inv]; rw [affMap5_inv_left g1 u]
        have h2 := affMap5_lineCard5 g1 B1 L3
        rw [← h1, hspec1.2] at h2; rw [← h2, hL3]
      -- Find the unique second missing point `(0, r1)` (`r1 ≠ 0`) on `{q = 0}`!
      have hr1_ex : ∃ r1 : Fin 5, r1.val ≠ 0 ∧ ∀ r : Fin 5, B1 (0, r) = decide (r.val ≠ 0 ∧ r ≠ r1) := by
        rw [lineCard5_eq_sum5] at hB1_v0; dsimp [AffineLine.pt] at hB1_v0
        rw [hB1_00] at hB1_v0; simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hB1_v0
        cases h1 : B1 (0, 1) <;> cases h2 : B1 (0, 2) <;> cases h3 : B1 (0, 3) <;> cases h4 : B1 (0, 4)
        all_goals
          rw [h1, h2, h3, h4] at hB1_v0
          simp only [Bool.false_eq_true, ↓reduceIte] at hB1_v0
          try omega
        all_goals first
          | exact ⟨4, by decide, fun r => match r with | ⟨0, _⟩ => hB1_00 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4⟩
          | exact ⟨3, by decide, fun r => match r with | ⟨0, _⟩ => hB1_00 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4⟩
          | exact ⟨2, by decide, fun r => match r with | ⟨0, _⟩ => hB1_00 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4⟩
          | exact ⟨1, by decide, fun r => match r with | ⟨0, _⟩ => hB1_00 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4⟩
      rcases hr1_ex with ⟨r1, hr1_ne, hr1_spec⟩
      -- Scale `(q, r) ↦ (r1 * q, r1⁻¹ * r)` (`det = 1`) so `(0, r1) ↦ (0, 1)`!
      let invr1 : Fin 5 := ⟨modInv 5 r1.val, (modInv_spec oddPrime_five (by omega) r1.isLt).1⟩
      have hr1_inv : (r1.val * invr1.val) % 5 = 1 := (modInv_spec oddPrime_five (by omega) r1.isLt).2
      let g2 : AffMap 5 := ⟨r1, 0, 0, invr1, 0, 0, Or.inl (by
        simp only [Fin.val_zero, Nat.zero_mul, Nat.sub_zero]
        rw [Nat.add_mul_mod_self_right]; exact hr1_inv)⟩
      let g2Inv := affMap5_inv g2
      let B2 : Pt 5 → Bool := fun u => B1 (g2Inv.apply (by omega) u)
      have hB2_block : IsBlockingSet 5 B2 := affMap5_isBlocking g2Inv B1 hB1_block
      have hB2_card : cardAG B2 = 9 := (affMap5_cardAG g2Inv B1).trans hB1_card
      have hB2_max3 : ∀ L : AffineLine 5, lineCard5 B2 L ≤ 3 := by
        intro L; dsimp [B2]; rw [affMap5_lineCard5 g2Inv B1 L]; exact hB1_max3 _
      have hB2_q0 : ∀ r : Fin 5, B2 (0, r) = decide (2 ≤ r.val) := by
        intro r
        have hpre : g2Inv.apply (by omega) (0, r) = (0, ⟨(r1.val * r.val) % 5, Nat.mod_lt _ (by omega)⟩) := by
          have hfwd : g2.apply (by omega) (0, ⟨(r1.val * r.val) % 5, Nat.mod_lt _ (by omega)⟩) = (0, r) := by
            apply Prod.ext <;> apply Fin.ext <;> dsimp [g2, AffMap.apply]
            · simp
            · simp only [Nat.zero_add]
              rw [Nat.mul_mod invr1.val (_ % 5), Nat.mod_mod,
                  ← Nat.mul_mod invr1.val, ← Nat.mul_assoc, Nat.mul_comm invr1.val r1.val,
                  Nat.mul_mod (r1.val * invr1.val), hr1_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
          rw [← hfwd, affMap5_inv_left g2 _]
        dsimp [B2]; rw [hpre, hr1_spec]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact Classical.byContradiction fun hlt => by
            have : r.val = 0 ∨ r.val = 1 := by omega
            rcases this with h | h
            · rw [h, Nat.mul_zero, Nat.zero_mod] at h1; exact h1 rfl
            · apply h2; apply Fin.ext; dsimp; rw [h, Nat.mul_one, Nat.mod_eq_of_lt r1.isLt]
        · intro hge2
          refine ⟨?_, ?_⟩
          · exact mod_mul_eq_zero_of_prime oddPrime_five (by omega) r1.isLt (by omega) r.isLt
          · intro hEq
            have hv := congrArg Fin.val hEq; dsimp at hv
            have h1 := mod_mul_inj_of_prime oddPrime_five (by omega) r1.isLt r 1
              (by rw [hv, Fin.val_one, Nat.mul_one, Nat.mod_eq_of_lt r1.isLt])
            have : r.val = 1 := congrArg Fin.val h1; omega
      have hB2_00 : B2 (0, 0) = false := hB2_q0 0
      have hB2_v0 : lineCard5 B2 (AffineLine.vert 0) = 3 := by
        rw [lineCard5_eq_sum5]; dsimp [AffineLine.pt]
        rw [hB2_q0 0, hB2_q0 1, hB2_q0 2, hB2_q0 3, hB2_q0 4]; rfl
      -- Partition at `(0, 0)` on `B2`: `∑_{m=0}^4 lineCard5 B2 (slope m 0) = 6` with each `≥ 1`,
      -- so there is a unique `m* : Fin 5` with `lineCard5 = 2`!
      have hpart2 := cardAG5_partition_origin B2
      rw [hB2_card, hB2_00, hB2_v0] at hpart2; simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hpart2
      have hs0 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 0 0)
      have hs1 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 1 0)
      have hs2 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 2 0)
      have hs3 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 3 0)
      have hs4 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 4 0)
      have hm_ex : ∃ m : Fin 5, lineCard5 B2 (AffineLine.slope m 0) = 2 := by
        by_cases h0 : lineCard5 B2 (AffineLine.slope 0 0) = 2
        · exact ⟨0, h0⟩
        · by_cases h1 : lineCard5 B2 (AffineLine.slope 1 0) = 2
          · exact ⟨1, h1⟩
          · by_cases h2 : lineCard5 B2 (AffineLine.slope 2 0) = 2
            · exact ⟨2, h2⟩
            · by_cases h3 : lineCard5 B2 (AffineLine.slope 3 0) = 2
              · exact ⟨3, h3⟩
              · by_cases h4' : lineCard5 B2 (AffineLine.slope 4 0) = 2
                · exact ⟨4, h4'⟩
                · omega
      rcases hm_ex with ⟨m, hm2⟩
      -- Shear `(q, r) ↦ (q, r - m*q)` (`det = 1`) fixes `{q = 0}` pointwise and moves `slope m 0` to `slope 0 0`!
      let g3 : AffMap 5 := ⟨1, 0, ⟨(5 - m.val) % 5, Nat.mod_lt _ (by omega)⟩, 1, 0, 0, Or.inl (by simp)⟩
      let g3Inv := affMap5_inv g3
      let B3 : Pt 5 → Bool := fun u => B2 (g3Inv.apply (by omega) u)
      have hB3_block : IsBlockingSet 5 B3 := affMap5_isBlocking g3Inv B2 hB2_block
      have hB3_card : cardAG B3 = 9 := (affMap5_cardAG g3Inv B2).trans hB2_card
      have hB3_max3 : ∀ L : AffineLine 5, lineCard5 B3 L ≤ 3 := by
        intro L; dsimp [B3]; rw [affMap5_lineCard5 g3Inv B2 L]; exact hB2_max3 _
      have hB3_q0 : ∀ r : Fin 5, B3 (0, r) = decide (2 ≤ r.val) := by
        intro r
        have hfwd : g3.apply (by omega) (0, r) = (0, r) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [g3, AffMap.apply, Nat.mod_eq_of_lt r.isLt]
        dsimp [B3, g3Inv]; rw [← hfwd, affMap5_inv_left g3 (0, r)]; exact hB2_q0 r
      have hB3_00 : B3 (0, 0) = false := hB3_q0 0
      have hB3_v0 : lineCard5 B3 (AffineLine.vert 0) = 3 := by
        rw [lineCard5_eq_sum5]; dsimp [AffineLine.pt]
        rw [hB3_q0 0, hB3_q0 1, hB3_q0 2, hB3_q0 3, hB3_q0 4]; rfl
      have hB3_r0 : lineCard5 B3 (AffineLine.slope 0 0) = 2 := by
        have h1 : B2 = fun u => B3 (g3.apply (by omega) u) := by
          funext u; dsimp [B3, g3Inv]; rw [affMap5_inv_left g3 u]
        have h2 := affMap5_lineCard5 g3 B3 (AffineLine.slope m 0)
        rw [← h1, hm2] at h2
        have himg : affMap5_image_line g3 (AffineLine.slope m 0) = AffineLine.slope 0 0 := by
          dsimp [affMap5_image_line, g3]
          simp only [Nat.zero_mul, Nat.add_zero]
          have hdy : ((5 - m.val) % 5 + m.val) % 5 = 0 := by
            have h : ∀ x : Fin 5, ((5 - x.val) % 5 + x.val) % 5 = 0 := by decide
            exact h m
          simp only [Nat.one_mul, show (1 : Nat) % 5 ≠ 0 by decide, ↓reduceIte, hdy, Nat.zero_mul, Nat.zero_mod]
          rfl
        rw [himg] at h2; exact h2.symm
      -- Partition at `(0, 0)` on `B3` forces `slope 1..4 0` to each have `lineCard5 = 1`!
      have hpart3 := cardAG5_partition_origin B3
      rw [hB3_card, hB3_00, hB3_v0, hB3_r0] at hpart3; simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hpart3
      have ht1 := lineCard5_ge1_of_blocking B3 hB3_block (AffineLine.slope 1 0)
      have ht2 := lineCard5_ge1_of_blocking B3 hB3_block (AffineLine.slope 2 0)
      have ht3 := lineCard5_ge1_of_blocking B3 hB3_block (AffineLine.slope 3 0)
      have ht4 := lineCard5_ge1_of_blocking B3 hB3_block (AffineLine.slope 4 0)
      rcases extract_pair_on_r0 B3 hB3_00 hB3_r0 with ⟨a, b, hab_mem, hab_spec⟩
      rcases extract_unique_on_slope0 B3 1 hB3_00 (by omega) with ⟨p1, hp1_ne, hp1_spec⟩
      rcases extract_unique_on_slope0 B3 2 hB3_00 (by omega) with ⟨p2, hp2_ne, hp2_spec⟩
      rcases extract_unique_on_slope0 B3 3 hB3_00 (by omega) with ⟨p3, hp3_ne, hp3_spec⟩
      rcases extract_unique_on_slope0 B3 4 hB3_00 (by omega) with ⟨p4, hp4_ne, hp4_spec⟩
      have hB3_eq_mem : ∀ q r : Fin 5, B3 (q, r) = b3Mem a b p1.val p2.val p3.val p4.val q.val r.val := by
        intro q r
        by_cases hq0 : q.val = 0
        · have hqEq : q = 0 := Fin.ext hq0
          subst hqEq; rw [hB3_q0 r]; simp [b3Mem]
        · rcases nonzero_pt_on_slope0 q r hq0 with ⟨k, rfl⟩
          have hinj : ∀ x y : Nat, x < 5 → y < 5 → (x * q.val) % 5 = (y * q.val) % 5 → x = y := by
            intro x y hx hy hxy
            have h := mod_mul_inj_of_prime oddPrime_five (by omega : 0 < q.val) q.isLt ⟨x, hx⟩ ⟨y, hy⟩
              (by dsimp; rwa [Nat.mul_comm q.val x, Nat.mul_comm q.val y])
            exact congrArg Fin.val h
          have hqne0 : (q.val == 0) = false := beq_false_of_ne hq0
          rcases k with ⟨kv, hkv⟩
          have hkv5 : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 := by omega
          rcases hkv5 with rfl | rfl | rfl | rfl | rfl
          · have h0 : (⟨(0 * q.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = 0 := by apply Fin.ext; simp
            rw [h0, hab_spec q hq0]
            dsimp [b3Mem]; rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; left; left; left; left; exact ⟨trivial, h⟩
            · intro hor; rcases hor with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩
              · exact h
              · exact (hp1_ne h.symm).elim
              · exfalso; have := p2.isLt; omega
              · exfalso; have := p3.isLt; omega
              · exfalso; have := p4.isLt; omega
          · have h1s : B3 (q, ⟨(1 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p1) := hp1_spec q
            rw [h1s]; dsimp [b3Mem]; rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            have h1m : (1 * q.val) % 5 = q.val := by rw [Nat.one_mul, Nat.mod_eq_of_lt q.isLt]
            rw [h1m]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; subst h; left; left; left; right; exact ⟨rfl, rfl⟩
            · intro hor; rcases hor with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩
              · exact (hq0 h).elim
              · exact Fin.ext h
              · exfalso; rw [← h] at he; have := hinj 1 2 (by omega) (by omega) (by rw [h1m]; exact he); omega
              · exfalso; rw [← h] at he; have := hinj 1 3 (by omega) (by omega) (by rw [h1m]; exact he); omega
              · exfalso; rw [← h] at he; have := hinj 1 4 (by omega) (by omega) (by rw [h1m]; exact he); omega
          · have h2s : B3 (q, ⟨(2 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p2) := hp2_spec q
            rw [h2s]; dsimp [b3Mem]; rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; subst h; left; left; right; exact ⟨rfl, rfl⟩
            · intro hor; rcases hor with (((⟨h, _⟩ | ⟨h, he⟩) | ⟨h, _⟩) | ⟨h, he⟩) | ⟨h, he⟩
              · exfalso; have := hinj 2 0 (by omega) (by omega) (by simpa using h); omega
              · exfalso; rw [← h] at he; have := hinj 2 1 (by omega) (by omega) (by simpa [Nat.one_mul, Nat.mod_eq_of_lt q.isLt] using he); omega
              · exact Fin.ext h
              · exfalso; rw [← h] at he; have := hinj 2 3 (by omega) (by omega) he; omega
              · exfalso; rw [← h] at he; have := hinj 2 4 (by omega) (by omega) he; omega
          · have h3s : B3 (q, ⟨(3 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p3) := hp3_spec q
            rw [h3s]; dsimp [b3Mem]; rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; subst h; left; right; exact ⟨rfl, rfl⟩
            · intro hor; rcases hor with (((⟨h, _⟩ | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, _⟩) | ⟨h, he⟩
              · exfalso; have := hinj 3 0 (by omega) (by omega) (by rw [Nat.zero_mul, Nat.zero_mod]; exact h); omega
              · exfalso; rw [← h] at he; have := hinj 3 1 (by omega) (by omega) (by rw [Nat.one_mul, Nat.mod_eq_of_lt q.isLt]; exact he); omega
              · exfalso; rw [← h] at he; have := hinj 3 2 (by omega) (by omega) he; omega
              · exact Fin.ext h
              · exfalso; rw [← h] at he; have := hinj 3 4 (by omega) (by omega) he; omega
          · have h4s : B3 (q, ⟨(4 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p4) := hp4_spec q
            rw [h4s]; dsimp [b3Mem]; rw [hqne0]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            constructor
            · intro h; subst h; right; exact ⟨rfl, rfl⟩
            · intro hor; rcases hor with (((⟨h, _⟩ | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, _⟩
              · exfalso; have := hinj 4 0 (by omega) (by omega) (by rw [Nat.zero_mul, Nat.zero_mod]; exact h); omega
              · exfalso; rw [← h] at he; have := hinj 4 1 (by omega) (by omega) (by rw [Nat.one_mul, Nat.mod_eq_of_lt q.isLt]; exact he); omega
              · exfalso; rw [← h] at he; have := hinj 4 2 (by omega) (by omega) he; omega
              · exfalso; rw [← h] at he; have := hinj 4 3 (by omega) (by omega) he; omega
              · exact Fin.ext h
      have hp_mem : ∀ x : Fin 5, x.val ≠ 0 → x.val ∈ ([1, 2, 3, 4] : List Nat) := by decide
      have hbad := List.all_eq_true.mp allB3Bad_decide (a, b) hab_mem
      have hbad := List.all_eq_true.mp hbad p1.val (hp_mem p1 hp1_ne)
      have hbad := List.all_eq_true.mp hbad p2.val (hp_mem p2 hp2_ne)
      have hbad := List.all_eq_true.mp hbad p3.val (hp_mem p3 hp3_ne)
      have hbad := List.all_eq_true.mp hbad p4.val (hp_mem p4 hp4_ne)
      rcases exists_bad_line_of_hasBadLineB3 B3 (b3Mem a b p1.val p2.val p3.val p4.val) hB3_eq_mem hbad with ⟨L, h0 | h4'⟩
      · have := lineCard5_ge1_of_blocking B3 hB3_block L; omega
      · have := hB3_max3 L; omega

end AG25Classification

/-! ## Section 8: Exact Pure-Integer `Cyc5Z` SOS Certificates for All 4 Case B4 Orbits,
    Strict Quantum Lower Bound `β_Q(5) ≥ 10`,
    and Pure-State Upper Bound `β_Q^pure(5) ≤ 13` (tightened to exact `β_Q(5) = 10` & `β_Q^pure(5) ≤ 12` in Section 10) -/

section QuantumJamisonP5

/-! ### 8.1 Integer-to-`OrdField` Homomorphism `fOfInt` -/

section IntEmbed
variable {F : Type} [OrdField F]

/-- Canonical ring homomorphism `ℤ → F` into any linearly ordered field `F`. -/
def fOfInt (n : Int) : F :=
  match n with
  | Int.ofNat k => fOfNat k
  | Int.negSucc k => fNeg (fOfNat (k + 1))

private theorem fOfInt_zero : (fOfInt 0 : F) = fZero := rfl
private theorem fOfInt_one : (fOfInt 1 : F) = fOne := fZero_add fOne

private theorem fOfInt_neg (n : Int) : (fOfInt (-n) : F) = fNeg (fOfInt n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact fNeg_zero.symm
    | succ m => rfl
  | negSucc k =>
    change (fOfNat (k + 1) : F) = fNeg (fNeg (fOfNat (k + 1)))
    exact (fNeg_neg _).symm

private theorem fOfNat_sub_of_le {a b : Nat} (h : b ≤ a) :
    (fOfNat (a - b) : F) = fSub (fOfNat a) (fOfNat b) := by
  have hab : a - b + b = a := Nat.sub_add_cancel h
  have hadd : fAdd (fOfNat (a - b) : F) (fOfNat b) = fOfNat a := by
    rw [← fOfNat_add, hab]
  calc (fOfNat (a - b) : F) = fAdd (fOfNat (a - b)) fZero := (fAdd_zero _).symm
    _ = fAdd (fOfNat (a - b)) (fAdd (fOfNat b) (fNeg (fOfNat b))) := by rw [fAdd_neg]
    _ = fAdd (fAdd (fOfNat (a - b)) (fOfNat b)) (fNeg (fOfNat b)) := (fAdd_assoc _ _ _).symm
    _ = fSub (fOfNat a) (fOfNat b) := by rw [hadd]

private theorem fOfInt_subNat (a b : Nat) :
    (fOfInt ((a : Int) - (b : Int)) : F) = fSub (fOfNat a) (fOfNat b) := by
  by_cases h : b ≤ a
  · have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [heq]; exact fOfNat_sub_of_le h
  · have hlt : a < b := by omega
    have heq : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [heq]
    change fNeg (fOfNat (b - a - 1 + 1) : F) = fSub (fOfNat a) (fOfNat b)
    have h1 : b - a - 1 + 1 = b - a := by omega
    rw [h1, fOfNat_sub_of_le (by omega : a ≤ b)]
    unfold fSub
    rw [fNeg_add_distrib, fNeg_neg, fAdd_comm]

private theorem fOfInt_add (x y : Int) :
    (fOfInt (x + y) : F) = fAdd (fOfInt x) (fOfInt y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change (fOfNat (a + b) : F) = fAdd (fOfNat a) (fOfNat b)
      exact fOfNat_add a b
    | negSucc b =>
      have heq : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + (-((b + 1 : Nat) : Int)) = _; omega
      rw [heq, fOfInt_subNat]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have heq : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        change (-((a + 1 : Nat) : Int)) + (b : Int) = _; omega
      rw [heq, fOfInt_subNat]; unfold fSub; rw [fAdd_comm]; rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [heq]
      change fNeg (fOfNat (a + b + 1 + 1) : F) = fAdd (fNeg (fOfNat (a + 1))) (fNeg (fOfNat (b + 1)))
      have h1 : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [h1, fOfNat_add, fNeg_add_distrib]

private theorem fOfInt_sub (x y : Int) :
    (fOfInt (x - y) : F) = fSub (fOfInt x) (fOfInt y) := by
  rw [Int.sub_eq_add_neg, fOfInt_add, fOfInt_neg]

private theorem fOfInt_mul (x y : Int) :
    (fOfInt (x * y) : F) = fMul (fOfInt x) (fOfInt y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change (fOfNat (a * b) : F) = fMul (fOfNat a) (fOfNat b)
      exact fOfNat_mul a b
    | negSucc b =>
      have heq : Int.ofNat a * Int.negSucc b = -(Int.ofNat (a * (b + 1))) := by
        change (a : Int) * (-((b + 1 : Nat) : Int)) = -(((a * (b + 1) : Nat) : Int))
        rw [Int.mul_neg, Int.natCast_mul]
      rw [heq, fOfInt_neg]
      change fNeg (fOfNat (a * (b + 1)) : F) = fMul (fOfNat a) (fNeg (fOfNat (b + 1)))
      rw [fOfNat_mul, fMul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have heq : Int.negSucc a * Int.ofNat b = -(Int.ofNat ((a + 1) * b)) := by
        change (-((a + 1 : Nat) : Int)) * (b : Int) = -((((a + 1) * b : Nat) : Int))
        rw [Int.neg_mul, Int.natCast_mul]
      rw [heq, fOfInt_neg]
      change fNeg (fOfNat ((a + 1) * b) : F) = fMul (fNeg (fOfNat (a + 1))) (fOfNat b)
      rw [fOfNat_mul, fNeg_mul]
    | negSucc b =>
      have heq : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change (-((a + 1 : Nat) : Int)) * (-((b + 1 : Nat) : Int)) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.natCast_mul]
      rw [heq]
      change (fOfNat ((a + 1) * (b + 1)) : F) = fMul (fNeg (fOfNat (a + 1))) (fNeg (fOfNat (b + 1)))
      rw [fOfNat_mul, fNeg_mul_neg]

private theorem fOfInt_pos {n : Int} (hn : 0 < n) : fLt (fZero : F) (fOfInt n) := by
  cases n with
  | ofNat k =>
    have hk : 0 < k := by change (0 : Int) < (k : Int) at hn; omega
    exact fOfNat_pos hk
  | negSucc k => omega

private theorem fOfInt_nonneg {n : Int} (hn : 0 ≤ n) : fLe (fZero : F) (fOfInt n) := by
  by_cases h0 : n = 0
  · subst h0; exact fLe_refl fZero
  · exact fLe_of_lt (fOfInt_pos (by omega))

end IntEmbed

/-! ### 8.2 Pure-Integer Cyclotomic Ring `ℤ[ζ_5]` (`Cyc5Z`) & Exact Kernel Evaluator -/

/-- Exact element `a0 + a1·ζ + a2·ζ² + a3·ζ³ ∈ ℤ[ζ_5]` (zero fractions, zero `Nat.gcd`). -/
structure Cyc5Z where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq

private def czZero : Cyc5Z := ⟨0, 0, 0, 0⟩

private def czAdd (x y : Cyc5Z) : Cyc5Z :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

private def czScale (k : Int) (x : Cyc5Z) : Cyc5Z :=
  ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3⟩

private def czPow5 (k : Nat) : Cyc5Z :=
  match k % 5 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

private def czConj (x : Cyc5Z) : Cyc5Z :=
  ⟨x.a0 - x.a1, -x.a1, x.a3 - x.a1, x.a2 - x.a1⟩

private def czMul (x y : Cyc5Z) : Cyc5Z :=
  let p0 := x.a0 * y.a0 + x.a2 * y.a3 + x.a3 * y.a2
  let p1 := x.a0 * y.a1 + x.a1 * y.a0 + x.a3 * y.a3
  let p2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let p3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0
  let p4 := x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1
  ⟨p0 - p4, p1 - p4, p2 - p4, p3 - p4⟩

/-- Exact encoding of `p + q·θ ∈ ℤ[θ] ⊂ ℤ[ζ_5]` where `θ = ζ + ζ⁴ = -1 - ζ² - ζ³`. -/
private def czRealAB (p q : Int) : Cyc5Z := ⟨p - q, 0, -q, -q⟩

/-- Exact pure-integer positivity predicate for `p + q·θ > 0` when `θ > 0` and `θ² + θ = 1`. -/
private def posThetaZ (p q : Int) : Bool :=
  (decide (0 ≤ p) && decide (0 ≤ q) && (decide (0 < p) || decide (0 < q))) ||
  (decide (0 < p) && decide (q < 0) && decide (q * q < p * p - p * q)) ||
  (decide (p < 0) && decide (0 < q) && decide (p * p - p * q < q * q))

section Cyc5ZSoundness
variable {F : Type} [OrdField F]

/-- Evaluation homomorphism `ℤ[ζ_5] → Cx F` sending `ζ_5 ↦ ζ`. -/
def evalCyc5Z (ζ : Cx F) (x : Cyc5Z) : Cx F :=
  cxAdd (cxAdd (cxReal (fOfInt x.a0)) (cxScale (fOfInt x.a1) ζ))
        (cxAdd (cxScale (fOfInt x.a2) (cxPow ζ 2)) (cxScale (fOfInt x.a3) (cxPow ζ 3)))

private theorem cxSum5_eq (g : Fin 5 → Cx F) :
    cxSum g = cxAdd (cxAdd (cxAdd (cxAdd (g 0) (g 1)) (g 2)) (g 3)) (g 4) := by
  change cxAdd (cxAdd (cxAdd (cxAdd (cxAdd cxZero (g 0)) (g 1)) (g 2)) (g 3)) (g 4) = _
  rw [cxZero_add]

private theorem fSum5_eq (g : Fin 5 → F) :
    fSum g = fAdd (fAdd (fAdd (fAdd (g 0) (g 1)) (g 2)) (g 3)) (g 4) := by
  change fAdd (fAdd (fAdd (fAdd (fAdd fZero (g 0)) (g 1)) (g 2)) (g 3)) (g 4) = _
  rw [fZero_add]

private theorem cxPow_succ_eq (z : Cx F) (n : Nat) : cxPow z (n + 1) = cxMul (cxPow z n) z := rfl
private theorem cxPow_one_eq (z : Cx F) : cxPow z 1 = z := cxOne_mul z

private theorem cxScale_add (a b : F) (z : Cx F) :
    cxScale (fAdd a b) z = cxAdd (cxScale a z) (cxScale b z) := by
  rw [cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxReal_add, cxRight_distrib]

private theorem cxScale_neg (a : F) (z : Cx F) :
    cxScale (fNeg a) z = cxNeg (cxScale a z) := by
  rw [cxScale_eq_mul, cxScale_eq_mul]
  have h : cxReal (fNeg a) = cxNeg (cxReal a) := cxExt rfl fNeg_zero.symm
  rw [h, cxNeg_mul]

private theorem cxScale_sub (a b : F) (z : Cx F) :
    cxScale (fSub a b) z = cxSub (cxScale a z) (cxScale b z) := by
  unfold fSub cxSub; rw [cxScale_add, cxScale_neg]

private theorem cxScale_mul_assoc (a b : F) (z : Cx F) :
    cxScale (fMul a b) z = cxScale a (cxScale b z) := by
  rw [cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxReal_mul, cxMul_assoc]

private theorem cxScale_zero_left (z : Cx F) : cxScale (fZero : F) z = cxZero := by
  rw [cxScale_eq_mul]; exact cxZero_mul z

private theorem cxScale_one_left (z : Cx F) : cxScale (fOne : F) z = z := by
  rw [cxScale_eq_mul]; exact cxOne_mul z

private theorem cxScale_cxAdd (a : F) (z w : Cx F) :
    cxScale a (cxAdd z w) = cxAdd (cxScale a z) (cxScale a w) := by
  rw [cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxLeft_distrib]

private theorem cxScale_cxMul (a b : F) (z w : Cx F) :
    cxMul (cxScale a z) (cxScale b w) = cxScale (fMul a b) (cxMul z w) := by
  rw [cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxReal_mul,
      cxMul_assoc (cxReal a) z, ← cxMul_assoc z (cxReal b) w, cxMul_comm z (cxReal b),
      cxMul_assoc (cxReal b) z w, ← cxMul_assoc (cxReal a) (cxReal b)]

private theorem cxConj_scale (a : F) (z : Cx F) :
    cxConj (cxScale a z) = cxScale a (cxConj z) := by
  rw [cxScale_eq_mul, cxScale_eq_mul, cxConj_mul]
  have : cxConj (cxReal a) = cxReal a := cxExt rfl fNeg_zero
  rw [this]

private theorem cxNeg_eq_of_add {a b : Cx F} (h : cxAdd a b = cxZero) : b = cxNeg a := by
  calc b = cxAdd cxZero b := (cxZero_add b).symm
    _ = cxAdd (cxAdd (cxNeg a) a) b := by rw [cxNeg_add]
    _ = cxAdd (cxNeg a) (cxAdd a b) := cxAdd_assoc _ _ _
    _ = cxNeg a := by rw [h, cxAdd_zero]

private theorem cxNeg_add_distrib (a b : Cx F) : cxNeg (cxAdd a b) = cxAdd (cxNeg a) (cxNeg b) :=
  cxExt (fNeg_add_distrib _ _) (fNeg_add_distrib _ _)

/-- Fundamental cyclotomic relation `ζ⁴ = -(1 + ζ + ζ² + ζ³)` for any `IsPrimRoot 5 ζ`. -/
private theorem primRoot5_pow4 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    cxPow ζ 4 = cxNeg (cxAdd (cxAdd cxOne ζ) (cxAdd (cxPow ζ 2) (cxPow ζ 3))) := by
  have hsum := hζ.sum_zero
  rw [cxSum5_eq] at hsum
  have h0 : cxPow ζ (0 : Fin 5).val = cxOne := rfl
  have h1 : cxPow ζ (1 : Fin 5).val = ζ := cxOne_mul ζ
  have h2 : cxPow ζ (2 : Fin 5).val = cxPow ζ 2 := rfl
  have h3 : cxPow ζ (3 : Fin 5).val = cxPow ζ 3 := rfl
  have h4 : cxPow ζ (4 : Fin 5).val = cxPow ζ 4 := rfl
  rw [h0, h1, h2, h3, h4] at hsum
  have hreg : cxAdd (cxAdd (cxAdd cxOne ζ) (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxPow ζ 4) = cxZero := by
    rw [← cxAdd_assoc (cxAdd cxOne ζ) (cxPow ζ 2) (cxPow ζ 3)]; exact hsum
  exact cxNeg_eq_of_add hreg

/-- For any `IsPrimRoot 5 ζ`, `θ := 2·ζ.re` satisfies `cxReal θ = ζ + ζ⁴ = -(1 + ζ² + ζ³)` and `θ² + θ = 1`. -/
private theorem theta5_identities {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    let θ : F := fAdd ζ.re ζ.re
    cxReal θ = cxAdd ζ (cxPow ζ 4) ∧
    cxReal θ = cxNeg (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3))) ∧
    fAdd (fMul θ θ) θ = fOne := by
  have hconj1 : cxConj ζ = cxPow ζ 4 := by
    have h := cxConj_primRoot_pow hζ (by omega) 1
    simpa [cxPow_one_eq] using h
  have hreal : cxReal (fAdd ζ.re ζ.re) = cxAdd ζ (cxPow ζ 4) := by
    rw [← hconj1]
    exact cxExt rfl (fAdd_neg ζ.im).symm
  have hneg3 : cxAdd ζ (cxPow ζ 4) = cxNeg (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3))) := by
    apply cxNeg_eq_of_add
    have h4 := primRoot5_pow4 hζ
    calc cxAdd (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxAdd ζ (cxPow ζ 4))
        = cxAdd (cxAdd (cxAdd cxOne ζ) (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxPow ζ 4) := by
            rw [← cxAdd_assoc, cxAdd_assoc cxOne, cxAdd_comm (cxAdd (cxPow ζ 2) (cxPow ζ 3)) ζ,
                ← cxAdd_assoc cxOne ζ]
      _ = cxZero := by rw [h4, cxAdd_neg]
  have hquad_cx : cxAdd (cxMul (cxReal (fAdd ζ.re ζ.re)) (cxReal (fAdd ζ.re ζ.re)))
                        (cxReal (fAdd ζ.re ζ.re)) = cxOne := by
    rw [hreal]
    have hsq : cxMul (cxAdd ζ (cxPow ζ 4)) (cxAdd ζ (cxPow ζ 4)) =
               cxAdd (cxAdd cxOne cxOne) (cxAdd (cxPow ζ 2) (cxPow ζ 3)) := by
      rw [cxLeft_distrib, cxRight_distrib, cxRight_distrib]
      have p11 : cxMul ζ ζ = cxPow ζ 2 := by
        change cxMul ζ ζ = cxMul (cxMul cxOne ζ) ζ; rw [cxOne_mul]
      have p14 : cxMul ζ (cxPow ζ 4) = cxOne := by
        rw [cxMul_comm, ← cxPow_succ_eq]; exact hζ.pow_p
      have p41 : cxMul (cxPow ζ 4) ζ = cxOne := by rw [cxMul_comm]; exact p14
      have p44 : cxMul (cxPow ζ 4) (cxPow ζ 4) = cxPow ζ 3 := by
        rw [← cxPow_add, ← cxPow_mod hζ (4 + 4) (by omega)]
      rw [p11, p14, p41, p44]
      rw [cxAdd_comm (cxPow ζ 2) cxOne, cxAdd_assoc cxOne (cxPow ζ 2),
          ← cxAdd_assoc (cxPow ζ 2) cxOne (cxPow ζ 3), cxAdd_comm (cxPow ζ 2) cxOne,
          cxAdd_assoc cxOne (cxPow ζ 2) (cxPow ζ 3), ← cxAdd_assoc cxOne cxOne]
    rw [hsq]
    have hsum0 : cxAdd (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxAdd ζ (cxPow ζ 4)) = cxZero := by
      rw [hneg3, cxAdd_neg]
    calc cxAdd (cxAdd (cxAdd cxOne cxOne) (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxAdd ζ (cxPow ζ 4))
        = cxAdd cxOne (cxAdd (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3))) (cxAdd ζ (cxPow ζ 4))) := by
            rw [cxAdd_assoc cxOne cxOne, cxAdd_assoc cxOne]
      _ = cxOne := by rw [hsum0, cxAdd_zero]
  refine ⟨hreal, hreal.trans hneg3, ?_⟩
  have hre := congrArg Cx.re hquad_cx
  rw [← cxReal_mul, ← cxReal_add] at hre
  exact hre

/-- Pure ordered-field positivity of `p + q·θ` whenever `0 < θ`, `θ² + θ = 1`, and `posThetaZ p q = true`. -/
private theorem posThetaZ_sound (θ : F) (hθ : fLt fZero θ) (hquad : fAdd (fMul θ θ) θ = fOne)
    (p q : Int) (hpos : posThetaZ p q = true) :
    fLt fZero (fAdd (fOfInt p) (fMul (fOfInt q) θ)) := by
  unfold posThetaZ at hpos
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpos
  have hfac : ∀ a b : F,
      fMul (fAdd a (fMul b θ)) (fAdd a (fSub (fNeg b) (fMul b θ))) =
      fSub (fSub (fMul a a) (fMul a b)) (fMul b b) := by
    intro a b
    -- `(a + bθ)(a - b - bθ) = a² - ab - b²(θ + θ²) = a² - ab - b²`
    have hθ2 : fAdd (fMul θ θ) θ = fOne := hquad
    unfold fSub
    rw [fLeft_distrib, fRight_distrib, fRight_distrib, fLeft_distrib a, fLeft_distrib (fMul b θ)]
    have t1 : fMul (fMul b θ) a = fMul a (fMul b θ) := fMul_comm _ _
    have t2 : fMul a (fNeg (fMul b θ)) = fNeg (fMul a (fMul b θ)) := fMul_neg _ _
    have t3 : fMul a (fNeg b) = fNeg (fMul a b) := fMul_neg _ _
    have t4 : fMul (fMul b θ) (fNeg b) = fNeg (fMul (fMul b b) θ) := by
      rw [fMul_neg, fMul_comm (fMul b θ) b, ← fMul_assoc]
    have t5 : fMul (fMul b θ) (fNeg (fMul b θ)) = fNeg (fMul (fMul b b) (fMul θ θ)) := by
      rw [fMul_neg, fMul_assoc b θ (fMul b θ), ← fMul_assoc θ b θ, fMul_comm θ b,
          fMul_assoc b θ θ, ← fMul_assoc b b (fMul θ θ)]
    have t6 : fAdd (fNeg (fMul (fMul b b) θ)) (fNeg (fMul (fMul b b) (fMul θ θ))) = fNeg (fMul b b) := by
      rw [← fNeg_add_distrib, ← fLeft_distrib, fAdd_comm θ (fMul θ θ), hθ2, fMul_one]
    rw [t1, t2, t3, t4, t5]
    have hcancel : ∀ u v w x y : F,
        fAdd (fAdd u w) (fAdd (fAdd v (fNeg w)) (fAdd x y)) = fAdd (fAdd u v) (fAdd x y) := by
      intro u v w x y
      rw [← fAdd_assoc (fAdd u w) (fAdd v (fNeg w)), fAdd_assoc u w (fAdd v (fNeg w)),
          fAdd_comm v (fNeg w), ← fAdd_assoc w (fNeg w) v, fAdd_neg, fZero_add]
    calc fAdd (fAdd (fMul a a) (fMul a (fMul b θ)))
              (fAdd (fAdd (fNeg (fMul a b)) (fNeg (fMul a (fMul b θ))))
                    (fAdd (fNeg (fMul (fMul b b) θ)) (fNeg (fMul (fMul b b) (fMul θ θ)))))
        = fAdd (fAdd (fMul a a) (fNeg (fMul a b)))
               (fAdd (fNeg (fMul (fMul b b) θ)) (fNeg (fMul (fMul b b) (fMul θ θ)))) :=
            hcancel _ _ _ _ _
      _ = fAdd (fAdd (fMul a a) (fNeg (fMul a b))) (fNeg (fMul b b)) := by rw [t6]
  rcases hpos with ((⟨⟨hp0, hq0⟩, hp_pos | hq_pos⟩ | ⟨⟨hp_pos, hq_neg⟩, hdisc⟩) | ⟨⟨hp_neg, hq_pos⟩, hdisc⟩)
  · have h1 := fAdd_lt_add_of_le_of_lt (fMul_nonneg (fOfInt_nonneg hq0) (fLe_of_lt hθ)) (fOfInt_pos hp_pos)
    rw [fAdd_zero, fAdd_comm] at h1; exact h1
  · have h1 := fAdd_lt_add_of_le_of_lt (fOfInt_nonneg hp0) (fMul_pos (fOfInt_pos hq_pos) hθ)
    rw [fZero_add] at h1; exact h1
  · -- Branch 2: `p > 0`, `q < 0`, `q² < p² - pq`. Note `a - b - bθ = p + (-q) + (-q)θ > 0`!
    have hP : fLt (fZero : F) (fOfInt p) := fOfInt_pos hp_pos
    have hQ : fLt (fZero : F) (fNeg (fOfInt q)) := by rw [← fOfInt_neg]; exact fOfInt_pos (by omega)
    have hfac2_pos : fLt (fZero : F) (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ))) := by
      unfold fSub; rw [← fNeg_mul]
      exact fAdd_pos hP (fAdd_pos hQ (fMul_pos hQ hθ))
    have hprod_pos : fLt (fZero : F) (fMul (fAdd (fOfInt p) (fMul (fOfInt q) θ))
                                           (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ)))) := by
      rw [hfac (fOfInt p) (fOfInt q)]
      have hval : fSub (fSub (fMul (fOfInt p : F) (fOfInt p)) (fMul (fOfInt p) (fOfInt q)))
                       (fMul (fOfInt q) (fOfInt q)) = fOfInt (p * p - p * q - q * q) := by
        rw [fOfInt_sub, fOfInt_sub, fOfInt_mul, fOfInt_mul, fOfInt_mul]
      rw [hval]; exact fOfInt_pos (by omega)
    rcases OrdField.lt_total fZero (fAdd (fOfInt p) (fMul (fOfInt q) θ)) with hlt | heq | hgt
    · exact hlt
    · rw [← heq, fZero_mul] at hprod_pos; exact (OrdField.lt_irrefl fZero hprod_pos).elim
    · have hneg : fLt (fMul (fAdd (fOfInt p) (fMul (fOfInt q) θ))
                            (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ)))) fZero := by
        rw [fMul_comm]; exact fMul_lt_of_pos_of_neg hfac2_pos hgt
      exact (OrdField.lt_irrefl fZero (OrdField.lt_trans _ _ _ hprod_pos hneg)).elim
  · -- Branch 3: `p < 0`, `q > 0`, `p² - pq < q²`. Note `-(a - b - bθ) = (-p) + q + qθ > 0`!
    have hP : fLt (fZero : F) (fNeg (fOfInt p)) := by rw [← fOfInt_neg]; exact fOfInt_pos (by omega)
    have hQ : fLt (fZero : F) (fOfInt q) := fOfInt_pos hq_pos
    have hfac2_neg : fLt (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ))) (fZero : F) := by
      have hneg_pos : fLt (fZero : F) (fNeg (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ)))) := by
        unfold fSub; rw [fNeg_add_distrib, fNeg_add_distrib, fNeg_neg, fNeg_neg]
        exact fAdd_pos hP (fAdd_pos hQ (fMul_pos hQ hθ))
      have := fNeg_lt_neg hneg_pos; rw [fNeg_neg, fNeg_zero] at this; exact this
    have hprod_neg : fLt (fMul (fAdd (fOfInt p) (fMul (fOfInt q) θ))
                               (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ)))) (fZero : F) := by
      rw [hfac (fOfInt p) (fOfInt q)]
      have hval : fSub (fSub (fMul (fOfInt p : F) (fOfInt p)) (fMul (fOfInt p) (fOfInt q)))
                       (fMul (fOfInt q) (fOfInt q)) = fNeg (fOfInt (q * q - (p * p - p * q))) := by
        rw [← fOfInt_neg]
        have : -(q * q - (p * p - p * q)) = p * p - p * q - q * q := by omega
        rw [this, fOfInt_sub, fOfInt_sub, fOfInt_mul, fOfInt_mul, fOfInt_mul]
      rw [hval]
      have h := fNeg_lt_neg (fOfInt_pos (by omega : 0 < q * q - (p * p - p * q)) : fLt (fZero : F) _)
      rwa [fNeg_zero] at h
    rcases OrdField.lt_total fZero (fAdd (fOfInt p) (fMul (fOfInt q) θ)) with hlt | heq | hgt
    · exact hlt
    · rw [← heq, fZero_mul] at hprod_neg; exact (OrdField.lt_irrefl fZero hprod_neg).elim
    · have hpos' : fLt (fZero : F) (fMul (fAdd (fOfInt p) (fMul (fOfInt q) θ))
                                         (fAdd (fOfInt p) (fSub (fNeg (fOfInt q)) (fMul (fOfInt q) θ)))) := by
        rw [← fNeg_mul_neg]; exact fMul_pos (fNeg_pos_of_neg hgt) (fNeg_pos_of_neg hfac2_neg)
      exact (OrdField.lt_irrefl fZero (OrdField.lt_trans _ _ _ hpos' hprod_neg)).elim

private theorem evalCyc5Z_zero (ζ : Cx F) : evalCyc5Z ζ czZero = cxZero := by
  unfold evalCyc5Z czZero
  rw [fOfInt_zero, cxScale_zero_left, cxScale_zero_left, cxScale_zero_left]
  change cxAdd (cxAdd cxZero cxZero) (cxAdd cxZero cxZero) = cxZero
  rw [cxAdd_zero, cxAdd_zero]

private theorem evalCyc5Z_add (ζ : Cx F) (x y : Cyc5Z) :
    evalCyc5Z ζ (czAdd x y) = cxAdd (evalCyc5Z ζ x) (evalCyc5Z ζ y) := by
  unfold evalCyc5Z czAdd
  simp only [fOfInt_add, cxReal_add, cxScale_add]
  have h4 : ∀ a b c d : Cx F, cxAdd (cxAdd a b) (cxAdd c d) = cxAdd (cxAdd a c) (cxAdd b d) := by
    intro a b c d
    rw [cxAdd_assoc a b, ← cxAdd_assoc b c d, cxAdd_comm b c, cxAdd_assoc c b d, ← cxAdd_assoc a c]
  rw [h4 (cxReal (fOfInt x.a0)) (cxReal (fOfInt y.a0)) (cxScale (fOfInt x.a1) ζ) (cxScale (fOfInt y.a1) ζ),
      h4 (cxScale (fOfInt x.a2) (cxPow ζ 2)) (cxScale (fOfInt y.a2) (cxPow ζ 2))
         (cxScale (fOfInt x.a3) (cxPow ζ 3)) (cxScale (fOfInt y.a3) (cxPow ζ 3)),
      h4]

private theorem evalCyc5Z_scale (ζ : Cx F) (k : Int) (x : Cyc5Z) :
    evalCyc5Z ζ (czScale k x) = cxScale (fOfInt k) (evalCyc5Z ζ x) := by
  unfold evalCyc5Z czScale
  simp only [fOfInt_mul, cxScale_cxAdd, cxScale_mul_assoc]
  congr 1; congr 1
  rw [cxScale_eq_mul, cxReal_mul]

private theorem evalCyc5Z_pow5 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (k : Nat) :
    evalCyc5Z ζ (czPow5 k) = cxPow ζ (k % 5) := by
  unfold czPow5
  have hlt : k % 5 < 5 := Nat.mod_lt k (by omega)
  have h5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases h5 with h | h | h | h | h <;> rw [h]
  · change cxAdd (cxAdd (cxReal (fOfInt 1)) (cxScale (fOfInt 0) ζ))
           (cxAdd (cxScale (fOfInt 0) (cxPow ζ 2)) (cxScale (fOfInt 0) (cxPow ζ 3))) = cxPow ζ 0
    rw [fOfInt_one, fOfInt_zero, cxScale_zero_left, cxScale_zero_left, cxScale_zero_left,
        cxAdd_zero, cxAdd_zero, cxAdd_zero]; rfl
  · change cxAdd (cxAdd (cxReal (fOfInt 0)) (cxScale (fOfInt 1) ζ))
           (cxAdd (cxScale (fOfInt 0) (cxPow ζ 2)) (cxScale (fOfInt 0) (cxPow ζ 3))) = cxPow ζ 1
    rw [fOfInt_zero, fOfInt_one, cxScale_one_left, cxScale_zero_left, cxScale_zero_left]
    change cxAdd (cxAdd cxZero ζ) (cxAdd cxZero cxZero) = cxPow ζ 1
    rw [cxZero_add, cxAdd_zero, cxAdd_zero, cxPow_one_eq]
  · change cxAdd (cxAdd (cxReal (fOfInt 0)) (cxScale (fOfInt 0) ζ))
           (cxAdd (cxScale (fOfInt 1) (cxPow ζ 2)) (cxScale (fOfInt 0) (cxPow ζ 3))) = cxPow ζ 2
    rw [fOfInt_zero, fOfInt_one, cxScale_one_left, cxScale_zero_left, cxScale_zero_left]
    change cxAdd (cxAdd cxZero cxZero) (cxAdd (cxPow ζ 2) cxZero) = cxPow ζ 2
    rw [cxAdd_zero, cxAdd_zero, cxZero_add]
  · change cxAdd (cxAdd (cxReal (fOfInt 0)) (cxScale (fOfInt 0) ζ))
           (cxAdd (cxScale (fOfInt 0) (cxPow ζ 2)) (cxScale (fOfInt 1) (cxPow ζ 3))) = cxPow ζ 3
    rw [fOfInt_zero, fOfInt_one, cxScale_one_left, cxScale_zero_left, cxScale_zero_left]
    change cxAdd (cxAdd cxZero cxZero) (cxAdd cxZero (cxPow ζ 3)) = cxPow ζ 3
    rw [cxAdd_zero, cxZero_add, cxZero_add]
  · change cxAdd (cxAdd (cxReal (fOfInt (-1))) (cxScale (fOfInt (-1)) ζ))
           (cxAdd (cxScale (fOfInt (-1)) (cxPow ζ 2)) (cxScale (fOfInt (-1)) (cxPow ζ 3))) = cxPow ζ 4
    have hm1 : (fOfInt (-1) : F) = fNeg fOne := by rw [fOfInt_neg, fOfInt_one]
    rw [hm1, cxScale_neg, cxScale_neg, cxScale_neg, cxScale_one_left, cxScale_one_left, cxScale_one_left]
    have hneg1 : cxReal (fNeg (fOne : F)) = cxNeg cxOne := cxExt rfl (fNeg_zero (F := F)).symm
    rw [hneg1, ← cxNeg_add_distrib, ← cxNeg_add_distrib, ← cxNeg_add_distrib, primRoot5_pow4 hζ]

private theorem evalCyc5Z_realAB {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (p q : Int) :
    evalCyc5Z ζ (czRealAB p q) = cxReal (fAdd (fOfInt p) (fMul (fOfInt q) (fAdd ζ.re ζ.re))) := by
  have hθ := (theta5_identities hζ).2.1
  rw [cxReal_add, cxReal_mul, hθ]
  unfold evalCyc5Z czRealAB; dsimp only
  rw [fOfInt_sub, fOfInt_zero, fOfInt_neg, cxScale_zero_left, cxAdd_zero,
      cxScale_neg, cxScale_neg, cxScale_eq_mul (fOfInt q), cxMul_neg,
      cxLeft_distrib (cxReal (fOfInt q)) cxOne, cxMul_one,
      cxLeft_distrib (cxReal (fOfInt q)) (cxPow ζ 2) (cxPow ζ 3),
      cxNeg_add_distrib, cxNeg_add_distrib, ← cxScale_eq_mul, ← cxScale_eq_mul]
  have hsub : cxReal (fSub (fOfInt p : F) (fOfInt q)) =
              cxAdd (cxReal (fOfInt p : F)) (cxNeg (cxReal (fOfInt q : F))) := by
    unfold fSub; rw [cxReal_add]
    exact congrArg (cxAdd (cxReal (fOfInt p : F))) (cxExt rfl (fNeg_zero (F := F)).symm)
  rw [hsub, cxAdd_assoc]

private theorem evalCyc5Z_conj {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (x : Cyc5Z) :
    evalCyc5Z ζ (czConj x) = cxConj (evalCyc5Z ζ x) := by
  have hc1 : cxConj ζ = cxPow ζ 4 := by
    have h := cxConj_primRoot_pow hζ (by omega) 1; simpa [cxPow_one_eq] using h
  have hc2 : cxConj (cxPow ζ 2) = cxPow ζ 3 := by
    have h := cxConj_primRoot_pow hζ (by omega) 2; exact h
  have hc3 : cxConj (cxPow ζ 3) = cxPow ζ 2 := by
    have h := cxConj_primRoot_pow hζ (by omega) 3; exact h
  have h4 := primRoot5_pow4 hζ
  unfold evalCyc5Z czConj; dsimp only
  simp only [fOfInt_sub, fOfInt_neg, cxConj_add, cxConj_scale, hc1, hc2, hc3]
  have hcR : cxConj (cxReal (fOfInt x.a0 : F)) = cxReal (fOfInt x.a0 : F) := cxExt rfl fNeg_zero
  rw [hcR, h4, cxScale_eq_mul (fOfInt x.a1), cxMul_neg, cxLeft_distrib, cxLeft_distrib, cxLeft_distrib,
      cxMul_one, cxNeg_add_distrib, cxNeg_add_distrib, cxNeg_add_distrib,
      ← cxScale_eq_mul, ← cxScale_eq_mul, ← cxScale_eq_mul]
  have hs0 : cxReal (fSub (fOfInt x.a0 : F) (fOfInt x.a1)) =
             cxAdd (cxReal (fOfInt x.a0 : F)) (cxNeg (cxReal (fOfInt x.a1 : F))) := by
    unfold fSub; rw [cxReal_add]
    exact congrArg (cxAdd (cxReal (fOfInt x.a0 : F))) (cxExt rfl (fNeg_zero (F := F)).symm)
  rw [hs0, cxScale_neg, cxScale_sub, cxScale_sub]
  unfold cxSub
  have hperm : ∀ A B C D E F1 G : Cx F,
      cxAdd (cxAdd (cxAdd A B) C) (cxAdd (cxAdd D E) (cxAdd F1 G)) =
      cxAdd (cxAdd A (cxAdd (cxAdd B C) (cxAdd E G))) (cxAdd F1 D) := by
    intro A B C D E F1 G
    have hL : cxAdd (cxAdd (cxAdd A B) C) (cxAdd (cxAdd D E) (cxAdd F1 G)) =
              cxAdd (cxAdd (cxAdd A (cxAdd B C)) (cxAdd E G)) (cxAdd F1 D) := by
      rw [cxAdd_assoc A B C]
      calc cxAdd (cxAdd A (cxAdd B C)) (cxAdd (cxAdd D E) (cxAdd F1 G))
          = cxAdd (cxAdd A (cxAdd B C)) (cxAdd (cxAdd E G) (cxAdd D F1)) := by
              congr 1
              rw [cxAdd_comm D E, cxAdd_assoc E D (cxAdd F1 G), ← cxAdd_assoc D F1 G,
                  cxAdd_comm (cxAdd D F1) G, ← cxAdd_assoc E G (cxAdd D F1)]
        _ = cxAdd (cxAdd (cxAdd A (cxAdd B C)) (cxAdd E G)) (cxAdd D F1) := (cxAdd_assoc _ _ _).symm
        _ = cxAdd (cxAdd (cxAdd A (cxAdd B C)) (cxAdd E G)) (cxAdd F1 D) := by rw [cxAdd_comm D F1]
    rw [hL, cxAdd_assoc A (cxAdd B C) (cxAdd E G)]
  exact hperm _ _ _ _ _ _ _

private theorem evalCyc5Z_mul {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (x y : Cyc5Z) :
    evalCyc5Z ζ (czMul x y) = cxMul (evalCyc5Z ζ x) (evalCyc5Z ζ y) := by
  have hp4 := primRoot5_pow4 hζ
  have hp5 : cxPow ζ 5 = cxOne := hζ.pow_p
  have hp6 : cxPow ζ 6 = ζ := by rw [← cxPow_mod hζ 6 (by omega)]; exact cxPow_one_eq ζ
  have hmul_pow : ∀ a b : Nat, cxMul (cxPow ζ a) (cxPow ζ b) = cxPow ζ (a + b) :=
    fun a b => (cxPow_add ζ a b).symm
  have hR_eq : ∀ a : F, cxReal a = cxScale a cxOne := fun a => by rw [cxScale_eq_mul, cxMul_one]
  let a0 : F := fOfInt x.a0; let a1 : F := fOfInt x.a1; let a2 : F := fOfInt x.a2; let a3 : F := fOfInt x.a3
  let b0 : F := fOfInt y.a0; let b1 : F := fOfInt y.a1; let b2 : F := fOfInt y.a2; let b3 : F := fOfInt y.a3
  let z1 := ζ; let z2 := cxPow ζ 2; let z3 := cxPow ζ 3; let z4 := cxPow ζ 4
  have hP0 : (fOfInt (x.a0 * y.a0 + x.a2 * y.a3 + x.a3 * y.a2) : F) =
      fAdd (fAdd (fMul a0 b0) (fMul a2 b3)) (fMul a3 b2) := by simp only [fOfInt_add, fOfInt_mul]; rfl
  have hP1 : (fOfInt (x.a0 * y.a1 + x.a1 * y.a0 + x.a3 * y.a3) : F) =
      fAdd (fAdd (fMul a0 b1) (fMul a1 b0)) (fMul a3 b3) := by simp only [fOfInt_add, fOfInt_mul]; rfl
  have hP2 : (fOfInt (x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0) : F) =
      fAdd (fAdd (fMul a0 b2) (fMul a1 b1)) (fMul a2 b0) := by simp only [fOfInt_add, fOfInt_mul]; rfl
  have hP3 : (fOfInt (x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0) : F) =
      fAdd (fAdd (fAdd (fMul a0 b3) (fMul a1 b2)) (fMul a2 b1)) (fMul a3 b0) := by simp only [fOfInt_add, fOfInt_mul]; rfl
  have hP4 : (fOfInt (x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1) : F) =
      fAdd (fAdd (fMul a1 b3) (fMul a2 b2)) (fMul a3 b1) := by simp only [fOfInt_add, fOfInt_mul]; rfl
  let P0 := fAdd (fAdd (fMul a0 b0) (fMul a2 b3)) (fMul a3 b2)
  let P1 := fAdd (fAdd (fMul a0 b1) (fMul a1 b0)) (fMul a3 b3)
  let P2 := fAdd (fAdd (fMul a0 b2) (fMul a1 b1)) (fMul a2 b0)
  let P3 := fAdd (fAdd (fAdd (fMul a0 b3) (fMul a1 b2)) (fMul a2 b1)) (fMul a3 b0)
  let P4 := fAdd (fAdd (fMul a1 b3) (fMul a2 b2)) (fMul a3 b1)
  have hLHS : evalCyc5Z ζ (czMul x y) =
      cxAdd (cxAdd (cxAdd (cxReal P0) (cxScale P1 z1)) (cxAdd (cxScale P2 z2) (cxScale P3 z3)))
            (cxScale P4 z4) := by
    unfold evalCyc5Z czMul
    dsimp only
    simp only [fOfInt_sub, hP0, hP1, hP2, hP3, hP4]
    change cxAdd (cxAdd (cxReal (fSub P0 P4)) (cxScale (fSub P1 P4) z1))
                 (cxAdd (cxScale (fSub P2 P4) z2) (cxScale (fSub P3 P4) z3)) = _
    have hsR : cxReal (fSub P0 P4) = cxAdd (cxReal P0) (cxNeg (cxReal P4)) := by
      unfold fSub; rw [cxReal_add]
      exact congrArg (cxAdd (cxReal P0)) (cxExt rfl (fNeg_zero (F := F)).symm)
    rw [hsR, cxScale_sub, cxScale_sub, cxScale_sub]
    unfold cxSub
    have hz4 : cxScale P4 z4 =
        cxAdd (cxAdd (cxNeg (cxReal P4)) (cxNeg (cxScale P4 z1)))
              (cxAdd (cxNeg (cxScale P4 z2)) (cxNeg (cxScale P4 z3))) := by
      dsimp only [z4]; rw [hp4, cxScale_eq_mul P4, cxMul_neg, cxLeft_distrib, cxLeft_distrib,
        cxLeft_distrib, cxMul_one, cxNeg_add_distrib, cxNeg_add_distrib, cxNeg_add_distrib,
        ← cxScale_eq_mul, ← cxScale_eq_mul, ← cxScale_eq_mul]
    rw [hz4]
    have h4 : ∀ u1 v1 u2 v2 : Cx F,
        cxAdd (cxAdd u1 v1) (cxAdd u2 v2) = cxAdd (cxAdd u1 u2) (cxAdd v1 v2) := by
      intro u1 v1 u2 v2
      rw [cxAdd_assoc u1 v1, ← cxAdd_assoc v1 u2 v2, cxAdd_comm v1 u2, cxAdd_assoc u2 v1 v2, ← cxAdd_assoc u1 u2]
    rw [h4 (cxReal P0) (cxNeg (cxReal P4)) (cxScale P1 z1) (cxNeg (cxScale P1 |> fun _ => cxScale P4 z1)),
        h4 (cxScale P2 z2) (cxNeg (cxScale P4 z2)) (cxScale P3 z3) (cxNeg (cxScale P4 z3)),
        h4]
  rw [hLHS]
  unfold evalCyc5Z
  change _ = cxMul (cxAdd (cxAdd (cxReal a0) (cxScale a1 z1)) (cxAdd (cxScale a2 z2) (cxScale a3 z3)))
                   (cxAdd (cxAdd (cxReal b0) (cxScale b1 z1)) (cxAdd (cxScale b2 z2) (cxScale b3 z3)))
  have hR_z : ∀ (c d : F) (z : Cx F), cxMul (cxReal c) (cxScale d z) = cxScale (fMul c d) z := by
    intro c d z; rw [hR_eq c, cxScale_cxMul, cxOne_mul]
  have hz_R : ∀ (c d : F) (z : Cx F), cxMul (cxScale c z) (cxReal d) = cxScale (fMul c d) z := by
    intro c d z; rw [hR_eq d, cxScale_cxMul, cxMul_one]
  have hz11 : cxMul z1 z1 = z2 := by
    dsimp [z1, z2]; change cxMul ζ ζ = cxMul (cxMul cxOne ζ) ζ; rw [cxOne_mul]
  have hz12 : cxMul z1 z2 = z3 := by
    dsimp [z1, z2, z3]; rw [cxMul_comm]; rfl
  have hz13 : cxMul z1 z3 = z4 := by
    dsimp [z1, z3, z4]; rw [cxMul_comm]; rfl
  have hz21 : cxMul z2 z1 = z3 := by rw [cxMul_comm]; exact hz12
  have hz22 : cxMul z2 z2 = z4 := by dsimp [z2, z4]; rw [hmul_pow]
  have hz23 : cxMul z2 z3 = cxOne := by dsimp [z2, z3]; rw [hmul_pow]; exact hp5
  have hz31 : cxMul z3 z1 = z4 := by rw [cxMul_comm]; exact hz13
  have hz32 : cxMul z3 z2 = cxOne := by rw [cxMul_comm]; exact hz23
  have hz33 : cxMul z3 z3 = z1 := by dsimp [z3, z1]; rw [hmul_pow]; exact hp6
  have hdist4 : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : Cx F,
      cxMul (cxAdd (cxAdd u0 u1) (cxAdd u2 u3)) (cxAdd (cxAdd v0 v1) (cxAdd v2 v3)) =
      cxAdd (cxAdd (cxAdd (cxAdd (cxMul u0 v0) (cxMul u0 v1)) (cxAdd (cxMul u1 v0) (cxMul u1 v1)))
                   (cxAdd (cxAdd (cxMul u2 v0) (cxMul u2 v1)) (cxAdd (cxMul u3 v0) (cxMul u3 v1))))
            (cxAdd (cxAdd (cxAdd (cxMul u0 v2) (cxMul u0 v3)) (cxAdd (cxMul u1 v2) (cxMul u1 v3)))
                   (cxAdd (cxAdd (cxMul u2 v2) (cxMul u2 v3)) (cxAdd (cxMul u3 v2) (cxMul u3 v3)))) := by
    intro u0 u1 u2 u3 v0 v1 v2 v3
    have hd2 : ∀ p q r s : Cx F,
        cxMul (cxAdd p q) (cxAdd r s) = cxAdd (cxAdd (cxMul p r) (cxMul p s)) (cxAdd (cxMul q r) (cxMul q s)) := by
      intro p q r s; rw [cxRight_distrib, cxLeft_distrib, cxLeft_distrib]
    rw [cxLeft_distrib (cxAdd (cxAdd u0 u1) (cxAdd u2 u3)) (cxAdd v0 v1) (cxAdd v2 v3),
        cxRight_distrib (cxAdd u0 u1) (cxAdd u2 u3) (cxAdd v0 v1),
        cxRight_distrib (cxAdd u0 u1) (cxAdd u2 u3) (cxAdd v2 v3),
        hd2 u0 u1 v0 v1, hd2 u2 u3 v0 v1, hd2 u0 u1 v2 v3, hd2 u2 u3 v2 v3]
  rw [hdist4]
  simp only [← cxReal_mul, hR_z, hz_R, cxScale_cxMul, hz11, hz12, hz13, hz21, hz22, hz23, hz31, hz32, hz33,
             ← hR_eq]
  simp only [P0, P1, P2, P3, P4, cxReal_add, cxScale_add]
  have h16 : ∀ (t00 t01 t02 t03 t10 t11 t12 t13 t20 t21 t22 t23 t30 t31 t32 t33 : Cx F),
      cxAdd (cxAdd (cxAdd (cxAdd (cxAdd t00 t23) t32) (cxAdd (cxAdd t01 t10) t33))
                   (cxAdd (cxAdd (cxAdd t02 t11) t20) (cxAdd (cxAdd (cxAdd t03 t12) t21) t30)))
            (cxAdd (cxAdd t13 t22) t31) =
      cxAdd (cxAdd (cxAdd (cxAdd t00 t01) (cxAdd t10 t11)) (cxAdd (cxAdd t20 t21) (cxAdd t30 t31)))
            (cxAdd (cxAdd (cxAdd t02 t03) (cxAdd t12 t13)) (cxAdd (cxAdd t22 t23) (cxAdd t32 t33))) := by
    intro t00 t01 t02 t03 t10 t11 t12 t13 t20 t21 t22 t23 t30 t31 t32 t33
    have hswap : ∀ a b c d : Cx F, cxAdd (cxAdd a b) (cxAdd c d) = cxAdd (cxAdd a c) (cxAdd b d) := by
      intro a b c d
      rw [cxAdd_assoc a b, ← cxAdd_assoc b c d, cxAdd_comm b c, cxAdd_assoc c b d, ← cxAdd_assoc a c]
    have hL1 : cxAdd (cxAdd (cxAdd t00 t23) t32) (cxAdd (cxAdd t01 t10) t33) =
               cxAdd (cxAdd t00 (cxAdd t01 t10)) (cxAdd (cxAdd t23 t32) t33) := by
      rw [cxAdd_assoc t00 t23 t32, hswap t00 (cxAdd t23 t32) (cxAdd t01 t10) t33]
    have hL2 : cxAdd (cxAdd (cxAdd t02 t11) t20) (cxAdd (cxAdd (cxAdd t03 t12) t21) t30) =
               cxAdd (cxAdd t11 (cxAdd t20 (cxAdd t21 t30))) (cxAdd t02 (cxAdd t03 t12)) := by
      rw [cxAdd_comm t02 t11, cxAdd_assoc t11 t02 t20, cxAdd_comm t02 t20, ← cxAdd_assoc t11 t20 t02,
          cxAdd_assoc (cxAdd t03 t12) t21 t30, cxAdd_comm (cxAdd t03 t12) (cxAdd t21 t30),
          hswap (cxAdd t11 t20) t02 (cxAdd t21 t30) (cxAdd t03 t12),
          cxAdd_assoc t11 t20 (cxAdd t21 t30)]
    have hR1 : cxAdd (cxAdd (cxAdd t00 t01) (cxAdd t10 t11)) (cxAdd (cxAdd t20 t21) (cxAdd t30 t31)) =
               cxAdd (cxAdd (cxAdd t00 (cxAdd t01 t10)) (cxAdd t11 (cxAdd t20 (cxAdd t21 t30)))) t31 := by
      rw [cxAdd_assoc t00 t01 (cxAdd t10 t11), ← cxAdd_assoc t01 t10 t11,
          ← cxAdd_assoc t00 (cxAdd t01 t10) t11,
          cxAdd_assoc t20 t21 (cxAdd t30 t31), ← cxAdd_assoc t21 t30 t31,
          ← cxAdd_assoc t20 (cxAdd t21 t30) t31,
          ← cxAdd_assoc (cxAdd (cxAdd t00 (cxAdd t01 t10)) t11) (cxAdd t20 (cxAdd t21 t30)) t31,
          cxAdd_assoc (cxAdd t00 (cxAdd t01 t10)) t11 (cxAdd t20 (cxAdd t21 t30))]
    have hR2 : cxAdd (cxAdd (cxAdd t02 t03) (cxAdd t12 t13)) (cxAdd (cxAdd t22 t23) (cxAdd t32 t33)) =
               cxAdd (cxAdd (cxAdd t02 (cxAdd t03 t12)) (cxAdd (cxAdd t23 t32) t33)) (cxAdd t13 t22) := by
      rw [cxAdd_assoc t02 t03 (cxAdd t12 t13), ← cxAdd_assoc t03 t12 t13,
          ← cxAdd_assoc t02 (cxAdd t03 t12) t13,
          cxAdd_assoc t22 t23 (cxAdd t32 t33), ← cxAdd_assoc t23 t32 t33,
          cxAdd_comm t22 (cxAdd (cxAdd t23 t32) t33),
          hswap (cxAdd t02 (cxAdd t03 t12)) t13 (cxAdd (cxAdd t23 t32) t33) t22]
    rw [hL1, hL2, hR1, hR2]
    -- Now only 6 chunks: X1, Y1, X2, Y2, Z12, Z3!
    let X1 := cxAdd t00 (cxAdd t01 t10)
    let Y1 := cxAdd (cxAdd t23 t32) t33
    let X2 := cxAdd t11 (cxAdd t20 (cxAdd t21 t30))
    let Y2 := cxAdd t02 (cxAdd t03 t12)
    let Z12 := cxAdd t13 t22
    change cxAdd (cxAdd (cxAdd X1 Y1) (cxAdd X2 Y2)) (cxAdd Z12 t31) =
           cxAdd (cxAdd (cxAdd X1 X2) t31) (cxAdd (cxAdd Y2 Y1) Z12)
    rw [hswap X1 Y1 X2 Y2, cxAdd_comm Y1 Y2, cxAdd_comm Z12 t31,
        hswap (cxAdd X1 X2) (cxAdd Y2 Y1) t31 Z12]
  exact h16 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Pure-integer matrix LHS `∑_{(q,r)} wt(q,r) · A_5(q,r)_{i,j}` in `Cyc5Z`. -/
private def czMatLHS (wt : Fin 5 → Fin 5 → Int) (i j : Fin 5) : Cyc5Z :=
  (List.finRange 5).foldl (fun acc q =>
    (List.finRange 5).foldl (fun acc2 r =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero

/-- Pure-integer matrix RHS `∑_{k=0}^4 (p_k + q_k θ) · V[k,i] · conj(V[k,j])` in `Cyc5Z`. -/
private def czMatRHS (pq : Fin 5 → Int × Int) (V : Fin 5 → Fin 5 → Cyc5Z) (i j : Fin 5) : Cyc5Z :=
  (List.finRange 5).foldl (fun acc k =>
    czAdd acc (czMul (czRealAB (pq k).1 (pq k).2) (czMul (V k i) (czConj (V k j))))) czZero

/-- Pure-integer SOS certificate checker: `S > 0`, all 5 pivots `p_k + q_k θ > 0`,
    and exact `5 × 5` matrix identity `S · LHS = RHS` in `ℤ[ζ_5]`. -/
private def checkCert (S : Int) (wt : Fin 5 → Fin 5 → Int) (pq : Fin 5 → Int × Int)
    (V : Fin 5 → Fin 5 → Cyc5Z) : Bool :=
  decide (0 < S) &&
  (List.finRange 5).all (fun k => posThetaZ (pq k).1 (pq k).2) &&
  (List.finRange 5).all (fun i =>
    (List.finRange 5).all (fun j =>
      czScale S (czMatLHS wt i j) == czMatRHS pq V i j))

private theorem evalCyc5Z_foldl5 (ζ : Cx F) (f : Fin 5 → Cyc5Z) :
    evalCyc5Z ζ ((List.finRange 5).foldl (fun acc k => czAdd acc (f k)) czZero) =
    cxSum (fun k : Fin 5 => evalCyc5Z ζ (f k)) := by
  change evalCyc5Z ζ (czAdd (czAdd (czAdd (czAdd (czAdd czZero (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) = _
  rw [cxSum5_eq]
  simp only [evalCyc5Z_add, evalCyc5Z_zero, cxZero_add]

private theorem evalCyc5Z_czMatLHS {ζ : Cx F} (hζ : IsPrimRoot 5 ζ)
    (B : Pt 5 → Bool) (wt : Fin 5 → Fin 5 → Int)
    (hwt0 : ∀ q r : Fin 5, B (q, r) = true → wt q r = 0) (i j : Fin 5) :
    evalCyc5Z ζ (czMatLHS wt i j) =
    cxSum (fun q : Fin 5 => cxSum (fun r : Fin 5 =>
      if B (q, r) = false then cxScale (fOfInt (wt q r)) (phasePointOp 5 ζ (q, r) i j) else cxZero)) := by
  -- Express `czMatLHS` as nested 5-fold `czAdd`
  have hfold_inner : ∀ (acc : Cyc5Z) (q : Fin 5),
      evalCyc5Z ζ ((List.finRange 5).foldl (fun acc2 r =>
        if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd acc2 (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
        else acc2) acc) =
      cxAdd (evalCyc5Z ζ acc) (cxSum (fun r : Fin 5 =>
        if B (q, r) = false then cxScale (fOfInt (wt q r)) (phasePointOp 5 ζ (q, r) i j) else cxZero)) := by
    intro acc q
    have hterm : ∀ r : Fin 5,
        (if (i.val + j.val) % 5 == (2 * q.val) % 5 then
           evalCyc5Z ζ (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
         else cxZero) =
        (if B (q, r) = false then cxScale (fOfInt (wt q r)) (phasePointOp 5 ζ (q, r) i j) else cxZero) := by
      intro r
      unfold phasePointOp
      by_cases hcond : (i.val + j.val) % 5 = (2 * q.val) % 5
      · simp only [hcond, beq_self_eq_true, ↓reduceIte]
        rw [evalCyc5Z_scale, evalCyc5Z_pow5 hζ]
        cases hB : B (q, r)
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte, hwt0 q r hB, fOfInt_zero, cxScale_zero_left]
      · have hbeq : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := beq_false_of_ne hcond
        simp only [hbeq, Bool.false_eq_true, hcond, ↓reduceIte]
        cases B (q, r)
        · simp [cxScale_eq_mul, cxMul_zero]
        · rfl
    by_cases hcond : (i.val + j.val) % 5 = (2 * q.val) % 5
    · have hbeq : ((i.val + j.val) % 5 == (2 * q.val) % 5) = true := beq_iff_eq.mpr hcond
      change evalCyc5Z ζ (List.foldl (fun acc2 r =>
        if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd acc2 (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
        else acc2) acc [0, 1, 2, 3, 4]) = _
      simp only [hbeq, ↓reduceIte, List.foldl_cons, List.foldl_nil, evalCyc5Z_add]
      rw [cxSum5_eq]
      have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3; have t4 := hterm 4
      simp only [hbeq, ↓reduceIte] at t0 t1 t2 t3 t4
      rw [t0, t1, t2, t3, t4, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc]
    · have hbeq : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := beq_false_of_ne hcond
      change evalCyc5Z ζ (List.foldl (fun acc2 r =>
        if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd acc2 (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
        else acc2) acc [0, 1, 2, 3, 4]) = _
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      rw [cxSum5_eq]
      have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3; have t4 := hterm 4
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at t0 t1 t2 t3 t4
      rw [← t0, ← t1, ← t2, ← t3, ← t4, cxAdd_zero, cxAdd_zero, cxAdd_zero, cxAdd_zero, cxAdd_zero]
  unfold czMatLHS
  change evalCyc5Z ζ (List.foldl (fun acc q =>
    (List.finRange 5).foldl (fun acc2 r =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (wt q r) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero [0, 1, 2, 3, 4]) = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hfold_inner, hfold_inner, hfold_inner, hfold_inner, hfold_inner, evalCyc5Z_zero, cxZero_add]
  exact (cxSum5_eq (fun q : Fin 5 => cxSum (fun r : Fin 5 =>
    if B (q, r) = false then cxScale (fOfInt (wt q r)) (phasePointOp 5 ζ (q, r) i j) else cxZero))).symm

private theorem evalCyc5Z_czMatRHS {ζ : Cx F} (hζ : IsPrimRoot 5 ζ)
    (pq : Fin 5 → Int × Int) (V : Fin 5 → Fin 5 → Cyc5Z) (i j : Fin 5) :
    evalCyc5Z ζ (czMatRHS pq V i j) =
    cxSum (fun k : Fin 5 =>
      cxScale (fAdd (fOfInt (pq k).1) (fMul (fOfInt (pq k).2) (fAdd ζ.re ζ.re)))
              (outerProd (fun t => evalCyc5Z ζ (V k t)) i j)) := by
  unfold czMatRHS
  rw [evalCyc5Z_foldl5]
  apply cxSum_congr; intro k
  rw [evalCyc5Z_mul hζ, evalCyc5Z_realAB hζ, evalCyc5Z_mul hζ, evalCyc5Z_conj hζ, cxScale_eq_mul]
  rfl

/-- Master soundness bridge: ANY pure-integer `checkCert = true` produces a genuine `HasSOSCert 5 ζ B`
    over EVERY linearly ordered field `F` and EVERY primitive 5th root `ζ` with `0 < ζ.re`! -/
private theorem hasSOSCert_of_checkCert {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (hre : fLt fZero ζ.re)
    (B : Pt 5 → Bool) (S : Int) (wt : Fin 5 → Fin 5 → Int) (pq : Fin 5 → Int × Int)
    (V : Fin 5 → Fin 5 → Cyc5Z)
    (hwt_pos : ∀ q r : Fin 5, B (q, r) = false → 0 < wt q r)
    (hwt_zero : ∀ q r : Fin 5, B (q, r) = true → wt q r = 0)
    (hchk : checkCert S wt pq V = true) :
    HasSOSCert 5 ζ B := by
  unfold checkCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hSpos, hpq_pos⟩, hmat⟩
  let θ : F := fAdd ζ.re ζ.re
  have hθ_pos : fLt fZero θ := fAdd_pos hre hre
  have hθ_quad : fAdd (fMul θ θ) θ = fOne := (theta5_identities hζ).2.2
  have hSF_pos : fLt (fZero : F) (fOfInt S) := fOfInt_pos hSpos
  have hSF_ne : (fOfInt S : F) ≠ fZero := (fNe_of_lt hSF_pos).symm
  have hSinv_pos : fLt (fZero : F) (fInv (fOfInt S)) := fInv_pos hSF_pos
  refine ⟨fun u => fOfInt (wt u.1 u.2), 5,
    fun k => fMul (fInv (fOfInt S)) (fAdd (fOfInt (pq k).1) (fMul (fOfInt (pq k).2) θ)),
    fun k i => evalCyc5Z ζ (V k i), ?_, ?_, ?_⟩
  · intro u hu; exact fOfInt_pos (hwt_pos u.1 u.2 hu)
  · intro k
    have hk := posThetaZ_sound θ hθ_pos hθ_quad (pq k).1 (pq k).2 (hpq_pos k (List.mem_finRange k))
    exact fLe_of_lt (fMul_pos hSinv_pos hk)
  · intro i j
    have hij := congrArg (evalCyc5Z ζ) (hmat i (List.mem_finRange i) j (List.mem_finRange j))
    rw [evalCyc5Z_scale, evalCyc5Z_czMatLHS hζ B wt hwt_zero i j, evalCyc5Z_czMatRHS hζ pq V i j] at hij
    have hmul := congrArg (cxScale (fInv (fOfInt S))) hij
    rw [← cxScale_mul_assoc, fInv_mul hSF_ne, cxScale_one_left] at hmul
    rw [hmul, cxScale_eq_mul, ← cxSum_mul_left]
    apply cxSum_congr; intro k
    rw [← cxScale_eq_mul, ← cxScale_mul_assoc]

end Cyc5ZSoundness

/-! ### 8.3 The 4 Exact Pure-Integer Case B4 SOS Certificates & Theorem 9 -/

private def wtOrb0 (q r : Fin 5) : Int :=
  match q.val, r.val with
  | 0, 0 => 2
  | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 2
  | 4, 0 => 2 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 2
  | _, _ => 0

private def pqOrb0 (k : Fin 5) : Int × Int :=
  match k.val with
  | 0 => (8700144407667075, 0)
  | 1 => (5800096271778050, 2900048135889025)
  | 2 => (-76030501250, 179431982950)
  | 3 => (55441626, -15685398)
  | _ => (29024725895171820, -35149966684198410)

private def vOrb0 (k i : Fin 5) : Cyc5Z :=
  match k.val, i.val with
  | 0, 0 => ⟨2,0,0,0⟩ | 0, 1 => ⟨2,1,1,2⟩ | 0, 2 => ⟨-1,1,-1,0⟩ | 0, 3 => ⟨1,0,1,-1⟩ | 0, 4 => ⟨0,-1,0,1⟩
  | 1, 1 => ⟨3,0,0,0⟩ | 1, 2 => ⟨2,-12,7,-10⟩ | 1, 3 => ⟨-1,3,-3,2⟩ | 1, 4 => ⟨3,1,0,2⟩
  | 2, 2 => ⟨1381,0,0,0⟩ | 2, 3 => ⟨-314,-84,-562,-503⟩ | 2, 4 => ⟨218,204,-254,-200⟩
  | 3, 3 => ⟨38995,0,0,0⟩ | 3, 4 => ⟨-10477,-15962,115,3099⟩
  | 4, 4 => ⟨1,0,0,0⟩
  | _, _ => czZero

private def wtOrb1 (q r : Fin 5) : Int :=
  match q.val, r.val with
  | 0, 0 => 2
  | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 3 => 2 | 3, 4 => 1
  | 4, 0 => 2 | 4, 1 => 1 | 4, 3 => 1 | 4, 4 => 1
  | _, _ => 0

private def pqOrb1 (k : Fin 5) : Int × Int :=
  match k.val with
  | 0 => (371086870561, 0)
  | 1 => (12267334564, 3066833641)
  | 2 => (324324660, 10810822)
  | 3 => (2332396, 4033898)
  | _ => (1819966706118, -922158813862)

private def vOrb1 (k i : Fin 5) : Cyc5Z :=
  match k.val, i.val with
  | 0, 0 => ⟨2,0,0,0⟩ | 0, 1 => ⟨0,0,-1,1⟩ | 0, 2 => ⟨-1,0,-1,0⟩ | 0, 3 => ⟨1,-1,0,0⟩ | 0, 4 => ⟨0,-1,0,0⟩
  | 1, 1 => ⟨11,0,0,0⟩ | 1, 2 => ⟨-1,-3,-5,-6⟩ | 1, 3 => ⟨4,4,0,5⟩ | 1, 4 => ⟨21,4,7,12⟩
  | 2, 2 => ⟨79,0,0,0⟩ | 2, 3 => ⟨94,-2,19,38⟩ | 2, 4 => ⟨44,42,58,54⟩
  | 3, 3 => ⟨701,0,0,0⟩ | 3, 4 => ⟨623,-243,452,461⟩
  | 4, 4 => ⟨1,0,0,0⟩
  | _, _ => czZero

private def wtOrb2 (q r : Fin 5) : Int :=
  match q.val, r.val with
  | 0, 0 => 2
  | 1, 1 => 2 | 1, 2 => 1 | 1, 4 => 2
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 3 | 2, 4 => 2
  | 3, 0 => 3 | 3, 2 => 2 | 3, 3 => 2 | 3, 4 => 2
  | 4, 0 => 2 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 2
  | _, _ => 0

private def pqOrb2 (k : Fin 5) : Int × Int :=
  match k.val with
  | 0 => (165246315025, 0)
  | 1 => (6828360125, 2731344050)
  | 2 => (11714450, -4169550)
  | 3 => (-4047934, 11296560)
  | _ => (4047317113686, -6112374221030)

private def vOrb2 (k i : Fin 5) : Cyc5Z :=
  match k.val, i.val with
  | 0, 0 => ⟨2,0,0,0⟩ | 0, 1 => ⟨1,-2,0,0⟩ | 0, 2 => ⟨-1,-1,1,1⟩ | 0, 3 => ⟨0,-1,0,-2⟩ | 0, 4 => ⟨-2,-1,0,-3⟩
  | 1, 1 => ⟨11,0,0,0⟩ | 1, 2 => ⟨5,3,3,5⟩ | 1, 3 => ⟨-2,29,-8,26⟩ | 1, 4 => ⟨44,33,0,55⟩
  | 2, 2 => ⟨389,0,0,0⟩ | 2, 3 => ⟨75,-77,-153,-196⟩ | 2, 4 => ⟨4,59,-198,-160⟩
  | 3, 3 => ⟨475,0,0,0⟩ | 3, 4 => ⟨492,-181,701,-19⟩
  | 4, 4 => ⟨1,0,0,0⟩
  | _, _ => czZero

private def wtOrb3 (q r : Fin 5) : Int :=
  match q.val, r.val with
  | 0, 0 => 3
  | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 2
  | 2, 0 => 2 | 2, 1 => 1 | 2, 4 => 2
  | 3, 0 => 2 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 2
  | 4, 0 => 2 | 4, 1 => 2 | 4, 3 => 1 | 4, 4 => 3
  | _, _ => 0

private def pqOrb3 (k : Fin 5) : Int × Int :=
  match k.val with
  | 0 => (1235050828437960075, 0)
  | 1 => (225701306997531, -13276547470443)
  | 2 => (1784450826945, 64815467040)
  | 3 => (-27110368775, 345372429100)
  | _ => (14198531565115640350, -10060128808591858725)

private def vOrb3 (k i : Fin 5) : Cyc5Z :=
  match k.val, i.val with
  | 0, 0 => ⟨3,0,0,0⟩ | 0, 1 => ⟨0,-2,-1,-1⟩ | 0, 2 => ⟨-2,0,-1,0⟩ | 0, 3 => ⟨1,-1,2,1⟩ | 0, 4 => ⟨1,1,-1,-1⟩
  | 1, 1 => ⟨305,0,0,0⟩ | 1, 2 => ⟨20,-3,-109,-58⟩ | 1, 3 => ⟨67,36,52,50⟩ | 1, 4 => ⟨114,-93,-66,-10⟩
  | 2, 2 => ⟨2449,0,0,0⟩ | 2, 3 => ⟨4183,-100,1362,1364⟩ | 2, 4 => ⟨1113,807,-606,1484⟩
  | 3, 3 => ⟨7731,0,0,0⟩ | 3, 4 => ⟨2267,2325,1172,5242⟩
  | 4, 4 => ⟨1,0,0,0⟩
  | _, _ => czZero

private theorem checkCert_orb0 : checkCert 17400288815334150 wtOrb0 pqOrb0 vOrb0 = true := by decide
private theorem checkCert_orb1 : checkCert 742173741122 wtOrb1 pqOrb1 vOrb1 = true := by decide
private theorem checkCert_orb2 : checkCert 330492630050 wtOrb2 pqOrb2 vOrb2 = true := by decide
private theorem checkCert_orb3 : checkCert 3705152485313880225 wtOrb3 pqOrb3 vOrb3 = true := by decide

private theorem wtOrb0_pos : ∀ q r : Fin 5, caseB4Rep 0 (q, r) = false → 0 < wtOrb0 q r := by decide
private theorem wtOrb0_zero : ∀ q r : Fin 5, caseB4Rep 0 (q, r) = true → wtOrb0 q r = 0 := by decide
private theorem wtOrb1_pos : ∀ q r : Fin 5, caseB4Rep 1 (q, r) = false → 0 < wtOrb1 q r := by decide
private theorem wtOrb1_zero : ∀ q r : Fin 5, caseB4Rep 1 (q, r) = true → wtOrb1 q r = 0 := by decide
private theorem wtOrb2_pos : ∀ q r : Fin 5, caseB4Rep 2 (q, r) = false → 0 < wtOrb2 q r := by decide
private theorem wtOrb2_zero : ∀ q r : Fin 5, caseB4Rep 2 (q, r) = true → wtOrb2 q r = 0 := by decide
private theorem wtOrb3_pos : ∀ q r : Fin 5, caseB4Rep 3 (q, r) = false → 0 < wtOrb3 q r := by decide
private theorem wtOrb3_zero : ∀ q r : Fin 5, caseB4Rep 3 (q, r) = true → wtOrb3 q r = 0 := by decide

/-- **Theorem 9 (`caseB4_all_four_orbits_exact_ldl_certs`)**:
    ALL FOUR `SL^{±}_2(F_5) ⋉ F_5^2`-orbit representatives of non-line 9-point blocking sets in
    `AG(2, 5)` admit exact, pure-kernel-verified positive-definite SOS certificates over EVERY
    linearly ordered field `F` and EVERY primitive 5th root `ζ` with `0 < ζ.re`. -/
theorem caseB4_all_four_orbits_exact_ldl_certs {F : Type} [OrdField F]
    {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (hre : fLt fZero ζ.re) (idx : Fin 4) :
    HasSOSCert 5 ζ (caseB4Rep idx) := by
  have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by
    rcases idx with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hidx with rfl | rfl | rfl | rfl
  · exact hasSOSCert_of_checkCert hζ hre (caseB4Rep 0) _ wtOrb0 pqOrb0 vOrb0 wtOrb0_pos wtOrb0_zero checkCert_orb0
  · exact hasSOSCert_of_checkCert hζ hre (caseB4Rep 1) _ wtOrb1 pqOrb1 vOrb1 wtOrb1_pos wtOrb1_zero checkCert_orb1
  · exact hasSOSCert_of_checkCert hζ hre (caseB4Rep 2) _ wtOrb2 pqOrb2 vOrb2 wtOrb2_pos wtOrb2_zero checkCert_orb2
  · exact hasSOSCert_of_checkCert hζ hre (caseB4Rep 3) _ wtOrb3 pqOrb3 vOrb3 wtOrb3_pos wtOrb3_zero checkCert_orb3

/-! ### 8.4 Root-Sign Reduction, Subset Padding & Theorem 10 (`β_Q(5) ≥ 10 > 9`) -/

section MainTheoremsP5
variable {F : Type} [OrdField F]

/-- Any primitive 5th root `ζ` with `ζ.re ≤ 0` satisfies `ζ.re < 0`, and `ζ' := ζ²` is a primitive
    5th root with `0 < (ζ').re` and `wigner 5 ζ ρ (q, r) = wigner 5 ζ' ρ (q, 3r)`. -/
private theorem primRoot5_re_ne_zero {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) : ζ.re ≠ fZero := by
  intro h0
  have hq := (theta5_identities hζ).2.2
  rw [h0, fAdd_zero, fMul_zero, fAdd_zero] at hq
  exact (fNe_of_lt fZero_lt_one) hq

theorem primRoot5_sq_pos_re {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (hneg : fLt ζ.re fZero) :
    IsPrimRoot 5 (cxPow ζ 2) ∧ fLt fZero (cxPow ζ 2).re ∧
    ∀ (ρ : Mat 5 F) (q r : Fin 5),
      wigner 5 ζ ρ (q, r) = wigner 5 (cxPow ζ 2) ρ (q, ⟨(3 * r.val) % 5, Nat.mod_lt _ (by omega)⟩) := by
  have hprim : IsPrimRoot 5 (cxPow ζ 2) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← cxPow_mul, Nat.mul_comm, cxPow_mul, hζ.pow_p]
      change cxMul (cxMul cxOne cxOne) cxOne = cxOne; rw [cxOne_mul, cxOne_mul]
    · exact cxPow_unit ζ hζ.unit 2
    · have hsum := cxSum_primRoot_mul_eq_zero oddPrime_five hζ 2 (by omega)
      rw [← hsum]
      apply cxSum_congr; intro k
      rw [← cxPow_mul]
  have hre_pos : fLt fZero (cxPow ζ 2).re := by
    let θ : F := fAdd ζ.re ζ.re
    have hθ_neg : fLt θ fZero := by
      have := fAdd_lt_add_of_le_of_lt (fLe_of_lt hneg) hneg; rwa [fAdd_zero] at this
    have hθ_quad : fAdd (fMul θ θ) θ = fOne := (theta5_identities hζ).2.2
    -- Prove `θ < -1` (i.e. `0 < -1 - θ`): if `-1 ≤ θ` then `θ * (θ + 1) ≤ 0 < 1`, contradiction!
    have hθ_lt_neg1 : fLt θ (fNeg fOne) := by
      rcases OrdField.lt_total θ (fNeg fOne) with hlt | heq | hgt
      · exact hlt
      · rw [heq, fNeg_mul_neg, fMul_one, fAdd_neg] at hθ_quad
        exact (fNe_of_lt fZero_lt_one hθ_quad).elim
      · have hpos1 : fLt fZero (fAdd θ fOne) := by
          have := fAdd_lt_add_right fOne hgt; rwa [fNeg_add] at this
        have hprod_neg : fLt (fMul θ (fAdd θ fOne)) fZero := by
          rw [fMul_comm]; exact fMul_lt_of_pos_of_neg hpos1 hθ_neg
        rw [fLeft_distrib, fMul_one, hθ_quad] at hprod_neg
        exact (OrdField.lt_irrefl fZero (OrdField.lt_trans _ _ _ fZero_lt_one hprod_neg)).elim
    -- Now `2 * (ζ²).re = (ζ² + ζ³).re = -1 - θ > 0`!
    have hc2 : cxConj (cxPow ζ 2) = cxPow ζ 3 := cxConj_primRoot_pow hζ (by omega) 2
    have h2re : fAdd (cxPow ζ 2).re (cxPow ζ 2).re = fNeg (fAdd fOne θ) := by
      have h1 : cxReal (fAdd (cxPow ζ 2).re (cxPow ζ 2).re) = cxAdd (cxPow ζ 2) (cxPow ζ 3) := by
        rw [← hc2]; exact cxExt rfl (fAdd_neg _).symm
      have h2 : cxAdd (cxAdd cxOne (cxReal θ)) (cxAdd (cxPow ζ 2) (cxPow ζ 3)) = cxZero := by
        have hneg3 := (theta5_identities hζ).2.1
        rw [hneg3]
        calc cxAdd (cxAdd cxOne (cxNeg (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3)))))
                   (cxAdd (cxPow ζ 2) (cxPow ζ 3))
            = cxAdd (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3)))
                    (cxNeg (cxAdd cxOne (cxAdd (cxPow ζ 2) (cxPow ζ 3)))) := by
                rw [cxAdd_comm (cxAdd cxOne _), ← cxAdd_assoc, cxAdd_comm (cxAdd (cxPow ζ 2) (cxPow ζ 3)) cxOne]
          _ = cxZero := cxAdd_neg _
      have hre2 := congrArg Cx.re h2
      rw [← h1] at hre2
      change fAdd (fAdd fOne θ) (fAdd (cxPow ζ 2).re (cxPow ζ 2).re) = fZero at hre2
      exact fNeg_eq_of_add hre2
    have h2pos : fLt fZero (fAdd (cxPow ζ 2).re (cxPow ζ 2).re) := by
      rw [h2re]
      have h := fAdd_lt_add_left θ (fNeg fOne) fOne hθ_lt_neg1
      rw [fAdd_neg] at h
      exact fNeg_pos_of_neg h
    rcases OrdField.lt_total fZero (cxPow ζ 2).re with hlt | heq | hgt
    · exact hlt
    · rw [← heq, fAdd_zero] at h2pos; exact (OrdField.lt_irrefl fZero h2pos).elim
    · have := fAdd_lt_add_of_le_of_lt (fLe_of_lt hgt) hgt
      rw [fAdd_zero] at this
      exact (OrdField.lt_irrefl fZero (OrdField.lt_trans _ _ _ h2pos this)).elim
  refine ⟨hprim, hre_pos, ?_⟩
  intro ρ q r
  unfold wigner
  congr 2
  have hA : phasePointOp 5 ζ (q, r) =
            phasePointOp 5 (cxPow ζ 2) (q, ⟨(3 * r.val) % 5, Nat.mod_lt _ (by omega)⟩) := by
    funext i j
    unfold phasePointOp
    dsimp only
    split
    · rw [← cxPow_mul]
      have hmod6 : (r.val * (i.val + 5 - j.val)) % 5 =
                   (2 * (((3 * r.val) % 5) * (i.val + 5 - j.val) % 5)) % 5 := by
        rw [Nat.mul_mod 2 (_ % 5) 5, Nat.mod_mod, ← Nat.mul_mod 2 _ 5,
            ← Nat.mul_assoc 2 ((3 * r.val) % 5),
            Nat.mul_mod (2 * ((3 * r.val) % 5)) _ 5, Nat.mul_mod 2 ((3 * r.val) % 5) 5,
            Nat.mod_mod, ← Nat.mul_mod 2 (3 * r.val) 5, ← Nat.mul_assoc 2 3 r.val,
            Nat.mul_mod 6 r.val 5, show 6 % 5 = 1 by rfl, Nat.one_mul, Nat.mod_mod, ← Nat.mul_mod]
      rw [hmod6, cxPow_mod hζ _ (by omega)]
    · rfl
  rw [hA]

/-- Bijection `(q, r) ↦ (q, 2r)` preserves `cardAG` on `AG(2, 5)`. -/
private theorem cardAG_scaleR3 (B : Pt 5 → Bool) :
    cardAG (fun u : Pt 5 => B (u.1, ⟨(2 * u.2.val) % 5, Nat.mod_lt _ (by omega)⟩)) = cardAG B := by
  rw [cardAG5_eq_sum25, cardAG5_eq_sum25]
  have hrow : ∀ q : Fin 5,
      boolNat (B (q, 0)) + boolNat (B (q, 2)) + boolNat (B (q, 4)) + boolNat (B (q, 1)) + boolNat (B (q, 3)) =
      boolNat (B (q, 0)) + boolNat (B (q, 1)) + boolNat (B (q, 2)) + boolNat (B (q, 3)) + boolNat (B (q, 4)) := by
    intro q; omega
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3; have h4 := hrow 4
  change (boolNat (B (0, 0)) + boolNat (B (0, 2)) + boolNat (B (0, 4)) + boolNat (B (0, 1)) + boolNat (B (0, 3))) +
         (boolNat (B (1, 0)) + boolNat (B (1, 2)) + boolNat (B (1, 4)) + boolNat (B (1, 1)) + boolNat (B (1, 3))) +
         (boolNat (B (2, 0)) + boolNat (B (2, 2)) + boolNat (B (2, 4)) + boolNat (B (2, 1)) + boolNat (B (2, 3))) +
         (boolNat (B (3, 0)) + boolNat (B (3, 2)) + boolNat (B (3, 4)) + boolNat (B (3, 1)) + boolNat (B (3, 3))) +
         (boolNat (B (4, 0)) + boolNat (B (4, 2)) + boolNat (B (4, 4)) + boolNat (B (4, 1)) + boolNat (B (4, 3))) = _
  rw [h0, h1, h2, h3, h4]

/-- Any subset `B` of `AG(2, 5)` with `cardAG B < 25` has a missing point `B u0 = false`. -/
private theorem exists_false_of_cardAG5_lt25 (B : Pt 5 → Bool) (hlt : cardAG B < 25) :
    ∃ u0 : Pt 5, B u0 = false :=
  Classical.byContradiction fun hnone => by
    have hall : ∀ u : Pt 5, B u = true := fun u => by
      cases hBu : B u
      · exact (hnone ⟨u, hBu⟩).elim
      · rfl
    rw [cardAG5_eq_sum25] at hlt
    simp only [hall, boolNat, ↓reduceIte] at hlt
    omega

/-- Any subset `B` of `AG(2, 5)` with `cardAG B ≤ 9` can be padded to a superset `B'` with `cardAG B' = 9`. -/
private theorem exists_superset_card9 (B : Pt 5 → Bool) (hle : cardAG B ≤ 9) :
    ∃ B' : Pt 5 → Bool, cardAG B' = 9 ∧ ∀ u : Pt 5, B u = true → B' u = true := by
  have hstep : ∀ (k : Nat) (S : Pt 5 → Bool), cardAG S + k = 9 →
      ∃ B' : Pt 5 → Bool, cardAG B' = 9 ∧ ∀ u : Pt 5, S u = true → B' u = true := by
    intro k
    induction k with
    | zero =>
      intro S hS; exact ⟨S, by omega, fun _ h => h⟩
    | succ k ih =>
      intro S hS
      rcases exists_false_of_cardAG5_lt25 S (by omega) with ⟨⟨q0, r0⟩, hu0⟩
      let S1 : Pt 5 → Bool := fun u => if u.1.val == q0.val && u.2.val == r0.val then true else S u
      have hcard1 : cardAG S1 = cardAG S + 1 := by
        have hrow : ∀ q : Fin 5,
            boolNat (S1 (q, 0)) + boolNat (S1 (q, 1)) + boolNat (S1 (q, 2)) + boolNat (S1 (q, 3)) + boolNat (S1 (q, 4)) =
            (boolNat (S (q, 0)) + boolNat (S (q, 1)) + boolNat (S (q, 2)) + boolNat (S (q, 3)) + boolNat (S (q, 4))) +
            (if q = q0 then 1 else 0) := by
          intro q
          by_cases hq : q = q0
          · subst hq
            have hr : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 ∨ r0 = 4 := by
              rcases r0 with ⟨v, hv⟩
              have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · simp [S1, hu0, boolNat]; omega
            · simp [S1, hu0, boolNat]; omega
            · simp [S1, hu0, boolNat]; omega
            · simp [S1, hu0, boolNat]; omega
            · simp [S1, hu0, boolNat]
          · have hne : (q.val == q0.val) = false := beq_false_of_ne (fun h => hq (Fin.ext h))
            simp only [S1, hne, Bool.false_and, Bool.false_eq_true, hq, ↓reduceIte, Nat.add_zero]
        rw [cardAG5_eq_sum25, cardAG5_eq_sum25, hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
        have hq : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 ∨ q0 = 3 ∨ q0 = 4 := by
          rcases q0 with ⟨v, hv⟩
          have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      rcases ih S1 (by omega) with ⟨B', hB'card, hB'sub⟩
      refine ⟨B', hB'card, fun u hu => hB'sub u ?_⟩
      dsimp only [S1]; split
      · rfl
      · exact hu
  exact hstep (9 - cardAG B) B (by omega)

/-- **Theorem 10 (`quantum_jamison_p5_strict_lower_bound`) — QUANTUM JAMISON SEPARATION AT `p = 5`**:
    For EVERY linearly ordered field `F`, EVERY primitive 5th root of unity `ζ` (with ZERO sign
    assumption on `ζ.re`), EVERY valid quantum state `ρ` on `ℂ^5` (pure or mixed), and EVERY
    subset `B ⊆ AG(2, 5)` of cardinality `|B| ≤ 9`, there exists a phase-space point `u ∉ B`
    with `W_ρ(u) ≥ 0`.
    Equivalently: **NO quantum state has its non-negative Wigner support contained in ANY
    9-point subset of `AG(2, 5)`**, establishing `β_Q(5) ≥ 10` (paired with `ag25_jamison_lower_bound`
    and `quantum_jamison_p5_exact_10` in Section 10 for exact `β_Q(5) = 10 > 9 = β_W(5)`). -/
theorem quantum_jamison_p5_strict_lower_bound {ζ : Cx F} (hζ : IsPrimRoot 5 ζ)
    (ρ : Mat 5 F) (hρ : IsQuantumState 5 ρ)
    (B : Pt 5 → Bool) (hcard : cardAG B ≤ 9) :
    ∃ u : Pt 5, B u = false ∧ fLe fZero (wigner 5 ζ ρ u) := by
  -- First prove the statement assuming `0 < ζ.re`, then drop `0 < ζ.re` via `ζ ↦ ζ²`!
  have hpos_case : ∀ (ζ' : Cx F), IsPrimRoot 5 ζ' → fLt fZero ζ'.re →
      ∀ (B0 : Pt 5 → Bool), cardAG B0 ≤ 9 →
        ∃ u : Pt 5, B0 u = false ∧ fLe fZero (wigner 5 ζ' ρ u) := by
    intro ζ' hζ' hre' B0 hcard0
    rcases exists_superset_card9 B0 hcard0 with ⟨B', hB'card, hB'sub⟩
    suffices hex' : ∃ u : Pt 5, B' u = false ∧ fLe fZero (wigner 5 ζ' ρ u) by
      rcases hex' with ⟨u, huB', huW⟩
      refine ⟨u, ?_, huW⟩
      cases hBu : B0 u
      · rfl
      · exfalso; have := hB'sub u hBu; rw [huB'] at this; simp at this
    exact Classical.byContradiction fun hnone => by
      have hall_neg : ∀ u : Pt 5, B' u = false → fLt (wigner 5 ζ' ρ u) fZero := by
        intro u hu
        rcases OrdField.lt_total (wigner 5 ζ' ρ u) fZero with hlt | heq | hgt
        · exact hlt
        · exact (hnone ⟨u, hu, Or.inr heq.symm⟩).elim
        · exact (hnone ⟨u, hu, Or.inl hgt⟩).elim
      have hblock : IsBlockingSet 5 B' :=
        (wigner_nonneg_support_is_blocking oddPrime_five hζ' ρ hρ).2 B' hall_neg
      rcases ag25_blocking9_classification B' hblock hB'card with ⟨ℓ, hℓ⟩ | ⟨idx, g, hEq⟩
      · exact hnone (no_line_minimal_blocking_all_odd_primes oddPrime_five (by omega) hζ' B' hblock hB'card ℓ hℓ ρ hρ)
      · have hcert0 : HasSOSCert 5 ζ' (caseB4Rep idx) :=
          caseB4_all_four_orbits_exact_ldl_certs hζ' hre' idx
        have hcert_g : HasSOSCert 5 ζ' (fun u => caseB4Rep idx (g.apply (by omega) u)) :=
          clifford_conj_preserves_sos_cert oddPrime_five hζ' g hcert0
        have hB'eq : B' = fun u => caseB4Rep idx (g.apply (by omega) u) := funext hEq
        rw [← hB'eq] at hcert_g
        rcases exists_false_of_cardAG5_lt25 B' (by omega) with ⟨u0, hu0⟩
        exact hnone (no_quantum_state_of_sos_cert oddPrime_five hcert_g u0 hu0 ρ hρ)
  rcases OrdField.lt_total fZero ζ.re with hpos | hzero | hneg
  · exact hpos_case ζ hζ hpos B hcard
  · exact (primRoot5_re_ne_zero hζ hzero.symm).elim
  · rcases primRoot5_sq_pos_re hζ hneg with ⟨hζ2, hre2, hwig⟩
    let B2 : Pt 5 → Bool := fun u => B (u.1, ⟨(2 * u.2.val) % 5, Nat.mod_lt _ (by omega)⟩)
    have hcard2 : cardAG B2 ≤ 9 := by rw [cardAG_scaleR3]; exact hcard
    rcases hpos_case (cxPow ζ 2) hζ2 hre2 B2 hcard2 with ⟨⟨q, r⟩, hB2f, hW2⟩
    let r' : Fin 5 := ⟨(2 * r.val) % 5, Nat.mod_lt _ (by omega)⟩
    refine ⟨(q, r'), hB2f, ?_⟩
    rw [hwig ρ q r']
    have hr_back : (⟨(3 * r'.val) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = r := by
      apply Fin.ext; dsimp [r']
      rw [Nat.mul_mod 3 ((2 * r.val) % 5), Nat.mod_mod, ← Nat.mul_mod 3 (2 * r.val),
          ← Nat.mul_assoc 3 2 r.val, Nat.mul_mod 6 r.val, show 6 % 5 = 1 by rfl,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hr_back]; exact hW2

/-! ### 8.5 Exact `p = 5` Pure-State Upper Bound `10 ≤ β_Q(5) ≤ 13` (Theorem 11) -/

/-- Exact 13-point non-negative Wigner support of `v = (-5, 1, 1, 1, 1)` when `0 < ζ.re`. -/
def p5Upper13Pos (u : Pt 5) : Bool :=
  match u.1.val, u.2.val with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 1 | 1, 4
  | 2, 2 | 2, 3
  | 3, 2 | 3, 3
  | 4, 1 | 4, 4 => true
  | _, _ => false

def vUpper13Z (i : Fin 5) : Int :=
  if i.val == 0 then -5 else 1

private def qfUpper13Z (q r : Fin 5) : Cyc5Z :=
  (List.finRange 5).foldl (fun acc i =>
    (List.finRange 5).foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero

/-- Pure-kernel check that for ALL 25 points `(q, r) ∈ AG(2, 5)`, `v† A(q, r) v = P + Q·θ`
    with `P + Q·θ > 0` iff `p5Upper13Pos (q, r) = true` and `P + Q·θ < 0` iff `false`! -/
private def checkUpper13 : Bool :=
  (List.finRange 5).all fun q =>
    (List.finRange 5).all fun r =>
      let z := qfUpper13Z q r
      let Q := -z.a2
      let P := z.a0 + Q
      (z == czRealAB P Q) &&
      (if p5Upper13Pos (q, r) then posThetaZ P Q else posThetaZ (-P) (-Q))

private theorem checkUpper13_decide : checkUpper13 = true := by decide
private theorem cardAG_p5Upper13Pos : cardAG p5Upper13Pos = 13 := by decide

private theorem evalCyc5Z_qfUpper13Z {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (q r : Fin 5) :
    evalCyc5Z ζ (qfUpper13Z q r) =
    quadForm (phasePointOp 5 ζ (q, r)) (fun i => cxReal (fOfInt (vUpper13Z i))) := by
  have hterm : ∀ i j : Fin 5,
      (if (i.val + j.val) % 5 == (2 * q.val) % 5 then
         evalCyc5Z ζ (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
       else cxZero) =
      cxMul (cxConj (cxReal (fOfInt (vUpper13Z i))))
            (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vUpper13Z j)))) := by
    intro i j
    have hcR : cxConj (cxReal (fOfInt (vUpper13Z i) : F)) = cxReal (fOfInt (vUpper13Z i) : F) := cxExt rfl fNeg_zero
    rw [hcR]; unfold phasePointOp
    by_cases hcond : (i.val + j.val) % 5 = (2 * q.val) % 5
    · simp only [hcond, beq_self_eq_true, ↓reduceIte]
      rw [evalCyc5Z_scale, evalCyc5Z_pow5 hζ, fOfInt_mul, cxScale_eq_mul, cxReal_mul,
          cxMul_comm (cxPow ζ _) (cxReal (fOfInt (vUpper13Z j))), ← cxMul_assoc]
    · have hbeq : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := beq_false_of_ne hcond
      simp only [hbeq, Bool.false_eq_true, hcond, ↓reduceIte, cxZero_mul, cxMul_zero]
  have hfold_inner : ∀ (acc : Cyc5Z) (i : Fin 5),
      evalCyc5Z ζ ((List.finRange 5).foldl (fun acc2 j =>
        if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd acc2 (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
        else acc2) acc) =
      cxAdd (evalCyc5Z ζ acc) (cxSum (fun j : Fin 5 =>
        cxMul (cxConj (cxReal (fOfInt (vUpper13Z i))))
              (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vUpper13Z j)))))) := by
    intro acc i
    have hstep : ∀ (a : Cyc5Z) (j : Fin 5),
        evalCyc5Z ζ (if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd a (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
        else a) =
        cxAdd (evalCyc5Z ζ a)
              (cxMul (cxConj (cxReal (fOfInt (vUpper13Z i))))
                     (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vUpper13Z j))))) := by
      intro a j
      rw [← hterm i j]
      by_cases hb : ((i.val + j.val) % 5 == (2 * q.val) % 5) = true
      · simp only [hb, ↓reduceIte, evalCyc5Z_add]
      · have hbf : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := by
          cases h : ((i.val + j.val) % 5 == (2 * q.val) % 5)
          · rfl
          · exact (hb h).elim
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, cxAdd_zero]
    change evalCyc5Z ζ (List.foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc [0, 1, 2, 3, 4]) = _
    simp only [List.foldl_cons, List.foldl_nil, hstep]
    rw [cxSum5_eq, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc]
  unfold qfUpper13Z quadForm
  change evalCyc5Z ζ (List.foldl (fun acc i =>
    (List.finRange 5).foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vUpper13Z i * vUpper13Z j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero [0, 1, 2, 3, 4]) = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hfold_inner, hfold_inner, hfold_inner, hfold_inner, hfold_inner, evalCyc5Z_zero, cxZero_add]
  exact (cxSum5_eq (fun i : Fin 5 => cxSum (fun j : Fin 5 =>
    cxMul (cxConj (cxReal (fOfInt (vUpper13Z i))))
          (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vUpper13Z j))))))).symm

/-- **Theorem 11 (`p5_quantum_pure_state_upper_bound_13`)**:
    For EVERY linearly ordered field `F` and EVERY primitive 5th root of unity `ζ` (no sign
    assumption on `ζ.re`), the normalized pure state `ρ = (1/29) |v⟩⟨v|` with `v = (-5, 1, 1, 1, 1)`
    satisfies `IsQuantumState 5 ρ` and has an exact 13-point non-negative Wigner support `B`
    (`cardAG B = 13`), strictly positive on `B` and strictly negative outside `B`.
    Together with Theorem 10, this establishes the exact bracket **`10 ≤ β_Q(5) ≤ 13`**. -/
theorem p5_quantum_pure_state_upper_bound_13 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    ∃ (ρ : Mat 5 F) (B : Pt 5 → Bool),
      IsQuantumState 5 ρ ∧ cardAG B = 13 ∧
      (∀ u : Pt 5, B u = true → fLt fZero (wigner 5 ζ ρ u)) ∧
      (∀ u : Pt 5, B u = false → fLt (wigner 5 ζ ρ u) fZero) := by
  let v : Fin 5 → Cx F := fun i => cxReal (fOfInt (vUpper13Z i))
  have hnorm_eq : fSum (fun i : Fin 5 => cxNormSq (v i)) = fOfNat 29 := by
    rw [fSum5_eq]
    have hsq : ∀ n : Int, cxNormSq (cxReal (fOfInt n) : Cx F) = fOfInt (n * n) := by
      intro n; unfold cxNormSq cxReal; dsimp only
      rw [fMul_zero, fAdd_zero, fOfInt_mul]
    simp only [v, hsq]
    have hv0 : vUpper13Z 0 = -5 := rfl
    have hv1 : vUpper13Z 1 = 1 := rfl
    have hv2 : vUpper13Z 2 = 1 := rfl
    have hv3 : vUpper13Z 3 = 1 := rfl
    have hv4 : vUpper13Z 4 = 1 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    rw [← fOfInt_add, ← fOfInt_add, ← fOfInt_add, ← fOfInt_add]; rfl
  have hnorm_pos : fLt (fZero : F) (fSum (fun i : Fin 5 => cxNormSq (v i))) := by
    rw [hnorm_eq]; exact fOfNat_pos (by omega)
  let ρ : Mat 5 F := fun i j => cxScale (fInv (fSum (fun i : Fin 5 => cxNormSq (v i)))) (outerProd v i j)
  have hρ : IsQuantumState 5 ρ := pureState_isQuantumState v hnorm_pos
  have hwig_eq : ∀ (ζ' : Cx F) (u : Pt 5),
      wigner 5 ζ' ρ u =
      fMul (fInv (fOfNat 5)) (fMul (fInv (fOfNat 29)) (quadForm (phasePointOp 5 ζ' u) v).re) := by
    intro ζ' u
    unfold wigner
    congr 1
    have htr : trMul (phasePointOp 5 ζ' u) ρ =
        cxScale (fInv (fOfNat 29)) (quadForm (phasePointOp 5 ζ' u) v) := by
      -- `Tr(A · (c |v⟩⟨v|)) = c · Tr(A |v⟩⟨v|) = c · Tr(|v⟩⟨v| A) = c · (v† A v)`
      unfold trMul
      have hcomm : trMul (phasePointOp 5 ζ' u) (outerProd v) = quadForm (phasePointOp 5 ζ' u) v := by
        rw [← trMul_outerProd v (phasePointOp 5 ζ' u)]
        unfold trMul; rw [cxSum_swap]
        apply cxSum_congr; intro i; apply cxSum_congr; intro j; exact cxMul_comm _ _
      rw [← hcomm]; unfold trMul
      rw [cxScale_eq_mul, ← cxSum_mul_left]
      apply cxSum_congr; intro i
      rw [← cxSum_mul_left]
      apply cxSum_congr; intro j
      dsimp only [ρ]; rw [hnorm_eq, cxScale_eq_mul, ← cxMul_assoc,
        cxMul_comm (phasePointOp 5 ζ' u i j) (cxReal (fInv (fOfNat 29))), cxMul_assoc]
    rw [htr]; rfl
  have hpos_signs : ∀ (ζ' : Cx F), IsPrimRoot 5 ζ' → fLt fZero ζ'.re →
      (∀ u : Pt 5, p5Upper13Pos u = true → fLt fZero (wigner 5 ζ' ρ u)) ∧
      (∀ u : Pt 5, p5Upper13Pos u = false → fLt (wigner 5 ζ' ρ u) fZero) := by
    intro ζ' hζ' hre'
    have hθ_pos : fLt fZero (fAdd ζ'.re ζ'.re) := fAdd_pos hre' hre'
    have hθ_quad : fAdd (fMul (fAdd ζ'.re ζ'.re) (fAdd ζ'.re ζ'.re)) (fAdd ζ'.re ζ'.re) = fOne :=
      (theta5_identities hζ').2.2
    have hc5 : fLt (fZero : F) (fInv (fOfNat 5)) := fInv_pos (fOfNat_pos (by omega))
    have hc29 : fLt (fZero : F) (fInv (fOfNat 29)) := fInv_pos (fOfNat_pos (by omega))
    have hall := checkUpper13_decide
    unfold checkUpper13 at hall
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    have hval_re : ∀ q r : Fin 5,
        let z := qfUpper13Z q r
        let Q := -z.a2
        let P := z.a0 + Q
        (quadForm (phasePointOp 5 ζ' (q, r)) v).re =
        fAdd (fOfInt P) (fMul (fOfInt Q) (fAdd ζ'.re ζ'.re)) := by
      intro q r
      have hqr := (hall q (List.mem_finRange q) r (List.mem_finRange r)).1
      have hev := congrArg (fun x => (evalCyc5Z ζ' x).re) hqr
      rw [evalCyc5Z_qfUpper13Z hζ' q r, evalCyc5Z_realAB hζ'] at hev
      exact hev
    constructor
    · intro ⟨q, r⟩ hu
      have hpos := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, ↓reduceIte] at hpos
      rw [hwig_eq ζ' (q, r), hval_re q r]
      exact fMul_pos hc5 (fMul_pos hc29 (posThetaZ_sound _ hθ_pos hθ_quad _ _ hpos))
    · intro ⟨q, r⟩ hu
      have hneg := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hneg
      rw [hwig_eq ζ' (q, r), hval_re q r]
      have hneg_pos := posThetaZ_sound _ hθ_pos hθ_quad _ _ hneg
      rw [fOfInt_neg, fOfInt_neg, fNeg_mul, ← fNeg_add_distrib] at hneg_pos
      have hlt0 : fLt (fAdd (fOfInt ((qfUpper13Z q r).a0 + -(qfUpper13Z q r).a2))
                            (fMul (fOfInt (-(qfUpper13Z q r).a2)) (fAdd ζ'.re ζ'.re))) fZero := by
        have h := fNeg_lt_neg hneg_pos; rwa [fNeg_neg, fNeg_zero] at h
      exact fMul_lt_of_pos_of_neg hc5 (fMul_lt_of_pos_of_neg hc29 hlt0)
  rcases OrdField.lt_total fZero ζ.re with hpos | hzero | hneg
  · rcases hpos_signs ζ hζ hpos with ⟨hp, hn⟩
    exact ⟨ρ, p5Upper13Pos, hρ, cardAG_p5Upper13Pos, hp, hn⟩
  · exact (primRoot5_re_ne_zero hζ hzero.symm).elim
  · rcases primRoot5_sq_pos_re hζ hneg with ⟨hζ2, hre2, hwig⟩
    rcases hpos_signs (cxPow ζ 2) hζ2 hre2 with ⟨hp, hn⟩
    let B' : Pt 5 → Bool := fun u => p5Upper13Pos (u.1, ⟨(3 * u.2.val) % 5, Nat.mod_lt _ (by omega)⟩)
    have hcardB' : cardAG B' = 13 := by
      have h2 : cardAG B' = 13 := by decide
      exact h2
    refine ⟨ρ, B', hρ, hcardB', ?_, ?_⟩
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hp _ hu
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hn _ hu

end MainTheoremsP5
end QuantumJamisonP5

/-! ============================================================================
    SECTION 9 (M11): NATIVE MATHLIB `v4.37.0-rc1` INTEGRATION & STANDARD `ℝ` INSTANTIATION
    ============================================================================ -/

section MathlibIntegration

/-- Every Mathlib linearly ordered field `(F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]`
    (such as `ℚ` or `ℝ`) canonically instantiates `OrdField F`. -/
@[instance_reducible]
def ordFieldOfMathlib (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : OrdField F where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  lt := (· < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  zero_lt_one := zero_lt_one
  mul_inv := fun _ ha => mul_inv_cancel₀ ha
  lt_irrefl := lt_irrefl
  lt_trans := fun _ _ _ => lt_trans
  lt_total := lt_trichotomy
  add_lt_add_left := fun _ _ c h => add_lt_add_right (by simpa [add_comm] using h : _ < _) c |> fun h' => by simpa [add_comm] using h'
  mul_pos := fun _ _ => mul_pos

/-- Bridge from Mathlib `[Fact (Nat.Prime p)]` with `p ≠ 2` to `IsOddPrime p`. -/
theorem isOddPrime_of_mathlib (p : Nat) [hp : Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    IsOddPrime p := by
  have hprime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · have := hprime.two_le; omega
  · rcases hprime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  · intro d h1 h2 hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hprime.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

/-- Canonical equivalence between `Pt p = Fin p × Fin p` and Mathlib's `ZMod p × ZMod p` for `[NeZero p]`. -/
def ptEquivZModProd (p : Nat) [NeZero p] : Pt p ≃ ZMod p × ZMod p where
  toFun u := ((u.1.val : ZMod p), (u.2.val : ZMod p))
  invFun z := (⟨z.1.val, ZMod.val_lt z.1⟩, ⟨z.2.val, ZMod.val_lt z.2⟩)
  left_inv u := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · exact ZMod.val_natCast_of_lt u.1.isLt
    · exact ZMod.val_natCast_of_lt u.2.isLt
  right_inv z := by
    apply Prod.ext <;> dsimp <;> exact ZMod.natCast_zmod_val _

/-- Phase-space cardinality `|Pt p| = p * p` via `ptEquivZModProd` and Mathlib's `ZMod.card`. -/
theorem card_pt_eq_zmod_sq (p : Nat) [NeZero p] :
    Fintype.card (Pt p) = p * p := by
  rw [Fintype.card_congr (ptEquivZModProd p), Fintype.card_prod, ZMod.card]

/-- Exact definitional identification of `Mat p F` with Mathlib's `Matrix (Fin p) (Fin p) (Cx F)`. -/
theorem mat_eq_mathlib_matrix (p : Nat) (F : Type) :
    Mat p F = Matrix (Fin p) (Fin p) (Cx F) := rfl

/-- Exact bridge between our computable cardinality `cardAG B` and Mathlib's `Finset.card`. -/
theorem cardAG_eq_finset_card {p : Nat} (B : Pt p → Bool) :
    cardAG B = (Finset.univ.filter (fun u : Pt p => B u = true)).card := by
  have hfold : ∀ (L : List (Fin p)) (acc : Nat),
      L.foldl (fun a q => a + ((List.finRange p).filter fun r => B (q, r)).length) acc =
      acc + (L.map (fun q => ((List.finRange p).filter fun r => B (q, r)).length)).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hrow_card : ∀ q : Fin p,
      ((List.finRange p).filter fun r => B (q, r)).length =
      (Finset.univ.filter (fun r : Fin p => B (q, r) = true)).card := by
    intro q
    have hnd : ((List.finRange p).filter fun r => B (q, r)).Nodup :=
      (List.nodup_finRange p).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext r
    simp
  have hlist_sum : ((List.finRange p).map (fun q =>
      (Finset.univ.filter (fun r : Fin p => B (q, r) = true)).card)).sum =
      ∑ q : Fin p, (Finset.univ.filter (fun r : Fin p => B (q, r) = true)).card := by
    have hnd := List.nodup_finRange p
    have huniv : (List.finRange p).toFinset = (Finset.univ : Finset (Fin p)) := by
      ext x; simp
    rw [← huniv, List.sum_toFinset _ hnd]
  have hprod_card :
      (Finset.univ.filter (fun u : Pt p => B u = true)).card =
      ∑ q : Fin p, (Finset.univ.filter (fun r : Fin p => B (q, r) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
  unfold cardAG
  rw [hfold, Nat.zero_add]
  have hmap : ((List.finRange p).map (fun q => ((List.finRange p).filter fun r => B (q, r)).length)) =
      ((List.finRange p).map (fun q => (Finset.univ.filter (fun r : Fin p => B (q, r) = true)).card)) :=
    List.map_congr_left fun q _ => hrow_card q
  rw [hmap, hlist_sum, hprod_card]

/-- **Mathlib-Typed Universal Line-Blocking Obstruction**:
    For ANY Mathlib linearly ordered field `(F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]`,
    ANY Mathlib prime `p ≥ 5` (`[Fact (Nat.Prime p)]`), ANY primitive `p`-th root of unity `ζ`,
    ANY quantum state `ρ : Matrix (Fin p) (Fin p) (Cx F)`, and ANY blocking set `B` of Mathlib
    `Finset.card` equal to `2 * p - 1` containing a full affine line `ℓ`, there exists `u ∉ B`
    with `0 ≤ wigner p ζ ρ u`. -/
theorem mathlib_no_line_minimal_blocking_all_odd_primes
    (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (p : Nat) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    {ζ : Cx F} (hζ : @IsPrimRoot F (ordFieldOfMathlib F) p ζ)
    (ρ : Matrix (Fin p) (Fin p) (Cx F)) (hρ : @IsQuantumState F (ordFieldOfMathlib F) p ρ)
    (B : Pt p → Bool) (hblk : IsBlockingSet p B)
    (hcard : (Finset.univ.filter (fun u : Pt p => B u = true)).card = 2 * p - 1)
    (ℓ : AffineLine p) (hline : ∀ u : Pt p, ℓ.mem u → B u = true) :
    ∃ u : Pt p, B u = false ∧ (0 : F) ≤ @wigner F (ordFieldOfMathlib F) p ζ ρ u := by
  let _ : OrdField F := ordFieldOfMathlib F
  have hp : IsOddPrime p := isOddPrime_of_mathlib p (by omega)
  have hcard' : cardAG B = 2 * p - 1 := by rw [cardAG_eq_finset_card]; exact hcard
  rcases no_line_minimal_blocking_all_odd_primes hp hp5 hζ B hblk hcard' ℓ hline ρ hρ with ⟨u, hBu, hle⟩
  refine ⟨u, hBu, ?_⟩
  rcases hle with hlt | heq
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Explicit primitive 3rd root of unity `ζ₃ = (-1/2) + (√3 / 2) i` over Mathlib's `ℝ`. -/
noncomputable def realPrimRoot3 : Cx ℝ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Proof that `realPrimRoot3` satisfies `IsPrimRoot 3` over Mathlib's `ℝ` (zero trigonometry!). -/
theorem realPrimRoot3_isPrimRoot :
    @IsPrimRoot ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  have hmul3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hunit : cxMul realPrimRoot3 (cxConj realPrimRoot3) = cxOne := by
    apply cxExt
    · change (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) - (Real.sqrt 3 / 2) * (-(Real.sqrt 3 / 2)) = 1
      nlinarith
    · change (-(1 / 2 : ℝ)) * (-(Real.sqrt 3 / 2)) + (Real.sqrt 3 / 2) * (-(1 / 2 : ℝ)) = 0
      ring
  have hpow1 : cxPow realPrimRoot3 1 = realPrimRoot3 := by
    change cxMul cxOne realPrimRoot3 = realPrimRoot3
    apply cxExt
    · change (1 : ℝ) * (-(1 / 2 : ℝ)) - 0 * (Real.sqrt 3 / 2) = -(1 / 2 : ℝ); ring
    · change (1 : ℝ) * (Real.sqrt 3 / 2) + 0 * (-(1 / 2 : ℝ)) = Real.sqrt 3 / 2; ring
  have hpow2 : cxPow realPrimRoot3 2 = cxConj realPrimRoot3 := by
    change cxMul (cxPow realPrimRoot3 1) realPrimRoot3 = cxConj realPrimRoot3
    rw [hpow1]
    apply cxExt
    · change (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) - (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = -(1 / 2 : ℝ)
      nlinarith
    · change (-(1 / 2 : ℝ)) * (Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * (-(1 / 2 : ℝ)) = -(Real.sqrt 3 / 2)
      ring
  have hpow3 : cxPow realPrimRoot3 3 = cxOne := by
    change cxMul (cxPow realPrimRoot3 2) realPrimRoot3 = cxOne
    rw [hpow2, cxMul_comm, hunit]
  have hsum : cxSum (fun k : Fin 3 => cxPow realPrimRoot3 k.val) = cxZero := by
    change cxAdd (cxAdd (cxAdd cxZero (cxPow realPrimRoot3 0)) (cxPow realPrimRoot3 1))
                 (cxPow realPrimRoot3 2) = cxZero
    rw [cxZero_add, hpow1, hpow2]
    apply cxExt
    · change ((1 : ℝ) + (-(1 / 2 : ℝ))) + (-(1 / 2 : ℝ)) = 0; ring
    · change ((0 : ℝ) + (Real.sqrt 3 / 2)) + (-(Real.sqrt 3 / 2)) = 0; ring
  exact ⟨hpow3, hunit, hsum⟩

/-- Explicit primitive 5th root of unity `ζ₅ = ((√5 - 1)/4) + (√(10 + 2√5)/4) i` over Mathlib's `ℝ`. -/
noncomputable def realPrimRoot5 : Cx ℝ :=
  ⟨(Real.sqrt 5 - 1) / 4, Real.sqrt (10 + 2 * Real.sqrt 5) / 4⟩

/-- Proof that `realPrimRoot5` satisfies `IsPrimRoot 5` over Mathlib's `ℝ` (pure radical algebra!). -/
theorem realPrimRoot5_isPrimRoot :
    @IsPrimRoot ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  set c : ℝ := (Real.sqrt 5 - 1) / 4
  set s : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h10pos : (0 : ℝ) ≤ 10 + 2 * Real.sqrt 5 := by positivity
  have hsqs : Real.sqrt (10 + 2 * Real.sqrt 5) * Real.sqrt (10 + 2 * Real.sqrt 5) = 10 + 2 * Real.sqrt 5 :=
    Real.mul_self_sqrt h10pos
  have hc_quad : 4 * c * c + 2 * c - 1 = 0 := by
    dsimp [c]; nlinarith
  have hcs_unit : c * c + s * s = 1 := by
    dsimp [c, s]; nlinarith
  have hunit : cxMul realPrimRoot5 (cxConj realPrimRoot5) = cxOne := by
    apply cxExt
    · change c * c - s * (-s) = 1; linarith
    · change c * (-s) + s * c = 0; ring
  have hpow1 : cxPow realPrimRoot5 1 = realPrimRoot5 := by
    change cxMul cxOne realPrimRoot5 = realPrimRoot5
    apply cxExt
    · change (1 : ℝ) * c - 0 * s = c; ring
    · change (1 : ℝ) * s + 0 * c = s; ring
  have hpow2 : cxPow realPrimRoot5 2 = ⟨2 * c * c - 1, 2 * c * s⟩ := by
    change cxMul (cxPow realPrimRoot5 1) realPrimRoot5 = _
    rw [hpow1]
    apply cxExt
    · change c * c - s * s = 2 * c * c - 1; linarith
    · change c * s + s * c = 2 * c * s; ring
  have hpow3 : cxPow realPrimRoot5 3 = ⟨2 * c * c - 1, -(2 * c * s)⟩ := by
    change cxMul (cxPow realPrimRoot5 2) realPrimRoot5 = _
    rw [hpow2]
    apply cxExt
    · change (2 * c * c - 1) * c - (2 * c * s) * s = 2 * c * c - 1
      have h1 : 4 * c * c * c - 3 * c = 2 * c * c - 1 := by nlinarith
      nlinarith
    · change (2 * c * c - 1) * s + (2 * c * s) * c = -(2 * c * s)
      have h2 : (4 * c * c + 2 * c - 1) * s = 0 := by rw [hc_quad]; ring
      nlinarith
  have hpow4 : cxPow realPrimRoot5 4 = cxConj realPrimRoot5 := by
    change cxMul (cxPow realPrimRoot5 3) realPrimRoot5 = cxConj realPrimRoot5
    rw [hpow3]
    apply cxExt
    · change (2 * c * c - 1) * c - (-(2 * c * s)) * s = c
      nlinarith
    · change (2 * c * c - 1) * s + (-(2 * c * s)) * c = -s
      ring
  have hpow5 : cxPow realPrimRoot5 5 = cxOne := by
    change cxMul (cxPow realPrimRoot5 4) realPrimRoot5 = cxOne
    rw [hpow4, cxMul_comm, hunit]
  have hsum : cxSum (fun k : Fin 5 => cxPow realPrimRoot5 k.val) = cxZero := by
    change cxAdd (cxAdd (cxAdd (cxAdd (cxAdd cxZero (cxPow realPrimRoot5 0))
                 (cxPow realPrimRoot5 1)) (cxPow realPrimRoot5 2))
                 (cxPow realPrimRoot5 3)) (cxPow realPrimRoot5 4) = cxZero
    rw [cxZero_add, hpow1, hpow2, hpow3, hpow4]
    apply cxExt
    · change ((((1 + c) + (2 * c * c - 1)) + (2 * c * c - 1)) + c) = 0
      linarith
    · change ((((0 + s) + (2 * c * s)) + (-(2 * c * s))) + (-s)) = 0
      ring
  exact ⟨hpow5, hunit, hsum⟩

/-- **Concrete Mathlib `ℝ` Instantiation (`p = 3`)**:
    Over Mathlib's standard real field `ℝ` with `ζ₃ = (-1/2) + (√3/2)i`, there exists a qutrit
    quantum state `ρ : Matrix (Fin 3) (Fin 3) (Cx ℝ)` whose discrete Wigner function is strictly
    positive on the 5-point Jamison blocking set `twoLineSet 3` and strictly negative outside it. -/
theorem mathlib_p3_quantum_saturates_jamison_real :
    ∃ ρ : Matrix (Fin 3) (Fin 3) (Cx ℝ),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 3 ρ ∧
      (Finset.univ.filter (fun u : Pt 3 => twoLineSet 3 u = true)).card = 5 ∧
      (∀ u : Pt 3, twoLineSet 3 u = true → (0 : ℝ) < @wigner ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 ρ u) ∧
      (∀ u : Pt 3, twoLineSet 3 u = false → @wigner ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 ρ u < (0 : ℝ)) := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  rcases p3_quantum_saturates_jamison realPrimRoot3_isPrimRoot with ⟨hρ, hpos, hneg⟩
  have hcard3 : cardAG (twoLineSet 3) = 5 := by decide
  refine ⟨_, hρ, ?_, hpos, hneg⟩
  rw [← cardAG_eq_finset_card]
  exact hcard3

/-- **Concrete Mathlib `ℝ` Instantiation (`p = 5`, Exact Bracket `10 ≤ β_Q(5) ≤ 13`)**:
    Over Mathlib's standard real field `ℝ` with `ζ₅ = ((√5 - 1)/4) + (√(10 + 2√5)/4)i`:
    1. Every ququint quantum state `ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)` and every subset `B` with
       `Finset.card ≤ 9` leaves a point `u ∉ B` with `0 ≤ wigner 5 ζ₅ ρ u` (`β_Q(5) ≥ 10`);
    2. There exists a ququint pure state `ρ` and a 13-point set `B` with `W_ρ > 0` on `B` and
       `W_ρ < 0` outside `B` (`β_Q(5) ≤ 13`). -/
theorem mathlib_p5_quantum_jamison_bracket_real :
    (∀ (ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 5 ρ →
      ∀ (B : Pt 5 → Bool), (Finset.univ.filter (fun u : Pt 5 => B u = true)).card ≤ 9 →
      ∃ u : Pt 5, B u = false ∧ (0 : ℝ) ≤ @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u) ∧
    (∃ (ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)) (B : Pt 5 → Bool),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 5 ρ ∧
      (Finset.univ.filter (fun u : Pt 5 => B u = true)).card = 13 ∧
      (∀ u : Pt 5, B u = true → (0 : ℝ) < @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u) ∧
      (∀ u : Pt 5, B u = false → @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u < (0 : ℝ))) := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  constructor
  · intro ρ hρ B hcard
    have hcard' : cardAG B ≤ 9 := by rw [cardAG_eq_finset_card]; exact hcard
    rcases quantum_jamison_p5_strict_lower_bound realPrimRoot5_isPrimRoot ρ hρ B hcard' with ⟨u, hBu, hle⟩
    refine ⟨u, hBu, ?_⟩
    rcases hle with hlt | heq
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · rcases p5_quantum_pure_state_upper_bound_13 realPrimRoot5_isPrimRoot with ⟨ρ, B, hρ, hcard, hpos, hneg⟩
    exact ⟨ρ, B, hρ, by rw [← cardAG_eq_finset_card]; exact hcard, hpos, hneg⟩

end MathlibIntegration

/-! ============================================================================
    SECTION 10: EXACT JAMISON LOWER BOUNDS AT `p = 3, 5`, `M8` CONVERSE & ORBIT
    DISTINCTNESS, EXACT `β_Q(5) = 10` RANK-2 MIXED WITNESS, AND `β_Q^pure(5) ≤ 12`
    ============================================================================ -/

section ExactTightBounds

/-! ### 10.1 Pure-Kernel Jamison Lower Bound at `p = 3` (`β_W(3) = 5` & Exact `β_Q(3) = 5`) -/

private def grid3Val (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) (q r : Nat) : Bool :=
  match q, r with
  | 0, 0 => b00 | 0, 1 => b01 | 0, 2 => b02
  | 1, 0 => b10 | 1, 1 => b11 | 1, 2 => b12
  | 2, 0 => b20 | 2, 1 => b21 | _, _ => b22

private def grid3IsBlocking (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Bool :=
  (b00 || b01 || b02) && (b10 || b11 || b12) && (b20 || b21 || b22) &&
  (b00 || b10 || b20) && (b01 || b11 || b21) && (b02 || b12 || b22) &&
  (b00 || b11 || b22) && (b01 || b12 || b20) && (b02 || b10 || b21) &&
  (b00 || b12 || b21) && (b01 || b10 || b22) && (b02 || b11 || b20)

private def grid3Pop (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Nat :=
  boolNat b00 + boolNat b01 + boolNat b02 +
  boolNat b10 + boolNat b11 + boolNat b12 +
  boolNat b20 + boolNat b21 + boolNat b22

private theorem ag23_all_grids_jamison :
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      grid3IsBlocking b00 b01 b02 b10 b11 b12 b20 b21 b22 = true →
      5 ≤ grid3Pop b00 b01 b02 b10 b11 b12 b20 b21 b22 := by
  decide

private theorem cardAG3_eq_sum9 (B : Pt 3 → Bool) :
    cardAG B = grid3Pop (B (0, 0)) (B (0, 1)) (B (0, 2))
                        (B (1, 0)) (B (1, 1)) (B (1, 2))
                        (B (2, 0)) (B (2, 1)) (B (2, 2)) := by
  have hrow : ∀ q : Fin 3, ((List.finRange 3).filter fun r => B (q, r)).length =
      boolNat (B (q, 0)) + boolNat (B (q, 1)) + boolNat (B (q, 2)) := by
    intro q
    change (List.filter (fun r => B (q, r)) [0, 1, 2]).length = _
    simp only [List.filter_cons, List.filter_nil, boolNat]
    cases B (q, 0) <;> cases B (q, 1) <;> cases B (q, 2) <;> rfl
  unfold cardAG grid3Pop
  change List.foldl (fun acc q => acc + ((List.finRange 3).filter fun r => B (q, r)).length) 0 [0, 1, 2] = _
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hrow]
  omega

/-- **Jamison Lower Bound at `p = 3` (`ag23_jamison_lower_bound`)**:
    Every affine blocking set `B` in `AG(2, 3)` has cardinality `cardAG B ≥ 5`,
    establishing exact `β_W(3) = 5` alongside `stab_polytope_achieves_jamison_bound`. -/
theorem ag23_jamison_lower_bound (B : Pt 3 → Bool) (hblock : IsBlockingSet 3 B) :
    5 ≤ cardAG B := by
  rw [cardAG3_eq_sum9]
  apply ag23_all_grids_jamison
  have hv : ∀ c : Fin 3, (B (c, 0) || B (c, 1) || B (c, 2)) = true := by
    intro c
    rcases hblock (AffineLine.vert c) with ⟨⟨q, r⟩, hmem, hBu⟩
    dsimp [AffineLine.mem] at hmem; subst hmem
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => change B (q, 0) = true at hBu; simp [hBu]
    | 1 => change B (q, 1) = true at hBu; simp [hBu]
    | 2 => change B (q, 2) = true at hBu; simp [hBu]
  have hs : ∀ a b : Fin 3,
      (B (0, b) || B (1, ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩) ||
       B (2, ⟨(2 * a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩)) = true := by
    intro a b
    rcases hblock (AffineLine.slope a b) with ⟨⟨q, r⟩, hmem, hBu⟩
    dsimp [AffineLine.mem] at hmem
    rcases q with ⟨q, hq⟩
    match q with
    | 0 =>
      have hr : r = b := Fin.ext (by simpa [Nat.mod_eq_of_lt b.isLt] using hmem)
      rw [hr] at hBu; change B (0, b) = true at hBu; simp [hBu]
    | 1 =>
      have hr : r = ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simpa using hmem)
      rw [hr] at hBu
      change B (1, ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩) = true at hBu
      simp [hBu]
    | 2 =>
      have hr : r = ⟨(2 * a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simpa [Nat.mul_comm] using hmem)
      rw [hr] at hBu
      change B (2, ⟨(2 * a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩) = true at hBu
      simp [hBu]
  unfold grid3IsBlocking
  have h1 : (B (0, 0) || B (0, 1) || B (0, 2)) = true := hv 0
  have h2 : (B (1, 0) || B (1, 1) || B (1, 2)) = true := hv 1
  have h3 : (B (2, 0) || B (2, 1) || B (2, 2)) = true := hv 2
  have h4 : (B (0, 0) || B (1, 0) || B (2, 0)) = true := hs 0 0
  have h5 : (B (0, 1) || B (1, 1) || B (2, 1)) = true := hs 0 1
  have h6 : (B (0, 2) || B (1, 2) || B (2, 2)) = true := hs 0 2
  have h7 : (B (0, 0) || B (1, 1) || B (2, 2)) = true := hs 1 0
  have h8 : (B (0, 1) || B (1, 2) || B (2, 0)) = true := hs 1 1
  have h9 : (B (0, 2) || B (1, 0) || B (2, 1)) = true := hs 1 2
  have h10 : (B (0, 0) || B (1, 2) || B (2, 1)) = true := hs 2 0
  have h11 : (B (0, 1) || B (1, 0) || B (2, 2)) = true := hs 2 1
  have h12 : (B (0, 2) || B (1, 1) || B (2, 0)) = true := hs 2 2
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  rfl

/-- **Exact Qutrit Saturation (`p3_quantum_exact_5`)**:
    Over EVERY linearly ordered field `F` and EVERY primitive 3rd root `ζ`:
    1. Every qutrit quantum state `ρ` and every subset `B` with `cardAG B ≤ 4` leaves a point
       `u ∉ B` with `0 ≤ W_ρ(u)` (`β_Q(3) ≥ 5`);
    2. There exists a pure qutrit state achieving exact nonnegative support size `5` (`β_Q(3) ≤ 5`).
    Thus `β_Q(3) = 5 = β_W(3)`. -/
theorem p3_quantum_exact_5 {F : Type} [OrdField F] {ζ : Cx F} (hζ : IsPrimRoot 3 ζ) :
    (∀ (ρ : Mat 3 F), IsQuantumState 3 ρ →
      ∀ (B : Pt 3 → Bool), cardAG B ≤ 4 →
      ∃ u : Pt 3, B u = false ∧ fLe fZero (wigner 3 ζ ρ u)) ∧
    (∃ (ρ : Mat 3 F) (B : Pt 3 → Bool),
      IsQuantumState 3 ρ ∧ cardAG B = 5 ∧
      (∀ u : Pt 3, B u = true → fLt fZero (wigner 3 ζ ρ u)) ∧
      (∀ u : Pt 3, B u = false → fLt (wigner 3 ζ ρ u) fZero)) := by
  have hp3 : IsOddPrime 3 := ⟨by omega, by omega, fun d hd1 hd2 => by
    have : d = 2 := by omega
    subst this; decide⟩
  constructor
  · intro ρ hρ B hcard
    exact Classical.byContradiction fun hnone => by
      have hall_neg : ∀ u : Pt 3, B u = false → fLt (wigner 3 ζ ρ u) fZero := by
        intro u hu
        rcases OrdField.lt_total (wigner 3 ζ ρ u) fZero with hlt | heq | hgt
        · exact hlt
        · exact (hnone ⟨u, hu, Or.inr heq.symm⟩).elim
        · exact (hnone ⟨u, hu, Or.inl hgt⟩).elim
      have hblk := (wigner_nonneg_support_is_blocking hp3 hζ ρ hρ).2 B hall_neg
      have hge5 := ag23_jamison_lower_bound B hblk
      omega
  · rcases p3_quantum_saturates_jamison hζ with ⟨hρ, hpos, hneg⟩
    have hcard3 : cardAG (twoLineSet 3) = 5 := by decide
    exact ⟨_, twoLineSet 3, hρ, hcard3, hpos, hneg⟩

/-! ### 10.2 Pure-Kernel Jamison Lower Bound at `p = 5` (`β_W(5) = 9`) -/

private def allLines5 : List (AffineLine 5) :=
  ((List.finRange 5).map AffineLine.vert) ++
  ((List.finRange 5).flatMap fun a => (List.finRange 5).map fun b => AffineLine.slope a b)

private def allPts5 : List (Pt 5) :=
  (List.finRange 5).flatMap fun q => (List.finRange 5).map fun r => (q, r)

private theorem allLines5_length : allLines5.length = 30 := by decide

private theorem pt_line_count_5 :
    allPts5.all (fun u => (allLines5.filter fun ℓ => lineMemBool5 ℓ u).length == 6) = true := by
  decide

private theorem pair_line_count_5 :
    allPts5.all (fun u => allPts5.all (fun v =>
      decide (u = v) || ((allLines5.filter fun ℓ => lineMemBool5 ℓ u && lineMemBool5 ℓ v).length == 1))) = true := by
  decide

private theorem cardAG5_eq_count_allPts5 (B : Pt 5 → Bool) :
    cardAG B = (allPts5.map (fun u => boolNat (B u))).sum := by
  rw [cardAG5_eq_sum25]
  change _ =
    boolNat (B (0, 0)) + (boolNat (B (0, 1)) + (boolNat (B (0, 2)) + (boolNat (B (0, 3)) + (boolNat (B (0, 4)) +
    (boolNat (B (1, 0)) + (boolNat (B (1, 1)) + (boolNat (B (1, 2)) + (boolNat (B (1, 3)) + (boolNat (B (1, 4)) +
    (boolNat (B (2, 0)) + (boolNat (B (2, 1)) + (boolNat (B (2, 2)) + (boolNat (B (2, 3)) + (boolNat (B (2, 4)) +
    (boolNat (B (3, 0)) + (boolNat (B (3, 1)) + (boolNat (B (3, 2)) + (boolNat (B (3, 3)) + (boolNat (B (3, 4)) +
    (boolNat (B (4, 0)) + (boolNat (B (4, 1)) + (boolNat (B (4, 2)) + (boolNat (B (4, 3)) + (boolNat (B (4, 4)) + 0))))))))))))))))))))))))
  omega

private theorem list_sum_flatMap {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem lineCard5_eq_sum_allPts5 (B : Pt 5 → Bool) (ℓ : AffineLine 5) :
    lineCard5 B ℓ = (allPts5.map (fun u => if lineMemBool5 ℓ u && B u then 1 else 0)).sum := by
  have hall : (allPts5.map (fun u => if lineMemBool5 ℓ u && B u then 1 else 0)).sum =
      ((List.finRange 5).map (fun q =>
        ((List.finRange 5).map (fun r => if lineMemBool5 ℓ (q, r) && B (q, r) then 1 else 0)).sum)).sum := by
    unfold allPts5
    rw [List.map_flatMap, list_sum_flatMap]
    exact congrArg List.sum (List.map_congr_left fun q _ => by rw [List.map_map]; rfl)
  rw [hall, lineCard5_eq_sum5]
  cases ℓ with
  | vert c =>
    have hrow : ∀ q : Fin 5,
        ((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (q, r) && B (q, r) then 1 else 0)).sum =
        if q = c then
          boolNat (B (c, 0)) + boolNat (B (c, 1)) + boolNat (B (c, 2)) + boolNat (B (c, 3)) + boolNat (B (c, 4))
        else 0 := by
      intro q
      change (if (q == c) && B (q, 0) then 1 else 0) +
        ((if (q == c) && B (q, 1) then 1 else 0) +
        ((if (q == c) && B (q, 2) then 1 else 0) +
        ((if (q == c) && B (q, 3) then 1 else 0) +
        ((if (q == c) && B (q, 4) then 1 else 0) + 0)))) = _
      by_cases hqc : q = c
      · subst hqc; simp [boolNat]; omega
      · have hf : (q == c) = false := beq_false_of_ne hqc
        simp [hqc, hf]
    change _ =
      ((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (0, r) && B (0, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (1, r) && B (1, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (2, r) && B (2, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (3, r) && B (3, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.vert c) (4, r) && B (4, r) then 1 else 0)).sum + 0))))
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
    dsimp [AffineLine.pt]
    have hpick : ∀ (k : Fin 5) (x : Nat),
        x =
        (if (0 : Fin 5) = k then x else 0) +
        ((if (1 : Fin 5) = k then x else 0) +
        ((if (2 : Fin 5) = k then x else 0) +
        ((if (3 : Fin 5) = k then x else 0) +
        ((if (4 : Fin 5) = k then x else 0) + 0)))) := by
      intro ⟨k, hk⟩ x
      match k with
      | 0 => simp
      | 1 => simp
      | 2 => simp
      | 3 => simp
      | 4 => simp
    exact hpick c _
  | slope a b =>
    have hrow : ∀ q : Fin 5,
        ((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (q, r) && B (q, r) then 1 else 0)).sum =
        boolNat (B (q, ⟨(a.val * q.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩)) := by
      intro q
      let r0 : Fin 5 := ⟨(a.val * q.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
      have hmem : ∀ r : Fin 5, lineMemBool5 (AffineLine.slope a b) (q, r) = (r == r0) := by
        intro r; dsimp [lineMemBool5, r0]
        by_cases hr : r = ⟨(a.val * q.val + b.val) % 5, Nat.mod_lt _ (by omega)⟩
        · subst hr; simp
        · have hne : r.val ≠ (a.val * q.val + b.val) % 5 := fun h => hr (Fin.ext h)
          rw [beq_false_of_ne hne, beq_false_of_ne hr]
      change (if lineMemBool5 (AffineLine.slope a b) (q, 0) && B (q, 0) then 1 else 0) +
        ((if lineMemBool5 (AffineLine.slope a b) (q, 1) && B (q, 1) then 1 else 0) +
        ((if lineMemBool5 (AffineLine.slope a b) (q, 2) && B (q, 2) then 1 else 0) +
        ((if lineMemBool5 (AffineLine.slope a b) (q, 3) && B (q, 3) then 1 else 0) +
        ((if lineMemBool5 (AffineLine.slope a b) (q, 4) && B (q, 4) then 1 else 0) + 0)))) =
        boolNat (B (q, r0))
      rw [hmem 0, hmem 1, hmem 2, hmem 3, hmem 4]
      have hsum5 : ∀ k : Fin 5,
          (if (0 == k) && B (q, 0) then 1 else 0) +
          ((if (1 == k) && B (q, 1) then 1 else 0) +
          ((if (2 == k) && B (q, 2) then 1 else 0) +
          ((if (3 == k) && B (q, 3) then 1 else 0) +
          ((if (4 == k) && B (q, 4) then 1 else 0) + 0)))) = boolNat (B (q, k)) := by
        intro ⟨k, hk⟩
        match k with
        | 0 => simp [boolNat]
        | 1 => simp [boolNat]
        | 2 => simp [boolNat]
        | 3 => simp [boolNat]
        | 4 => simp [boolNat]
      exact hsum5 r0
    change _ =
      ((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (0, r) && B (0, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (1, r) && B (1, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (2, r) && B (2, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (3, r) && B (3, r) then 1 else 0)).sum +
      (((List.finRange 5).map (fun r => if lineMemBool5 (AffineLine.slope a b) (4, r) && B (4, r) then 1 else 0)).sum + 0))))
    rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
    dsimp [AffineLine.pt]; omega

private theorem list_sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
    (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b s ihs => simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_map_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_sum_map_mul_right {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem list_sum_indicator_eq_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x then 1 else 0).sum = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp [ih]; omega

private theorem sum_lineCard5_eq_6_card (B : Pt 5 → Bool) :
    (allLines5.map (fun ℓ => lineCard5 B ℓ)).sum = 6 * cardAG B := by
  have h1 : (allLines5.map (fun ℓ => lineCard5 B ℓ)).sum =
      (allLines5.map (fun ℓ => (allPts5.map (fun u => if lineMemBool5 ℓ u && B u then 1 else 0)).sum)).sum :=
    congrArg List.sum (List.map_congr_left fun ℓ _ => lineCard5_eq_sum_allPts5 B ℓ)
  rw [h1, list_sum_map_swap]
  have hpt : ∀ u ∈ allPts5,
      (allLines5.map (fun ℓ => if lineMemBool5 ℓ u && B u then 1 else 0)).sum = 6 * boolNat (B u) := by
    intro u hu
    have h6 := beq_iff_eq.mp (List.all_eq_true.mp pt_line_count_5 u hu)
    cases hBu : B u
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, boolNat, Nat.mul_zero]
      have : ∀ (L : List (AffineLine 5)), (L.map fun _ => (0 : Nat)).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
      exact this allLines5
    · simp only [Bool.and_true, boolNat, ↓reduceIte, Nat.mul_one]
      rw [list_sum_indicator_eq_filter_length, h6]
  have h2 : (allPts5.map (fun u => (allLines5.map (fun ℓ => if lineMemBool5 ℓ u && B u then 1 else 0)).sum)).sum =
      (allPts5.map (fun u => 6 * boolNat (B u))).sum :=
    congrArg List.sum (List.map_congr_left hpt)
  rw [h2, list_sum_map_mul_left, cardAG5_eq_count_allPts5]

private theorem allPts5_nodup : allPts5.Nodup := by decide

private theorem sum_lineCard5_pairs_eq_card_sq (B : Pt 5 → Bool) :
    (allLines5.map (fun ℓ => lineCard5 B ℓ * (lineCard5 B ℓ - 1))).sum = cardAG B * (cardAG B - 1) := by
  have hpair_line : ∀ ℓ : AffineLine 5,
      lineCard5 B ℓ * (lineCard5 B ℓ - 1) =
      (allPts5.map (fun u => (allPts5.map (fun v =>
        if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum)).sum := by
    intro ℓ
    let f : Pt 5 → Nat := fun u => if lineMemBool5 ℓ u && B u then 1 else 0
    have hc : lineCard5 B ℓ = (allPts5.map f).sum := lineCard5_eq_sum_allPts5 B ℓ
    have hdiag : ∀ u ∈ allPts5,
        (allPts5.map (fun v => if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum +
        f u = f u * (allPts5.map f).sum := by
      intro u hu
      have hsplit : ∀ (xs : List (Pt 5)), xs.Nodup → u ∈ xs →
          (xs.map (fun v => if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum + f u =
          (xs.map (fun v => f u * f v)).sum := by
        intro xs hnd hmem
        induction xs with
        | nil => cases hmem
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · have hneq : ∀ v ∈ t, (!decide (u = v)) = true := by
              intro v hv
              have : u ≠ v := fun h => hnd.1 (h ▸ hv)
              simp [this]
            have hcongr : (t.map (fun v => if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum =
                (t.map (fun v => f u * f v)).sum :=
              congrArg List.sum (List.map_congr_left fun v hv => by
                rw [hneq v hv]; dsimp [f]
                cases lineMemBool5 ℓ u <;> cases lineMemBool5 ℓ v <;> cases B u <;> cases B v <;> rfl)
            have hself : f u * f u = f u := by dsimp [f]; cases lineMemBool5 ℓ u <;> cases B u <;> rfl
            rw [hcongr, hself]
            simp only [decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            omega
          · have hne : u ≠ a := fun h => hnd.1 (h ▸ ht)
            have hterm : (if (!decide (u = a)) && lineMemBool5 ℓ u && lineMemBool5 ℓ a && B u && B a then 1 else 0) =
                f u * f a := by
              simp only [hne, decide_false, Bool.not_false, Bool.true_and]
              dsimp [f]; cases lineMemBool5 ℓ u <;> cases lineMemBool5 ℓ a <;> cases B u <;> cases B a <;> rfl
            rw [hterm]
            have := ih hnd.2 ht
            omega
      rw [hsplit allPts5 allPts5_nodup hu, list_sum_map_mul_left]
    have hsum := congrArg List.sum (List.map_congr_left hdiag)
    rw [list_sum_map_add, list_sum_map_mul_right, ← hc] at hsum
    have hmul_sub : lineCard5 B ℓ * (lineCard5 B ℓ - 1) + lineCard5 B ℓ = lineCard5 B ℓ * lineCard5 B ℓ := by
      cases lineCard5 B ℓ with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hlhs : (allLines5.map (fun ℓ => lineCard5 B ℓ * (lineCard5 B ℓ - 1))).sum =
      (allPts5.map (fun u => (allPts5.map (fun v =>
        (allLines5.map (fun ℓ =>
          if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum)).sum)).sum := by
    have h1 : (allLines5.map (fun ℓ => lineCard5 B ℓ * (lineCard5 B ℓ - 1))).sum =
        (allLines5.map (fun ℓ => (allPts5.map (fun u => (allPts5.map (fun v =>
          if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum)).sum)).sum :=
      congrArg List.sum (List.map_congr_left fun ℓ _ => hpair_line ℓ)
    rw [h1, list_sum_map_swap]
    exact congrArg List.sum (List.map_congr_left fun u _ => list_sum_map_swap allLines5 allPts5 _)
  rw [hlhs]
  have hinner : ∀ u ∈ allPts5, ∀ v ∈ allPts5,
      (allLines5.map (fun ℓ =>
        if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum =
      if (!decide (u = v)) && B u && B v then 1 else 0 := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      simp only [decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have : ∀ (L : List (AffineLine 5)), (L.map fun _ => (0 : Nat)).sum = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
      exact this allLines5
    · have hpair := List.all_eq_true.mp (List.all_eq_true.mp pair_line_count_5 u hu) v hv
      simp only [huv, decide_false, Bool.false_or, beq_iff_eq] at hpair
      simp only [huv, decide_false, Bool.not_false, Bool.true_and]
      cases hBu : B u <;> cases hBv : B v
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have : ∀ (L : List (AffineLine 5)), (L.map fun _ => (0 : Nat)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
        exact this allLines5
      · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have : ∀ (L : List (AffineLine 5)), (L.map fun _ => (0 : Nat)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
        exact this allLines5
      · simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have : ∀ (L : List (AffineLine 5)), (L.map fun _ => (0 : Nat)).sum = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
        exact this allLines5
      · simp only [Bool.and_true, ↓reduceIte]
        rw [list_sum_indicator_eq_filter_length, hpair]
  have h2 : (allPts5.map (fun u => (allPts5.map (fun v =>
      (allLines5.map (fun ℓ =>
        if (!decide (u = v)) && lineMemBool5 ℓ u && lineMemBool5 ℓ v && B u && B v then 1 else 0)).sum)).sum)).sum =
      (allPts5.map (fun u => (allPts5.map (fun v =>
        if (!decide (u = v)) && B u && B v then 1 else 0)).sum)).sum :=
    congrArg List.sum (List.map_congr_left fun u hu =>
      congrArg List.sum (List.map_congr_left fun v hv => hinner u hu v hv))
  rw [h2]
  have hdiag2 : ∀ u ∈ allPts5,
      (allPts5.map (fun v => if (!decide (u = v)) && B u && B v then 1 else 0)).sum + boolNat (B u) =
      boolNat (B u) * (allPts5.map (fun v => boolNat (B v))).sum := by
    intro u hu
    have hsplit : ∀ (xs : List (Pt 5)), xs.Nodup → u ∈ xs →
        (xs.map (fun v => if (!decide (u = v)) && B u && B v then 1 else 0)).sum + boolNat (B u) =
        (xs.map (fun v => boolNat (B u) * boolNat (B v))).sum := by
      intro xs hnd hmem
      induction xs with
      | nil => cases hmem
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have hneq : ∀ v ∈ t, (!decide (u = v)) = true := by
            intro v hv; have : u ≠ v := fun h => hnd.1 (h ▸ hv); simp [this]
          have hcongr : (t.map (fun v => if (!decide (u = v)) && B u && B v then 1 else 0)).sum =
              (t.map (fun v => boolNat (B u) * boolNat (B v))).sum :=
            congrArg List.sum (List.map_congr_left fun v hv => by
              rw [hneq v hv]; cases B u <;> cases B v <;> rfl)
          have hself : boolNat (B u) * boolNat (B u) = boolNat (B u) := by cases B u <;> rfl
          rw [hcongr, hself]
          simp only [decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          omega
        · have hne : u ≠ a := fun h => hnd.1 (h ▸ ht)
          have hterm : (if (!decide (u = a)) && B u && B a then 1 else 0) = boolNat (B u) * boolNat (B a) := by
            simp only [hne, decide_false, Bool.not_false, Bool.true_and]
            cases B u <;> cases B a <;> rfl
          rw [hterm]
          have := ih hnd.2 ht
          omega
    rw [hsplit allPts5 allPts5_nodup hu, list_sum_map_mul_left]
  have hsum2 := congrArg List.sum (List.map_congr_left hdiag2)
  rw [list_sum_map_add, list_sum_map_mul_right, ← cardAG5_eq_count_allPts5] at hsum2
  have hmul_sub : cardAG B * (cardAG B - 1) + cardAG B = cardAG B * cardAG B := by
    cases cardAG B with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  omega

private def sz8B3Mem (rMiss q1 q2 q3 q4 q r : Nat) : Bool :=
  if q == 0 then
    (r != 0) && (r != rMiss)
  else
    (q == 1 && r == 0) ||
    (q == q1 && r == (1 * q1) % 5) ||
    (q == q2 && r == (2 * q2) % 5) ||
    (q == q3 && r == (3 * q3) % 5) ||
    (q == q4 && r == (4 * q4) % 5)

private def hasZeroLine5 (mem : Nat → Nat → Bool) : Bool :=
  ([0, 1, 2, 3, 4].any fun c => lineCount5Aux mem true c 0 == 0) ||
  ([0, 1, 2, 3, 4].any fun a =>
    [0, 1, 2, 3, 4].any fun b => lineCount5Aux mem false a b == 0)

private theorem allSz8B3Bad_decide :
    ([1, 2, 3, 4].all fun rMiss =>
      [1, 2, 3, 4].all fun q1 =>
        [1, 2, 3, 4].all fun q2 =>
          [1, 2, 3, 4].all fun q3 =>
            [1, 2, 3, 4].all fun q4 =>
              hasZeroLine5 (sz8B3Mem rMiss q1 q2 q3 q4)) = true := by
  decide

private theorem exists_zero_line_of_hasZeroLine5 (B : Pt 5 → Bool) (mem : Nat → Nat → Bool)
    (hEq : ∀ u : Pt 5, B u = mem u.1.val u.2.val) (hbad : hasZeroLine5 mem = true) :
    ∃ L : AffineLine 5, lineCard5 B L = 0 := by
  unfold hasZeroLine5 at hbad
  rcases Bool.or_eq_true_iff.mp hbad with hv | hs
  · rcases List.any_eq_true.mp hv with ⟨c, hc_mem, hcnt⟩
    have hc5 : c < 5 := by simp at hc_mem; omega
    refine ⟨AffineLine.vert ⟨c, hc5⟩, ?_⟩
    rw [← (lineCount5Aux_eq_lineCard5 B mem (fun q r => hEq (q, r))).1 ⟨c, hc5⟩]
    exact beq_iff_eq.mp hcnt
  · rcases List.any_eq_true.mp hs with ⟨a, ha_mem, hs2⟩
    rcases List.any_eq_true.mp hs2 with ⟨b, hb_mem, hcnt⟩
    have ha5 : a < 5 := by simp at ha_mem; omega
    have hb5 : b < 5 := by simp at hb_mem; omega
    refine ⟨AffineLine.slope ⟨a, ha5⟩ ⟨b, hb5⟩, ?_⟩
    rw [← (lineCount5Aux_eq_lineCard5 B mem (fun q r => hEq (q, r))).2 ⟨a, ha5⟩ ⟨b, hb5⟩]
    exact beq_iff_eq.mp hcnt

/-- **Jamison Lower Bound at `p = 5` (`ag25_jamison_lower_bound`)**:
    Every affine blocking set `B` in `AG(2, 5)` has cardinality `cardAG B ≥ 9`,
    establishing exact `β_W(5) = 9` alongside `stab_polytope_achieves_jamison_bound`. -/
theorem ag25_jamison_lower_bound (B : Pt 5 → Bool) (hblock : IsBlockingSet 5 B) :
    9 ≤ cardAG B := by
  by_contra hlt
  have hle8 : cardAG B ≤ 8 := by omega
  -- Case 1: Some line has ≥ 5 points (`lineCard5 B ℓ = 5`)
  by_cases h5 : ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 5
  · rcases h5 with ⟨ℓ, hℓ5⟩
    let P0 : Pt 5 := ℓ.pt (by omega) 0
    have hP0 : ℓ.mem P0 := by
      cases ℓ with
      | vert c => rfl
      | slope a b => dsimp [P0, AffineLine.pt, AffineLine.mem]
    let g := ag25_norm_line_map ℓ P0
    have hspec := ag25_norm_line_map_spec ℓ P0 hP0
    let B1 : Pt 5 → Bool := fun u => B ((affMap5_inv g).apply (by omega) u)
    have hB1_card : cardAG B1 = cardAG B := affMap5_cardAG (affMap5_inv g) B
    have hB1_block : IsBlockingSet 5 B1 := affMap5_isBlocking (affMap5_inv g) B hblock
    have hB1_v0 : lineCard5 B1 (AffineLine.vert 0) = 5 := by
      have := affMap5_lineCard5 g B1 ℓ
      have hB1g : (fun u => B1 (g.apply (by omega) u)) = B := funext fun u => by
        dsimp [B1]; rw [affMap5_inv_left]
      rw [hB1g, hspec.2] at this
      omega
    have hsum_v : cardAG B1 =
        lineCard5 B1 (AffineLine.vert 0) + lineCard5 B1 (AffineLine.vert 1) +
        lineCard5 B1 (AffineLine.vert 2) + lineCard5 B1 (AffineLine.vert 3) +
        lineCard5 B1 (AffineLine.vert 4) := by
      rw [cardAG5_eq_sum25, lineCard5_eq_sum5, lineCard5_eq_sum5, lineCard5_eq_sum5,
          lineCard5_eq_sum5, lineCard5_eq_sum5]
      rfl
    have h1 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.vert 1)
    have h2 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.vert 2)
    have h3 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.vert 3)
    have h4 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.vert 4)
    omega
  -- Case 2: Some line has 4 points (`lineCard5 B ℓ = 4`)
  by_cases h4 : ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 4
  · rcases h4 with ⟨ℓ, hℓ4⟩
    have hex_miss : ∃ P0 : Pt 5, ℓ.mem P0 ∧ B P0 = false := by
      exact Classical.byContradiction fun hall => by
        have hfull : ∀ u : Pt 5, ℓ.mem u → B u = true := by
          intro u hu
          cases hBu : B u
          · exact (hall ⟨u, hu, hBu⟩).elim
          · rfl
        have := (lineCard5_eq5_iff B ℓ).mpr hfull
        omega
    rcases hex_miss with ⟨P0, hP0, hBP0⟩
    let g := ag25_norm_line_map ℓ P0
    have hspec := ag25_norm_line_map_spec ℓ P0 hP0
    let B1 : Pt 5 → Bool := fun u => B ((affMap5_inv g).apply (by omega) u)
    have hB1_card : cardAG B1 = cardAG B := affMap5_cardAG (affMap5_inv g) B
    have hB1_block : IsBlockingSet 5 B1 := affMap5_isBlocking (affMap5_inv g) B hblock
    have hB1_00 : B1 (0, 0) = false := by
      dsimp [B1]; rw [← hspec.1, affMap5_inv_left]; exact hBP0
    have hB1_v0 : lineCard5 B1 (AffineLine.vert 0) = 4 := by
      have := affMap5_lineCard5 g B1 ℓ
      have hB1g : (fun u => B1 (g.apply (by omega) u)) = B := funext fun u => by
        dsimp [B1]; rw [affMap5_inv_left]
      rw [hB1g, hspec.2] at this
      omega
    have hpart := cardAG5_partition_origin B1
    rw [hB1_00, hB1_v0] at hpart
    dsimp [boolNat] at hpart
    have hs0 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 0 0)
    have hs1 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 1 0)
    have hs2 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 2 0)
    have hs3 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 3 0)
    have hs4 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 4 0)
    omega
  -- Case 3: Some line has 3 points (`lineCard5 B ℓ = 3`)
  by_cases h3 : ∃ ℓ : AffineLine 5, lineCard5 B ℓ = 3
  · rcases h3 with ⟨ℓ, hℓ3⟩
    have hex_miss : ∃ P0 : Pt 5, ℓ.mem P0 ∧ B P0 = false := by
      exact Classical.byContradiction fun hall => by
        have hfull : ∀ u : Pt 5, ℓ.mem u → B u = true := by
          intro u hu
          cases hBu : B u
          · exact (hall ⟨u, hu, hBu⟩).elim
          · rfl
        have := (lineCard5_eq5_iff B ℓ).mpr hfull
        omega
    rcases hex_miss with ⟨P0, hP0, hBP0⟩
    let g := ag25_norm_line_map ℓ P0
    have hspec := ag25_norm_line_map_spec ℓ P0 hP0
    let B1 : Pt 5 → Bool := fun u => B ((affMap5_inv g).apply (by omega) u)
    have hB1_card : cardAG B1 = cardAG B := affMap5_cardAG (affMap5_inv g) B
    have hB1_block : IsBlockingSet 5 B1 := affMap5_isBlocking (affMap5_inv g) B hblock
    have hB1_00 : B1 (0, 0) = false := by
      dsimp [B1]; rw [← hspec.1, affMap5_inv_left]; exact hBP0
    have hB1_v0 : lineCard5 B1 (AffineLine.vert 0) = 3 := by
      have := affMap5_lineCard5 g B1 ℓ
      have hB1g : (fun u => B1 (g.apply (by omega) u)) = B := funext fun u => by
        dsimp [B1]; rw [affMap5_inv_left]
      rw [hB1g, hspec.2] at this
      omega
    have hpart := cardAG5_partition_origin B1
    rw [hB1_00, hB1_v0] at hpart
    dsimp [boolNat] at hpart
    have hs0 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 0 0)
    have hs1 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 1 0)
    have hs2 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 2 0)
    have hs3 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 3 0)
    have hs4 := lineCard5_ge1_of_blocking B1 hB1_block (AffineLine.slope 4 0)
    have hs0_eq1 : lineCard5 B1 (AffineLine.slope 0 0) = 1 := by omega
    rcases extract_unique_on_slope0 B1 0 hB1_00 hs0_eq1 with ⟨q0, hq0_ne, hq0_spec⟩
    -- Scale `(q, r) ↦ (q0 * q, (modInv 5 q0) * r)` so `(1, 0) ∈ B2`!
    have hq0_det : ((q0.val * ((modInv 5 q0.val) % 5) + 25 - 0 * 0) % 5 = 1) := by
      have hchk : ∀ x : Fin 5, x.val ≠ 0 → (x.val * ((modInv 5 x.val) % 5) + 25 - 0 * 0) % 5 = 1 := by decide
      exact hchk q0 hq0_ne
    let gS : AffMap 5 := ⟨q0, 0, 0, ⟨(modInv 5 q0.val) % 5, Nat.mod_lt _ (by omega)⟩, 0, 0, Or.inl hq0_det⟩
    let B2 : Pt 5 → Bool := fun u => B1 (gS.apply (by omega) u)
    have hB2_card : cardAG B2 = cardAG B1 := affMap5_cardAG gS B1
    have hB2_block : IsBlockingSet 5 B2 := affMap5_isBlocking gS B1 hB1_block
    have hB2_00 : B2 (0, 0) = false := by
      dsimp [B2, gS, AffMap.apply]; exact hB1_00
    have hB2_v0 : lineCard5 B2 (AffineLine.vert 0) = 3 := by
      have himg : affMap5_image_line gS (AffineLine.vert 0) = AffineLine.vert 0 := by
        dsimp [affMap5_image_line, gS]
      have hcardEq := affMap5_lineCard5 gS B1 (AffineLine.vert 0)
      rw [himg] at hcardEq
      exact hcardEq.trans hB1_v0
    have hpart2 := cardAG5_partition_origin B2
    rw [hB2_00, hB2_v0] at hpart2
    dsimp [boolNat] at hpart2
    have h2s0 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 0 0)
    have h2s1 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 1 0)
    have h2s2 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 2 0)
    have h2s3 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 3 0)
    have h2s4 := lineCard5_ge1_of_blocking B2 hB2_block (AffineLine.slope 4 0)
    have h2s0_eq1 : lineCard5 B2 (AffineLine.slope 0 0) = 1 := by omega
    have h2s1_eq1 : lineCard5 B2 (AffineLine.slope 1 0) = 1 := by omega
    have h2s2_eq1 : lineCard5 B2 (AffineLine.slope 2 0) = 1 := by omega
    have h2s3_eq1 : lineCard5 B2 (AffineLine.slope 3 0) = 1 := by omega
    have h2s4_eq1 : lineCard5 B2 (AffineLine.slope 4 0) = 1 := by omega
    have hB2_10 : B2 (1, 0) = true := by
      have h10 : gS.apply (by omega) (1, 0) = (q0, 0) := by
        dsimp [gS, AffMap.apply]
        apply Prod.ext <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt q0.isLt]
      dsimp [B2]; rw [h10]
      have := hq0_spec q0
      simpa using this
    rcases extract_unique_on_slope0 B2 0 hB2_00 h2s0_eq1 with ⟨p0, hp0_ne, hp0_spec⟩
    have hp0_eq1 : p0 = 1 := by
      have h1 := hp0_spec 1
      change B2 (1, 0) = decide ((1 : Fin 5) = p0) at h1
      rw [hB2_10] at h1
      exact (decide_eq_true_eq.mp h1.symm).symm
    rcases extract_unique_on_slope0 B2 1 hB2_00 h2s1_eq1 with ⟨p1, hp1_ne, hp1_spec⟩
    rcases extract_unique_on_slope0 B2 2 hB2_00 h2s2_eq1 with ⟨p2, hp2_ne, hp2_spec⟩
    rcases extract_unique_on_slope0 B2 3 hB2_00 h2s3_eq1 with ⟨p3, hp3_ne, hp3_spec⟩
    rcases extract_unique_on_slope0 B2 4 hB2_00 h2s4_eq1 with ⟨p4, hp4_ne, hp4_spec⟩
    -- Extract the unique missing `rMiss ∈ {1,2,3,4}` on `vert 0` (`lineCard5 B2 (vert 0) = 3` and `B2 (0,0) = false`)!
    have hex_rMiss : ∃ rMiss : Fin 5, rMiss.val ≠ 0 ∧
        ∀ r : Fin 5, B2 (0, r) = ((r.val != 0) && (r.val != rMiss.val)) := by
      rw [lineCard5_eq_sum5] at hB2_v0
      dsimp [AffineLine.pt] at hB2_v0
      rw [hB2_00] at hB2_v0
      simp only [boolNat, Bool.false_eq_true, ↓reduceIte] at hB2_v0
      cases hb1 : B2 (0, 1) <;> cases hb2 : B2 (0, 2) <;>
      cases hb3 : B2 (0, 3) <;> cases hb4 : B2 (0, 4)
      all_goals
        rw [hb1, hb2, hb3, hb4] at hB2_v0
        simp only [Bool.false_eq_true, ↓reduceIte] at hB2_v0
        try omega
      all_goals first
        | omega
        | exact ⟨4, by decide, fun r => match r with | ⟨0, _⟩ => hB2_00 | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
        | exact ⟨3, by decide, fun r => match r with | ⟨0, _⟩ => hB2_00 | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
        | exact ⟨2, by decide, fun r => match r with | ⟨0, _⟩ => hB2_00 | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
        | exact ⟨1, by decide, fun r => match r with | ⟨0, _⟩ => hB2_00 | ⟨1, _⟩ => hb1 | ⟨2, _⟩ => hb2 | ⟨3, _⟩ => hb3 | ⟨4, _⟩ => hb4⟩
    rcases hex_rMiss with ⟨rMiss, hrMiss_ne, hrMiss_spec⟩
    have hB2_eq_mem : ∀ u : Pt 5, B2 u = sz8B3Mem rMiss.val p1.val p2.val p3.val p4.val u.1.val u.2.val := by
      intro ⟨q, r⟩
      by_cases hq0 : q.val = 0
      · have hq_eq : q = 0 := Fin.ext hq0
        subst hq_eq
        change B2 (0, r) = ((r.val != 0) && (r.val != rMiss.val))
        exact hrMiss_spec r
      · rcases nonzero_pt_on_slope0 q r hq0 with ⟨m, hm⟩
        have hq_ne : (q.val == 0) = false := beq_false_of_ne hq0
        simp only [sz8B3Mem, hq_ne, Bool.false_eq_true, ↓reduceIte]
        rw [hm]
        have hneq_term : ∀ (m k : Nat) (p : Fin 5), m < 5 → k < 5 → m ≠ k →
            (q.val == p.val && (m * q.val) % 5 == (k * p.val) % 5) = false := by
          intro m k p hm5 hk5 hmk
          by_cases hqp : q.val = p.val
          · rw [← hqp]
            have hmod : ∀ (a b c : Fin 5), a ≠ b → c.val ≠ 0 → (a.val * c.val) % 5 ≠ (b.val * c.val) % 5 := by decide
            have hne := hmod ⟨m, hm5⟩ ⟨k, hk5⟩ q (fun h => hmk (congrArg Fin.val h)) hq0
            dsimp at hne
            rw [beq_false_of_ne hne, Bool.and_false]
          · rw [beq_false_of_ne hqp, Bool.false_and]
        have heq_term : ∀ (m : Nat) (p : Fin 5),
            (q.val == p.val && (m * q.val) % 5 == (m * p.val) % 5) = decide (q = p) := by
          intro m p
          by_cases hqp : q = p
          · subst hqp; simp
          · have hne : q.val ≠ p.val := fun h => hqp (Fin.ext h)
            simp [hqp, beq_false_of_ne hne]
        rcases m with ⟨m, hm5⟩
        match m with
        | 0 =>
          have hspec := hp0_spec q
          rw [hp0_eq1] at hspec
          change B2 (q, ⟨(0 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = 1) at hspec
          rw [hspec]
          have ht0 : (q.val == 1 && (0 * q.val) % 5 == 0) = decide (q = 1) := heq_term 0 1
          have ht1 := hneq_term 0 1 p1 (by omega) (by omega) (by omega)
          have ht2 := hneq_term 0 2 p2 (by omega) (by omega) (by omega)
          have ht3 := hneq_term 0 3 p3 (by omega) (by omega) (by omega)
          have ht4 := hneq_term 0 4 p4 (by omega) (by omega) (by omega)
          change decide (q = 1) =
            ((q.val == 1 && (0 * q.val) % 5 == 0) ||
             (q.val == p1.val && (0 * q.val) % 5 == (1 * p1.val) % 5) ||
             (q.val == p2.val && (0 * q.val) % 5 == (2 * p2.val) % 5) ||
             (q.val == p3.val && (0 * q.val) % 5 == (3 * p3.val) % 5) ||
             (q.val == p4.val && (0 * q.val) % 5 == (4 * p4.val) % 5))
          rw [ht0, ht1, ht2, ht3, ht4]; simp
        | 1 =>
          have hspec := hp1_spec q
          change B2 (q, ⟨(1 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p1) at hspec
          rw [hspec]
          have ht0 : (q.val == 1 && (1 * q.val) % 5 == 0) = false := hneq_term 1 0 1 (by omega) (by omega) (by omega)
          have ht1 := heq_term 1 p1
          have ht2 := hneq_term 1 2 p2 (by omega) (by omega) (by omega)
          have ht3 := hneq_term 1 3 p3 (by omega) (by omega) (by omega)
          have ht4 := hneq_term 1 4 p4 (by omega) (by omega) (by omega)
          change decide (q = p1) =
            ((q.val == 1 && (1 * q.val) % 5 == 0) ||
             (q.val == p1.val && (1 * q.val) % 5 == (1 * p1.val) % 5) ||
             (q.val == p2.val && (1 * q.val) % 5 == (2 * p2.val) % 5) ||
             (q.val == p3.val && (1 * q.val) % 5 == (3 * p3.val) % 5) ||
             (q.val == p4.val && (1 * q.val) % 5 == (4 * p4.val) % 5))
          rw [ht0, ht1, ht2, ht3, ht4]; simp
        | 2 =>
          have hspec := hp2_spec q
          change B2 (q, ⟨(2 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p2) at hspec
          rw [hspec]
          have ht0 : (q.val == 1 && (2 * q.val) % 5 == 0) = false := hneq_term 2 0 1 (by omega) (by omega) (by omega)
          have ht1 := hneq_term 2 1 p1 (by omega) (by omega) (by omega)
          have ht2 := heq_term 2 p2
          have ht3 := hneq_term 2 3 p3 (by omega) (by omega) (by omega)
          have ht4 := hneq_term 2 4 p4 (by omega) (by omega) (by omega)
          change decide (q = p2) =
            ((q.val == 1 && (2 * q.val) % 5 == 0) ||
             (q.val == p1.val && (2 * q.val) % 5 == (1 * p1.val) % 5) ||
             (q.val == p2.val && (2 * q.val) % 5 == (2 * p2.val) % 5) ||
             (q.val == p3.val && (2 * q.val) % 5 == (3 * p3.val) % 5) ||
             (q.val == p4.val && (2 * q.val) % 5 == (4 * p4.val) % 5))
          rw [ht0, ht1, ht2, ht3, ht4]; simp
        | 3 =>
          have hspec := hp3_spec q
          change B2 (q, ⟨(3 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p3) at hspec
          rw [hspec]
          have ht0 : (q.val == 1 && (3 * q.val) % 5 == 0) = false := hneq_term 3 0 1 (by omega) (by omega) (by omega)
          have ht1 := hneq_term 3 1 p1 (by omega) (by omega) (by omega)
          have ht2 := hneq_term 3 2 p2 (by omega) (by omega) (by omega)
          have ht3 := heq_term 3 p3
          have ht4 := hneq_term 3 4 p4 (by omega) (by omega) (by omega)
          change decide (q = p3) =
            ((q.val == 1 && (3 * q.val) % 5 == 0) ||
             (q.val == p1.val && (3 * q.val) % 5 == (1 * p1.val) % 5) ||
             (q.val == p2.val && (3 * q.val) % 5 == (2 * p2.val) % 5) ||
             (q.val == p3.val && (3 * q.val) % 5 == (3 * p3.val) % 5) ||
             (q.val == p4.val && (3 * q.val) % 5 == (4 * p4.val) % 5))
          rw [ht0, ht1, ht2, ht3, ht4]; simp
        | 4 =>
          have hspec := hp4_spec q
          change B2 (q, ⟨(4 * q.val) % 5, Nat.mod_lt _ (by omega)⟩) = decide (q = p4) at hspec
          rw [hspec]
          have ht0 : (q.val == 1 && (4 * q.val) % 5 == 0) = false := hneq_term 4 0 1 (by omega) (by omega) (by omega)
          have ht1 := hneq_term 4 1 p1 (by omega) (by omega) (by omega)
          have ht2 := hneq_term 4 2 p2 (by omega) (by omega) (by omega)
          have ht3 := hneq_term 4 3 p3 (by omega) (by omega) (by omega)
          have ht4 := heq_term 4 p4
          change decide (q = p4) =
            ((q.val == 1 && (4 * q.val) % 5 == 0) ||
             (q.val == p1.val && (4 * q.val) % 5 == (1 * p1.val) % 5) ||
             (q.val == p2.val && (4 * q.val) % 5 == (2 * p2.val) % 5) ||
             (q.val == p3.val && (4 * q.val) % 5 == (3 * p3.val) % 5) ||
             (q.val == p4.val && (4 * q.val) % 5 == (4 * p4.val) % 5))
          rw [ht0, ht1, ht2, ht3, ht4]; simp
    have hp_mem : ∀ x : Fin 5, x.val ≠ 0 → x.val ∈ ([1, 2, 3, 4] : List Nat) := by
      intro x hx; have := x.isLt; simp; omega
    have hbad := List.all_eq_true.mp allSz8B3Bad_decide rMiss.val (hp_mem rMiss hrMiss_ne)
    have hbad := List.all_eq_true.mp hbad p1.val (hp_mem p1 hp1_ne)
    have hbad := List.all_eq_true.mp hbad p2.val (hp_mem p2 hp2_ne)
    have hbad := List.all_eq_true.mp hbad p3.val (hp_mem p3 hp3_ne)
    have hbad := List.all_eq_true.mp hbad p4.val (hp_mem p4 hp4_ne)
    rcases exists_zero_line_of_hasZeroLine5 B2 (sz8B3Mem rMiss.val p1.val p2.val p3.val p4.val) hB2_eq_mem hbad with ⟨L, hL0⟩
    have := lineCard5_ge1_of_blocking B2 hB2_block L
    omega
  -- Case 4: Every line has `1 ≤ lineCard5 B ℓ ≤ 2`! Double-counting yields `n*(n-1) + 60 = 12*n`, impossible!
  have hall_le2 : ∀ ℓ : AffineLine 5, lineCard5 B ℓ ≤ 2 := by
    intro ℓ
    have hle5 := lineCard5_le5 B ℓ
    have hne5 : lineCard5 B ℓ ≠ 5 := fun h => h5 ⟨ℓ, h⟩
    have hne4 : lineCard5 B ℓ ≠ 4 := fun h => h4 ⟨ℓ, h⟩
    have hne3 : lineCard5 B ℓ ≠ 3 := fun h => h3 ⟨ℓ, h⟩
    omega
  have hline_id : ∀ ℓ ∈ allLines5,
      lineCard5 B ℓ * (lineCard5 B ℓ - 1) + 2 = 2 * lineCard5 B ℓ := by
    intro ℓ _
    have hge1 := lineCard5_ge1_of_blocking B hblock ℓ
    have hle2 := hall_le2 ℓ
    have hc : lineCard5 B ℓ = 1 ∨ lineCard5 B ℓ = 2 := by omega
    rcases hc with h | h <;> rw [h]
  have hsum_id := congrArg List.sum (List.map_congr_left hline_id)
  rw [list_sum_map_add, list_sum_map_mul_left, sum_lineCard5_pairs_eq_card_sq, sum_lineCard5_eq_6_card] at hsum_id
  have hconst2 : (allLines5.map (fun _ => (2 : Nat))).sum = 60 := by decide
  rw [hconst2] at hsum_id
  -- `cardAG B * (cardAG B - 1) + 60 = 2 * (6 * cardAG B)`, impossible for `cardAG B ≤ 8`!
  have hcheck : ∀ n : Nat, n ≤ 8 → n * (n - 1) + 60 ≠ 2 * (6 * n) := by decide
  exact hcheck (cardAG B) hle8 hsum_id

/-! ### 10.3 `M8` Converse and Pairwise Orbit Distinctness (`caseB4Rep 0..3`) -/

private def checkB4RepValid : Bool :=
  (List.finRange 4).all fun idx =>
    (cardAG (caseB4Rep idx) == 9) &&
    (allLines5.all fun ℓ =>
      let c := lineCard5 (caseB4Rep idx) ℓ
      (1 ≤ c) && (c ≤ 4))

private theorem checkB4RepValid_decide : checkB4RepValid = true := by decide

/-- **`M8` Converse (`caseB4Rep_is_nonline_blocking9`)**:
    Every orbit representative `caseB4Rep idx` (`idx : Fin 4`) is a genuine 9-point affine
    blocking set in `AG(2, 5)` containing NO full affine line. -/
theorem caseB4Rep_is_nonline_blocking9 (idx : Fin 4) :
    cardAG (caseB4Rep idx) = 9 ∧
    IsBlockingSet 5 (caseB4Rep idx) ∧
    ¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → caseB4Rep idx u = true := by
  have h := List.all_eq_true.mp checkB4RepValid_decide idx (List.mem_finRange idx)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have hallL : ∀ ℓ : AffineLine 5, ℓ ∈ allLines5 := by
    intro ℓ; cases ℓ with
    | vert c =>
      unfold allLines5; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
    | slope a b =>
      unfold allLines5; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  refine ⟨h.1, ?_, ?_⟩
  · intro ℓ
    have hge1 := (h.2 ℓ (hallL ℓ)).1
    exact Classical.byContradiction fun hno => by
      have h0 : lineCard5 (caseB4Rep idx) ℓ = 0 := by
        rw [lineCard5_eq_sum5]
        have hf : ∀ t : Fin 5, caseB4Rep idx (ℓ.pt (by omega) t) = false := by
          intro t
          cases hv : caseB4Rep idx (ℓ.pt (by omega) t)
          · rfl
          · exfalso; apply hno; refine ⟨ℓ.pt (by omega) t, ?_, hv⟩
            cases ℓ with
            | vert c => rfl
            | slope a b => dsimp [AffineLine.pt, AffineLine.mem]
        simp [hf, boolNat]
      omega
  · rintro ⟨ℓ, hfull⟩
    have h5 := (lineCard5_eq5_iff (caseB4Rep idx) ℓ).mpr hfull
    have hle4 := (h.2 ℓ (hallL ℓ)).2
    omega

private def affApply5Raw (a b c d tq tr : Fin 5) (u : Pt 5) : Pt 5 :=
  (⟨(a.val * u.1.val + b.val * u.2.val + tq.val) % 5, Nat.mod_lt _ (by omega)⟩,
   ⟨(c.val * u.1.val + d.val * u.2.val + tr.val) % 5, Nat.mod_lt _ (by omega)⟩)

private def noAffEquivB4Pair (i j : Fin 4) : Bool :=
  (List.finRange 5).all fun tq =>
  (List.finRange 5).all fun tr =>
    if caseB4Rep j (tq, tr) then true
    else
      (List.finRange 5).all fun b =>
      (List.finRange 5).all fun d =>
        let p1 := (⟨(b.val + tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(d.val + tr.val) % 5, Nat.mod_lt _ (by omega)⟩)
        let p2 := (⟨(2 * b.val + tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(2 * d.val + tr.val) % 5, Nat.mod_lt _ (by omega)⟩)
        let p3 := (⟨(3 * b.val + tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(3 * d.val + tr.val) % 5, Nat.mod_lt _ (by omega)⟩)
        let p4 := (⟨(4 * b.val + tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(4 * d.val + tr.val) % 5, Nat.mod_lt _ (by omega)⟩)
        if !(caseB4Rep j p1 && caseB4Rep j p2 && caseB4Rep j p3 && caseB4Rep j p4) then true
        else
          (List.finRange 5).all fun a =>
          (List.finRange 5).all fun c =>
            let det := (a.val * d.val + 25 - b.val * c.val) % 5
            if !(det == 1 || det == 4) then true
            else
              !(allPts5.all fun u => caseB4Rep i u == caseB4Rep j (affApply5Raw a b c d tq tr u))

private theorem caseB4Rep_distinct_decide :
    (List.finRange 4).all (fun i => (List.finRange 4).all (fun j =>
      (i == j) || noAffEquivB4Pair i j)) = true := by
  decide

/-- **`M8` Orbit Distinctness (`caseB4Rep_orbits_pairwise_disjoint`)**:
    The 4 non-line 9-point blocking-set representatives `caseB4Rep 0..3` lie in pairwise
    disjoint `SL^{±}_2(F_5) ⋉ F_5^2` orbits. Combined with `ag25_blocking9_classification`
    and `caseB4Rep_is_nonline_blocking9`, this certifies that `AG(2, 5)` has **exactly 4**
    non-line `SL^{±}_2(F_5) ⋉ F_5^2` orbits of 9-point blocking sets. -/
theorem caseB4Rep_orbits_pairwise_disjoint (i j : Fin 4) (hij : i ≠ j) :
    ¬ ∃ g : AffMap 5, ∀ u : Pt 5, caseB4Rep i u = caseB4Rep j (g.apply (by omega) u) := by
  rintro ⟨g, hEq⟩
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp caseB4Rep_distinct_decide i (List.mem_finRange i)) j (List.mem_finRange j)
  have hne : (i == j) = false := beq_false_of_ne hij
  rw [hne, Bool.false_or] at hpair
  unfold noAffEquivB4Pair at hpair
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpair g.tq (List.mem_finRange g.tq)) g.tr (List.mem_finRange g.tr)
  have hg00 : g.apply (by omega) (0, 0) = (g.tq, g.tr) := by
    dsimp [AffMap.apply]
    apply Prod.ext <;> apply Fin.ext <;> simp [Nat.mod_eq_of_lt g.tq.isLt, Nat.mod_eq_of_lt g.tr.isLt]
  have hrep00 : caseB4Rep i (0, 0) = false := by fin_cases i <;> rfl
  have hj00 : caseB4Rep j (g.tq, g.tr) = false := by
    rw [← hg00, ← hEq (0, 0), hrep00]
  rw [hj00] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 g.b (List.mem_finRange g.b)) g.d (List.mem_finRange g.d)
  have hgr : ∀ r : Fin 5, g.apply (by omega) (0, r) =
      (⟨(r.val * g.b.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩,
       ⟨(r.val * g.d.val + g.tr.val) % 5, Nat.mod_lt _ (by omega)⟩) := by
    intro r; dsimp [AffMap.apply]
    apply Prod.ext <;> apply Fin.ext <;> simp [Nat.mul_comm]
  have hrep1 : caseB4Rep i (0, 1) = true := by fin_cases i <;> rfl
  have hrep2 : caseB4Rep i (0, 2) = true := by fin_cases i <;> rfl
  have hrep3 : caseB4Rep i (0, 3) = true := by fin_cases i <;> rfl
  have hrep4 : caseB4Rep i (0, 4) = true := by fin_cases i <;> rfl
  have hj1 : caseB4Rep j (⟨(g.b.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(g.d.val + g.tr.val) % 5, Nat.mod_lt _ (by omega)⟩) = true := by
    have := hEq (0, 1); rw [hrep1, hgr 1] at this; simpa [Nat.one_mul] using this.symm
  have hj2 : caseB4Rep j (⟨(2 * g.b.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(2 * g.d.val + g.tr.val) % 5, Nat.mod_lt _ (by omega)⟩) = true := by
    have := hEq (0, 2); rw [hrep2, hgr 2] at this; exact this.symm
  have hj3 : caseB4Rep j (⟨(3 * g.b.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(3 * g.d.val + g.tr.val) % 5, Nat.mod_lt _ (by omega)⟩) = true := by
    have := hEq (0, 3); rw [hrep3, hgr 3] at this; exact this.symm
  have hj4 : caseB4Rep j (⟨(4 * g.b.val + g.tq.val) % 5, Nat.mod_lt _ (by omega)⟩, ⟨(4 * g.d.val + g.tr.val) % 5, Nat.mod_lt _ (by omega)⟩) = true := by
    have := hEq (0, 4); rw [hrep4, hgr 4] at this; exact this.symm
  simp only [hj1, hj2, hj3, hj4, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 g.a (List.mem_finRange g.a)) g.c (List.mem_finRange g.c)
  have hdet_bool : (((g.a.val * g.d.val + 25 - g.b.val * g.c.val) % 5 == 1) ||
      ((g.a.val * g.d.val + 25 - g.b.val * g.c.val) % 5 == 4)) = true := by
    rcases g.det_pm1 with hd1 | hd4
    · rw [beq_iff_eq.mpr hd1]; rfl
    · rw [beq_iff_eq.mpr hd4]; simp
  simp only [hdet_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h3
  have hall_eq : (allPts5.all fun u => caseB4Rep i u == caseB4Rep j (affApply5Raw g.a g.b g.c g.d g.tq g.tr u)) = true := by
    rw [List.all_eq_true]; intro u _
    exact beq_iff_eq.mpr (hEq u)
  rw [hall_eq] at h3
  exact Bool.noConfusion h3

/-! ### 10.4 Exact `β_Q(5) = 10` Rank-2 Real Mixed Witness and Pure-State `β_Q^pure(5) ≤ 12` -/

/-- Exact integer vector `v₁ = (21, -27, 13, -7, 17)` (`‖v₁‖² = 1677`) for the rank-2
    mixed quantum state `ρ₁₀ = (1/2516)(|v₁⟩⟨v₁| + |v₂⟩⟨v₂|)` achieving exact `β_Q(5) = 10`. -/
def vExact10AZ (i : Fin 5) : Int :=
  match i.val with
  | 0 => 21 | 1 => -27 | 2 => 13 | 3 => -7 | _ => 17

/-- Exact integer vector `v₂ = (11, 6, 12, 23, -3)` (`‖v₂‖² = 839`) for `ρ₁₀`. -/
def vExact10BZ (i : Fin 5) : Int :=
  match i.val with
  | 0 => 11 | 1 => 6 | 2 => 12 | 3 => 23 | _ => -3

/-- Exact 10-point non-line blocking set realized as the nonnegative Wigner support of `ρ₁₀`
    when `0 < ζ.re`. -/
def p5Exact10Pos (u : Pt 5) : Bool :=
  match u.1.val, u.2.val with
  | 0, 1 | 0, 4
  | 1, 0 | 1, 2 | 1, 3
  | 2, 0
  | 3, 2 | 3, 3
  | 4, 2 | 4, 3 => true
  | _, _ => false

/-- Exact integer pure-state vector `v₁₂ = (-8, 7, 6, 2, 8)` (`‖v₁₂‖² = 217`) achieving
    nonnegative Wigner support size `12 < 13` (`β_Q^pure(5) ≤ 12`). -/
def vUpper12Z (i : Fin 5) : Int :=
  match i.val with
  | 0 => -8 | 1 => 7 | 2 => 6 | 3 => 2 | _ => 8

/-- Exact 12-point nonnegative Wigner support of `v₁₂ = (-8, 7, 6, 2, 8)` when `0 < ζ.re`. -/
def p5Upper12Pos (u : Pt 5) : Bool :=
  match u.1.val, u.2.val with
  | 0, 0 | 0, 2 | 0, 3
  | 1, 1 | 1, 4
  | 2, 2 | 2, 3
  | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 4 => true
  | _, _ => false

private def qfVecZ (vZ : Fin 5 → Int) (q r : Fin 5) : Cyc5Z :=
  (List.finRange 5).foldl (fun acc i =>
    (List.finRange 5).foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero

private def checkExact10 : Bool :=
  (List.finRange 5).all fun q =>
    (List.finRange 5).all fun r =>
      let z := czAdd (qfVecZ vExact10AZ q r) (qfVecZ vExact10BZ q r)
      let Q := -z.a2
      let P := z.a0 + Q
      (z == czRealAB P Q) &&
      (if p5Exact10Pos (q, r) then posThetaZ P Q else posThetaZ (-P) (-Q))

private def checkUpper12 : Bool :=
  (List.finRange 5).all fun q =>
    (List.finRange 5).all fun r =>
      let z := qfVecZ vUpper12Z q r
      let Q := -z.a2
      let P := z.a0 + Q
      (z == czRealAB P Q) &&
      (if p5Upper12Pos (q, r) then posThetaZ P Q else posThetaZ (-P) (-Q))

private theorem checkExact10_decide : checkExact10 = true := by decide
private theorem checkUpper12_decide : checkUpper12 = true := by decide
private theorem cardAG_p5Exact10Pos : cardAG p5Exact10Pos = 10 := by decide
private theorem cardAG_p5Upper12Pos : cardAG p5Upper12Pos = 12 := by decide
private theorem p5Exact10Pos_noLine_decide :
    allLines5.all (fun ℓ => lineCard5 p5Exact10Pos ℓ ≤ 4) = true := by decide

section ExactWitnessProofs
variable {F : Type} [OrdField F]

private theorem evalCyc5Z_qfVecZ (vZ : Fin 5 → Int) {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) (q r : Fin 5) :
    evalCyc5Z ζ (qfVecZ vZ q r) =
    quadForm (phasePointOp 5 ζ (q, r)) (fun i => cxReal (fOfInt (vZ i))) := by
  have hterm : ∀ i j : Fin 5,
      (if (i.val + j.val) % 5 == (2 * q.val) % 5 then
         evalCyc5Z ζ (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
       else cxZero) =
      cxMul (cxConj (cxReal (fOfInt (vZ i))))
            (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vZ j)))) := by
    intro i j
    have hcR : cxConj (cxReal (fOfInt (vZ i) : F)) = cxReal (fOfInt (vZ i) : F) := cxExt rfl fNeg_zero
    rw [hcR]; unfold phasePointOp
    by_cases hcond : (i.val + j.val) % 5 = (2 * q.val) % 5
    · simp only [hcond, beq_self_eq_true, ↓reduceIte]
      rw [evalCyc5Z_scale, evalCyc5Z_pow5 hζ, fOfInt_mul, cxScale_eq_mul, cxReal_mul,
          cxMul_comm (cxPow ζ _) (cxReal (fOfInt (vZ j))), ← cxMul_assoc]
    · have hbeq : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := beq_false_of_ne hcond
      simp only [hbeq, Bool.false_eq_true, hcond, ↓reduceIte, cxZero_mul, cxMul_zero]
  have hfold_inner : ∀ (acc : Cyc5Z) (i : Fin 5),
      evalCyc5Z ζ ((List.finRange 5).foldl (fun acc2 j =>
        if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd acc2 (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
        else acc2) acc) =
      cxAdd (evalCyc5Z ζ acc) (cxSum (fun j : Fin 5 =>
        cxMul (cxConj (cxReal (fOfInt (vZ i))))
              (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vZ j)))))) := by
    intro acc i
    have hstep : ∀ (a : Cyc5Z) (j : Fin 5),
        evalCyc5Z ζ (if (i.val + j.val) % 5 == (2 * q.val) % 5 then
          czAdd a (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
        else a) =
        cxAdd (evalCyc5Z ζ a)
              (cxMul (cxConj (cxReal (fOfInt (vZ i))))
                     (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vZ j))))) := by
      intro a j
      rw [← hterm i j]
      by_cases hb : ((i.val + j.val) % 5 == (2 * q.val) % 5) = true
      · simp only [hb, ↓reduceIte, evalCyc5Z_add]
      · have hbf : ((i.val + j.val) % 5 == (2 * q.val) % 5) = false := by
          cases h : ((i.val + j.val) % 5 == (2 * q.val) % 5)
          · rfl
          · exact (hb h).elim
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, cxAdd_zero]
    change evalCyc5Z ζ (List.foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc [0, 1, 2, 3, 4]) = _
    simp only [List.foldl_cons, List.foldl_nil, hstep]
    rw [cxSum5_eq, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc, ← cxAdd_assoc]
  unfold qfVecZ quadForm
  change evalCyc5Z ζ (List.foldl (fun acc i =>
    (List.finRange 5).foldl (fun acc2 j =>
      if (i.val + j.val) % 5 == (2 * q.val) % 5 then
        czAdd acc2 (czScale (vZ i * vZ j) (czPow5 (r.val * (i.val + 5 - j.val))))
      else acc2) acc) czZero [0, 1, 2, 3, 4]) = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [hfold_inner, hfold_inner, hfold_inner, hfold_inner, hfold_inner, evalCyc5Z_zero, cxZero_add]
  exact (cxSum5_eq (fun i : Fin 5 => cxSum (fun j : Fin 5 =>
    cxMul (cxConj (cxReal (fOfInt (vZ i))))
          (cxMul (phasePointOp 5 ζ (q, r) i j) (cxReal (fOfInt (vZ j))))))).symm

private theorem convexComb_isQuantumState {p : Nat} (ρ₁ ρ₂ : Mat p F)
    (h1 : IsQuantumState p ρ₁) (h2 : IsQuantumState p ρ₂)
    (w1 w2 : F) (hw1 : fLe fZero w1) (hw2 : fLe fZero w2) (hsum : fAdd w1 w2 = fOne) :
    IsQuantumState p (fun i j => cxAdd (cxScale w1 (ρ₁ i j)) (cxScale w2 (ρ₂ i j))) := by
  have hreal : ∀ c : F, cxConj (cxReal c) = cxReal c := fun _ => cxExt rfl fNeg_zero
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [cxConj_add, cxScale_eq_mul, cxConj_mul, hreal, h1.1 i j, h2.1 i j]
  · intro u
    have hq : quadForm (fun i j => cxAdd (cxScale w1 (ρ₁ i j)) (cxScale w2 (ρ₂ i j))) u =
        cxAdd (cxScale w1 (quadForm ρ₁ u)) (cxScale w2 (quadForm ρ₂ u)) := by
      unfold quadForm
      rw [cxScale_eq_mul, cxScale_eq_mul, ← cxSum_mul_left, ← cxSum_mul_left, ← cxSum_add]
      apply cxSum_congr; intro i
      rw [← cxSum_mul_left, ← cxSum_mul_left, ← cxSum_add]
      apply cxSum_congr; intro j
      dsimp only
      have hmul3 : ∀ c x y z : Cx F, cxMul x (cxMul (cxMul c y) z) = cxMul c (cxMul x (cxMul y z)) := by
        intro c x y z
        rw [← cxMul_assoc x (cxMul c y) z, ← cxMul_assoc x c y, cxMul_comm x c,
            cxMul_assoc c x y, cxMul_assoc c (cxMul x y) z, cxMul_assoc x y z]
      rw [cxScale_eq_mul, cxScale_eq_mul, cxRight_distrib, cxLeft_distrib, hmul3, hmul3]
    rw [hq]
    change fLe fZero (fAdd (fMul w1 (quadForm ρ₁ u).re) (fMul w2 (quadForm ρ₂ u).re))
    have ha := fMul_nonneg hw1 (h1.2.1 u)
    have hb := fMul_nonneg hw2 (h2.2.1 u)
    have hab := fAdd_le_add ha hb
    rwa [fAdd_zero] at hab
  · rw [cxSum_add]
    have hs1 : cxSum (fun i : Fin p => cxScale w1 (ρ₁ i i)) = cxReal w1 := by
      have : (fun i : Fin p => cxScale w1 (ρ₁ i i)) = fun i => cxMul (cxReal w1) (ρ₁ i i) :=
        funext fun i => cxScale_eq_mul w1 (ρ₁ i i)
      rw [this, cxSum_mul_left, h1.2.2, cxMul_one]
    have hs2 : cxSum (fun i : Fin p => cxScale w2 (ρ₂ i i)) = cxReal w2 := by
      have : (fun i : Fin p => cxScale w2 (ρ₂ i i)) = fun i => cxMul (cxReal w2) (ρ₂ i i) :=
        funext fun i => cxScale_eq_mul w2 (ρ₂ i i)
      rw [this, cxSum_mul_left, h2.2.2, cxMul_one]
    rw [hs1, hs2, ← cxReal_add, hsum]; rfl

/-- **Exact `p = 5` Rank-2 Mixed-State Upper Bound (`p5_quantum_mixed_state_upper_bound_10`)**:
    For EVERY linearly ordered field `F` and EVERY primitive 5th root of unity `ζ` (no sign
    assumption on `ζ.re`), the rank-2 real mixed state `ρ₁₀ = (1/2516)(|v₁⟩⟨v₁| + |v₂⟩⟨v₂|)`
    with `v₁ = (21, -27, 13, -7, 17)` and `v₂ = (11, 6, 12, 23, -3)` is a valid quantum state
    whose exact nonnegative Wigner support `B` has `cardAG B = 10`, contains NO full affine line,
    and satisfies `W_ρ(u) > 0` on `B` and `W_ρ(u) < 0` outside `B`. -/
theorem p5_quantum_mixed_state_upper_bound_10 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    ∃ (ρ : Mat 5 F) (B : Pt 5 → Bool),
      IsQuantumState 5 ρ ∧ cardAG B = 10 ∧
      (¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B u = true) ∧
      (∀ u : Pt 5, B u = true → fLt fZero (wigner 5 ζ ρ u)) ∧
      (∀ u : Pt 5, B u = false → fLt (wigner 5 ζ ρ u) fZero) := by
  let v1 : Fin 5 → Cx F := fun i => cxReal (fOfInt (vExact10AZ i))
  let v2 : Fin 5 → Cx F := fun i => cxReal (fOfInt (vExact10BZ i))
  have hsq : ∀ n : Int, cxNormSq (cxReal (fOfInt n) : Cx F) = fOfInt (n * n) := by
    intro n; unfold cxNormSq cxReal; dsimp only; rw [fMul_zero, fAdd_zero, fOfInt_mul]
  have hnorm1 : fSum (fun i : Fin 5 => cxNormSq (v1 i)) = fOfNat 1677 := by
    rw [fSum5_eq]; simp only [v1, hsq]
    change fAdd (fAdd (fAdd (fAdd (fOfInt (21 * 21)) (fOfInt ((-27) * (-27)))) (fOfInt (13 * 13))) (fOfInt ((-7) * (-7)))) (fOfInt (17 * 17)) = fOfNat 1677
    rw [← fOfInt_add, ← fOfInt_add, ← fOfInt_add, ← fOfInt_add]; rfl
  have hnorm2 : fSum (fun i : Fin 5 => cxNormSq (v2 i)) = fOfNat 839 := by
    rw [fSum5_eq]; simp only [v2, hsq]
    change fAdd (fAdd (fAdd (fAdd (fOfInt (11 * 11)) (fOfInt (6 * 6))) (fOfInt (12 * 12))) (fOfInt (23 * 23))) (fOfInt ((-3) * (-3))) = fOfNat 839
    rw [← fOfInt_add, ← fOfInt_add, ← fOfInt_add, ← fOfInt_add]; rfl
  have hnorm1_pos : fLt (fZero : F) (fSum (fun i : Fin 5 => cxNormSq (v1 i))) := by
    rw [hnorm1]; exact fOfNat_pos (by omega)
  have hnorm2_pos : fLt (fZero : F) (fSum (fun i : Fin 5 => cxNormSq (v2 i))) := by
    rw [hnorm2]; exact fOfNat_pos (by omega)
  let ρ1 : Mat 5 F := fun i j => cxScale (fInv (fSum (fun i : Fin 5 => cxNormSq (v1 i)))) (outerProd v1 i j)
  let ρ2 : Mat 5 F := fun i j => cxScale (fInv (fSum (fun i : Fin 5 => cxNormSq (v2 i)))) (outerProd v2 i j)
  have hρ1 : IsQuantumState 5 ρ1 := pureState_isQuantumState v1 hnorm1_pos
  have hρ2 : IsQuantumState 5 ρ2 := pureState_isQuantumState v2 hnorm2_pos
  let c2516 : F := fInv (fOfNat 2516)
  have hc2516_pos : fLt fZero c2516 := fInv_pos (fOfNat_pos (by omega))
  let w1 : F := fMul (fOfNat 1677) c2516
  let w2 : F := fMul (fOfNat 839) c2516
  have hw1_nonneg : fLe fZero w1 := Or.inl (fMul_pos (fOfNat_pos (by omega)) hc2516_pos)
  have hw2_nonneg : fLe fZero w2 := Or.inl (fMul_pos (fOfNat_pos (by omega)) hc2516_pos)
  have hw_sum : fAdd w1 w2 = fOne := by
    dsimp [w1, w2, c2516]
    rw [← fRight_distrib, ← fOfNat_add]
    exact fMul_inv (fNe_of_lt (fOfNat_pos (by omega))).symm
  let ρ : Mat 5 F := fun i j => cxAdd (cxScale w1 (ρ1 i j)) (cxScale w2 (ρ2 i j))
  have hρ : IsQuantumState 5 ρ := convexComb_isQuantumState ρ1 ρ2 hρ1 hρ2 w1 w2 hw1_nonneg hw2_nonneg hw_sum
  have hρ_entry : ∀ i j : Fin 5,
      ρ i j = cxScale c2516 (cxAdd (outerProd v1 i j) (outerProd v2 i j)) := by
    intro i j
    dsimp [ρ, ρ1, ρ2, w1, w2]
    rw [hnorm1, hnorm2, cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul, cxScale_eq_mul,
        cxScale_eq_mul, ← cxMul_assoc, ← cxMul_assoc, ← cxReal_mul, ← cxReal_mul]
    have h1 : fMul (fMul (fOfNat 1677) c2516) (fInv (fOfNat 1677)) = c2516 := by
      rw [fMul_comm (fOfNat 1677) c2516, fMul_assoc,
          fMul_inv (fNe_of_lt (fOfNat_pos (by omega))).symm, fMul_one]
    have h2 : fMul (fMul (fOfNat 839) c2516) (fInv (fOfNat 839)) = c2516 := by
      rw [fMul_comm (fOfNat 839) c2516, fMul_assoc,
          fMul_inv (fNe_of_lt (fOfNat_pos (by omega))).symm, fMul_one]
    rw [h1, h2, ← cxLeft_distrib]
  have hwig_eq : ∀ (ζ' : Cx F) (u : Pt 5),
      wigner 5 ζ' ρ u =
      fMul (fInv (fOfNat 5)) (fMul c2516
        (cxAdd (quadForm (phasePointOp 5 ζ' u) v1) (quadForm (phasePointOp 5 ζ' u) v2)).re) := by
    intro ζ' u
    unfold wigner; congr 1
    have hcomm : ∀ w : Fin 5 → Cx F,
        trMul (phasePointOp 5 ζ' u) (outerProd w) = quadForm (phasePointOp 5 ζ' u) w := by
      intro w
      rw [← trMul_outerProd w (phasePointOp 5 ζ' u)]
      unfold trMul; rw [cxSum_swap]
      apply cxSum_congr; intro i; apply cxSum_congr; intro j; exact cxMul_comm _ _
    have htr : trMul (phasePointOp 5 ζ' u) ρ =
        cxScale c2516 (cxAdd (quadForm (phasePointOp 5 ζ' u) v1) (quadForm (phasePointOp 5 ζ' u) v2)) := by
      rw [← hcomm v1, ← hcomm v2]
      unfold trMul
      rw [cxScale_eq_mul, ← cxSum_add, ← cxSum_mul_left]
      apply cxSum_congr; intro i
      rw [← cxSum_add, ← cxSum_mul_left]
      apply cxSum_congr; intro j
      rw [hρ_entry j i, cxScale_eq_mul, ← cxMul_assoc,
          cxMul_comm (phasePointOp 5 ζ' u i j) (cxReal c2516), cxMul_assoc, cxLeft_distrib]
    rw [htr]; rfl
  have hpos_signs : ∀ (ζ' : Cx F), IsPrimRoot 5 ζ' → fLt fZero ζ'.re →
      (∀ u : Pt 5, p5Exact10Pos u = true → fLt fZero (wigner 5 ζ' ρ u)) ∧
      (∀ u : Pt 5, p5Exact10Pos u = false → fLt (wigner 5 ζ' ρ u) fZero) := by
    intro ζ' hζ' hre'
    have hθ_pos : fLt fZero (fAdd ζ'.re ζ'.re) := fAdd_pos hre' hre'
    have hθ_quad : fAdd (fMul (fAdd ζ'.re ζ'.re) (fAdd ζ'.re ζ'.re)) (fAdd ζ'.re ζ'.re) = fOne :=
      (theta5_identities hζ').2.2
    have hc5 : fLt (fZero : F) (fInv (fOfNat 5)) := fInv_pos (fOfNat_pos (by omega))
    have hall := checkExact10_decide
    unfold checkExact10 at hall
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    have hval_re : ∀ q r : Fin 5,
        let z := czAdd (qfVecZ vExact10AZ q r) (qfVecZ vExact10BZ q r)
        let Q := -z.a2
        let P := z.a0 + Q
        (cxAdd (quadForm (phasePointOp 5 ζ' (q, r)) v1) (quadForm (phasePointOp 5 ζ' (q, r)) v2)).re =
        fAdd (fOfInt P) (fMul (fOfInt Q) (fAdd ζ'.re ζ'.re)) := by
      intro q r
      have hqr := (hall q (List.mem_finRange q) r (List.mem_finRange r)).1
      have hev := congrArg (fun x => (evalCyc5Z ζ' x).re) hqr
      rw [evalCyc5Z_add, evalCyc5Z_qfVecZ vExact10AZ hζ' q r, evalCyc5Z_qfVecZ vExact10BZ hζ' q r,
          evalCyc5Z_realAB hζ'] at hev
      exact hev
    constructor
    · intro ⟨q, r⟩ hu
      have hpos := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, ↓reduceIte] at hpos
      rw [hwig_eq ζ' (q, r), hval_re q r]
      exact fMul_pos hc5 (fMul_pos hc2516_pos (posThetaZ_sound _ hθ_pos hθ_quad _ _ hpos))
    · intro ⟨q, r⟩ hu
      have hneg := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hneg
      rw [hwig_eq ζ' (q, r), hval_re q r]
      have hneg_pos := posThetaZ_sound _ hθ_pos hθ_quad _ _ hneg
      rw [fOfInt_neg, fOfInt_neg, fNeg_mul, ← fNeg_add_distrib] at hneg_pos
      let z := czAdd (qfVecZ vExact10AZ q r) (qfVecZ vExact10BZ q r)
      have hlt0 : fLt (fAdd (fOfInt (z.a0 + -z.a2)) (fMul (fOfInt (-z.a2)) (fAdd ζ'.re ζ'.re))) fZero := by
        have h := fNeg_lt_neg hneg_pos; rwa [fNeg_neg, fNeg_zero] at h
      exact fMul_lt_of_pos_of_neg hc5 (fMul_lt_of_pos_of_neg hc2516_pos hlt0)
  have hnoLine_base : ¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → p5Exact10Pos u = true := by
    rintro ⟨ℓ, hfull⟩
    have h5 := (lineCard5_eq5_iff p5Exact10Pos ℓ).mpr hfull
    have hmem : ℓ ∈ allLines5 := by
      cases ℓ with
      | vert c => unfold allLines5; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
      | slope a b =>
        unfold allLines5; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
    have hle4 := decide_eq_true_eq.mp (List.all_eq_true.mp p5Exact10Pos_noLine_decide ℓ hmem)
    omega
  rcases OrdField.lt_total fZero ζ.re with hpos | hzero | hneg
  · rcases hpos_signs ζ hζ hpos with ⟨hp, hn⟩
    exact ⟨ρ, p5Exact10Pos, hρ, cardAG_p5Exact10Pos, hnoLine_base, hp, hn⟩
  · exact (primRoot5_re_ne_zero hζ hzero.symm).elim
  · rcases primRoot5_sq_pos_re hζ hneg with ⟨hζ2, hre2, hwig⟩
    rcases hpos_signs (cxPow ζ 2) hζ2 hre2 with ⟨hp, hn⟩
    let B' : Pt 5 → Bool := fun u => p5Exact10Pos (u.1, ⟨(3 * u.2.val) % 5, Nat.mod_lt _ (by omega)⟩)
    have hcardB' : cardAG B' = 10 := by decide
    have hnoLineB' : ¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B' u = true := by
      rintro ⟨ℓ, hfull⟩
      have h5 := (lineCard5_eq5_iff B' ℓ).mpr hfull
      have hle4_all : allLines5.all (fun L => lineCard5 B' L ≤ 4) = true := by decide
      have hmem : ℓ ∈ allLines5 := by
        cases ℓ with
        | vert c => unfold allLines5; exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
        | slope a b =>
          unfold allLines5; apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
      have hle4 := decide_eq_true_eq.mp (List.all_eq_true.mp hle4_all ℓ hmem)
      omega
    refine ⟨ρ, B', hρ, hcardB', hnoLineB', ?_, ?_⟩
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hp _ hu
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hn _ hu

/-- **Exact Ququint Quantum–Jamison Theorem (`quantum_jamison_p5_exact_10`)**:
    For EVERY linearly ordered field `F` and EVERY primitive 5th root of unity `ζ` (with ZERO
    sign assumption on `ζ.re`):
    1. (`β_Q(5) ≥ 10`): Every quantum state `ρ` and every subset `B` with `cardAG B ≤ 9` leaves
       a point `u ∉ B` with `0 ≤ W_ρ(u)`;
    2. (`β_Q(5) ≤ 10`): There exists a rank-2 real mixed quantum state `ρ` and a 10-point
       non-line blocking set `B` with `W_ρ > 0` on `B` and `W_ρ < 0` outside `B`.
    Together with `ag25_jamison_lower_bound` (`β_W(5) = 9`), this establishes the exact separation
    **`β_Q(5) = 10 > 9 = β_W(5)`**. -/
theorem quantum_jamison_p5_exact_10 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    (∀ (ρ : Mat 5 F), IsQuantumState 5 ρ →
      ∀ (B : Pt 5 → Bool), cardAG B ≤ 9 →
      ∃ u : Pt 5, B u = false ∧ fLe fZero (wigner 5 ζ ρ u)) ∧
    (∃ (ρ : Mat 5 F) (B : Pt 5 → Bool),
      IsQuantumState 5 ρ ∧ cardAG B = 10 ∧
      (¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B u = true) ∧
      (∀ u : Pt 5, B u = true → fLt fZero (wigner 5 ζ ρ u)) ∧
      (∀ u : Pt 5, B u = false → fLt (wigner 5 ζ ρ u) fZero)) :=
  ⟨fun ρ hρ B hcard => quantum_jamison_p5_strict_lower_bound hζ ρ hρ B hcard,
   p5_quantum_mixed_state_upper_bound_10 hζ⟩

/-- **Tightened Pure-State Upper Bound at `p = 5` (`p5_quantum_pure_state_upper_bound_12`)**:
    For EVERY linearly ordered field `F` and EVERY primitive 5th root `ζ` (no sign assumption
    on `ζ.re`), the normalized pure state `ρ = (1/217) |v₁₂⟩⟨v₁₂|` with `v₁₂ = (-8, 7, 6, 2, 8)`
    is a valid quantum state with exact 12-point nonnegative Wigner support (`β_Q^pure(5) ≤ 12`). -/
theorem p5_quantum_pure_state_upper_bound_12 {ζ : Cx F} (hζ : IsPrimRoot 5 ζ) :
    ∃ (ρ : Mat 5 F) (B : Pt 5 → Bool),
      IsQuantumState 5 ρ ∧ cardAG B = 12 ∧
      (∀ u : Pt 5, B u = true → fLt fZero (wigner 5 ζ ρ u)) ∧
      (∀ u : Pt 5, B u = false → fLt (wigner 5 ζ ρ u) fZero) := by
  let v : Fin 5 → Cx F := fun i => cxReal (fOfInt (vUpper12Z i))
  have hsq : ∀ n : Int, cxNormSq (cxReal (fOfInt n) : Cx F) = fOfInt (n * n) := by
    intro n; unfold cxNormSq cxReal; dsimp only; rw [fMul_zero, fAdd_zero, fOfInt_mul]
  have hnorm_eq : fSum (fun i : Fin 5 => cxNormSq (v i)) = fOfNat 217 := by
    rw [fSum5_eq]; simp only [v, hsq]
    change fAdd (fAdd (fAdd (fAdd (fOfInt ((-8) * (-8))) (fOfInt (7 * 7))) (fOfInt (6 * 6))) (fOfInt (2 * 2))) (fOfInt (8 * 8)) = fOfNat 217
    rw [← fOfInt_add, ← fOfInt_add, ← fOfInt_add, ← fOfInt_add]; rfl
  have hnorm_pos : fLt (fZero : F) (fSum (fun i : Fin 5 => cxNormSq (v i))) := by
    rw [hnorm_eq]; exact fOfNat_pos (by omega)
  let ρ : Mat 5 F := fun i j => cxScale (fInv (fSum (fun i : Fin 5 => cxNormSq (v i)))) (outerProd v i j)
  have hρ : IsQuantumState 5 ρ := pureState_isQuantumState v hnorm_pos
  have hwig_eq : ∀ (ζ' : Cx F) (u : Pt 5),
      wigner 5 ζ' ρ u =
      fMul (fInv (fOfNat 5)) (fMul (fInv (fOfNat 217)) (quadForm (phasePointOp 5 ζ' u) v).re) := by
    intro ζ' u
    unfold wigner; congr 1
    have hcomm : trMul (phasePointOp 5 ζ' u) (outerProd v) = quadForm (phasePointOp 5 ζ' u) v := by
      rw [← trMul_outerProd v (phasePointOp 5 ζ' u)]
      unfold trMul; rw [cxSum_swap]
      apply cxSum_congr; intro i; apply cxSum_congr; intro j; exact cxMul_comm _ _
    have htr : trMul (phasePointOp 5 ζ' u) ρ =
        cxScale (fInv (fOfNat 217)) (quadForm (phasePointOp 5 ζ' u) v) := by
      rw [← hcomm]; unfold trMul
      rw [cxScale_eq_mul, ← cxSum_mul_left]
      apply cxSum_congr; intro i
      rw [← cxSum_mul_left]
      apply cxSum_congr; intro j
      dsimp only [ρ]; rw [hnorm_eq, cxScale_eq_mul, ← cxMul_assoc,
        cxMul_comm (phasePointOp 5 ζ' u i j) (cxReal (fInv (fOfNat 217))), cxMul_assoc]
    rw [htr]; rfl
  have hpos_signs : ∀ (ζ' : Cx F), IsPrimRoot 5 ζ' → fLt fZero ζ'.re →
      (∀ u : Pt 5, p5Upper12Pos u = true → fLt fZero (wigner 5 ζ' ρ u)) ∧
      (∀ u : Pt 5, p5Upper12Pos u = false → fLt (wigner 5 ζ' ρ u) fZero) := by
    intro ζ' hζ' hre'
    have hθ_pos : fLt fZero (fAdd ζ'.re ζ'.re) := fAdd_pos hre' hre'
    have hθ_quad : fAdd (fMul (fAdd ζ'.re ζ'.re) (fAdd ζ'.re ζ'.re)) (fAdd ζ'.re ζ'.re) = fOne :=
      (theta5_identities hζ').2.2
    have hc5 : fLt (fZero : F) (fInv (fOfNat 5)) := fInv_pos (fOfNat_pos (by omega))
    have hc217 : fLt (fZero : F) (fInv (fOfNat 217)) := fInv_pos (fOfNat_pos (by omega))
    have hall := checkUpper12_decide
    unfold checkUpper12 at hall
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hall
    have hval_re : ∀ q r : Fin 5,
        let z := qfVecZ vUpper12Z q r
        let Q := -z.a2
        let P := z.a0 + Q
        (quadForm (phasePointOp 5 ζ' (q, r)) v).re =
        fAdd (fOfInt P) (fMul (fOfInt Q) (fAdd ζ'.re ζ'.re)) := by
      intro q r
      have hqr := (hall q (List.mem_finRange q) r (List.mem_finRange r)).1
      have hev := congrArg (fun x => (evalCyc5Z ζ' x).re) hqr
      rw [evalCyc5Z_qfVecZ vUpper12Z hζ' q r, evalCyc5Z_realAB hζ'] at hev
      exact hev
    constructor
    · intro ⟨q, r⟩ hu
      have hpos := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, ↓reduceIte] at hpos
      rw [hwig_eq ζ' (q, r), hval_re q r]
      exact fMul_pos hc5 (fMul_pos hc217 (posThetaZ_sound _ hθ_pos hθ_quad _ _ hpos))
    · intro ⟨q, r⟩ hu
      have hneg := (hall q (List.mem_finRange q) r (List.mem_finRange r)).2
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hneg
      rw [hwig_eq ζ' (q, r), hval_re q r]
      have hneg_pos := posThetaZ_sound _ hθ_pos hθ_quad _ _ hneg
      rw [fOfInt_neg, fOfInt_neg, fNeg_mul, ← fNeg_add_distrib] at hneg_pos
      have hlt0 : fLt (fAdd (fOfInt ((qfVecZ vUpper12Z q r).a0 + -(qfVecZ vUpper12Z q r).a2))
                            (fMul (fOfInt (-(qfVecZ vUpper12Z q r).a2)) (fAdd ζ'.re ζ'.re))) fZero := by
        have h := fNeg_lt_neg hneg_pos; rwa [fNeg_neg, fNeg_zero] at h
      exact fMul_lt_of_pos_of_neg hc5 (fMul_lt_of_pos_of_neg hc217 hlt0)
  rcases OrdField.lt_total fZero ζ.re with hpos | hzero | hneg
  · rcases hpos_signs ζ hζ hpos with ⟨hp, hn⟩
    exact ⟨ρ, p5Upper12Pos, hρ, cardAG_p5Upper12Pos, hp, hn⟩
  · exact (primRoot5_re_ne_zero hζ hzero.symm).elim
  · rcases primRoot5_sq_pos_re hζ hneg with ⟨hζ2, hre2, hwig⟩
    rcases hpos_signs (cxPow ζ 2) hζ2 hre2 with ⟨hp, hn⟩
    let B' : Pt 5 → Bool := fun u => p5Upper12Pos (u.1, ⟨(3 * u.2.val) % 5, Nat.mod_lt _ (by omega)⟩)
    have hcardB' : cardAG B' = 12 := by decide
    refine ⟨ρ, B', hρ, hcardB', ?_, ?_⟩
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hp _ hu
    · intro ⟨q, r⟩ hu; rw [hwig ρ q r]; exact hn _ hu

end ExactWitnessProofs

/-! ### 10.5 Concrete Mathlib `ℝ` Exports for Exact `β_Q(3) = 5` and Exact `β_Q(5) = 10` -/

/-- **Concrete Mathlib `ℝ` Exact Qutrit Saturation (`β_Q(3) = 5 = β_W(3)`)**:
    Over Mathlib's `ℝ` with `realPrimRoot3`:
    1. Every affine blocking set in `AG(2, 3)` has `Finset.card ≥ 5` (`β_W(3) ≥ 5`);
    2. Every qutrit quantum state `ρ : Matrix (Fin 3) (Fin 3) (Cx ℝ)` and subset `B` with
       `Finset.card ≤ 4` leaves a point `u ∉ B` with `0 ≤ W_ρ(u)` (`β_Q(3) ≥ 5`);
    3. There exists a pure qutrit state with exact 5-point nonnegative Wigner support (`β_Q(3) ≤ 5`). -/
theorem mathlib_p3_quantum_exact_5_real :
    (∀ B : Pt 3 → Bool, IsBlockingSet 3 B →
      5 ≤ (Finset.univ.filter (fun u : Pt 3 => B u = true)).card) ∧
    (∀ (ρ : Matrix (Fin 3) (Fin 3) (Cx ℝ)),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 3 ρ →
      ∀ (B : Pt 3 → Bool), (Finset.univ.filter (fun u : Pt 3 => B u = true)).card ≤ 4 →
      ∃ u : Pt 3, B u = false ∧ (0 : ℝ) ≤ @wigner ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 ρ u) ∧
    (∃ (ρ : Matrix (Fin 3) (Fin 3) (Cx ℝ)) (B : Pt 3 → Bool),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 3 ρ ∧
      (Finset.univ.filter (fun u : Pt 3 => B u = true)).card = 5 ∧
      (∀ u : Pt 3, B u = true → (0 : ℝ) < @wigner ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 ρ u) ∧
      (∀ u : Pt 3, B u = false → @wigner ℝ (ordFieldOfMathlib ℝ) 3 realPrimRoot3 ρ u < (0 : ℝ))) := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  rcases p3_quantum_exact_5 realPrimRoot3_isPrimRoot with ⟨hlow, hup⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B hB; rw [← cardAG_eq_finset_card]; exact ag23_jamison_lower_bound B hB
  · intro ρ hρ B hcard
    have hcard' : cardAG B ≤ 4 := by rw [cardAG_eq_finset_card]; exact hcard
    rcases hlow ρ hρ B hcard' with ⟨u, hBu, hle⟩
    refine ⟨u, hBu, ?_⟩
    rcases hle with hlt | heq
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · rcases hup with ⟨ρ, B, hρ, hcard, hpos, hneg⟩
    exact ⟨ρ, B, hρ, by rw [← cardAG_eq_finset_card]; exact hcard, hpos, hneg⟩

/-- **Concrete Mathlib `ℝ` Exact Ququint Separation (`β_Q(5) = 10 > 9 = β_W(5)` & `β_Q^pure(5) ≤ 12`)**:
    Over Mathlib's `ℝ` with `realPrimRoot5`:
    1. Every affine blocking set in `AG(2, 5)` has `Finset.card ≥ 9` (`β_W(5) = 9`);
    2. Every ququint quantum state `ρ` and subset `B` with `Finset.card ≤ 9` leaves a point
       `u ∉ B` with `0 ≤ W_ρ(u)` (`β_Q(5) ≥ 10`);
    3. There exists a rank-2 real mixed quantum state `ρ` with exact 10-point non-line
       nonnegative Wigner support (`β_Q(5) ≤ 10`, hence exact `β_Q(5) = 10`);
    4. There exists a pure ququint quantum state with exact 12-point nonnegative Wigner support
       (`β_Q^pure(5) ≤ 12`). -/
theorem mathlib_p5_quantum_exact_10_real :
    (∀ B : Pt 5 → Bool, IsBlockingSet 5 B →
      9 ≤ (Finset.univ.filter (fun u : Pt 5 => B u = true)).card) ∧
    (∀ (ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 5 ρ →
      ∀ (B : Pt 5 → Bool), (Finset.univ.filter (fun u : Pt 5 => B u = true)).card ≤ 9 →
      ∃ u : Pt 5, B u = false ∧ (0 : ℝ) ≤ @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u) ∧
    (∃ (ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)) (B : Pt 5 → Bool),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 5 ρ ∧
      (Finset.univ.filter (fun u : Pt 5 => B u = true)).card = 10 ∧
      (¬ ∃ ℓ : AffineLine 5, ∀ u : Pt 5, ℓ.mem u → B u = true) ∧
      (∀ u : Pt 5, B u = true → (0 : ℝ) < @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u) ∧
      (∀ u : Pt 5, B u = false → @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u < (0 : ℝ))) ∧
    (∃ (ρ : Matrix (Fin 5) (Fin 5) (Cx ℝ)) (B : Pt 5 → Bool),
      @IsQuantumState ℝ (ordFieldOfMathlib ℝ) 5 ρ ∧
      (Finset.univ.filter (fun u : Pt 5 => B u = true)).card = 12 ∧
      (∀ u : Pt 5, B u = true → (0 : ℝ) < @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u) ∧
      (∀ u : Pt 5, B u = false → @wigner ℝ (ordFieldOfMathlib ℝ) 5 realPrimRoot5 ρ u < (0 : ℝ))) := by
  let _ : OrdField ℝ := ordFieldOfMathlib ℝ
  rcases quantum_jamison_p5_exact_10 realPrimRoot5_isPrimRoot with ⟨hlow, hup10⟩
  rcases p5_quantum_pure_state_upper_bound_12 realPrimRoot5_isPrimRoot with ⟨ρ12, B12, hρ12, hcard12, hp12, hn12⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB; rw [← cardAG_eq_finset_card]; exact ag25_jamison_lower_bound B hB
  · intro ρ hρ B hcard
    have hcard' : cardAG B ≤ 9 := by rw [cardAG_eq_finset_card]; exact hcard
    rcases hlow ρ hρ B hcard' with ⟨u, hBu, hle⟩
    refine ⟨u, hBu, ?_⟩
    rcases hle with hlt | heq
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · rcases hup10 with ⟨ρ10, B10, hρ10, hcard10, hnoL, hp10, hn10⟩
    exact ⟨ρ10, B10, hρ10, by rw [← cardAG_eq_finset_card]; exact hcard10, hnoL, hp10, hn10⟩
  · exact ⟨ρ12, B12, hρ12, by rw [← cardAG_eq_finset_card]; exact hcard12, hp12, hn12⟩

end ExactTightBounds
end WignerBlockingSets


