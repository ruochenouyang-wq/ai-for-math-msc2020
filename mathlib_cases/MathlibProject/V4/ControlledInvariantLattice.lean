module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

/-!
# Case R19 (`93-1`): Lattice Trichotomy and Finite-Field Möbius Laws of Controlled Invariant Subspaces

MSC2020 Cross-Domain Route:
`93B27` (Geometric linear control theory / controlled invariant subspaces / pole placement)
-> `06C10` (Semimodular, geometric, graded lattices and finite-poset Möbius functions).

Mathlib-native Lean 4 (`v4.37.0-rc1`) formalization built over arbitrary Mathlib `[Field K]`,
`Matrix (Fin n) (Fin n) K`, `Submodule K (Fin n → K)`, `Polynomial K`, `Irreducible`,
`IsAlgClosed K`, `IsModularLattice` / `IsUpperModularLattice` / `IsLowerModularLattice`
(`Mathlib.Order.ModularLattice`), `IncidenceAlgebra.mu ℤ`
(`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`), `[Fintype K]`, `ZMod 2`, `ZMod 3`, and `ℚ`.
-/

@[expose] public section

namespace ControlledInvariantLattice

/-!
================================================================================
SECTION 1: MATHLIB FIELD LINEAR ALGEBRA, SUBSPACES & GRASSMANN ENGINE
================================================================================
-/

section FieldLinearAlgebra

variable {K : Type} [Field K]

def fzero : K := 0
def fone : K := 1
def fadd (a b : K) : K := a + b
def fneg (a : K) : K := -a
def fsub (a b : K) : K := fadd a (fneg b)
def fmul (a b : K) : K := a * b
def finv (a : K) : K := a⁻¹

theorem fadd_assoc (a b c : K) : fadd (fadd a b) c = fadd a (fadd b c) := add_assoc a b c
theorem fadd_comm (a b : K) : fadd a b = fadd b a := add_comm a b
theorem fzero_add (a : K) : fadd fzero a = a := zero_add a
theorem fadd_zero (a : K) : fadd a fzero = a := add_zero a
theorem fneg_add (a : K) : fadd (fneg a) a = fzero := neg_add_cancel a
theorem fadd_neg (a : K) : fadd a (fneg a) = fzero := add_neg_cancel a
theorem fmul_assoc (a b c : K) : fmul (fmul a b) c = fmul a (fmul b c) := mul_assoc a b c
theorem fmul_comm (a b : K) : fmul a b = fmul b a := mul_comm a b
theorem fone_mul (a : K) : fmul fone a = a := one_mul a
theorem fmul_one (a : K) : fmul a fone = a := mul_one a
theorem fmul_add (a b c : K) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := mul_add a b c
theorem fadd_mul (a b c : K) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := add_mul a b c
theorem fzero_ne_one : (fzero : K) ≠ fone := zero_ne_one
theorem fmul_inv {a : K} (ha : a ≠ fzero) : fmul a (finv a) = fone := mul_inv_cancel₀ ha
theorem finv_mul {a : K} (ha : a ≠ fzero) : fmul (finv a) a = fone := inv_mul_cancel₀ ha

theorem fadd_left_cancel {a b c : K} (h : fadd a b = fadd a c) : b = c := by
  calc b = fadd fzero b := (fzero_add b).symm
    _ = fadd (fadd (fneg a) a) b := by rw [fneg_add]
    _ = fadd (fneg a) (fadd a b) := fadd_assoc _ _ _
    _ = fadd (fneg a) (fadd a c) := by rw [h]
    _ = fadd (fadd (fneg a) a) c := (fadd_assoc _ _ _).symm
    _ = c := by rw [fneg_add, fzero_add]

theorem fmul_zero (a : K) : fmul a fzero = fzero := by
  apply fadd_left_cancel (a := fmul a fzero)
  rw [← fmul_add, fzero_add, fadd_zero]

theorem fzero_mul (a : K) : fmul fzero a = fzero := by rw [fmul_comm, fmul_zero]

theorem fneg_zero : fneg (fzero : K) = fzero := by
  apply fadd_left_cancel (a := fzero); rw [fadd_neg, fzero_add]

theorem fneg_neg (a : K) : fneg (fneg a) = a := by
  apply fadd_left_cancel (a := fneg a); rw [fadd_neg, fneg_add]

theorem fneg_add_distrib (a b : K) : fneg (fadd a b) = fadd (fneg a) (fneg b) := by
  apply fadd_left_cancel (a := fadd a b)
  rw [fadd_neg, fadd_assoc, ← fadd_assoc b, fadd_comm b (fneg a), fadd_assoc (fneg a),
      fadd_neg, fadd_zero, fadd_neg]

theorem fmul_neg (a b : K) : fmul a (fneg b) = fneg (fmul a b) := by
  apply fadd_left_cancel (a := fmul a b)
  rw [← fmul_add, fadd_neg, fmul_zero, fadd_neg]

theorem fneg_mul (a b : K) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fsub_self (a : K) : fsub a a = fzero := fadd_neg a

theorem fsub_eq_zero {a b : K} (h : fsub a b = fzero) : a = b := by
  calc a = fadd a fzero := (fadd_zero a).symm
    _ = fadd a (fadd (fneg b) b) := by rw [fneg_add]
    _ = fadd (fsub a b) b := (fadd_assoc _ _ _).symm
    _ = b := by rw [h, fzero_add]

theorem fmul_eq_zero_iff {a b : K} : fmul a b = fzero ↔ a = fzero ∨ b = fzero := by
  constructor
  · intro h
    by_cases ha : a = fzero
    · exact Or.inl ha
    · right
      calc b = fmul fone b := (fone_mul b).symm
        _ = fmul (fmul (finv a) a) b := by rw [finv_mul ha]
        _ = fmul (finv a) (fmul a b) := fmul_assoc _ _ _
        _ = fzero := by rw [h, fmul_zero]
  · rintro (rfl | rfl)
    · exact fzero_mul _
    · exact fmul_zero _

/-- Finite sum `∑_{i < n} f i` over `K`. -/
def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => fzero
  | _ + 1, f => fadd (finSum (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (fzero : K)) = fzero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, fzero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => fadd (f i) (g i)) = fadd (finSum f) (finSum g) := by
  induction n with
  | zero => exact (fzero_add fzero).symm
  | succ m ih =>
    simp only [finSum, ih]
    rw [fadd_assoc, ← fadd_assoc (finSum fun i => g i.castSucc),
        fadd_comm (finSum fun i => g i.castSucc), fadd_assoc, ← fadd_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => fneg (f i)) = fneg (finSum f) := by
  induction n with
  | zero => exact fneg_zero.symm
  | succ m ih => simp only [finSum, ih, fneg_add_distrib]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => fmul c (f i)) = fmul c (finSum f) := by
  induction n with
  | zero => exact (fmul_zero c).symm
  | succ m ih => simp only [finSum, ih, fmul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => fmul (f i) c) = fmul (finSum f) c := by
  induction n with
  | zero => exact (fzero_mul c).symm
  | succ m ih => simp only [finSum, ih, fadd_mul]

theorem finSum_single {n : Nat} (k : Fin n) (v : K) :
    finSum (fun i : Fin n => if i = k then v else fzero) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ k.isLt)
  | succ m ih =>
    simp only [finSum]
    by_cases hkm : k.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte, fadd_zero]
      have hcongr : ∀ i : Fin m, (if i.castSucc = k then v else fzero) =
          if i = ⟨k.val, hkm⟩ then v else fzero := fun i => by
        by_cases h : i = ⟨k.val, hkm⟩
        · subst h; have heq : (⟨k.val, hkm⟩ : Fin m).castSucc = k := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne2 : i.castSucc ≠ k := fun h2 => h (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; exact this))
          simp only [h, hne2, ↓reduceIte]
      rw [finSum_congr hcongr, ih ⟨k.val, hkm⟩]
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
      subst hkeq; simp only [↓reduceIte]
      have hz : ∀ i : Fin m, (if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then v else (fzero : K)) = fzero := fun i => by
        have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simp only [hne, ↓reduceIte]
      rw [finSum_congr hz, finSum_zero, fzero_add]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_add_split {a b : Nat} (f : Fin (a + b) → K) :
    finSum f = fadd (finSum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
                    (finSum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero => simp only [finSum, fadd_zero]; rfl
  | succ t ih =>
    change fadd (finSum (fun k : Fin (a + t) => f k.castSucc)) (f ⟨a + t, Nat.lt_succ_self _⟩) =
      fadd (finSum (fun i : Fin a => f ⟨i.val, _⟩))
           (fadd (finSum (fun j : Fin t => f ⟨a + j.val, _⟩)) (f ⟨a + t, _⟩))
    rw [ih (fun k => f k.castSucc), fadd_assoc]; rfl

/-! ### Vectors and Matrices over `K` -/

abbrev Vec (K : Type) (n : Nat) := Fin n → K
abbrev Mat (K : Type) (m n : Nat) := Matrix (Fin m) (Fin n) K

def vzero (n : Nat) : Vec K n := fun _ => fzero
def vadd {n : Nat} (x y : Vec K n) : Vec K n := fun i => fadd (x i) (y i)
def vneg {n : Nat} (x : Vec K n) : Vec K n := fun i => fneg (x i)
def vsub {n : Nat} (x y : Vec K n) : Vec K n := vadd x (vneg y)
def vsmul {n : Nat} (c : K) (x : Vec K n) : Vec K n := fun i => fmul c (x i)
def vbasis {n : Nat} (k : Fin n) : Vec K n := fun i => if i = k then fone else fzero
def vsum {n k : Nat} (f : Fin k → Vec K n) : Vec K n := fun i => finSum (fun j => f j i)

def matId (n : Nat) : Mat K n n := fun i j => if i = j then fone else fzero
def matAdd {m n : Nat} (A B : Mat K m n) : Mat K m n := fun i j => fadd (A i j) (B i j)
def matMul {m k n : Nat} (A : Mat K m k) (B : Mat K k n) : Mat K m n :=
  fun i j => finSum (fun t => fmul (A i t) (B t j))
def matVec {m n : Nat} (A : Mat K m n) (x : Vec K n) : Vec K m :=
  fun i => finSum (fun j => fmul (A i j) (x j))
def matPow {n : Nat} (A : Mat K n n) : Nat → Mat K n n
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

theorem vadd_assoc {n : Nat} (x y z : Vec K n) : vadd (vadd x y) z = vadd x (vadd y z) := by
  funext i; exact fadd_assoc _ _ _

theorem vadd_comm {n : Nat} (x y : Vec K n) : vadd x y = vadd y x := by
  funext i; exact fadd_comm _ _

theorem vzero_add {n : Nat} (x : Vec K n) : vadd (vzero n) x = x := by
  funext i; exact fzero_add _

theorem vadd_zero {n : Nat} (x : Vec K n) : vadd x (vzero n) = x := by
  funext i; exact fadd_zero _

theorem vadd_neg {n : Nat} (x : Vec K n) : vadd x (vneg x) = vzero n := by
  funext i; exact fadd_neg _

theorem vneg_add {n : Nat} (x : Vec K n) : vadd (vneg x) x = vzero n := by
  funext i; exact fneg_add _

theorem vsmul_zero {n : Nat} (c : K) : vsmul c (vzero n) = vzero n := by
  funext i; exact fmul_zero c

theorem vzero_smul {n : Nat} (x : Vec K n) : vsmul fzero x = vzero n := by
  funext i; exact fzero_mul (x i)

theorem vone_smul {n : Nat} (x : Vec K n) : vsmul fone x = x := by
  funext i; exact fone_mul (x i)

theorem vsmul_smul {n : Nat} (a b : K) (x : Vec K n) : vsmul a (vsmul b x) = vsmul (fmul a b) x := by
  funext i; exact (fmul_assoc a b (x i)).symm

theorem vsmul_add {n : Nat} (c : K) (x y : Vec K n) : vsmul c (vadd x y) = vadd (vsmul c x) (vsmul c y) := by
  funext i; exact fmul_add c (x i) (y i)

theorem vadd_smul {n : Nat} (a b : K) (x : Vec K n) : vsmul (fadd a b) x = vadd (vsmul a x) (vsmul b x) := by
  funext i; exact fadd_mul a b (x i)

theorem vneg_eq_smul {n : Nat} (x : Vec K n) : vneg x = vsmul (fneg fone) x := by
  funext i; dsimp only [vneg, vsmul]; rw [fneg_mul, fone_mul]

theorem matVec_mul {m k n : Nat} (A : Mat K m k) (B : Mat K k n) (x : Vec K n) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i; dsimp only [matVec, matMul]
  have h1 : ∀ t : Fin n, fmul (finSum fun s : Fin k => fmul (A i s) (B s t)) (x t) =
      finSum fun s : Fin k => fmul (A i s) (fmul (B s t) (x t)) := fun t => by
    rw [← finSum_mul_right]; exact finSum_congr (fun s => fmul_assoc _ _ _)
  rw [finSum_congr h1, finSum_comm]
  exact finSum_congr (fun s => finSum_mul_left _ _)

theorem matVec_id {n : Nat} (x : Vec K n) : matVec (matId n) x = x := by
  funext i; dsimp only [matVec, matId]
  have h : ∀ j : Fin n, fmul (if i = j then fone else fzero) (x j) = if j = i then x i else fzero := fun j => by
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte, fone_mul]
    · have hne : i ≠ j := fun h => hj h.symm
      simp only [hj, hne, ↓reduceIte, fzero_mul]
  rw [finSum_congr h, finSum_single]

theorem matVec_add {m n : Nat} (A : Mat K m n) (x y : Vec K n) :
    matVec A (vadd x y) = vadd (matVec A x) (matVec A y) := by
  funext i; dsimp only [matVec, vadd]
  rw [← finSum_add]; exact finSum_congr (fun j => fmul_add _ _ _)

theorem matVec_matAdd {m n : Nat} (A B : Mat K m n) (x : Vec K n) :
    matVec (matAdd A B) x = vadd (matVec A x) (matVec B x) := by
  funext i; dsimp only [matVec, matAdd, vadd]
  rw [← finSum_add]; exact finSum_congr (fun j => fadd_mul _ _ _)

theorem matVec_smul {m n : Nat} (A : Mat K m n) (c : K) (x : Vec K n) :
    matVec A (vsmul c x) = vsmul c (matVec A x) := by
  funext i; dsimp only [matVec, vsmul]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by rw [← fmul_assoc, fmul_comm (A i j) c, fmul_assoc])

theorem matVec_zero {m n : Nat} (A : Mat K m n) : matVec A (vzero n) = vzero m := by
  funext i; dsimp only [matVec, vzero]
  rw [finSum_congr (fun _ => fmul_zero _), finSum_zero]

theorem matVec_vsum {m n k : Nat} (A : Mat K m n) (f : Fin k → Vec K n) :
    matVec A (vsum f) = vsum (fun j => matVec A (f j)) := by
  funext i; dsimp only [matVec, vsum]
  have h1 : ∀ t : Fin n, fmul (A i t) (finSum fun j : Fin k => f j t) =
      finSum fun j : Fin k => fmul (A i t) (f j t) := fun t => (finSum_mul_left _ _).symm
  rw [finSum_congr h1, finSum_comm]

theorem matVec_vbasis {m n : Nat} (A : Mat K m n) (k : Fin n) :
    matVec A (vbasis k) = fun i => A i k := by
  funext i; dsimp only [matVec, vbasis]
  have h : ∀ j : Fin n, fmul (A i j) (if j = k then fone else fzero) = if j = k then A i k else fzero := fun j => by
    by_cases hj : j = k
    · subst hj; simp only [↓reduceIte, fmul_one]
    · simp only [hj, ↓reduceIte, fmul_zero]
  rw [finSum_congr h, finSum_single]

theorem matPow_succ_vec {n : Nat} (A : Mat K n n) (k : Nat) (x : Vec K n) :
    matVec (matPow A (k + 1)) x = matVec A (matVec (matPow A k) x) := by
  induction k generalizing x with
  | zero => simp only [matPow, matVec_mul, matVec_id]
  | succ t ih =>
    change matVec (matMul (matPow A (t + 1)) A) x = matVec A (matVec (matPow A (t + 1)) x)
    rw [matVec_mul, ih (matVec A x)]
    simp only [matPow, matVec_mul]

theorem matPow_add_vec {n : Nat} (A : Mat K n n) (a b : Nat) (x : Vec K n) :
    matVec (matPow A (a + b)) x = matVec (matPow A a) (matVec (matPow A b) x) := by
  induction a with
  | zero => simp only [Nat.zero_add, matPow, matVec_id]
  | succ k ih =>
    rw [Nat.succ_add, matPow_succ_vec, ih, ← matPow_succ_vec]

/-! ### Linear Independence, Span, Steinitz Exchange, and Subspaces -/

def LinIndep {n r : Nat} (v : Fin r → Vec K n) : Prop :=
  ∀ c : Fin r → K, vsum (fun j => vsmul (c j) (v j)) = vzero n → ∀ j, c j = fzero

def InSpan {n s : Nat} (w : Fin s → Vec K n) (x : Vec K n) : Prop :=
  ∃ c : Fin s → K, vsum (fun j => vsmul (c j) (w j)) = x

theorem vbasis_linIndep (n : Nat) : LinIndep (fun k : Fin n => (vbasis k : Vec K n)) := by
  intro c hc j
  have hj := congrFun hc j
  dsimp only [vsum, vsmul, vbasis, vzero] at hj
  have ht : ∀ k : Fin n, fmul (c k) (if j = k then fone else fzero) = if k = j then c j else fzero := fun k => by
    by_cases h : k = j
    · subst h; simp only [↓reduceIte, fmul_one]
    · have hne : j ≠ k := fun h2 => h h2.symm
      simp only [h, hne, ↓reduceIte, fmul_zero]
  rw [finSum_congr ht, finSum_single] at hj
  exact hj

theorem vbasis_inSpan {n : Nat} (x : Vec K n) : InSpan (fun k : Fin n => (vbasis k : Vec K n)) x := by
  refine ⟨x, ?_⟩
  funext i; dsimp only [vsum, vsmul, vbasis]
  have ht : ∀ k : Fin n, fmul (x k) (if i = k then fone else fzero) = if k = i then x i else fzero := fun k => by
    by_cases h : k = i
    · subst h; simp only [↓reduceIte, fmul_one]
    · have hne : i ≠ k := fun h2 => h h2.symm
      simp only [h, hne, ↓reduceIte, fmul_zero]
  rw [finSum_congr ht, finSum_single]

/-- **Steinitz Exchange Lemma**: Over any `Field K`, `r` linearly independent vectors in the span
of `s` vectors satisfy `r ≤ s`. -/
theorem linIndep_le_span {m : Nat} : ∀ (s r : Nat) (v : Fin r → Vec K m) (w : Fin s → Vec K m),
    LinIndep v → (∀ j : Fin r, InSpan w (v j)) → r ≤ s := by
  intro s; induction s with
  | zero =>
    intro r v w hli hsp
    cases r with
    | zero => exact Nat.le_refl 0
    | succ r' =>
      rcases hsp ⟨0, Nat.zero_lt_succ r'⟩ with ⟨c, hc⟩
      have hv0 : v ⟨0, Nat.zero_lt_succ r'⟩ = vzero m := hc.symm
      have hdep : vsum (fun j : Fin (r' + 1) => vsmul (if j = ⟨0, Nat.zero_lt_succ r'⟩ then fone else fzero) (v j)) = vzero m := by
        funext i; dsimp only [vsum, vsmul, vzero]
        have ht : ∀ j : Fin (r' + 1), fmul (if j = ⟨0, Nat.zero_lt_succ r'⟩ then fone else fzero) (v j i) = fzero := fun j => by
          by_cases hj : j = ⟨0, Nat.zero_lt_succ r'⟩
          · subst hj; rw [hv0]; simp only [↓reduceIte, vzero, fmul_zero]
          · simp only [hj, ↓reduceIte, fzero_mul]
        rw [finSum_congr ht, finSum_zero]
      have h10 := hli _ hdep ⟨0, Nat.zero_lt_succ r'⟩
      simp only [↓reduceIte] at h10
      exact False.elim (fzero_ne_one h10.symm)
  | succ s' ih =>
    intro r v w hli hsp
    have hchoice : ∃ C : Fin r → Fin (s' + 1) → K, ∀ j : Fin r, vsum (fun t => vsmul (C j t) (w t)) = v j := by
      have h1 : ∀ j : Fin r, Nonempty { c : Fin (s' + 1) → K // vsum (fun t => vsmul (c t) (w t)) = v j } := fun j =>
        let ⟨c, hc⟩ := hsp j; ⟨⟨c, hc⟩⟩
      exact ⟨fun j => (Classical.choice (h1 j)).val, fun j => (Classical.choice (h1 j)).property⟩
    rcases hchoice with ⟨C, hC⟩
    by_cases hall0 : ∀ j : Fin r, C j ⟨s', Nat.lt_succ_self s'⟩ = fzero
    · have hsp' : ∀ j : Fin r, InSpan (fun t : Fin s' => w t.castSucc) (v j) := fun j => by
        refine ⟨fun t => C j t.castSucc, ?_⟩
        funext i; have hji := congrFun (hC j) i
        dsimp only [vsum, vsmul] at hji ⊢
        simp only [finSum, hall0 j, fzero_mul, fadd_zero] at hji
        exact hji
      exact Nat.le_trans (ih r v (fun t => w t.castSucc) hli hsp') (Nat.le_succ s')
    · have hex : ∃ j0 : Fin r, C j0 ⟨s', Nat.lt_succ_self s'⟩ ≠ fzero :=
        Classical.byContradiction fun hne => hall0 fun j => Classical.byContradiction fun hnz => hne ⟨j, hnz⟩
      rcases hex with ⟨j0, hj0⟩
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
        let skip : Fin r' → Fin (r' + 1) := fun k =>
          if hk : k.val < j0.val then ⟨k.val, Nat.lt_trans hk j0.isLt⟩
          else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        have hskip_ne : ∀ k : Fin r', skip k ≠ j0 := fun k h => by
          dsimp only [skip] at h; split at h
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
        have hskip_inj : ∀ k1 k2 : Fin r', skip k1 = skip k2 → k1 = k2 := fun k1 k2 h => by
          dsimp only [skip] at h
          split at h <;> split at h
          · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        let a := C j0 ⟨s', Nat.lt_succ_self s'⟩
        let alpha (k : Fin r') : K := fmul (C (skip k) ⟨s', Nat.lt_succ_self s'⟩) (finv a)
        let v' (k : Fin r') : Vec K m := vadd (v (skip k)) (vsmul (fneg (alpha k)) (v j0))
        have hli' : LinIndep v' := by
          intro d hd
          let e : Fin (r' + 1) → K := fun j =>
            if hj : j = j0 then fneg (finSum (fun k => fmul (d k) (alpha k)))
            else if hlt : j.val < j0.val then d ⟨j.val, by have := j0.isLt; omega⟩
            else d ⟨j.val - 1, by have := j.isLt; have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h); omega⟩
          have he_skip : ∀ k : Fin r', e (skip k) = d k := fun k => by
            dsimp only [e]
            have hne := hskip_ne k
            simp only [hne, ↓reduceDIte]
            dsimp only [skip]
            by_cases hlt : k.val < j0.val
            · simp only [hlt, ↓reduceDIte]
            · have hnot : ¬ (k.val + 1 < j0.val) := by omega
              simp only [hlt, hnot, ↓reduceDIte, Nat.add_sub_cancel]
          have hsum_e : vsum (fun j => vsmul (e j) (v j)) = vzero m := by
            funext i
            have hdi := congrFun hd i
            dsimp only [vsum, vsmul, v', vadd, vzero] at hdi ⊢
            have hsplit_j : ∀ (f : Fin (r' + 1) → K),
                finSum f = fadd (f j0) (finSum (fun k : Fin r' => f (skip k))) := by
              intro f
              have h1 : ∀ j : Fin (r' + 1), f j =
                  fadd (if j = j0 then f j0 else fzero)
                       (if j = j0 then fzero else f j) := fun j => by
                by_cases h : j = j0
                · subst h; simp only [↓reduceIte, fadd_zero]
                · simp only [h, ↓reduceIte, fzero_add]
              rw [finSum_congr h1, finSum_add, finSum_single]
              congr 1
              have h2 : ∀ k : Fin r', f (skip k) =
                  finSum (fun j : Fin (r' + 1) => if j = skip k then (if j = j0 then fzero else f j) else fzero) := fun k => by
                have hcongr : ∀ j : Fin (r' + 1),
                    (if j = skip k then (if j = j0 then fzero else f j) else fzero) =
                    if j = skip k then f (skip k) else fzero := fun j => by
                  by_cases h : j = skip k
                  · subst h; simp only [hskip_ne k, ↓reduceIte]
                  · simp only [h, ↓reduceIte]
                rw [finSum_congr hcongr, finSum_single]
              rw [finSum_congr h2, finSum_comm]
              apply finSum_congr; intro j
              by_cases hj : j = j0
              · rw [hj]; simp only [↓reduceIte]
                have hz : ∀ k : Fin r', (if j0 = skip k then (fzero : K) else fzero) = fzero := fun _ => by split <;> rfl
                rw [finSum_congr hz, finSum_zero]
              · simp only [hj, ↓reduceIte]
                have hne_v : j.val ≠ j0.val := fun h => hj (Fin.ext h)
                let kj : Fin r' := if hlt : j.val < j0.val then ⟨j.val, by have := j0.isLt; omega⟩
                                   else ⟨j.val - 1, by have := j.isLt; omega⟩
                have hskj : skip kj = j := by
                  dsimp only [skip, kj]
                  by_cases hlt : j.val < j0.val
                  · simp only [hlt, ↓reduceDIte]
                  · have hnot : ¬ (j.val - 1 < j0.val) := by omega
                    simp only [hlt, hnot, ↓reduceDIte]
                    exact Fin.ext (by dsimp; omega)
                have h3 : ∀ k : Fin r', (if j = skip k then f j else fzero) = if k = kj then f j else fzero := fun k => by
                  by_cases hk : k = kj
                  · subst hk; rw [hskj]; simp only [↓reduceIte]
                  · have hne2 : j ≠ skip k := fun h => hk (hskip_inj k kj (h.symm.trans hskj.symm))
                    simp only [hk, hne2, ↓reduceIte]
                rw [finSum_congr h3, finSum_single]
            rw [hsplit_j (fun j => fmul (e j) (v j i))]
            have he0 : e j0 = fneg (finSum (fun k => fmul (d k) (alpha k))) := by dsimp only [e]; simp only [↓reduceDIte]
            have hcongr_e : finSum (fun k : Fin r' => fmul (e (skip k)) (v (skip k) i)) =
                finSum (fun k : Fin r' => fmul (d k) (v (skip k) i)) :=
              finSum_congr (fun k => by rw [he_skip k])
            rw [he0, hcongr_e]
            have hexp : ∀ k : Fin r', fmul (d k) (fadd (v (skip k) i) (fmul (fneg (alpha k)) (v j0 i))) =
                fadd (fmul (d k) (v (skip k) i)) (fneg (fmul (fmul (d k) (alpha k)) (v j0 i))) := fun k => by
              rw [fmul_add, fneg_mul, fmul_neg, ← fmul_assoc]
            rw [finSum_congr hexp, finSum_add, finSum_neg, finSum_mul_right] at hdi
            rw [fneg_mul, fadd_comm]; exact hdi
          have he_zero := hli e hsum_e
          intro k; rw [← he_skip k]; exact he_zero (skip k)
        have hsp' : ∀ k : Fin r', InSpan (fun t : Fin s' => w t.castSucc) (v' k) := fun k => by
          refine ⟨fun t => fadd (C (skip k) t.castSucc) (fneg (fmul (alpha k) (C j0 t.castSucc))), ?_⟩
          funext i
          have h1 := congrFun (hC (skip k)) i
          have h2 := congrFun (hC j0) i
          dsimp only [vsum, vsmul, v', vadd] at h1 h2 ⊢
          rw [← h1, ← h2]
          simp only [finSum]
          have hcancel : fadd (fmul (C (skip k) ⟨s', Nat.lt_succ_self s'⟩) (w ⟨s', Nat.lt_succ_self s'⟩ i))
                              (fmul (fneg (alpha k)) (fmul a (w ⟨s', Nat.lt_succ_self s'⟩ i))) = fzero := by
            rw [fneg_mul, ← fmul_assoc (alpha k) a]
            have haa : fmul (alpha k) a = C (skip k) ⟨s', Nat.lt_succ_self s'⟩ := by
              dsimp only [alpha]; rw [fmul_assoc, finv_mul hj0, fmul_one]
            rw [haa, fadd_neg]
          have hdist : ∀ t : Fin s',
              fmul (fadd (C (skip k) t.castSucc) (fneg (fmul (alpha k) (C j0 t.castSucc)))) (w t.castSucc i) =
              fadd (fmul (C (skip k) t.castSucc) (w t.castSucc i))
                   (fmul (fneg (alpha k)) (fmul (C j0 t.castSucc) (w t.castSucc i))) := fun t => by
            rw [fadd_mul, fneg_mul, fneg_mul, fmul_assoc]
          rw [finSum_congr hdist, finSum_add, finSum_mul_left]
          rw [fmul_add, fadd_assoc, ← fadd_assoc (fmul (C (skip k) ⟨s', Nat.lt_succ_self s'⟩) _),
              fadd_comm (fmul (C (skip k) ⟨s', Nat.lt_succ_self s'⟩) _), fadd_assoc, hcancel, fadd_zero]
        have hle := ih r' v' (fun t => w t.castSucc) hli' hsp'
        omega

/-! ### Linear Subspaces of `K^n`, Basis Extension, Dimension & Grassmann's Identity -/

structure Subspace (K : Type) [Field K] (n : Nat) where
  mem : Vec K n → Prop
  zero_mem : mem (vzero n)
  add_mem : ∀ {x y}, mem x → mem y → mem (vadd x y)
  smul_mem : ∀ (c : K) {x}, mem x → mem (vsmul c x)

theorem Subspace.ext {n : Nat} {U V : Subspace K n} (h : ∀ x, U.mem x ↔ V.mem x) : U = V := by
  cases U; cases V; congr; funext x; exact propext (h x)

theorem Subspace.neg_mem {n : Nat} (U : Subspace K n) {x : Vec K n} (hx : U.mem x) : U.mem (vneg x) := by
  rw [vneg_eq_smul]; exact U.smul_mem (fneg fone) hx

theorem Subspace.sub_mem {n : Nat} (U : Subspace K n) {x y : Vec K n} (hx : U.mem x) (hy : U.mem y) :
    U.mem (vsub x y) := U.add_mem hx (U.neg_mem hy)

theorem Subspace.vsum_mem {n k : Nat} (U : Subspace K n) (f : Fin k → Vec K n) (hf : ∀ j, U.mem (f j)) :
    U.mem (vsum f) := by
  induction k with
  | zero => exact U.zero_mem
  | succ t ih =>
    have hsplit : vsum f = vadd (vsum (fun j : Fin t => f j.castSucc)) (f ⟨t, Nat.lt_succ_self t⟩) := by
      funext i; rfl
    rw [hsplit]
    exact U.add_mem (ih (fun j => f j.castSucc) (fun j => hf j.castSucc)) (hf ⟨t, Nat.lt_succ_self t⟩)

def subLE {n : Nat} (U V : Subspace K n) : Prop := ∀ x, U.mem x → V.mem x
def subLT {n : Nat} (U V : Subspace K n) : Prop := subLE U V ∧ U ≠ V

def botSub (n : Nat) : Subspace K n where
  mem x := x = vzero n
  zero_mem := rfl
  add_mem := fun hx hy => by subst hx; subst hy; exact vzero_add _
  smul_mem := fun c _ hx => by subst hx; exact vsmul_zero c

def topSub (n : Nat) : Subspace K n where
  mem _ := True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  smul_mem := fun _ _ _ => trivial

def addSub {n : Nat} (U V : Subspace K n) : Subspace K n where
  mem x := ∃ u v, U.mem u ∧ V.mem v ∧ x = vadd u v
  zero_mem := ⟨vzero n, vzero n, U.zero_mem, V.zero_mem, (vzero_add _).symm⟩
  add_mem := by
    rintro x y ⟨u1, v1, hu1, hv1, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩
    refine ⟨vadd u1 u2, vadd v1 v2, U.add_mem hu1 hu2, V.add_mem hv1 hv2, ?_⟩
    funext i; dsimp only [vadd]
    rw [fadd_assoc, ← fadd_assoc (v1 i), fadd_comm (v1 i) (u2 i), fadd_assoc (u2 i), ← fadd_assoc]
  smul_mem := by
    rintro c x ⟨u, v, hu, hv, rfl⟩
    exact ⟨vsmul c u, vsmul c v, U.smul_mem c hu, V.smul_mem c hv, vsmul_add c u v⟩

def interSub {n : Nat} (U V : Subspace K n) : Subspace K n where
  mem x := U.mem x ∧ V.mem x
  zero_mem := ⟨U.zero_mem, V.zero_mem⟩
  add_mem := fun hx hy => ⟨U.add_mem hx.1 hy.1, V.add_mem hx.2 hy.2⟩
  smul_mem := fun c _ hx => ⟨U.smul_mem c hx.1, V.smul_mem c hx.2⟩

def spanSub {n k : Nat} (v : Fin k → Vec K n) : Subspace K n where
  mem x := InSpan v x
  zero_mem := ⟨fun _ => fzero, by
    funext i; dsimp only [vsum, vsmul, vzero]
    rw [finSum_congr (fun _ => fzero_mul _), finSum_zero]⟩
  add_mem := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨fun j => fadd (cx j) (cy j), ?_⟩
    funext i; dsimp only [vsum, vsmul, vadd]
    rw [← finSum_add]; exact finSum_congr (fun j => fadd_mul _ _ _)
  smul_mem := by
    rintro c x ⟨cx, rfl⟩
    refine ⟨fun j => fmul c (cx j), ?_⟩
    funext i; dsimp only [vsum, vsmul]
    rw [← finSum_mul_left]; exact finSum_congr (fun j => fmul_assoc _ _ _)

def lineSub {n : Nat} (v : Vec K n) : Subspace K n where
  mem x := ∃ c : K, x = vsmul c v
  zero_mem := ⟨fzero, (vzero_smul v).symm⟩
  add_mem := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨fadd cx cy, (vadd_smul cx cy v).symm⟩
  smul_mem := by
    rintro c x ⟨cx, rfl⟩
    exact ⟨fmul c cx, vsmul_smul c cx v⟩

def imSub {n m : Nat} (B : Mat K n m) : Subspace K n where
  mem x := ∃ u : Vec K m, matVec B u = x
  zero_mem := ⟨vzero m, matVec_zero B⟩
  add_mem := by rintro x y ⟨ux, rfl⟩ ⟨uy, rfl⟩; exact ⟨vadd ux uy, matVec_add B ux uy⟩
  smul_mem := by rintro c x ⟨ux, rfl⟩; exact ⟨vsmul c ux, matVec_smul B c ux⟩

def preimSub {n m : Nat} (A : Mat K m n) (W : Subspace K m) : Subspace K n where
  mem x := W.mem (matVec A x)
  zero_mem := by rw [matVec_zero]; exact W.zero_mem
  add_mem := fun hx hy => by rw [matVec_add]; exact W.add_mem hx hy
  smul_mem := fun c _ hx => by rw [matVec_smul]; exact W.smul_mem c hx

def IsBasis {n d : Nat} (W : Subspace K n) (v : Fin d → Vec K n) : Prop :=
  LinIndep v ∧ ∀ x : Vec K n, W.mem x ↔ InSpan v x

def HasDim {n : Nat} (W : Subspace K n) (d : Nat) : Prop :=
  ∃ v : Fin d → Vec K n, IsBasis W v

theorem inSpan_mem {n k : Nat} {W : Subspace K n} {v : Fin k → Vec K n}
    (hv : ∀ j, W.mem (v j)) {x : Vec K n} (hx : InSpan v x) : W.mem x := by
  rcases hx with ⟨c, rfl⟩
  exact W.vsum_mem _ (fun j => W.smul_mem (c j) (hv j))

theorem inSpan_self {n k : Nat} (v : Fin k → Vec K n) (j : Fin k) : InSpan v (v j) := by
  refine ⟨fun t => if t = j then fone else fzero, ?_⟩
  funext i; dsimp only [vsum, vsmul]
  have ht : ∀ t : Fin k, fmul (if t = j then fone else fzero) (v t i) = if t = j then v j i else fzero := fun t => by
    by_cases h : t = j
    · subst h; simp only [↓reduceIte, fone_mul]
    · simp only [h, ↓reduceIte, fzero_mul]
  rw [finSum_congr ht, finSum_single]

theorem linIndep_snoc {n d : Nat} {v : Fin d → Vec K n} (hli : LinIndep v)
    {x : Vec K n} (hx : ¬ InSpan v x) :
    LinIndep (fun t : Fin (d + 1) => if ht : t.val < d then v ⟨t.val, ht⟩ else x) := by
  intro c hc
  have hcd : c ⟨d, Nat.lt_succ_self d⟩ = fzero := by
    apply Classical.byContradiction; intro hnz
    apply hx
    refine ⟨fun t => fneg (fmul (finv (c ⟨d, Nat.lt_succ_self d⟩)) (c t.castSucc)), ?_⟩
    funext i
    have hci := congrFun hc i
    dsimp only [vsum, vsmul, vzero] at hci ⊢
    simp only [finSum, Nat.lt_irrefl, ↓reduceDIte] at hci
    have hprev : ∀ t : Fin d,
        fmul (c t.castSucc) ((if ht : t.castSucc.val < d then v ⟨t.castSucc.val, ht⟩ else x) i) =
        fmul (c t.castSucc) (v t i) := fun t => by
      simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
    rw [finSum_congr hprev] at hci
    have hlast_eq : fmul (c ⟨d, Nat.lt_succ_self d⟩) (x i) =
        fneg (finSum (fun t : Fin d => fmul (c t.castSucc) (v t i))) := by
      apply fadd_left_cancel (a := finSum (fun t : Fin d => fmul (c t.castSucc) (v t i)))
      rw [fadd_neg]; exact hci
    calc finSum (fun t : Fin d => fmul (fneg (fmul (finv (c ⟨d, Nat.lt_succ_self d⟩)) (c t.castSucc))) (v t i))
        = finSum (fun t : Fin d => fmul (fneg (finv (c ⟨d, Nat.lt_succ_self d⟩))) (fmul (c t.castSucc) (v t i))) :=
            finSum_congr (fun t => by rw [fneg_mul, fneg_mul, fmul_assoc])
      _ = fmul (fneg (finv (c ⟨d, Nat.lt_succ_self d⟩))) (finSum (fun t : Fin d => fmul (c t.castSucc) (v t i))) :=
            finSum_mul_left _ _
      _ = fmul (finv (c ⟨d, Nat.lt_succ_self d⟩)) (fneg (finSum (fun t : Fin d => fmul (c t.castSucc) (v t i)))) := by
            rw [fneg_mul, fmul_neg]
      _ = fmul (finv (c ⟨d, Nat.lt_succ_self d⟩)) (fmul (c ⟨d, Nat.lt_succ_self d⟩) (x i)) := by rw [← hlast_eq]
      _ = x i := by rw [← fmul_assoc, finv_mul hnz, fone_mul]
  have hprev0 : ∀ t : Fin d, c t.castSucc = fzero := by
    apply hli (fun t => c t.castSucc)
    funext i; have hci := congrFun hc i
    dsimp only [vsum, vsmul, vzero] at hci ⊢
    simp only [finSum, hcd, fzero_mul, fadd_zero] at hci
    have hprev : ∀ t : Fin d,
        fmul (c t.castSucc) ((if ht : t.castSucc.val < d then v ⟨t.castSucc.val, ht⟩ else x) i) =
        fmul (c t.castSucc) (v t i) := fun t => by
      simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
    rw [finSum_congr hprev] at hci
    exact hci
  intro t
  by_cases ht : t.val < d
  · have heq : t = (⟨t.val, ht⟩ : Fin d).castSucc := Fin.ext rfl
    rw [heq]; exact hprev0 ⟨t.val, ht⟩
  · have heq : t = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
    rw [heq]; exact hcd

theorem linIndep_le_ambient {n d : Nat} {v : Fin d → Vec K n} (hli : LinIndep v) : d ≤ n :=
  linIndep_le_span n d v (fun k => vbasis k) hli (fun j => vbasis_inSpan (v j))

/-- **Basis Extension Theorem**: Any linearly independent tuple `v : Fin d → Vec K n` inside a
subspace `W` can be extended to a basis `w : Fin (d + k) → Vec K n` of `W` preserving `v` on the
first `d` indices. -/
theorem extend_linIndep_to_basis {n : Nat} (W : Subspace K n) :
    ∀ (gap : Nat) (d : Nat) (v : Fin d → Vec K n),
      d + gap = n → LinIndep v → (∀ j, W.mem (v j)) →
      ∃ (k : Nat) (w : Fin (d + k) → Vec K n),
        IsBasis W w ∧ ∀ j : Fin d, w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right d k)⟩ = v j := by
  intro gap; induction gap with
  | zero =>
    intro d v hdn hli hv
    refine ⟨0, v, ⟨hli, fun x => ⟨fun _ => ?_, inSpan_mem hv⟩⟩, fun j => rfl⟩
    apply Classical.byContradiction; intro hnot
    have hli' := linIndep_snoc hli hnot
    have hle := linIndep_le_ambient hli'
    omega
  | succ g ih =>
    intro d v hdn hli hv
    by_cases hspan : ∀ x : Vec K n, W.mem x → InSpan v x
    · exact ⟨0, v, ⟨hli, fun x => ⟨hspan x, inSpan_mem hv⟩⟩, fun j => rfl⟩
    · have hex : ∃ x : Vec K n, W.mem x ∧ ¬ InSpan v x :=
        Classical.byContradiction fun h => hspan fun x hx =>
          Classical.byContradiction fun hn => h ⟨x, hx, hn⟩
      rcases hex with ⟨x, hxW, hxnot⟩
      let v1 : Fin (d + 1) → Vec K n := fun t => if ht : t.val < d then v ⟨t.val, ht⟩ else x
      have hli1 : LinIndep v1 := linIndep_snoc hli hxnot
      have hv1 : ∀ t : Fin (d + 1), W.mem (v1 t) := fun t => by
        dsimp only [v1]; split; exact hv _; exact hxW
      rcases ih (d + 1) v1 (by omega) hli1 hv1 with ⟨k, w, hbw, hpref⟩
      let w' : Fin (d + (k + 1)) → Vec K n := fun t => w ⟨t.val, by have := t.isLt; omega⟩
      have hbw' : IsBasis W w' := by
        refine ⟨fun c hc t => ?_, fun y => ?_⟩
        · have hce : vsum (fun s : Fin (d + 1 + k) => vsmul (c ⟨s.val, by have := s.isLt; omega⟩) (w s)) = vzero n := by
            funext i; have hci := congrFun hc i
            dsimp only [vsum, vsmul, w', vzero] at hci ⊢
            have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → K),
                finSum f = finSum (fun s : Fin b => f ⟨s.val, hab ▸ s.isLt⟩) := by
              intro a b hab f; subst hab; rfl
            rw [hcast (d + (k + 1)) (d + 1 + k) (by omega)] at hci
            exact hci
          have hz := hbw.1 _ hce ⟨t.val, by have := t.isLt; omega⟩
          exact hz
        · constructor
          · intro hy
            rcases (hbw.2 y).mp hy with ⟨c, hc⟩
            refine ⟨fun t => c ⟨t.val, by have := t.isLt; omega⟩, ?_⟩
            funext i; have hci := congrFun hc i
            dsimp only [vsum, vsmul, w'] at hci ⊢
            have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → K),
                finSum f = finSum (fun s : Fin b => f ⟨s.val, hab ▸ s.isLt⟩) := by
              intro a b hab f; subst hab; rfl
            rw [hcast (d + (k + 1)) (d + 1 + k) (by omega)]
            exact hci
          · rintro ⟨c, rfl⟩
            apply (hbw.2 _).mpr
            refine ⟨fun s => c ⟨s.val, by have := s.isLt; omega⟩, ?_⟩
            funext i; dsimp only [vsum, vsmul, w']
            have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → K),
                finSum f = finSum (fun s : Fin b => f ⟨s.val, hab ▸ s.isLt⟩) := by
              intro a b hab f; subst hab; rfl
            rw [hcast (d + 1 + k) (d + (k + 1)) (by omega)]
      refine ⟨k + 1, w', hbw', fun j => ?_⟩
      dsimp only [w']
      have h1 := hpref ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have heq : (⟨j.val, by have := j.isLt; omega⟩ : Fin (d + 1 + k)) =
          ⟨(⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (d + 1)).val,
            Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt j.isLt) (Nat.le_add_right (d + 1) k)⟩ := rfl
      rw [heq, h1]
      dsimp only [v1]; simp only [j.isLt, ↓reduceDIte]

theorem exists_dim {n : Nat} (W : Subspace K n) : ∃ d, HasDim W d := by
  let empty : Fin 0 → Vec K n := fun j => False.elim (Nat.not_lt_zero _ j.isLt)
  rcases extend_linIndep_to_basis W n 0 empty (Nat.zero_add n)
    (fun _ _ j => False.elim (Nat.not_lt_zero _ j.isLt))
    (fun j => False.elim (Nat.not_lt_zero _ j.isLt)) with ⟨k, w, hbw, _⟩
  exact ⟨0 + k, w, hbw⟩

theorem hasDim_unique {n d1 d2 : Nat} {W : Subspace K n} (h1 : HasDim W d1) (h2 : HasDim W d2) :
    d1 = d2 := by
  rcases h1 with ⟨v1, hli1, hsp1⟩
  rcases h2 with ⟨v2, hli2, hsp2⟩
  have hle1 : d1 ≤ d2 := linIndep_le_span d2 d1 v1 v2 hli1 (fun j => (hsp2 _).mp ((hsp1 _).mpr (inSpan_self v1 j)))
  have hle2 : d2 ≤ d1 := linIndep_le_span d1 d2 v2 v1 hli2 (fun j => (hsp1 _).mp ((hsp2 _).mpr (inSpan_self v2 j)))
  omega

theorem hasDim_le_ambient {n d : Nat} {W : Subspace K n} (hd : HasDim W d) : d ≤ n := by
  rcases hd with ⟨v, hli, _⟩; exact linIndep_le_ambient hli

theorem hasDim_bot (n : Nat) : HasDim (botSub n : Subspace K n) 0 := by
  refine ⟨fun j => False.elim (Nat.not_lt_zero _ j.isLt),
          fun _ _ j => False.elim (Nat.not_lt_zero _ j.isLt), fun x => ?_⟩
  constructor
  · intro hx; exact ⟨fun j => False.elim (Nat.not_lt_zero _ j.isLt), hx.symm⟩
  · rintro ⟨_, rfl⟩; rfl

theorem hasDim_top (n : Nat) : HasDim (topSub n : Subspace K n) n :=
  ⟨fun k => vbasis k, vbasis_linIndep n, fun x => ⟨fun _ => vbasis_inSpan x, fun _ => trivial⟩⟩

theorem hasDim_mono {n d1 d2 : Nat} {U V : Subspace K n}
    (hle : subLE U V) (hU : HasDim U d1) (hV : HasDim V d2) : d1 ≤ d2 := by
  rcases hU with ⟨v1, hli1, hsp1⟩
  rcases hV with ⟨v2, _, hsp2⟩
  exact linIndep_le_span d2 d1 v1 v2 hli1 (fun j => (hsp2 _).mp (hle _ ((hsp1 _).mpr (inSpan_self v1 j))))

theorem hasDim_eq_of_subLE {n d : Nat} {U V : Subspace K n}
    (hle : subLE U V) (hU : HasDim U d) (hV : HasDim V d) : U = V := by
  rcases hU with ⟨v, hli, hspU⟩
  apply Subspace.ext; intro x
  constructor
  · exact hle x
  · intro hxV
    apply (hspU x).mpr
    apply Classical.byContradiction; intro hnot
    have hli' := linIndep_snoc hli hnot
    rcases hV with ⟨w, _, hspV⟩
    have hle' := linIndep_le_span d (d + 1) _ w hli' (fun t => by
      split
      · exact (hspV _).mp (hle _ ((hspU _).mpr (inSpan_self v _)))
      · exact (hspV _).mp hxV)
    omega

theorem hasDim_strict_mono {n d1 d2 : Nat} {U V : Subspace K n}
    (hlt : subLT U V) (hU : HasDim U d1) (hV : HasDim V d2) : d1 < d2 := by
  have hle := hasDim_mono hlt.1 hU hV
  have hne : d1 ≠ d2 := fun heq => by subst heq; exact hlt.2 (hasDim_eq_of_subLE hlt.1 hU hV)
  omega

/-- Noncomputable canonical dimension of a subspace `W ≤ K^n`. -/
noncomputable def dimChoice {n : Nat} (W : Subspace K n) : { d : Nat // HasDim W d } :=
  Classical.choice (let ⟨d, hd⟩ := exists_dim W; ⟨⟨d, hd⟩⟩)

noncomputable def dimOf {n : Nat} (W : Subspace K n) : Nat := (dimChoice W).val

theorem dimOf_spec {n : Nat} (W : Subspace K n) : HasDim W (dimOf W) := (dimChoice W).property

theorem dimOf_eq {n d : Nat} {W : Subspace K n} (hd : HasDim W d) : dimOf W = d :=
  hasDim_unique (dimOf_spec W) hd

theorem dimOf_le_n {n : Nat} (W : Subspace K n) : dimOf W ≤ n :=
  hasDim_le_ambient (dimOf_spec W)

theorem dimOf_bot (n : Nat) : dimOf (botSub n : Subspace K n) = 0 :=
  dimOf_eq (hasDim_bot n)

theorem dimOf_top (n : Nat) : dimOf (topSub n : Subspace K n) = n :=
  dimOf_eq (hasDim_top n)

theorem dimOf_mono {n : Nat} {U V : Subspace K n} (h : subLE U V) : dimOf U ≤ dimOf V :=
  hasDim_mono h (dimOf_spec U) (dimOf_spec V)

theorem dimOf_strict_mono {n : Nat} {U V : Subspace K n} (h : subLT U V) : dimOf U < dimOf V :=
  hasDim_strict_mono h (dimOf_spec U) (dimOf_spec V)

theorem eq_of_subLE_of_dimOf_eq {n : Nat} {U V : Subspace K n} (h : subLE U V) (hd : dimOf U = dimOf V) :
    U = V :=
  hasDim_eq_of_subLE h (dimOf_spec U) (hd ▸ dimOf_spec V)

theorem dimOf_eq_zero_iff {n : Nat} (W : Subspace K n) : dimOf W = 0 ↔ W = botSub n := by
  constructor
  · intro h
    symm; apply eq_of_subLE_of_dimOf_eq
    · intro x hx; rw [show x = vzero n from hx]; exact W.zero_mem
    · rw [dimOf_bot, h]
  · intro h; subst h; exact dimOf_bot n

theorem dimOf_eq_n_iff {n : Nat} (W : Subspace K n) : dimOf W = n ↔ W = topSub n := by
  constructor
  · intro h
    apply eq_of_subLE_of_dimOf_eq (fun _ _ => trivial)
    rw [h, dimOf_top]
  · intro h; subst h; exact dimOf_top n

theorem hasDim_add_line {n : Nat} {W : Subspace K n} {x : Vec K n} (hx : ¬ W.mem x) :
    dimOf (addSub W (lineSub x)) = dimOf W + 1 := by
  rcases dimOf_spec W with ⟨v, hli, hsp⟩
  have hnot : ¬ InSpan v x := fun hs => hx ((hsp x).mpr hs)
  let w : Fin (dimOf W + 1) → Vec K n := fun t => if ht : t.val < dimOf W then v ⟨t.val, ht⟩ else x
  apply dimOf_eq
  refine ⟨w, linIndep_snoc hli hnot, fun y => ?_⟩
  constructor
  · rintro ⟨u, z, hu, ⟨a, rfl⟩, rfl⟩
    rcases (hsp u).mp hu with ⟨c, rfl⟩
    refine ⟨fun t => if ht : t.val < dimOf W then c ⟨t.val, ht⟩ else a, ?_⟩
    funext i; dsimp only [vsum, vsmul, vadd]
    simp only [finSum]
    have hlast : w ⟨dimOf W, Nat.lt_succ_self _⟩ = x := by dsimp only [w]; simp only [Nat.lt_irrefl, ↓reduceDIte]
    simp only [Nat.lt_irrefl, ↓reduceDIte, hlast]
    congr 1; apply finSum_congr; intro t
    dsimp only [w]; simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
  · rintro ⟨c, rfl⟩
    refine ⟨vsum (fun t : Fin (dimOf W) => vsmul (c t.castSucc) (v t)),
            vsmul (c ⟨dimOf W, Nat.lt_succ_self _⟩) x,
            (hsp _).mpr ⟨fun t => c t.castSucc, rfl⟩,
            ⟨c ⟨dimOf W, Nat.lt_succ_self _⟩, rfl⟩, ?_⟩
    funext i; dsimp only [vsum, vsmul, vadd]
    simp only [finSum]
    have hlast : w ⟨dimOf W, Nat.lt_succ_self _⟩ = x := by dsimp only [w]; simp only [Nat.lt_irrefl, ↓reduceDIte]
    rw [hlast]; congr 1; apply finSum_congr; intro t
    dsimp only [w]; simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]

/-- **Grassmann's Dimension Identity**: For any subspaces `U, V ≤ K^n`,
`dim(U + V) + dim(U ∩ V) = dim(U) + dim(V)`. -/
theorem grassmann_dim {n : Nat} (U V : Subspace K n) :
    dimOf (addSub U V) + dimOf (interSub U V) = dimOf U + dimOf V := by
  let I := interSub U V
  rcases dimOf_spec I with ⟨bI, hliI, hspI⟩
  have hI_le_n : dimOf I ≤ n := dimOf_le_n I
  have hbI_U : ∀ j : Fin (dimOf I), U.mem (bI j) := fun j => ((hspI _).mpr (inSpan_self bI j)).1
  have hbI_V : ∀ j : Fin (dimOf I), V.mem (bI j) := fun j => ((hspI _).mpr (inSpan_self bI j)).2
  rcases extend_linIndep_to_basis U (n - dimOf I) (dimOf I) bI (by omega) hliI hbI_U with ⟨a, bU, hbU, hprefU⟩
  rcases extend_linIndep_to_basis V (n - dimOf I) (dimOf I) bI (by omega) hliI hbI_V with ⟨b, bV, hbV, hprefV⟩
  have hdimU : dimOf U = dimOf I + a := dimOf_eq ⟨bU, hbU⟩
  have hdimV : dimOf V = dimOf I + b := dimOf_eq ⟨bV, hbV⟩
  let bSum : Fin (dimOf I + a + b) → Vec K n := fun t =>
    if ht : t.val < dimOf I + a then bU ⟨t.val, ht⟩
    else bV ⟨dimOf I + (t.val - (dimOf I + a)), by have := t.isLt; omega⟩
  have hliSum : LinIndep bSum := by
    intro c hc
    let uVec : Vec K n := vsum (fun j : Fin (dimOf I + a) => vsmul (c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) (bU j))
    let vTail : Vec K n := vsum (fun j : Fin b => vsmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
                                                        (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩))
    have hsplit_eq : vadd uVec vTail = vzero n := by
      funext i
      have hci := congrFun hc i
      dsimp only [vsum, vsmul, vadd, vzero] at hci ⊢
      rw [finSum_add_split] at hci
      have h1 : ∀ j : Fin (dimOf I + a),
          fmul (c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩)
               (bSum ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ i) =
          fmul (c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) (bU j i) := fun j => by
        dsimp only [bSum]; simp only [j.isLt, ↓reduceDIte]
      have h2 : ∀ j : Fin b,
          fmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bSum ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩ i) =
          fmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) := fun j => by
        dsimp only [bSum]
        have hnot : ¬ (dimOf I + a + j.val < dimOf I + a) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : dimOf I + (dimOf I + a + j.val - (dimOf I + a)) = dimOf I + j.val := by omega
        simp only [hidx]
      rw [finSum_congr h1, finSum_congr h2] at hci
      exact hci
    have hvTail_eq_neg_u : vTail = vneg uVec := by
      funext i
      have hi := congrFun hsplit_eq i
      dsimp only [vadd, vneg, vzero] at hi ⊢
      apply fadd_left_cancel (a := uVec i)
      rw [fadd_neg]; exact hi
    have hvTail_in_U : U.mem vTail := by
      rw [hvTail_eq_neg_u]
      exact U.neg_mem ((hbU.2 _).mpr ⟨fun j => c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩, rfl⟩)
    have hvTail_in_V : V.mem vTail := by
      apply (hbV.2 _).mpr
      refine ⟨fun j => if hj : j.val < dimOf I then fzero else c ⟨dimOf I + a + (j.val - dimOf I), by have := j.isLt; omega⟩, ?_⟩
      funext i; dsimp only [vsum, vsmul, vTail]
      rw [finSum_add_split]
      have hz : ∀ j : Fin (dimOf I),
          fmul (if hj : j.val < dimOf I then fzero else c ⟨dimOf I + a + (j.val - dimOf I), by have := j.isLt; omega⟩)
               (bV ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ i) = fzero := fun j => by
        simp only [j.isLt, ↓reduceDIte, fzero_mul]
      have ht : ∀ j : Fin b,
          fmul (if hj : dimOf I + j.val < dimOf I then fzero else c ⟨dimOf I + a + (dimOf I + j.val - dimOf I), by have := j.isLt; omega⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) =
          fmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) := fun j => by
        have hnot : ¬ (dimOf I + j.val < dimOf I) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : dimOf I + a + (dimOf I + j.val - dimOf I) = dimOf I + a + j.val := by omega
        simp only [hidx]
      rw [finSum_congr hz, finSum_zero, fzero_add, finSum_congr ht]
    rcases (hspI vTail).mp ⟨hvTail_in_U, hvTail_in_V⟩ with ⟨d, hd⟩
    -- Express `vTail - ∑ d_j bI_j = 0` in basis `bV`:
    have hv_zero : vsum (fun j : Fin (dimOf I + b) =>
        vsmul (if hj : j.val < dimOf I then fneg (d ⟨j.val, hj⟩)
               else c ⟨dimOf I + a + (j.val - dimOf I), by have := j.isLt; omega⟩) (bV j)) = vzero n := by
      funext i; dsimp only [vsum, vsmul, vzero]
      rw [finSum_add_split]
      have h1 : ∀ j : Fin (dimOf I),
          fmul (if hj : j.val < dimOf I then fneg (d ⟨j.val, hj⟩) else c ⟨dimOf I + a + (j.val - dimOf I), by have := j.isLt; omega⟩)
               (bV ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ i) =
          fneg (fmul (d j) (bI j i)) := fun j => by
        simp only [j.isLt, ↓reduceDIte, hprefV j, fneg_mul]
      have h2 : ∀ j : Fin b,
          fmul (if hj : dimOf I + j.val < dimOf I then fneg (d ⟨dimOf I + j.val, hj⟩)
                else c ⟨dimOf I + a + (dimOf I + j.val - dimOf I), by have := j.isLt; omega⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) =
          fmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) := fun j => by
        have hnot : ¬ (dimOf I + j.val < dimOf I) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : dimOf I + a + (dimOf I + j.val - dimOf I) = dimOf I + a + j.val := by omega
        simp only [hidx]
      rw [finSum_congr h1, finSum_neg, finSum_congr h2]
      have hdi := congrFun hd i; dsimp only [vsum, vsmul, vTail] at hdi
      rw [hdi, fneg_add]
    have hc_tail : ∀ j : Fin b, c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩ = fzero := fun j => by
      have hz := hbV.1 _ hv_zero ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩
      have hnot : ¬ (dimOf I + j.val < dimOf I) := by omega
      simp only [hnot, ↓reduceDIte] at hz
      have hidx : dimOf I + a + (dimOf I + j.val - dimOf I) = dimOf I + a + j.val := by omega
      simp only [hidx] at hz
      exact hz
    have hvTail_zero : vTail = vzero n := by
      funext i; dsimp only [vTail, vsum, vsmul, vzero]
      rw [finSum_congr (fun j => by rw [hc_tail j, fzero_mul]), finSum_zero]
    have huVec_zero : uVec = vzero n := by
      rw [hvTail_zero, vadd_zero] at hsplit_eq; exact hsplit_eq
    have hc_head : ∀ j : Fin (dimOf I + a), c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = fzero :=
      hbU.1 _ huVec_zero
    intro t
    by_cases ht : t.val < dimOf I + a
    · exact hc_head ⟨t.val, ht⟩
    · have hteq : t = ⟨dimOf I + a + (t.val - (dimOf I + a)), by have := t.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hteq]; exact hc_tail ⟨t.val - (dimOf I + a), by have := t.isLt; omega⟩
  have hspSum : ∀ x : Vec K n, (addSub U V).mem x ↔ InSpan bSum x := fun x => by
    constructor
    · rintro ⟨u, v, hu, hv, rfl⟩
      rcases (hbU.2 u).mp hu with ⟨cu, rfl⟩
      rcases (hbV.2 v).mp hv with ⟨cv, rfl⟩
      let c : Fin (dimOf I + a + b) → K := fun t =>
        if ht : t.val < dimOf I then fadd (cu ⟨t.val, by omega⟩) (cv ⟨t.val, by omega⟩)
        else if ht2 : t.val < dimOf I + a then cu ⟨t.val, ht2⟩
        else cv ⟨dimOf I + (t.val - (dimOf I + a)), by have := t.isLt; omega⟩
      refine ⟨c, ?_⟩
      funext i; dsimp only [vsum, vsmul, vadd]
      rw [finSum_add_split, finSum_add_split (a := dimOf I) (b := a)]
      rw [finSum_add_split (a := dimOf I) (b := a), finSum_add_split (a := dimOf I) (b := b)]
      have h1 : ∀ j : Fin (dimOf I),
          fmul (c ⟨j.val, by have := j.isLt; omega⟩) (bSum ⟨j.val, by have := j.isLt; omega⟩ i) =
          fadd (fmul (cu ⟨j.val, by have := j.isLt; omega⟩) (bU ⟨j.val, by have := j.isLt; omega⟩ i))
               (fmul (cv ⟨j.val, by have := j.isLt; omega⟩) (bV ⟨j.val, by have := j.isLt; omega⟩ i)) := fun j => by
        dsimp only [c, bSum]
        have hlt1 : j.val < dimOf I := j.isLt
        have hlt2 : j.val < dimOf I + a := by omega
        simp only [hlt1, hlt2, ↓reduceDIte, fadd_mul, hprefU j, hprefV j]
      have h2 : ∀ j : Fin a,
          fmul (c ⟨dimOf I + j.val, by have := j.isLt; omega⟩) (bSum ⟨dimOf I + j.val, by have := j.isLt; omega⟩ i) =
          fmul (cu ⟨dimOf I + j.val, by have := j.isLt; omega⟩) (bU ⟨dimOf I + j.val, by have := j.isLt; omega⟩ i) := fun j => by
        dsimp only [c, bSum]
        have hn1 : ¬ (dimOf I + j.val < dimOf I) := by omega
        have hlt2 : dimOf I + j.val < dimOf I + a := by omega
        simp only [hn1, hlt2, ↓reduceDIte]
      have h3 : ∀ j : Fin b,
          fmul (c ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bSum ⟨dimOf I + a + j.val, Nat.add_lt_add_left j.isLt _⟩ i) =
          fmul (cv ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩)
               (bV ⟨dimOf I + j.val, Nat.add_lt_add_left j.isLt _⟩ i) := fun j => by
        dsimp only [c, bSum]
        have hn1 : ¬ (dimOf I + a + j.val < dimOf I) := by omega
        have hn2 : ¬ (dimOf I + a + j.val < dimOf I + a) := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        have hidx : dimOf I + (dimOf I + a + j.val - (dimOf I + a)) = dimOf I + j.val := by omega
        simp only [hidx]
      rw [finSum_congr h1, finSum_add, finSum_congr h2, finSum_congr h3]
      -- Rearrange `(s1 + s2) + s3 + s4 = (s1 + s3) + (s2 + s4)`
      rw [fadd_assoc, fadd_assoc, ← fadd_assoc (finSum (fun j : Fin (dimOf I) => fmul (cv _) _)),
          fadd_comm (finSum (fun j : Fin (dimOf I) => fmul (cv _) _)) (finSum (fun j : Fin a => _)),
          fadd_assoc (finSum (fun j : Fin a => _)), ← fadd_assoc]
    · apply inSpan_mem; intro t
      dsimp only [bSum]; split
      · refine ⟨bU _, vzero n, (hbU.2 _).mpr (inSpan_self bU _), V.zero_mem, (vadd_zero _).symm⟩
      · refine ⟨vzero n, bV _, U.zero_mem, (hbV.2 _).mpr (inSpan_self bV _), (vzero_add _).symm⟩
  have hdimSum : dimOf (addSub U V) = dimOf I + a + b := dimOf_eq ⟨bSum, hliSum, hspSum⟩
  dsimp only [I] at hdimU hdimV hdimSum
  omega

/-- Defining a linear map `M : Mat K m n` with prescribed values `y_j` on any basis `v : Fin n → Vec K n` of `K^n`. -/
theorem exists_mat_on_basis {m n : Nat} (v : Fin n → Vec K n) (hb : IsBasis (topSub n) v)
    (y : Fin n → Vec K m) :
    ∃ M : Mat K m n, ∀ j : Fin n, matVec M (v j) = y j := by
  -- Express each standard basis vector `vbasis k` in basis `v`:
  have hex : ∀ k : Fin n, Nonempty { c : Fin n → K // vsum (fun j => vsmul (c j) (v j)) = vbasis k } := fun k =>
    let ⟨c, hc⟩ := (hb.2 (vbasis k)).mp trivial; ⟨⟨c, hc⟩⟩
  let C : Fin n → Fin n → K := fun k => (Classical.choice (hex k)).val
  have hC : ∀ k : Fin n, vsum (fun j => vsmul (C k j) (v j)) = vbasis k := fun k => (Classical.choice (hex k)).property
  let M : Mat K m n := fun i k => finSum (fun j : Fin n => fmul (C k j) (y j i))
  refine ⟨M, fun j0 => ?_⟩
  -- For any `j0`, show `∑_k (v j0 k) C k j = δ_{j, j0}` using `hb.1`:
  have hcoeff : ∀ j : Fin n, finSum (fun k : Fin n => fmul (v j0 k) (C k j)) = if j = j0 then fone else fzero := by
    have hsum_eq : vsum (fun j : Fin n => vsmul (fsub (finSum (fun k => fmul (v j0 k) (C k j)))
                                                     (if j = j0 then fone else fzero)) (v j)) = vzero n := by
      funext r; dsimp only [vsum, vsmul, fsub, vzero]
      have hdist : ∀ j : Fin n,
          fmul (fadd (finSum (fun k => fmul (v j0 k) (C k j))) (fneg (if j = j0 then fone else fzero))) (v j r) =
          fadd (fmul (finSum (fun k => fmul (v j0 k) (C k j))) (v j r))
               (fneg (if j = j0 then v j0 r else fzero)) := fun j => by
        rw [fadd_mul, fneg_mul]
        congr 2; by_cases h : j = j0
        · subst h; simp only [↓reduceIte, fone_mul]
        · simp only [h, ↓reduceIte, fzero_mul]
      rw [finSum_congr hdist, finSum_add, finSum_neg, finSum_single]
      have hcomm : finSum (fun j : Fin n => fmul (finSum (fun k => fmul (v j0 k) (C k j))) (v j r)) = v j0 r := by
        have h1 : ∀ j : Fin n, fmul (finSum (fun k => fmul (v j0 k) (C k j))) (v j r) =
            finSum (fun k : Fin n => fmul (v j0 k) (fmul (C k j) (v j r))) := fun j => by
          rw [← finSum_mul_right]; exact finSum_congr (fun k => fmul_assoc _ _ _)
        rw [finSum_congr h1, finSum_comm]
        have h2 : ∀ k : Fin n, finSum (fun j : Fin n => fmul (v j0 k) (fmul (C k j) (v j r))) =
            if k = r then v j0 r else fzero := fun k => by
          rw [finSum_mul_left]
          have hck := congrFun (hC k) r; dsimp only [vsum, vsmul, vbasis] at hck
          rw [hck]
          by_cases h : k = r
          · subst h; simp only [↓reduceIte, fmul_one]
          · have hne : r ≠ k := fun h2 => h h2.symm
            simp only [h, hne, ↓reduceIte, fmul_zero]
        rw [finSum_congr h2, finSum_single]
      rw [hcomm, fadd_neg]
    intro j
    exact fsub_eq_zero (hb.1 _ hsum_eq j)
  funext i; dsimp only [matVec, M]
  have h1 : ∀ k : Fin n, fmul (finSum (fun j : Fin n => fmul (C k j) (y j i))) (v j0 k) =
      finSum (fun j : Fin n => fmul (fmul (v j0 k) (C k j)) (y j i)) := fun k => by
    rw [← finSum_mul_right]
    exact finSum_congr (fun j => by rw [fmul_comm (fmul (C k j) (y j i)), ← fmul_assoc])
  rw [finSum_congr h1, finSum_comm]
  have h2 : ∀ j : Fin n, finSum (fun k : Fin n => fmul (fmul (v j0 k) (C k j)) (y j i)) =
      if j = j0 then y j0 i else fzero := fun j => by
    rw [finSum_mul_right, hcoeff j]
    by_cases h : j = j0
    · subst h; simp only [↓reduceIte, fone_mul]
    · simp only [h, ↓reduceIte, fzero_mul]
  rw [finSum_congr h2, finSum_single]

/-!
================================================================================
SECTION 2: CONTROLLED-INVARIANT SUBSPACES, COMMON FRIEND, ISA LATTICE & THEOREM 1
================================================================================
-/

/-- A subspace `W ≤ K^n` is `(A, B)`-invariant (controlled invariant) iff `A W ⊆ W + im(B)`. -/
def IsABInv {n m : Nat} (A : Mat K n n) (B : Mat K n m) (W : Subspace K n) : Prop :=
  ∀ x : Vec K n, W.mem x → (addSub W (imSub B)).mem (matVec A x)

/-- State feedback `F` is a friend of `W` iff `(A + BF) W ⊆ W`. -/
def IsFriend {n m : Nat} (A : Mat K n n) (B : Mat K n m) (F : Mat K m n) (W : Subspace K n) : Prop :=
  ∀ x : Vec K n, W.mem x → W.mem (matVec (matAdd A (matMul B F)) x)

/-- **Common Friend Theorem**: For any chain `W₁ ⊆ W₂` of `(A, B)`-invariant subspaces, there exists
a single feedback matrix `F : Mat K m n` that is simultaneously a friend of both `W₁` and `W₂`. -/
theorem exists_common_friend {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    {W1 W2 : Subspace K n} (hle : subLE W1 W2) (h1 : IsABInv A B W1) (h2 : IsABInv A B W2) :
    ∃ F : Mat K m n, IsFriend A B F W1 ∧ IsFriend A B F W2 := by
  rcases dimOf_spec W1 with ⟨v1, hli1, hsp1⟩
  have h1_le_n : dimOf W1 ≤ n := dimOf_le_n W1
  have hv1_W2 : ∀ j : Fin (dimOf W1), W2.mem (v1 j) := fun j => hle _ ((hsp1 _).mpr (inSpan_self v1 j))
  rcases extend_linIndep_to_basis W2 (n - dimOf W1) (dimOf W1) v1 (by omega) hli1 hv1_W2 with ⟨k1, v2, hb2, hpref1⟩
  have h2_le_n : dimOf W1 + k1 ≤ n := linIndep_le_ambient hb2.1
  rcases extend_linIndep_to_basis (topSub n) (n - (dimOf W1 + k1)) (dimOf W1 + k1) v2 (by omega) hb2.1
    (fun _ => trivial) with ⟨k2, vAll, hbAll, hpref2⟩
  have htot : dimOf W1 + k1 + k2 = n := hasDim_unique ⟨vAll, hbAll⟩ (hasDim_top n)
  let bN : Fin n → Vec K n := fun j => vAll ⟨j.val, by have := j.isLt; omega⟩
  have hbN : IsBasis (topSub n) bN := by
    refine ⟨fun c hc j => ?_, fun x => ?_⟩
    · have hc' : vsum (fun t : Fin (dimOf W1 + k1 + k2) => vsmul (c ⟨t.val, by have := t.isLt; omega⟩) (vAll t)) = vzero n := by
        funext i; have hci := congrFun hc i; dsimp only [vsum, vsmul, bN, vzero] at hci ⊢
        have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → K),
            finSum f = finSum (fun s : Fin b => f ⟨s.val, hab ▸ s.isLt⟩) := by intro a b hab f; subst hab; rfl
        rw [hcast n _ htot.symm] at hci; exact hci
      exact hbAll.1 _ hc' ⟨j.val, by have := j.isLt; omega⟩
    · constructor
      · intro _
        rcases (hbAll.2 x).mp trivial with ⟨c, rfl⟩
        refine ⟨fun j => c ⟨j.val, by have := j.isLt; omega⟩, ?_⟩
        funext i; dsimp only [vsum, vsmul, bN]
        have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → K),
            finSum f = finSum (fun s : Fin b => f ⟨s.val, hab ▸ s.isLt⟩) := by intro a b hab f; subst hab; rfl
        rw [hcast n _ htot.symm]
      · intro _; trivial
  -- Choose feedback value `u j : Vec K m` for each basis vector `bN j`:
  have hchoose : ∀ j : Fin n, Nonempty { u : Vec K m //
      (j.val < dimOf W1 → W1.mem (vadd (matVec A (bN j)) (matVec B u))) ∧
      (j.val < dimOf W1 + k1 → W2.mem (vadd (matVec A (bN j)) (matVec B u))) } := fun j => by
    by_cases hj1 : j.val < dimOf W1
    · have hmem1 : W1.mem (bN j) := by
        have hbN_eq : bN j = v1 ⟨j.val, hj1⟩ := by
          dsimp only [bN]
          have h1' := hpref2 ⟨j.val, by omega⟩
          have h2' := hpref1 ⟨j.val, hj1⟩
          exact h1'.trans h2'
        rw [hbN_eq]; exact (hsp1 _).mpr (inSpan_self v1 _)
      rcases h1 _ hmem1 with ⟨w, _, hw, ⟨u, rfl⟩, heq⟩
      refine ⟨⟨vneg u, fun _ => ?_, fun _ => hle _ ?_⟩⟩
      all_goals
        have : vadd (matVec A (bN j)) (matVec B (vneg u)) = w := by
          rw [heq, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, vadd_assoc, vadd_neg, vadd_zero]
        rw [this]; exact hw
    · by_cases hj2 : j.val < dimOf W1 + k1
      · have hmem2 : W2.mem (bN j) := by
          have hbN_eq : bN j = v2 ⟨j.val, hj2⟩ := by
            dsimp only [bN]; exact hpref2 ⟨j.val, hj2⟩
          rw [hbN_eq]; exact (hb2.2 _).mpr (inSpan_self v2 _)
        rcases h2 _ hmem2 with ⟨w, _, hw, ⟨u, rfl⟩, heq⟩
        refine ⟨⟨vneg u, fun h => False.elim (hj1 h), fun _ => ?_⟩⟩
        have : vadd (matVec A (bN j)) (matVec B (vneg u)) = w := by
          rw [heq, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, vadd_assoc, vadd_neg, vadd_zero]
        rw [this]; exact hw
      · exact ⟨⟨vzero m, fun h => False.elim (hj1 h), fun h => False.elim (hj2 h)⟩⟩
  let uVal : Fin n → Vec K m := fun j => (Classical.choice (hchoose j)).val
  have huProp := fun j => (Classical.choice (hchoose j)).property
  rcases exists_mat_on_basis bN hbN uVal with ⟨F, hF⟩
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    rcases (hsp1 x).mp hx with ⟨c, rfl⟩
    rw [matVec_vsum]
    apply W1.vsum_mem; intro j
    rw [matVec_smul]
    apply W1.smul_mem
    have hlt : j.val < n := by omega
    have hbj : bN ⟨j.val, hlt⟩ = v1 j := by
      dsimp only [bN]
      exact (hpref2 ⟨j.val, by omega⟩).trans (hpref1 j)
    rw [← hbj, matVec_matAdd, matVec_mul, hF ⟨j.val, hlt⟩]
    exact (huProp ⟨j.val, hlt⟩).1 j.isLt
  · intro x hx
    rcases (hb2.2 x).mp hx with ⟨c, rfl⟩
    rw [matVec_vsum]
    apply W2.vsum_mem; intro j
    rw [matVec_smul]
    apply W2.smul_mem
    have hlt : j.val < n := by omega
    have hbj : bN ⟨j.val, hlt⟩ = v2 j := by
      dsimp only [bN]; exact hpref2 j
    rw [← hbj, matVec_matAdd, matVec_mul, hF ⟨j.val, hlt⟩]
    exact (huProp ⟨j.val, hlt⟩).2 j.isLt

theorem isABInv_iff_friend {n m : Nat} (A : Mat K n n) (B : Mat K n m) (W : Subspace K n) :
    IsABInv A B W ↔ ∃ F : Mat K m n, IsFriend A B F W := by
  constructor
  · intro hW
    rcases exists_common_friend A B (fun _ hx => hx) hW hW with ⟨F, hF, _⟩
    exact ⟨F, hF⟩
  · rintro ⟨F, hF⟩ x hx
    refine ⟨matVec (matAdd A (matMul B F)) x, matVec B (vneg (matVec F x)), hF x hx,
            ⟨vneg (matVec F x), rfl⟩, ?_⟩
    rw [matVec_matAdd, matVec_mul, vneg_eq_smul, matVec_smul, ← vneg_eq_smul,
        vadd_assoc, vadd_neg, vadd_zero]

theorem isABInv_bot {n m : Nat} (A : Mat K n n) (B : Mat K n m) : IsABInv A B (botSub n) := by
  intro x hx; rw [show x = vzero n from hx, matVec_zero]; exact (addSub _ _).zero_mem

theorem isABInv_top {n m : Nat} (A : Mat K n n) (B : Mat K n m) : IsABInv A B (topSub n) := by
  intro x _; exact ⟨matVec A x, vzero n, trivial, (imSub B).zero_mem, (vadd_zero _).symm⟩

theorem isABInv_add {n m : Nat} (A : Mat K n n) (B : Mat K n m) {U V : Subspace K n}
    (hU : IsABInv A B U) (hV : IsABInv A B V) : IsABInv A B (addSub U V) := by
  rintro x ⟨u, v, hu, hv, rfl⟩
  rw [matVec_add]
  rcases hU u hu with ⟨u', bu, hu', hbu, hequ⟩
  rcases hV v hv with ⟨v', bv, hv', hbv, heqv⟩
  refine ⟨vadd u' v', vadd bu bv, ⟨u', v', hu', hv', rfl⟩, (imSub B).add_mem hbu hbv, ?_⟩
  rw [hequ, heqv]
  funext i; dsimp only [vadd]
  rw [fadd_assoc, ← fadd_assoc (bu i), fadd_comm (bu i) (v' i), fadd_assoc (v' i), ← fadd_assoc]

/-! ### Invariant Subspace Algorithm (ISA) & Supremal `(A, B)`-Invariant Subspace `V*(K₀)` -/

def isaStep {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 W : Subspace K n) : Subspace K n :=
  interSub K0 (preimSub A (addSub W (imSub B)))

def isaIter {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) : Nat → Subspace K n
  | 0 => K0
  | t + 1 => isaStep A B K0 (isaIter A B K0 t)

def vStar {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) : Subspace K n :=
  isaIter A B K0 n

theorem isaStep_mono {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n)
    {U V : Subspace K n} (h : subLE U V) : subLE (isaStep A B K0 U) (isaStep A B K0 V) := by
  rintro x ⟨hxK, u, b, hu, hb, heq⟩
  exact ⟨hxK, u, b, h u hu, hb, heq⟩

theorem isaIter_antitone_step {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) (t : Nat) :
    subLE (isaIter A B K0 (t + 1)) (isaIter A B K0 t) := by
  induction t with
  | zero => intro x hx; exact hx.1
  | succ k ih => exact isaStep_mono A B K0 ih

theorem isaIter_le_K0 {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) (t : Nat) :
    subLE (isaIter A B K0 t) K0 := by
  induction t with
  | zero => intro x hx; exact hx
  | succ k _ => intro x hx; exact hx.1

theorem abInv_le_isaIter {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 V : Subspace K n)
    (hVK : subLE V K0) (hV : IsABInv A B V) (t : Nat) : subLE V (isaIter A B K0 t) := by
  induction t with
  | zero => exact hVK
  | succ k ih =>
    intro x hx
    refine ⟨hVK x hx, ?_⟩
    rcases hV x hx with ⟨w, b, hw, hb, heq⟩
    exact ⟨w, b, ih w hw, hb, heq⟩

theorem isaIter_fixed_of_step_eq {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n)
    {t : Nat} (heq : isaIter A B K0 (t + 1) = isaIter A B K0 t) :
    ∀ k, isaIter A B K0 (t + k) = isaIter A B K0 t := by
  intro k; induction k with
  | zero => rfl
  | succ j ih =>
    change isaStep A B K0 (isaIter A B K0 (t + j)) = isaIter A B K0 t
    rw [ih]; exact heq

theorem isaIter_stabilizes_by_n {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) :
    isaIter A B K0 (n + 1) = isaIter A B K0 n := by
  -- If no `t ≤ n` had `dimOf (isaIter (t+1)) = dimOf (isaIter t)`, dimensions would drop `n + 1` times from `≤ n`!
  have hex : ∃ t ≤ n, isaIter A B K0 (t + 1) = isaIter A B K0 t := by
    apply Classical.byContradiction; intro hnone
    have hdrop : ∀ t ≤ n + 1, dimOf (isaIter A B K0 t) + t ≤ dimOf K0 := by
      intro t; induction t with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih =>
        intro hk
        have hne : isaIter A B K0 (k + 1) ≠ isaIter A B K0 k := fun heq => hnone ⟨k, by omega, heq⟩
        have hlt : dimOf (isaIter A B K0 (k + 1)) < dimOf (isaIter A B K0 k) :=
          dimOf_strict_mono ⟨isaIter_antitone_step A B K0 k, hne⟩
        have hprev := ih (by omega)
        omega
    have hbad := hdrop (n + 1) (Nat.le_refl _)
    have hle := dimOf_le_n K0
    omega
  rcases hex with ⟨t, ht, heq⟩
  have h1 := isaIter_fixed_of_step_eq A B K0 heq (n - t)
  have h2 := isaIter_fixed_of_step_eq A B K0 heq (n + 1 - t)
  have heq1 : t + (n - t) = n := by omega
  have heq2 : t + (n + 1 - t) = n + 1 := by omega
  rw [heq1] at h1; rw [heq2] at h2
  rw [h1, h2]

theorem vStar_isABInv {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) :
    IsABInv A B (vStar A B K0) := by
  intro x hx
  have hfix := isaIter_stabilizes_by_n A B K0
  have hx' : (isaIter A B K0 (n + 1)).mem x := by rw [hfix]; exact hx
  exact hx'.2

theorem vStar_le {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) :
    subLE (vStar A B K0) K0 := isaIter_le_K0 A B K0 n

theorem le_vStar {n m : Nat} (A : Mat K n n) (B : Mat K n m) {K0 V : Subspace K n}
    (hVK : subLE V K0) (hV : IsABInv A B V) : subLE V (vStar A B K0) :=
  abInv_le_isaIter A B K0 V hVK hV n

theorem vStar_eq_self_iff {n m : Nat} (A : Mat K n n) (B : Mat K n m) (K0 : Subspace K n) :
    vStar A B K0 = K0 ↔ IsABInv A B K0 := by
  constructor
  · intro h; rw [← h]; exact vStar_isABInv A B K0
  · intro h
    apply Subspace.ext; intro x
    exact ⟨vStar_le A B K0 x, le_vStar A B (fun _ hx => hx) h x⟩

/-! ### Bounded Lattice Structure of `I(A, B)` and Lattice-Theoretic Properties -/

abbrev ABInvSub {n m : Nat} (A : Mat K n n) (B : Mat K n m) :=
  { W : Subspace K n // IsABInv A B W }

def abBot {n m : Nat} (A : Mat K n n) (B : Mat K n m) : ABInvSub A B := ⟨botSub n, isABInv_bot A B⟩
def abTop {n m : Nat} (A : Mat K n n) (B : Mat K n m) : ABInvSub A B := ⟨topSub n, isABInv_top A B⟩
def abLE {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) : Prop := subLE U.val V.val
def abLT {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) : Prop := subLT U.val V.val
def abJoin {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) : ABInvSub A B :=
  ⟨addSub U.val V.val, isABInv_add A B U.property V.property⟩
def abMeet {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) : ABInvSub A B :=
  ⟨vStar A B (interSub U.val V.val), vStar_isABInv A B _⟩

def abCover {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) : Prop :=
  abLT U V ∧ ∀ W : ABInvSub A B, abLE U W → abLE W V → W = U ∨ W = V

def abAtom {n m : Nat} {A : Mat K n n} {B : Mat K n m} (W : ABInvSub A B) : Prop :=
  abCover (abBot A B) W

/-- Lattice-theoretic predicates for `I(A, B)` (`06C10`). -/
def IsUpperSemimodular {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ U V : ABInvSub A B,
    abCover (abMeet U V) U → abCover (abMeet U V) V →
    abCover U (abJoin U V) ∧ abCover V (abJoin U V)

def IsLowerSemimodular {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ U V : ABInvSub A B,
    abCover U (abJoin U V) → abCover V (abJoin U V) →
    abCover (abMeet U V) U ∧ abCover (abMeet U V) V

def IsModular {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ X Y Z : ABInvSub A B, abLE X Z →
    abJoin X (abMeet Y Z) = abMeet (abJoin X Y) Z

def IsMaxChain {n m : Nat} {A : Mat K n n} {B : Mat K n m}
    (U V : ABInvSub A B) : {k : Nat} → (Fin (k + 1) → ABInvSub A B) → Prop
  | k, c =>
    c ⟨0, Nat.zero_lt_succ k⟩ = U ∧
    c ⟨k, Nat.lt_succ_self k⟩ = V ∧
    ∀ i : Fin k, abCover (c i.castSucc) (c i.succ)

def IsGraded {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ (k1 k2 : Nat) (c1 : Fin (k1 + 1) → ABInvSub A B) (c2 : Fin (k2 + 1) → ABInvSub A B),
    IsMaxChain (abBot A B) (abTop A B) c1 → IsMaxChain (abBot A B) (abTop A B) c2 → k1 = k2

def IsAtomistic {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ W : ABInvSub A B, ∀ U : ABInvSub A B,
    (∀ a : ABInvSub A B, abAtom a → abLE a W → abLE a U) → abLE W U

def IsGeometric {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  IsAtomistic A B ∧ IsUpperSemimodular A B

def AllCoversDimOne {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ U V : ABInvSub A B, abCover U V → dimOf V.val = dimOf U.val + 1

theorem abInvSub_ext {n m : Nat} {A : Mat K n n} {B : Mat K n m} {U V : ABInvSub A B}
    (h : U.val = V.val) : U = V := Subtype.ext h

theorem abJoin_spec {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) :
    abLE U (abJoin U V) ∧ abLE V (abJoin U V) ∧
    ∀ W : ABInvSub A B, abLE U W → abLE V W → abLE (abJoin U V) W := by
  refine ⟨fun x hx => ⟨x, vzero n, hx, V.val.zero_mem, (vadd_zero x).symm⟩,
          fun y hy => ⟨vzero n, y, U.val.zero_mem, hy, (vzero_add y).symm⟩,
          fun W hU hV x hx => ?_⟩
  rcases hx with ⟨u, v, hu, hv, rfl⟩
  exact W.val.add_mem (hU u hu) (hV v hv)

theorem abMeet_spec {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) :
    abLE (abMeet U V) U ∧ abLE (abMeet U V) V ∧
    ∀ W : ABInvSub A B, abLE W U → abLE W V → abLE W (abMeet U V) :=
  ⟨fun x hx => (vStar_le A B _ x hx).1,
   fun x hx => (vStar_le A B _ x hx).2,
   fun W hU hV => le_vStar A B (fun x hx => ⟨hU x hx, hV x hx⟩) W.property⟩

theorem abCover_of_dim_succ {n m : Nat} {A : Mat K n n} {B : Mat K n m} {U V : ABInvSub A B}
    (hle : abLE U V) (hd : dimOf V.val = dimOf U.val + 1) : abCover U V := by
  refine ⟨⟨hle, fun heq => by rw [heq] at hd; omega⟩, fun W hUW hWV => ?_⟩
  have h1 := dimOf_mono hUW
  have h2 := dimOf_mono hWV
  by_cases h : dimOf W.val = dimOf U.val
  · exact Or.inl (abInvSub_ext (eq_of_subLE_of_dimOf_eq hUW h.symm).symm)
  · have h3 : dimOf W.val = dimOf V.val := by omega
    exact Or.inr (abInvSub_ext (eq_of_subLE_of_dimOf_eq hWV h3))

/-- **Universal Dimension Submodularity**: `dim(U ∨ V) + dim(U ∧_I V) ≤ dim U + dim V`, with equality
if and only if `U ∩ V ∈ I(A, B)`. -/
theorem abInv_dim_submodular {n m : Nat} {A : Mat K n n} {B : Mat K n m} (U V : ABInvSub A B) :
    dimOf (abJoin U V).val + dimOf (abMeet U V).val ≤ dimOf U.val + dimOf V.val ∧
    (dimOf (abJoin U V).val + dimOf (abMeet U V).val = dimOf U.val + dimOf V.val ↔
      IsABInv A B (interSub U.val V.val)) := by
  have hg := grassmann_dim U.val V.val
  have hle : dimOf (vStar A B (interSub U.val V.val)) ≤ dimOf (interSub U.val V.val) :=
    dimOf_mono (vStar_le A B (interSub U.val V.val))
  dsimp only [abJoin, abMeet]
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hdeq : dimOf (vStar A B (interSub U.val V.val)) = dimOf (interSub U.val V.val) := by omega
    have hveq : vStar A B (interSub U.val V.val) = interSub U.val V.val :=
      eq_of_subLE_of_dimOf_eq (vStar_le A B _) hdeq
    exact (vStar_eq_self_iff A B _).mp hveq
  · intro hinv
    have hveq := (vStar_eq_self_iff A B _).mpr hinv
    rw [hveq]; exact hg

theorem abMaxChain_dim_sum {n m : Nat} {A : Mat K n n} {B : Mat K n m}
    (h1 : AllCoversDimOne A B) :
    ∀ {k : Nat} {U V : ABInvSub A B} (c : Fin (k + 1) → ABInvSub A B),
      IsMaxChain U V c → dimOf V.val = dimOf U.val + k := by
  intro k; induction k with
  | zero =>
    intro U V c ⟨hc0, hck, _⟩
    have heq : U = V := hc0.symm.trans hck
    subst heq; simp
  | succ t ih =>
    intro U V c ⟨hc0, hck, hcov⟩
    let c' : Fin (t + 1) → ABInvSub A B := fun i => c i.castSucc
    have hmc' : IsMaxChain U (c ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩) c' :=
      ⟨hc0, rfl, fun i => hcov i.castSucc⟩
    have hprev := ih c' hmc'
    have hlast := h1 _ _ (hcov ⟨t, Nat.lt_succ_self t⟩)
    have hsucc : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ = ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := rfl
    rw [hsucc, hck] at hlast
    have hstep : c (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc =
        c ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩ := rfl
    rw [hstep] at hlast
    omega

/-- **Birkhoff Dimension-1 Cover Criterion**: If every covering relation in `I(A, B)` jumps dimension
by `1`, then `I(A, B)` is BOTH upper semimodular AND graded of uniform height `n`. -/
theorem allCoversDimOne_implies_usm_and_graded {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (h1 : AllCoversDimOne A B) :
    IsUpperSemimodular A B ∧ IsGraded A B ∧
    (∀ k (c : Fin (k + 1) → ABInvSub A B), IsMaxChain (abBot A B) (abTop A B) c → k = n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V hU hV
    have hdU := h1 _ _ hU
    have hdV := h1 _ _ hV
    have hsub := (abInv_dim_submodular U V).1
    by_cases heq : U = V
    · subst heq
      -- Impossible since `abMeet U U = U` cannot strictly precede `U`!
      have hm : abMeet U U = U := abInvSub_ext (eq_of_subLE_of_dimOf_eq (abMeet_spec U U).1
        (Nat.le_antisymm (dimOf_mono (abMeet_spec U U).1)
                         (dimOf_mono ((abMeet_spec U U).2.2 U (fun _ h => h) (fun _ h => h)))))
      rw [hm] at hU; exact False.elim (hU.1.2 rfl)
    · have hU_lt : abLT U (abJoin U V) := by
        refine ⟨(abJoin_spec U V).1, fun h => heq ?_⟩
        have hVU : abLE V U := fun x hx => by rw [h]; exact (abJoin_spec U V).2.1 x hx
        exact (abInvSub_ext (eq_of_subLE_of_dimOf_eq hVU (by omega))).symm
      have hV_lt : abLT V (abJoin U V) := by
        refine ⟨(abJoin_spec U V).2.1, fun h => heq ?_⟩
        have hUV : abLE U V := fun x hx => by rw [h]; exact (abJoin_spec U V).1 x hx
        exact abInvSub_ext (eq_of_subLE_of_dimOf_eq hUV (by omega))
      have hdJ_geU : dimOf U.val + 1 ≤ dimOf (abJoin U V).val := dimOf_strict_mono hU_lt
      have hdJ_eq : dimOf (abJoin U V).val = dimOf U.val + 1 := by omega
      exact ⟨abCover_of_dim_succ (abJoin_spec U V).1 hdJ_eq,
             abCover_of_dim_succ (abJoin_spec U V).2.1 (by omega)⟩
  · intro k1 k2 c1 c2 hc1 hc2
    have h1' := abMaxChain_dim_sum h1 c1 hc1
    have h2' := abMaxChain_dim_sum h1 c2 hc2
    dsimp only [abTop, abBot] at h1' h2'
    rw [dimOf_top, dimOf_bot] at h1' h2'; omega
  · intro k c hc
    have h' := abMaxChain_dim_sum h1 c hc
    dsimp only [abTop, abBot] at h'
    rw [dimOf_top, dimOf_bot] at h'; omega

/-- **Main Theorem 1 (`abInv_friend_isa_lattice_and_dim_submodularity`)**:
Over any `Field K` and any linear pair `(A, B)`:
1. Grassmann's identity holds on all subspaces of `K^n`;
2. Every chain `W₁ ⊆ W₂` in `I(A, B)` has a common state-feedback friend `F`, and
   `W ∈ I(A, B) ↔ ∃ F, (A + BF) W ⊆ W`;
3. The finite-step ISA `V*(K₀) = isaIter A B K₀ n` is the unique supremal `(A, B)`-invariant
   subspace inside `K₀`, making `(I(A, B), ⊆)` a bounded lattice with join `+` and meet `V*(· ∩ ·)`;
4. Universal dimension submodularity `dim(U ∨ V) + dim(U ∧_I V) ≤ dim U + dim V` holds with equality
   iff `U ∩ V ∈ I(A, B)`;
5. `AllCoversDimOne A B` implies both upper semimodularity and uniform-height `n` gradedness. -/
theorem abInv_friend_isa_lattice_and_dim_submodularity {n m : Nat}
    (A : Mat K n n) (B : Mat K n m) :
    (∀ U V : Subspace K n, dimOf (addSub U V) + dimOf (interSub U V) = dimOf U + dimOf V) ∧
    (∀ W1 W2 : Subspace K n, subLE W1 W2 → IsABInv A B W1 → IsABInv A B W2 →
      ∃ F : Mat K m n, IsFriend A B F W1 ∧ IsFriend A B F W2) ∧
    (∀ W : Subspace K n, IsABInv A B W ↔ ∃ F : Mat K m n, IsFriend A B F W) ∧
    (∀ K0 : Subspace K n,
      IsABInv A B (vStar A B K0) ∧ subLE (vStar A B K0) K0 ∧
      ∀ V : Subspace K n, subLE V K0 → IsABInv A B V → subLE V (vStar A B K0)) ∧
    (∀ U V : ABInvSub A B,
      dimOf (abJoin U V).val + dimOf (abMeet U V).val ≤ dimOf U.val + dimOf V.val ∧
      (dimOf (abJoin U V).val + dimOf (abMeet U V).val = dimOf U.val + dimOf V.val ↔
        IsABInv A B (interSub U.val V.val))) ∧
    (AllCoversDimOne A B → IsUpperSemimodular A B ∧ IsGraded A B) :=
  ⟨fun U V => grassmann_dim U V,
   fun _ _ hle h1 h2 => exists_common_friend A B hle h1 h2,
   fun W => isABInv_iff_friend A B W,
   fun K0 => ⟨vStar_isABInv A B K0, vStar_le A B K0, fun _ h1 h2 => le_vStar A B h1 h2⟩,
   fun U V => abInv_dim_submodular U V,
   fun h1 => let h := allCoversDimOne_implies_usm_and_graded A B h1; ⟨h.1, h.2.1⟩⟩

/-!
================================================================================
SECTION 3: POLYNOMIALS OVER `Field K`, UNIVERSAL COVERING JUMP BOUND,
           BIRKHOFF SEMIMODULAR GRADING, AND THEOREM 2
================================================================================
-/

/-- Dense ascending-power polynomials `c_0 + c_1 t + ... + c_d t^d` over `K`. -/
abbrev Poly (K : Type) := List K

def polyAdd : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => fadd a b :: polyAdd p q

def polyNeg : Poly K → Poly K
  | [] => []
  | a :: p => fneg a :: polyNeg p

def polySub (p q : Poly K) : Poly K := polyAdd p (polyNeg q)

def polyScale (c : K) : Poly K → Poly K
  | [] => []
  | a :: p => fmul c a :: polyScale c p

def polyMul : Poly K → Poly K → Poly K
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (fzero :: polyMul p q)

/-- Horner evaluation `p(A) v` of a polynomial `p ∈ K[t]` on a matrix `A` and vector `v`. -/
def polyEvalMat {n : Nat} (A : Mat K n n) : Poly K → Vec K n → Vec K n
  | [], _ => vzero n
  | a :: p, v => vadd (vsmul a v) (polyEvalMat A p (matVec A v))

/-- Scalar evaluation `p(x)` of a polynomial `p ∈ K[t]` at `x ∈ K`. -/
def polyEvalScalar : Poly K → K → K
  | [], _ => fzero
  | a :: p, x => fadd a (fmul x (polyEvalScalar p x))

/-- Exact monic polynomial of degree `d` (`length = d + 1` and leading coefficient `1`). -/
def IsMonicDeg (p : Poly K) (d : Nat) : Prop :=
  p.length = d + 1 ∧ p.getLast? = some fone

/-- Exact degree `d` polynomial (`length = d + 1` and leading coefficient `≠ 0`). -/
def HasExactDeg (p : Poly K) (d : Nat) : Prop :=
  p.length = d + 1 ∧ ∃ c : K, c ≠ fzero ∧ p.getLast? = some c

/-- A monic polynomial `p` of degree `d ≥ 1` is irreducible iff it has no monic factorization
of degrees `d1, d2 ≥ 1`. -/
def IsMonicIrred (p : Poly K) (d : Nat) : Prop :=
  IsMonicDeg p d ∧ 1 ≤ d ∧
  ∀ (q h : Poly K) (d1 d2 : Nat),
    IsMonicDeg q d1 → IsMonicDeg h d2 → 1 ≤ d1 → 1 ≤ d2 → polyMul q h ≠ p

/-- Strip trailing zeros from a polynomial. -/
noncomputable def polyTrim : Poly K → Poly K
  | [] => []
  | a :: p =>
    let p' := polyTrim p
    match p' with
    | [] =>
      letI := Classical.propDecidable (a = fzero)
      if a = fzero then [] else [a]
    | _ => a :: p'

theorem polyEvalMat_add_vec {n : Nat} (A : Mat K n n) (p : Poly K) (x y : Vec K n) :
    polyEvalMat A p (vadd x y) = vadd (polyEvalMat A p x) (polyEvalMat A p y) := by
  induction p generalizing x y with
  | nil => exact (vzero_add _).symm
  | cons a p ih =>
    dsimp only [polyEvalMat]
    rw [vsmul_add, matVec_add, ih]
    funext i; dsimp only [vadd, vsmul]
    rw [fadd_assoc, ← fadd_assoc (fmul a (y i)), fadd_comm (fmul a (y i)), fadd_assoc, ← fadd_assoc]

theorem polyEvalMat_smul_vec {n : Nat} (A : Mat K n n) (p : Poly K) (c : K) (x : Vec K n) :
    polyEvalMat A p (vsmul c x) = vsmul c (polyEvalMat A p x) := by
  induction p generalizing x with
  | nil => exact (vsmul_zero c).symm
  | cons a p ih =>
    dsimp only [polyEvalMat]
    rw [matVec_smul, ih, vsmul_add, vsmul_smul, vsmul_smul, fmul_comm a c]

theorem polyEvalMat_zero_vec {n : Nat} (A : Mat K n n) (p : Poly K) :
    polyEvalMat A p (vzero n) = vzero n := by
  induction p with
  | nil => rfl
  | cons a p ih => dsimp only [polyEvalMat]; rw [vsmul_zero, matVec_zero, ih, vzero_add]

theorem polyEvalMat_matVec_comm {n : Nat} (A : Mat K n n) (p : Poly K) (x : Vec K n) :
    polyEvalMat A p (matVec A x) = matVec A (polyEvalMat A p x) := by
  induction p generalizing x with
  | nil => exact (matVec_zero A).symm
  | cons a p ih =>
    dsimp only [polyEvalMat]
    rw [matVec_add, matVec_smul, ih (matVec A x)]

theorem polyEvalMat_polyAdd {n : Nat} (A : Mat K n n) (p q : Poly K) (x : Vec K n) :
    polyEvalMat A (polyAdd p q) x = vadd (polyEvalMat A p x) (polyEvalMat A q x) := by
  induction p generalizing q x with
  | nil => dsimp only [polyAdd, polyEvalMat]; exact (vzero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => dsimp only [polyAdd, polyEvalMat]; exact (vadd_zero _).symm
    | cons b q =>
      dsimp only [polyAdd, polyEvalMat]
      rw [vadd_smul, ih q (matVec A x)]
      funext i; dsimp only [vadd, vsmul]
      rw [fadd_assoc, ← fadd_assoc (fmul b (x i)), fadd_comm (fmul b (x i)), fadd_assoc, ← fadd_assoc]

theorem polyEvalMat_polyNeg {n : Nat} (A : Mat K n n) (p : Poly K) (x : Vec K n) :
    polyEvalMat A (polyNeg p) x = vneg (polyEvalMat A p x) := by
  induction p generalizing x with
  | nil => funext i; exact fneg_zero.symm
  | cons a p ih =>
    dsimp only [polyNeg, polyEvalMat]
    rw [ih (matVec A x)]
    funext i; dsimp only [vadd, vsmul, vneg]
    rw [fneg_mul, fneg_add_distrib]

theorem polyEvalMat_polyScale {n : Nat} (A : Mat K n n) (c : K) (p : Poly K) (x : Vec K n) :
    polyEvalMat A (polyScale c p) x = vsmul c (polyEvalMat A p x) := by
  induction p generalizing x with
  | nil => exact (vsmul_zero c).symm
  | cons a p ih =>
    dsimp only [polyScale, polyEvalMat]
    rw [ih (matVec A x), vsmul_add, vsmul_smul]

theorem polyEvalMat_polyMul {n : Nat} (A : Mat K n n) (p q : Poly K) (x : Vec K n) :
    polyEvalMat A (polyMul p q) x = polyEvalMat A p (polyEvalMat A q x) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    dsimp only [polyMul, polyEvalMat]
    rw [polyEvalMat_polyAdd, polyEvalMat_polyScale]
    dsimp only [polyEvalMat]
    rw [vzero_smul, vzero_add, ih (matVec A x), polyEvalMat_matVec_comm]

theorem polyEvalMat_one {n : Nat} (A : Mat K n n) (x : Vec K n) :
    polyEvalMat A [fone] x = x := by
  dsimp only [polyEvalMat]; rw [vone_smul, vadd_zero]

theorem polyEvalMat_preserves_subspace {n : Nat} (A : Mat K n n) (W : Subspace K n)
    (hinv : ∀ x, W.mem x → W.mem (matVec A x)) (p : Poly K) :
    ∀ x, W.mem x → W.mem (polyEvalMat A p x) := by
  induction p with
  | nil => intro _ _; exact W.zero_mem
  | cons a p ih =>
    intro x hx
    dsimp only [polyEvalMat]
    exact W.add_mem (W.smul_mem a hx) (ih (matVec A x) (hinv x hx))

/-- Convert coefficient tuple `c : Fin k → K` into a polynomial of length `k` (or monic degree `k`). -/
def polyOfCoeffs : {k : Nat} → (Fin k → K) → Poly K
  | 0, _ => []
  | _ + 1, c => c ⟨0, Nat.zero_lt_succ _⟩ :: polyOfCoeffs (fun j => c j.succ)

theorem finSum_succ_head : ∀ {t : Nat} (f : Fin (t + 1) → K),
    finSum f = fadd (f ⟨0, Nat.zero_lt_succ t⟩) (finSum (fun j : Fin t => f j.succ)) := by
  intro t; induction t with
  | zero => intro f; simp only [finSum, fzero_add, fadd_zero]
  | succ s ih =>
    intro f
    have hstep : finSum f = fadd (finSum (fun j : Fin (s + 1) => f j.castSucc)) (f ⟨s + 1, Nat.lt_succ_self _⟩) := rfl
    rw [hstep, ih (fun j => f j.castSucc), fadd_assoc]; rfl

omit [Field K] in
theorem polyOfCoeffs_length {k : Nat} (c : Fin k → K) : (polyOfCoeffs c).length = k := by
  induction k with
  | zero => rfl
  | succ t ih => simp only [polyOfCoeffs, List.length_cons, ih]

theorem polyEvalMat_polyOfCoeffs {n : Nat} (A : Mat K n n) :
    ∀ {k : Nat} (c : Fin k → K) (x : Vec K n),
      polyEvalMat A (polyOfCoeffs c) x = vsum (fun j : Fin k => vsmul (c j) (matVec (matPow A j.val) x)) := by
  intro k; induction k with
  | zero => intro c x; funext i; rfl
  | succ t ih =>
    intro c x
    dsimp only [polyOfCoeffs, polyEvalMat]
    rw [ih (fun j => c j.succ) (matVec A x)]
    funext i; dsimp only [vsum, vsmul, vadd]
    rw [finSum_succ_head]
    congr 1
    · rw [show matVec (matPow A 0) x = x from matVec_id x]
    · apply finSum_congr; intro j
      have hpow : matVec (matPow A j.val) (matVec A x) = matVec (matPow A (j.val + 1)) x :=
        (matVec_mul (matPow A j.val) A x).symm
      rw [hpow]; rfl

theorem polyEvalMat_in_span {n : Nat} (A : Mat K n n) (p : Poly K) (x : Vec K n) :
    InSpan (fun j : Fin p.length => matVec (matPow A j.val) x) (polyEvalMat A p x) := by
  refine ⟨fun j => p.get j, ?_⟩
  have heq : polyOfCoeffs (fun j : Fin p.length => p.get j) = p := by
    induction p with
    | nil => rfl
    | cons a p' ih =>
      simp only [List.length_cons, polyOfCoeffs, List.get_eq_getElem, List.getElem_cons_zero]
      exact congrArg (List.cons a) ih
  rw [← polyEvalMat_polyOfCoeffs, heq]

/-- Monic polynomial `t^d - ∑_{j < d} c_j t^j`. -/
def monicPolyFromSub {d : Nat} (c : Fin d → K) : Poly K :=
  polyOfCoeffs (fun j : Fin d => fneg (c j)) ++ [fone]

theorem list_getLast?_append_singleton {α : Type} (l : List α) (x : α) :
    (l ++ [x]).getLast? = some x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l' => simp only [List.cons_append]; rw [List.getLast?_cons_cons]; exact ih

theorem monicPolyFromSub_isMonicDeg {d : Nat} (c : Fin d → K) :
    IsMonicDeg (monicPolyFromSub c) d := by
  dsimp only [IsMonicDeg, monicPolyFromSub]
  constructor
  · rw [List.length_append, polyOfCoeffs_length]; rfl
  · exact list_getLast?_append_singleton _ fone

theorem polyEvalMat_append_monic {n : Nat} (A : Mat K n n) (p : Poly K) (x : Vec K n) :
    polyEvalMat A (p ++ [fone]) x = vadd (polyEvalMat A p x) (matVec (matPow A p.length) x) := by
  induction p generalizing x with
  | nil =>
    dsimp only [List.nil_append, List.length_nil, polyEvalMat]
    rw [vone_smul, vadd_zero, vzero_add, matPow, matVec_id]
  | cons a p ih =>
    dsimp only [List.cons_append, List.length_cons, polyEvalMat]
    rw [ih (matVec A x), vadd_assoc]
    congr 2
    exact (matVec_mul (matPow A p.length) A x).symm

theorem polyEvalMat_monicPolyFromSub {n : Nat} (A : Mat K n n) {d : Nat} (c : Fin d → K) (x : Vec K n) :
    polyEvalMat A (monicPolyFromSub c) x =
    vsub (matVec (matPow A d) x) (vsum (fun j : Fin d => vsmul (c j) (matVec (matPow A j.val) x))) := by
  dsimp only [monicPolyFromSub]
  rw [polyEvalMat_append_monic, polyOfCoeffs_length, polyEvalMat_polyOfCoeffs, vadd_comm]
  funext i; dsimp only [vsub, vadd, vneg, vsum, vsmul]
  rw [← finSum_neg (fun j : Fin d => fmul (c j) (matVec (matPow A j.val) x i))]
  congr 1; apply finSum_congr; intro j; exact fneg_mul _ _

theorem polyTrim_eval {n : Nat} (A : Mat K n n) (p : Poly K) (x : Vec K n) :
    polyEvalMat A (polyTrim p) x = polyEvalMat A p x := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    dsimp only [polyTrim]
    cases htr : polyTrim p with
    | nil =>
      have hp0 : polyEvalMat A p (matVec A x) = vzero n := by rw [← ih (matVec A x), htr]; rfl
      by_cases ha : a = fzero
      · subst ha
        simp only [↓reduceIte, polyEvalMat, vzero_smul, hp0, vzero_add]
      · simp only [ha, ↓reduceIte, polyEvalMat, hp0, vadd_zero]
    | cons b q =>
      change vadd (vsmul a x) (polyEvalMat A (b :: q) (matVec A x)) =
             vadd (vsmul a x) (polyEvalMat A p (matVec A x))
      rw [← htr, ih (matVec A x)]

theorem polyTrim_length_le (p : Poly K) : (polyTrim p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons a p ih =>
    dsimp only [polyTrim]
    cases htr : polyTrim p with
    | nil =>
      by_cases ha : a = fzero
      · simp only [ha, ↓reduceIte, List.length_nil]; exact Nat.zero_le _
      · simp only [ha, ↓reduceIte, List.length_cons, List.length_nil]; omega
    | cons b q =>
      rw [htr] at ih
      simp only [List.length_cons] at ih ⊢; omega

theorem polyTrim_last_ne_zero (p : Poly K) :
    polyTrim p = [] ∨ ∃ c : K, c ≠ fzero ∧ (polyTrim p).getLast? = some c := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    dsimp only [polyTrim]
    cases htr : polyTrim p with
    | nil =>
      by_cases ha : a = fzero
      · left; simp only [ha, ↓reduceIte]
      · right; simp only [ha, ↓reduceIte]; exact ⟨a, ha, rfl⟩
    | cons b q =>
      rw [htr] at ih
      rcases ih with hnil | ⟨c, hc, hlast⟩
      · cases hnil
      · right; refine ⟨c, hc, ?_⟩
        rw [List.getLast?_cons_cons]; exact hlast

theorem polyScale_length (c : K) (p : Poly K) : (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [polyScale, List.length_cons, ih]

theorem polyScale_getLast? (c : K) (p : Poly K) :
    (polyScale c p).getLast? = p.getLast?.map (fmul c) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b q =>
      dsimp only [polyScale]
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact ih

theorem polyAdd_length_le (p q : Poly K) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q =>
      simp only [polyAdd, List.length_cons]
      have h := ih q; omega

theorem polyMul_length_le (p q : Poly K) :
    p ≠ [] → q ≠ [] → (polyMul p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => intro h; exact False.elim (h rfl)
  | cons a p ih =>
    intro _ hq
    have hqpos : 1 ≤ q.length := by cases q; exact False.elim (hq rfl); simp
    cases p with
    | nil =>
      dsimp only [polyMul]
      have hle := polyAdd_length_le (polyScale a q) [fzero]
      rw [polyScale_length] at hle
      simp only [List.length_cons, List.length_nil] at hle ⊢; omega
    | cons b p' =>
      change (polyAdd (polyScale a q) (fzero :: polyMul (b :: p') q)).length ≤ (a :: b :: p').length + q.length - 1
      have hle := polyAdd_length_le (polyScale a q) (fzero :: polyMul (b :: p') q)
      rw [polyScale_length, List.length_cons] at hle
      have hih := ih (by simp) hq
      simp only [List.length_cons] at hih ⊢; omega

def polyShiftPow : Nat → Poly K → Poly K
  | 0, p => p
  | k + 1, p => fzero :: polyShiftPow k p

theorem polyEvalMat_polyShiftPow {n : Nat} (A : Mat K n n) (k : Nat) (p : Poly K) (x : Vec K n) :
    polyEvalMat A (polyShiftPow k p) x = polyEvalMat A p (matVec (matPow A k) x) := by
  induction k generalizing x with
  | zero => simp only [polyShiftPow, matPow, matVec_id]
  | succ t ih =>
    dsimp only [polyShiftPow, polyEvalMat]
    rw [vzero_smul, vzero_add, ih (matVec A x)]
    rw [← matVec_mul (matPow A t) A x]; rfl

theorem polyShiftPow_length (k : Nat) (p : Poly K) : (polyShiftPow k p).length = k + p.length := by
  induction k with
  | zero => simp [polyShiftPow]
  | succ t ih => simp only [polyShiftPow, List.length_cons, ih]; omega

theorem polyShiftPow_getLast? (k : Nat) {p : Poly K} (hp : p ≠ []) :
    (polyShiftPow k p).getLast? = p.getLast? := by
  induction k with
  | zero => rfl
  | succ t ih =>
    dsimp only [polyShiftPow]
    have hne : polyShiftPow t p ≠ [] := by
      intro h; have := congrArg List.length h; rw [polyShiftPow_length] at this
      cases p; exact hp rfl; simp at this
    cases hs : polyShiftPow t p with
    | nil => exact False.elim (hne hs)
    | cons a q => rw [List.getLast?_cons_cons, ← hs, ih]

theorem polySub_length_eq : ∀ (p q : Poly K), p.length = q.length → (polySub p q).length = p.length := by
  intro p; induction p with
  | nil => intro q h; cases q; rfl; simp at h
  | cons a p ih =>
    intro q h; cases q with
    | nil => simp at h
    | cons b q => simp only [polySub, polyNeg, polyAdd, List.length_cons] at h ⊢; congr 1; exact ih q (by omega)

theorem polySub_getLast?_zero : ∀ (p q : Poly K) (c : K),
    p.length = q.length → p ≠ [] → p.getLast? = some c → q.getLast? = some c →
    (polySub p q).getLast? = some fzero := by
  intro p; induction p with
  | nil => intro _ _ _ h; exact False.elim (h rfl)
  | cons a p ih =>
    intro q c hlen _ hp hq
    cases q with
    | nil => simp at hlen
    | cons b q =>
      cases p with
      | nil =>
        cases q with
        | nil =>
          have ha : a = c := Option.some.inj hp
          have hb : b = c := Option.some.inj hq
          subst ha; subst hb
          dsimp only [polySub, polyNeg, polyAdd, List.getLast?]; rw [fadd_neg]; rfl
        | cons _ _ => simp at hlen
      | cons a' p' =>
        cases q with
        | nil => simp at hlen
        | cons b' q' =>
          dsimp only [polySub, polyNeg, polyAdd]
          rw [List.getLast?_cons_cons]
          have hlen' : (a' :: p').length = (b' :: q').length := by
            have := Nat.succ.inj hlen; exact this
          apply ih (b' :: q') c hlen' (by simp)
          · rw [List.getLast?_cons_cons] at hp; exact hp
          · rw [List.getLast?_cons_cons] at hq; exact hq

theorem polyAdd_cancel_last {p q : Poly K} {c : K} (hlen : p.length = q.length) (hne : p ≠ [])
    (hp : p.getLast? = some c) (hq : q.getLast? = some c) :
    (polyTrim (polySub p q)).length < p.length := by
  have hsub_len := polySub_length_eq p q hlen
  have hlast0 := polySub_getLast?_zero p q c hlen hne hp hq
  have hshrink : ∀ l : Poly K, l ≠ [] → l.getLast? = some fzero → (polyTrim l).length < l.length := by
    intro l; induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons a l ih =>
      intro _ hl
      cases l with
      | nil =>
        have ha : a = fzero := Option.some.inj hl
        subst ha; dsimp only [polyTrim]; simp
      | cons b l' =>
        rw [List.getLast?_cons_cons] at hl
        have hih := ih (by simp) hl
        have hstep : polyTrim (a :: b :: l') = match polyTrim (b :: l') with
            | [] => letI := Classical.propDecidable (a = fzero); if a = fzero then [] else [a]
            | _ => a :: polyTrim (b :: l') := rfl
        rw [hstep]
        cases htr : polyTrim (b :: l') with
        | nil =>
          by_cases ha : a = fzero
          · simp only [ha, ↓reduceIte, List.length_nil, List.length_cons]; omega
          · simp only [ha, ↓reduceIte, List.length_cons, List.length_nil]; omega
        | cons c' q' =>
          rw [htr] at hih; simp only [List.length_cons] at hih ⊢; omega
  have hne_sub : polySub p q ≠ [] := by
    intro h; have := congrArg List.length h; rw [hsub_len] at this
    cases p; exact hne rfl; simp at this
  have hlt := hshrink (polySub p q) hne_sub hlast0
  omega

/-- Coefficient of `t^i` in `p : Poly K` (padded with `0` beyond `p.length`). -/
def polyCoeff : Poly K → Nat → K
  | [], _ => fzero
  | a :: _, 0 => a
  | _ :: p, i + 1 => polyCoeff p i

theorem polyCoeff_ge_length {p : Poly K} {i : Nat} (h : p.length ≤ i) : polyCoeff p i = fzero := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    cases i with
    | zero => simp at h
    | succ j => exact ih (by simp at h; omega)

theorem polyCoeff_last {p : Poly K} {c : K} (h : p.getLast? = some c) :
    polyCoeff p (p.length - 1) = c := by
  induction p with
  | nil => cases h
  | cons a p ih =>
    cases p with
    | nil => exact Option.some.inj h
    | cons b q =>
      rw [List.getLast?_cons_cons] at h
      have hih := ih h
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      exact hih

theorem polyCoeff_polyAdd (p q : Poly K) (i : Nat) :
    polyCoeff (polyAdd p q) i = fadd (polyCoeff p i) (polyCoeff q i) := by
  induction p generalizing q i with
  | nil => exact (fzero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => exact (fadd_zero _).symm
    | cons b q =>
      cases i with
      | zero => rfl
      | succ j => exact ih q j

theorem polyCoeff_polyNeg (p : Poly K) (i : Nat) :
    polyCoeff (polyNeg p) i = fneg (polyCoeff p i) := by
  induction p generalizing i with
  | nil => exact fneg_zero.symm
  | cons a p ih => cases i with | zero => rfl | succ j => exact ih j

theorem polyCoeff_polyScale (c : K) (p : Poly K) (i : Nat) :
    polyCoeff (polyScale c p) i = fmul c (polyCoeff p i) := by
  induction p generalizing i with
  | nil => exact (fmul_zero c).symm
  | cons a p ih => cases i with | zero => rfl | succ j => exact ih j

theorem polyCoeff_polyShiftPow (k : Nat) (p : Poly K) (i : Nat) :
    polyCoeff (polyShiftPow k p) i = if i < k then fzero else polyCoeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [polyShiftPow]
  | succ t ih =>
    cases i with
    | zero => simp [polyShiftPow, polyCoeff]
    | succ j =>
      dsimp only [polyShiftPow, polyCoeff]
      rw [ih j]
      by_cases h : j < t
      · have h1 : j + 1 < t + 1 := by omega
        simp only [h, h1, ↓reduceIte]
      · have h1 : ¬ (j + 1 < t + 1) := by omega
        simp only [h, h1, ↓reduceIte, Nat.succ_sub_succ_eq_sub]

theorem polyCoeff_polyTrim (p : Poly K) (i : Nat) :
    polyCoeff (polyTrim p) i = polyCoeff p i := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    dsimp only [polyTrim]
    cases htr : polyTrim p with
    | nil =>
      have hp0 : ∀ j, polyCoeff p j = fzero := fun j => by rw [← ih j, htr]; rfl
      by_cases ha : a = fzero
      · subst ha; simp only [↓reduceIte]
        cases i with | zero => rfl | succ j => exact (hp0 j).symm
      · simp only [ha, ↓reduceIte]
        cases i with | zero => rfl | succ j => exact (hp0 j).symm
    | cons b q =>
      cases i with
      | zero => rfl
      | succ j => dsimp only [polyCoeff]; rw [← htr, ih j]

theorem poly_eq_of_len_and_coeff {p q : Poly K} (hlen : p.length = q.length)
    (hcoeff : ∀ i, polyCoeff p i = polyCoeff q i) : p = q := by
  induction p generalizing q with
  | nil => cases q; rfl; simp at hlen
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have hab : a = b := hcoeff 0
      subst hab
      congr 1; apply ih (by simp at hlen; omega) (fun i => hcoeff (i + 1))

theorem polyTrim_eq_of_coeff {p q : Poly K} (h : ∀ i, polyCoeff p i = polyCoeff q i) :
    polyTrim p = polyTrim q := by
  have h1 : ∀ i, polyCoeff (polyTrim p) i = polyCoeff (polyTrim q) i := fun i => by
    rw [polyCoeff_polyTrim, polyCoeff_polyTrim, h i]
  have hlen : (polyTrim p).length = (polyTrim q).length := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      rcases polyTrim_last_ne_zero p with hnil | ⟨c, hc, hlast⟩
      · rw [hnil] at hgt; simp at hgt
      · have hcp := polyCoeff_last hlast
        have hcq : polyCoeff (polyTrim q) ((polyTrim p).length - 1) = fzero :=
          polyCoeff_ge_length (by omega)
        rw [h1] at hcp; exact hc (hcp.symm.trans hcq)
    · apply Classical.byContradiction; intro hgt
      rcases polyTrim_last_ne_zero q with hnil | ⟨c, hc, hlast⟩
      · rw [hnil] at hgt; simp at hgt
      · have hcq := polyCoeff_last hlast
        have hcp : polyCoeff (polyTrim p) ((polyTrim q).length - 1) = fzero :=
          polyCoeff_ge_length (by omega)
        rw [← h1] at hcq; exact hc (hcq.symm.trans hcp)
  exact poly_eq_of_len_and_coeff hlen h1

/-- Convolution formula for `polyCoeff (polyMul p q) i`. -/
theorem polyCoeff_polyMul (p q : Poly K) (i : Nat) :
    polyCoeff (polyMul p q) i =
    finSum (fun j : Fin (i + 1) => fmul (polyCoeff p j.val) (polyCoeff q (i - j.val))) := by
  induction p generalizing i with
  | nil =>
    dsimp only [polyMul, polyCoeff]
    rw [finSum_congr (fun j => fzero_mul _), finSum_zero]
  | cons a p ih =>
    dsimp only [polyMul]
    rw [polyCoeff_polyAdd, polyCoeff_polyScale]
    cases i with
    | zero =>
      dsimp only [polyCoeff, finSum]
      rw [fadd_zero, fzero_add]
    | succ m =>
      dsimp only [polyCoeff]
      rw [ih m, finSum_succ_head (fun j : Fin (m + 2) => fmul (polyCoeff (a :: p) j.val) (polyCoeff q (m + 1 - j.val)))]
      congr 1
      apply finSum_congr; intro j
      simp only [Fin.val_succ, polyCoeff, Nat.succ_sub_succ_eq_sub]

theorem polyMul_monic {p q : Poly K} {dp dq : Nat} (hp : IsMonicDeg p dp) (hq : IsMonicDeg q dq) :
    IsMonicDeg (polyTrim (polyMul p q)) (dp + dq) := by
  have hp_gt : ∀ j, dp < j → polyCoeff p j = fzero := fun j hj => polyCoeff_ge_length (by rw [hp.1]; omega)
  have hq_gt : ∀ j, dq < j → polyCoeff q j = fzero := fun j hj => polyCoeff_ge_length (by rw [hq.1]; omega)
  have hp_top : polyCoeff p dp = fone := by have := polyCoeff_last hp.2; rw [hp.1] at this; exact this
  have hq_top : polyCoeff q dq = fone := by have := polyCoeff_last hq.2; rw [hq.1] at this; exact this
  have htop : polyCoeff (polyMul p q) (dp + dq) = fone := by
    rw [polyCoeff_polyMul]
    have hsingle : ∀ j : Fin (dp + dq + 1),
        fmul (polyCoeff p j.val) (polyCoeff q (dp + dq - j.val)) =
        if j = ⟨dp, by omega⟩ then fone else fzero := fun j => by
      by_cases hj : j = ⟨dp, by omega⟩
      · subst hj; simp only [↓reduceIte, Nat.add_sub_cancel_left, hp_top, hq_top, fmul_one]
      · have hne : j.val ≠ dp := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceIte]
        by_cases hlt : j.val < dp
        · rw [hq_gt (dp + dq - j.val) (by omega), fmul_zero]
        · rw [hp_gt j.val (by omega), fzero_mul]
    rw [finSum_congr hsingle, finSum_single]
  have hzero_gt : ∀ i, dp + dq < i → polyCoeff (polyMul p q) i = fzero := fun i hi => by
    rw [polyCoeff_polyMul]
    have hz : ∀ j : Fin (i + 1), fmul (polyCoeff p j.val) (polyCoeff q (i - j.val)) = fzero := fun j => by
      by_cases hle : j.val ≤ dp
      · rw [hq_gt (i - j.val) (by omega), fmul_zero]
      · rw [hp_gt j.val (by omega), fzero_mul]
    rw [finSum_congr hz, finSum_zero]
  -- Now deduce `(polyTrim (polyMul p q)).length = dp + dq + 1` and `getLast? = some fone`!
  have hlen : (polyTrim (polyMul p q)).length = dp + dq + 1 := by
    apply Nat.le_antisymm
    · apply Classical.byContradiction; intro hgt
      rcases polyTrim_last_ne_zero (polyMul p q) with hnil | ⟨c, hc, hlast⟩
      · rw [hnil] at hgt; simp at hgt
      · have hc1 := polyCoeff_last hlast
        rw [polyCoeff_polyTrim] at hc1
        rw [hzero_gt _ (by omega)] at hc1
        exact hc hc1.symm
    · apply Classical.byContradiction; intro hlt
      have h0 : polyCoeff (polyTrim (polyMul p q)) (dp + dq) = fzero := polyCoeff_ge_length (by omega)
      rw [polyCoeff_polyTrim, htop] at h0
      exact fzero_ne_one h0.symm
  refine ⟨hlen, ?_⟩
  rcases polyTrim_last_ne_zero (polyMul p q) with hnil | ⟨c, _, hlast⟩
  · rw [hnil] at hlen; simp at hlen
  · have hc1 := polyCoeff_last hlast
    rw [hlen, Nat.add_sub_cancel, polyCoeff_polyTrim, htop] at hc1
    rw [hlast, hc1]

theorem polyTrim_of_hasExactDeg {p : Poly K} {d : Nat} (hp : HasExactDeg p d) : polyTrim p = p := by
  have hlen : (polyTrim p).length = p.length := by
    apply Nat.le_antisymm (polyTrim_length_le p)
    apply Classical.byContradiction; intro hlt
    rcases hp with ⟨hplen, c, hc, hlast⟩
    have hc1 := polyCoeff_last hlast
    have hc2 : polyCoeff (polyTrim p) (p.length - 1) = fzero := polyCoeff_ge_length (by omega)
    rw [polyCoeff_polyTrim] at hc2
    exact hc (hc1.symm.trans hc2)
  exact poly_eq_of_len_and_coeff hlen (polyCoeff_polyTrim p)

theorem polyTrim_of_monic {p : Poly K} {d : Nat} (hp : IsMonicDeg p d) : polyTrim p = p :=
  polyTrim_of_hasExactDeg ⟨hp.1, fone, fzero_ne_one.symm, hp.2⟩

/-- **Polynomial Euclidean Division** in `K[t]` (exact up to `polyTrim`, AND on `polyEvalMat`)! -/
theorem poly_euclidean_div {b : Poly K} {db : Nat} (hb : HasExactDeg b db) :
    ∀ (L : Nat) (a : Poly K), a.length ≤ L →
      ∃ quo rem : Poly K,
        rem = polyTrim rem ∧ rem.length ≤ db ∧
        polyTrim a = polyTrim (polyAdd (polyMul quo b) rem) := by
  intro L; induction L with
  | zero =>
    intro a hL
    have ha : a = [] := by cases a; rfl; simp at hL
    subst ha
    exact ⟨[], [], rfl, Nat.zero_le db, rfl⟩
  | succ l ih =>
    intro a hL
    let a0 := polyTrim a
    have ha0_len : a0.length ≤ l + 1 := Nat.le_trans (polyTrim_length_le a) hL
    by_cases hlt : a0.length ≤ db
    · refine ⟨[], a0, ?_, hlt, ?_⟩
      · exact polyTrim_eq_of_coeff (fun i => (polyCoeff_polyTrim a i).symm)
      · exact polyTrim_eq_of_coeff (fun i => by dsimp only [polyMul, polyAdd, a0]; rw [polyCoeff_polyTrim])
    · rcases polyTrim_last_ne_zero a with hnil | ⟨ca, hca, hlast_a⟩
      · have : a0.length = 0 := by dsimp only [a0]; rw [hnil]; rfl
        omega
      · rcases hb with ⟨hblen, cb, hcb, hlast_b⟩
        let k := a0.length - (db + 1)
        let coeff := fmul ca (finv cb)
        let term : Poly K := polyScale coeff (polyShiftPow k b)
        let qStep : Poly K := polyShiftPow k [coeff]
        have hterm_len : term.length = a0.length := by
          dsimp only [term]; rw [polyScale_length, polyShiftPow_length, hblen]; omega
        have hb_ne : b ≠ [] := by intro h; rw [h] at hblen; simp at hblen
        have hterm_last : term.getLast? = some ca := by
          dsimp only [term]
          rw [polyScale_getLast?, polyShiftPow_getLast? k hb_ne, hlast_b]
          simp only [Option.map_some, coeff, fmul_assoc, finv_mul hcb, fmul_one]
        have ha0_ne : a0 ≠ [] := by intro h; rw [h] at hlt; simp at hlt
        have hrem_lt : (polyTrim (polySub a0 term)).length < a0.length :=
          polyAdd_cancel_last hterm_len.symm ha0_ne hlast_a hterm_last
        rcases ih (polyTrim (polySub a0 term)) (by omega) with ⟨q', r', hr_trim, hr_len, hr_eq⟩
        refine ⟨polyAdd qStep q', r', hr_trim, hr_len, ?_⟩
        apply polyTrim_eq_of_coeff; intro i
        have hqStep_coeff : ∀ j, polyCoeff (polyMul qStep b) j = polyCoeff term j := fun j => by
          rw [polyCoeff_polyMul]
          dsimp only [qStep, term]
          rw [polyCoeff_polyScale, polyCoeff_polyShiftPow]
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceIte, fmul_zero]
            have hz : ∀ t : Fin (j + 1), fmul (polyCoeff (polyShiftPow k [coeff]) t.val) (polyCoeff b (j - t.val)) = fzero := fun t => by
              rw [polyCoeff_polyShiftPow]
              have htk : t.val < k := by have := t.isLt; omega
              simp only [htk, ↓reduceIte, fzero_mul]
            rw [finSum_congr hz, finSum_zero]
          · simp only [hjk, ↓reduceIte]
            have hsingle : ∀ t : Fin (j + 1),
                fmul (polyCoeff (polyShiftPow k [coeff]) t.val) (polyCoeff b (j - t.val)) =
                if t = ⟨k, by omega⟩ then fmul coeff (polyCoeff b (j - k)) else fzero := fun t => by
              rw [polyCoeff_polyShiftPow]
              by_cases ht : t = ⟨k, by omega⟩
              · subst ht; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, polyCoeff]
              · have hne : t.val ≠ k := fun h => ht (Fin.ext h)
                simp only [ht, ↓reduceIte]
                by_cases htk : t.val < k
                · simp only [htk, ↓reduceIte, fzero_mul]
                · simp only [htk, ↓reduceIte]
                  have hpos : t.val - k ≥ 1 := by omega
                  have hz : polyCoeff [coeff] (t.val - k) = fzero := polyCoeff_ge_length (by simp; omega)
                  rw [hz, fzero_mul]
            rw [finSum_congr hsingle, finSum_single]
        have hmul_add_coeff : polyCoeff (polyMul (polyAdd qStep q') b) i =
            fadd (polyCoeff (polyMul qStep b) i) (polyCoeff (polyMul q' b) i) := by
          rw [polyCoeff_polyMul, polyCoeff_polyMul, polyCoeff_polyMul, ← finSum_add]
          apply finSum_congr; intro t; rw [polyCoeff_polyAdd, fadd_mul]
        have hr_c : polyCoeff (polySub a0 term) i = polyCoeff (polyAdd (polyMul q' b) r') i := by
          have := congrArg (fun l => polyCoeff l i) hr_eq
          rw [polyCoeff_polyTrim, polyCoeff_polyTrim, polyCoeff_polyTrim] at this
          exact this
        rw [polyCoeff_polyAdd, hmul_add_coeff, hqStep_coeff, fadd_assoc, ← polyCoeff_polyAdd, ← hr_c]
        dsimp only [polySub, a0]
        rw [polyCoeff_polyAdd, polyCoeff_polyNeg, polyCoeff_polyTrim,
            fadd_comm (polyCoeff a i), ← fadd_assoc, fadd_neg, fzero_add]

theorem polyEvalMat_eq_of_trim {n : Nat} (A : Mat K n n) {p q : Poly K}
    (h : polyTrim p = polyTrim q) (x : Vec K n) :
    polyEvalMat A p x = polyEvalMat A q x := by
  rw [← polyTrim_eval A p x, h, polyTrim_eval]

/-- Any factorization `polyTrim (polyMul a b) = p` of a monic irreducible `p` forces either
`a` or `b` to have degree `0` (`length = 1`)! -/
theorem irred_factor_deg_zero {p : Poly K} {d : Nat} (hp : IsMonicIrred p d)
    {a b : Poly K} (ha : a = polyTrim a) (hb : b = polyTrim b)
    (hmul : polyTrim (polyMul a b) = p) : a.length = 1 ∨ b.length = 1 := by
  have hane : a ≠ [] := by
    intro h; subst h; dsimp only [polyMul, polyTrim] at hmul
    have := congrArg List.length hmul; rw [hp.1.1] at this; simp at this
  have hbne : b ≠ [] := by
    intro h; subst h
    have h0 : ∀ i, polyCoeff (polyMul a []) i = polyCoeff ([] : Poly K) i := fun i => by
      rw [polyCoeff_polyMul]; dsimp only [polyCoeff]
      rw [finSum_congr (fun _ => fmul_zero _), finSum_zero]
    have ht : polyTrim (polyMul a []) = [] := polyTrim_eq_of_coeff h0
    rw [ht] at hmul; have := congrArg List.length hmul; rw [hp.1.1] at this; simp at this
  rcases polyTrim_last_ne_zero a with hnil | ⟨ca, hca, hlast_a⟩
  · rw [← ha] at hnil; exact False.elim (hane hnil)
  rcases polyTrim_last_ne_zero b with hnil | ⟨cb, hcb, hlast_b⟩
  · rw [← hb] at hnil; exact False.elim (hbne hnil)
  rw [← ha] at hlast_a; rw [← hb] at hlast_b
  by_cases ha1 : a.length = 1
  · exact Or.inl ha1
  by_cases hb1 : b.length = 1
  · exact Or.inr hb1
  exfalso
  have hda : 1 ≤ a.length - 1 := by
    cases a with | nil => exact False.elim (hane rfl) | cons _ xs => cases xs with | nil => exact False.elim (ha1 rfl) | cons _ _ => simp
  have hdb : 1 ≤ b.length - 1 := by
    cases b with | nil => exact False.elim (hbne rfl) | cons _ xs => cases xs with | nil => exact False.elim (hb1 rfl) | cons _ _ => simp
  let aM : Poly K := polyScale (finv ca) a
  let bM : Poly K := polyScale (finv cb) b
  have haM : IsMonicDeg aM (a.length - 1) := by
    refine ⟨by rw [polyScale_length]; cases a; exact False.elim (hane rfl); simp, ?_⟩
    rw [polyScale_getLast?, hlast_a]; simp [finv_mul hca]
  have hbM : IsMonicDeg bM (b.length - 1) := by
    refine ⟨by rw [polyScale_length]; cases b; exact False.elim (hbne rfl); simp, ?_⟩
    rw [polyScale_getLast?, hlast_b]; simp [finv_mul hcb]
  have hmulM_monic := polyMul_monic haM hbM
  have hsc : ∀ i, polyCoeff (polyMul aM bM) i = fmul (fmul (finv ca) (finv cb)) (polyCoeff (polyMul a b) i) := fun i => by
    rw [polyCoeff_polyMul, polyCoeff_polyMul, ← finSum_mul_left]
    apply finSum_congr; intro j
    rw [polyCoeff_polyScale, polyCoeff_polyScale]
    rw [fmul_assoc (finv ca) (polyCoeff a j.val), ← fmul_assoc (polyCoeff a j.val) (finv cb),
        fmul_comm (polyCoeff a j.val) (finv cb), fmul_assoc (finv cb), ← fmul_assoc (finv ca)]
  have hprod_eq_c : polyTrim (polyMul aM bM) = polyTrim (polyScale (fmul (finv ca) (finv cb)) p) := by
    apply polyTrim_eq_of_coeff; intro i
    rw [hsc i, polyCoeff_polyScale, ← hmul, polyCoeff_polyTrim]
  have hsc_ne : fmul (finv ca) (finv cb) ≠ fzero := by
    intro hz
    rcases fmul_eq_zero_iff.mp hz with h1 | h2
    · have := fmul_inv hca; rw [h1, fmul_zero] at this; exact fzero_ne_one this
    · have := fmul_inv hcb; rw [h2, fmul_zero] at this; exact fzero_ne_one this
  have hsc_p_deg : HasExactDeg (polyScale (fmul (finv ca) (finv cb)) p) d := by
    refine ⟨by rw [polyScale_length, hp.1.1], fmul (finv ca) (finv cb), hsc_ne, ?_⟩
    rw [polyScale_getLast?, hp.1.2]; simp [fmul_one]
  rw [polyTrim_of_hasExactDeg hsc_p_deg] at hprod_eq_c
  have hlast_eq := congrArg List.getLast? hprod_eq_c
  rw [hmulM_monic.2, polyScale_getLast?, hp.1.2] at hlast_eq
  simp only [Option.map_some, fmul_one] at hlast_eq
  have hc_one : fmul (finv ca) (finv cb) = fone := (Option.some.inj hlast_eq).symm
  have hdeg_sum : (a.length - 1) + (b.length - 1) = d := by
    have := congrArg List.length hprod_eq_c
    rw [hmulM_monic.1, polyScale_length, hp.1.1] at this; omega
  have hmul_len_eq : (polyMul aM bM).length = d + 1 := by
    apply Nat.le_antisymm
    · have hle := polyMul_length_le aM bM (fun h => by have := haM.1; rw [h] at this; simp at this)
                                          (fun h => by have := hbM.1; rw [h] at this; simp at this)
      rw [haM.1, hbM.1] at hle; omega
    · have hle := polyTrim_length_le (polyMul aM bM)
      rw [hmulM_monic.1] at hle; omega
  have htrim_eq : polyMul aM bM = p := by
    apply poly_eq_of_len_and_coeff (by rw [hmul_len_eq, hp.1.1])
    intro i; rw [← polyCoeff_polyTrim (polyMul aM bM) i, hprod_eq_c, polyCoeff_polyScale, hc_one, fone_mul]
  exact hp.2.2 aM bM (a.length - 1) (b.length - 1) haM hbM hda hdb htrim_eq

/-- **Bézout's Identity for Irreducible Polynomials**: If `p` is monic irreducible of degree `d` and
`q` is nonzero of length `≤ d`, then `∃ u r, u(A) q(A) x + r(A) p(A) x = x`. -/
theorem poly_bezout_of_irred {p : Poly K} {d : Nat} (hp : IsMonicIrred p d) :
    ∀ (L : Nat) (q : Poly K), q = polyTrim q → q ≠ [] → q.length ≤ L → L ≤ d →
      ∃ u r : Poly K, ∀ {n : Nat} (A : Mat K n n) (x : Vec K n),
        vadd (polyEvalMat A (polyMul u q) x) (polyEvalMat A (polyMul r p) x) = x := by
  intro L; induction L with
  | zero =>
    intro q _ hqne hqL _
    cases q; exact False.elim (hqne rfl); simp at hqL
  | succ l ih =>
    intro q hqtrim hqne hqL hLd
    have hq_last : ∃ cq, cq ≠ fzero ∧ q.getLast? = some cq := by
      rcases polyTrim_last_ne_zero q with hnil | h
      · rw [← hqtrim] at hnil; exact False.elim (hqne hnil)
      · rw [← hqtrim] at h; exact h
    rcases hq_last with ⟨cq, hcq, hqlast⟩
    by_cases hlen1 : q.length = 1
    · cases q with
      | nil => exact False.elim (hqne rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : a = cq := Option.some.inj hqlast
          subst ha
          refine ⟨[finv a], [], fun A x => ?_⟩
          dsimp only [polyMul, polyAdd, polyScale, polyEvalMat]
          rw [finv_mul hcq, fadd_zero, vone_smul, vadd_zero, vadd_zero]
        | cons _ _ => simp at hlen1
    · have hqpos : 2 ≤ q.length := by
        cases q with | nil => exact False.elim (hqne rfl) | cons _ xs => cases xs with | nil => exact False.elim (hlen1 rfl) | cons _ _ => simp
      let dq := q.length - 1
      have hqdeg : HasExactDeg q dq := ⟨by omega, cq, hcq, hqlast⟩
      rcases poly_euclidean_div hqdeg p.length p (Nat.le_refl _) with ⟨quo, rem, hrem_trim, hrem_len, hdiv⟩
      by_cases hrem_nil : rem = []
      · exfalso
        rw [hrem_nil] at hdiv
        have hmul_eq : polyTrim (polyMul (polyTrim quo) q) = p := by
          rw [← polyTrim_of_monic hp.1, hdiv]
          apply polyTrim_eq_of_coeff; intro i
          rw [polyCoeff_polyAdd, polyCoeff_polyMul, polyCoeff_polyMul]
          dsimp only [polyCoeff]; rw [fadd_zero]
          apply finSum_congr; intro j; rw [polyCoeff_polyTrim]
        have hqt_idem : polyTrim quo = polyTrim (polyTrim quo) :=
          polyTrim_eq_of_coeff (fun i => (polyCoeff_polyTrim quo i).symm)
        rcases irred_factor_deg_zero hp hqt_idem hqtrim hmul_eq with hq1 | hq1
        · -- `polyTrim quo` has length 1, so `deg(quo * q) = deg(q) < d`, contradicting `p` of degree `d`!
          have hle := polyMul_length_le (polyTrim quo) q (by intro h; rw [h] at hq1; simp at hq1) hqne
          have htr := polyTrim_length_le (polyMul (polyTrim quo) q)
          rw [hmul_eq, hp.1.1] at htr; omega
        · exact hlen1 hq1
      · rcases ih rem hrem_trim hrem_nil (by omega) (by omega) with ⟨u', r', hbez⟩
        refine ⟨polyNeg (polyMul u' quo), polyAdd u' r', fun A x => ?_⟩
        have hdiv_eval : polyEvalMat A p x = vadd (polyEvalMat A (polyMul quo q) x) (polyEvalMat A rem x) := by
          have := polyEvalMat_eq_of_trim A hdiv x
          rw [polyEvalMat_polyAdd] at this; exact this
        have hrem_eq : polyEvalMat A rem x = vsub (polyEvalMat A p x) (polyEvalMat A (polyMul quo q) x) := by
          funext i; have hdi := congrFun hdiv_eval i; dsimp only [vsub, vadd, vneg] at hdi ⊢
          apply fadd_left_cancel (a := polyEvalMat A (polyMul quo q) x i)
          rw [← hdi, fadd_comm (polyEvalMat A p x i), ← fadd_assoc, fadd_neg, fzero_add]
        have h1 : polyEvalMat A (polyMul (polyNeg (polyMul u' quo)) q) x =
            vneg (polyEvalMat A u' (polyEvalMat A (polyMul quo q) x)) := by
          rw [polyEvalMat_polyMul, polyEvalMat_polyNeg, polyEvalMat_polyMul, polyEvalMat_polyMul]
        have h2 : polyEvalMat A (polyMul (polyAdd u' r') p) x =
            vadd (polyEvalMat A u' (polyEvalMat A p x)) (polyEvalMat A (polyMul r' p) x) := by
          rw [polyEvalMat_polyMul, polyEvalMat_polyAdd, polyEvalMat_polyMul]
        rw [h1, h2]
        have h3 := hbez A x
        rw [polyEvalMat_polyMul, hrem_eq] at h3
        have hsub : polyEvalMat A u' (vsub (polyEvalMat A p x) (polyEvalMat A (polyMul quo q) x)) =
            vadd (vneg (polyEvalMat A u' (polyEvalMat A (polyMul quo q) x))) (polyEvalMat A u' (polyEvalMat A p x)) := by
          dsimp only [vsub]
          rw [polyEvalMat_add_vec, vneg_eq_smul, polyEvalMat_smul_vec, ← vneg_eq_smul, vadd_comm]
        rw [hsub] at h3
        rw [← vadd_assoc]; exact h3

/-! ### Universal Covering Jump Bound, Irreducible Cover Witness & Birkhoff USM ⇒ Graded -/

/-- Relative cyclic subspace `W₁ + span(v, A_F v, ..., A_F^{s-1} v)`. -/
def relCyclic {n : Nat} (A_F : Mat K n n) (W1 : Subspace K n) (v : Vec K n) (s : Nat) : Subspace K n :=
  addSub W1 (spanSub (fun j : Fin s => matVec (matPow A_F j.val) v))

theorem relCyclic_le_of_inv {n : Nat} {A_F : Mat K n n} {W1 W2 : Subspace K n}
    (hle : subLE W1 W2) (hinv : ∀ x, W2.mem x → W2.mem (matVec A_F x))
    {v : Vec K n} (hv : W2.mem v) (s : Nat) :
    subLE (relCyclic A_F W1 v s) W2 := by
  have hpow : ∀ k : Nat, W2.mem (matVec (matPow A_F k) v) := by
    intro k; induction k with
    | zero => rw [matPow, matVec_id]; exact hv
    | succ t ih => rw [matPow_succ_vec]; exact hinv _ ih
  rintro x ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
  exact W2.add_mem (hle w hw) (W2.vsum_mem _ (fun j => W2.smul_mem (c j) (hpow j.val)))

theorem relCyclic_dim_le {n : Nat} (A_F : Mat K n n) (W1 : Subspace K n) (v : Vec K n) (s : Nat) :
    dimOf (relCyclic A_F W1 v s) ≤ dimOf W1 + s := by
  induction s with
  | zero =>
    have heq : relCyclic A_F W1 v 0 = W1 := by
      apply Subspace.ext; intro x; constructor
      · rintro ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
        have hz : vsum (fun j : Fin 0 => vsmul (c j) (matVec (matPow A_F j.val) v)) = vzero n := rfl
        rw [hz, vadd_zero]; exact hw
      · intro hx; exact ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
    rw [heq, Nat.add_zero]
  | succ t ih =>
    have hstep : relCyclic A_F W1 v (t + 1) =
        addSub (relCyclic A_F W1 v t) (lineSub (matVec (matPow A_F t) v)) := by
      apply Subspace.ext; intro x; constructor
      · rintro ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
        refine ⟨vadd w (vsum (fun j : Fin t => vsmul (c j.castSucc) (matVec (matPow A_F j.val) v))),
                vsmul (c ⟨t, Nat.lt_succ_self t⟩) (matVec (matPow A_F t) v),
                ⟨w, _, hw, ⟨fun j => c j.castSucc, rfl⟩, rfl⟩,
                ⟨c ⟨t, Nat.lt_succ_self t⟩, rfl⟩, ?_⟩
        funext i; dsimp only [vadd, vsum, vsmul]; simp only [finSum, fadd_assoc]; rfl
      · rintro ⟨_, _, ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩, ⟨a, rfl⟩, rfl⟩
        refine ⟨w, vsum (fun j : Fin (t + 1) => vsmul (if hj : j.val < t then c ⟨j.val, hj⟩ else a) (matVec (matPow A_F j.val) v)),
                hw, ⟨fun j => if hj : j.val < t then c ⟨j.val, hj⟩ else a, rfl⟩, ?_⟩
        funext i; dsimp only [vadd, vsum, vsmul]; simp only [finSum, fadd_assoc]
        congr 1; congr 1
        · apply finSum_congr; intro j; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
        · simp only [Nat.lt_irrefl, ↓reduceDIte]
    rw [hstep]
    by_cases hmem : (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v)
    · have heq : addSub (relCyclic A_F W1 v t) (lineSub (matVec (matPow A_F t) v)) = relCyclic A_F W1 v t := by
        apply Subspace.ext; intro x; constructor
        · rintro ⟨u, _, hu, ⟨a, rfl⟩, rfl⟩; exact (relCyclic A_F W1 v t).add_mem hu ((relCyclic A_F W1 v t).smul_mem a hmem)
        · intro hx; exact ⟨x, vzero n, hx, (lineSub _).zero_mem, (vadd_zero x).symm⟩
      rw [heq]; omega
    · rw [hasDim_add_line hmem]; omega

theorem relCyclic_inv_of_closed {n : Nat} {A_F : Mat K n n} {W1 : Subspace K n}
    (hinv1 : ∀ x, W1.mem x → W1.mem (matVec A_F x)) (v : Vec K n) {s : Nat}
    (hclosed : (relCyclic A_F W1 v s).mem (matVec (matPow A_F s) v)) :
    ∀ x, (relCyclic A_F W1 v s).mem x → (relCyclic A_F W1 v s).mem (matVec A_F x) := by
  rintro x ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
  rw [matVec_add, matVec_vsum]
  apply (relCyclic A_F W1 v s).add_mem
  · exact ⟨matVec A_F w, vzero n, hinv1 w hw, (spanSub _).zero_mem, (vadd_zero _).symm⟩
  · apply (relCyclic A_F W1 v s).vsum_mem; intro j
    rw [matVec_smul]
    apply (relCyclic A_F W1 v s).smul_mem
    have hpow : matVec A_F (matVec (matPow A_F j.val) v) = matVec (matPow A_F (j.val + 1)) v :=
      (matPow_succ_vec A_F j.val v).symm
    rw [hpow]
    by_cases hlt : j.val + 1 < s
    · refine ⟨vzero n, matVec (matPow A_F (j.val + 1)) v, W1.zero_mem, ?_, (vzero_add _).symm⟩
      exact inSpan_self (fun t : Fin s => matVec (matPow A_F t.val) v) ⟨j.val + 1, hlt⟩
    · have heq : j.val + 1 = s := by have := j.isLt; omega
      rw [heq]; exact hclosed

/-- Existence of minimal cyclic degree `s` (`1 ≤ s ≤ dim W₂ - dim W₁`) for `v ∈ W₂ \ W₁`. -/
theorem exists_min_cyclic_deg {n : Nat} (A_F : Mat K n n) {W1 W2 : Subspace K n}
    (hle : subLE W1 W2) (hinv2 : ∀ x, W2.mem x → W2.mem (matVec A_F x))
    {v : Vec K n} (hv2 : W2.mem v) (hv1 : ¬ W1.mem v) :
    ∃ s : Nat, 1 ≤ s ∧ s ≤ dimOf W2 - dimOf W1 ∧
      (relCyclic A_F W1 v s).mem (matVec (matPow A_F s) v) ∧
      (∀ t < s, ¬ (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v)) := by
  let k := dimOf W2 - dimOf W1
  -- Show there exists some `t ≤ k` with `A_F^t v ∈ relCyclic t`:
  have hex : ∃ t ≤ k, (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v) := by
    apply Classical.byContradiction; intro hnone
    have hdim : ∀ t ≤ k + 1, dimOf (relCyclic A_F W1 v t) = dimOf W1 + t := by
      intro t; induction t with
      | zero =>
        intro _
        have heq : relCyclic A_F W1 v 0 = W1 := by
          apply Subspace.ext; intro x; constructor
          · rintro ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
            have hz : vsum (fun j : Fin 0 => vsmul (c j) (matVec (matPow A_F j.val) v)) = vzero n := rfl
            rw [hz, vadd_zero]; exact hw
          · intro hx; exact ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
        rw [heq, Nat.add_zero]
      | succ j ih =>
        intro hj
        have hnot : ¬ (relCyclic A_F W1 v j).mem (matVec (matPow A_F j) v) :=
          fun hmem => hnone ⟨j, by omega, hmem⟩
        have hstep : relCyclic A_F W1 v (j + 1) =
            addSub (relCyclic A_F W1 v j) (lineSub (matVec (matPow A_F j) v)) := by
          apply Subspace.ext; intro x; constructor
          · rintro ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩
            refine ⟨vadd w (vsum (fun t : Fin j => vsmul (c t.castSucc) (matVec (matPow A_F t.val) v))),
                    vsmul (c ⟨j, Nat.lt_succ_self j⟩) (matVec (matPow A_F j) v),
                    ⟨w, _, hw, ⟨fun t => c t.castSucc, rfl⟩, rfl⟩,
                    ⟨c ⟨j, Nat.lt_succ_self j⟩, rfl⟩, ?_⟩
            funext i; dsimp only [vadd, vsum, vsmul]; simp only [finSum, fadd_assoc]; rfl
          · rintro ⟨_, _, ⟨w, _, hw, ⟨c, rfl⟩, rfl⟩, ⟨a, rfl⟩, rfl⟩
            refine ⟨w, vsum (fun t : Fin (j + 1) => vsmul (if ht : t.val < j then c ⟨t.val, ht⟩ else a) (matVec (matPow A_F t.val) v)),
                    hw, ⟨fun t => if ht : t.val < j then c ⟨t.val, ht⟩ else a, rfl⟩, ?_⟩
            funext i; dsimp only [vadd, vsum, vsmul]; simp only [finSum, fadd_assoc]
            congr 1; congr 1
            · apply finSum_congr; intro t; simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte]
            · simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [hstep, hasDim_add_line hnot, ih (by omega)]; omega
    have hbad := hdim (k + 1) (Nat.le_refl _)
    have hle2 : dimOf (relCyclic A_F W1 v (k + 1)) ≤ dimOf W2 :=
      dimOf_mono (relCyclic_le_of_inv hle hinv2 hv2 (k + 1))
    have h12 : dimOf W1 ≤ dimOf W2 := dimOf_mono hle
    omega
  -- Take the minimal `s` via well-ordering on `Nat`:
  have hmin : ∀ N : Nat, (∃ t ≤ N, (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v)) →
      ∃ s ≤ N, (relCyclic A_F W1 v s).mem (matVec (matPow A_F s) v) ∧
        ∀ t < s, ¬ (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v) := by
    intro N; induction N with
    | zero =>
      rintro ⟨t, ht, hmem⟩
      have ht0 : t = 0 := by omega
      subst ht0; exact ⟨0, Nat.le_refl 0, hmem, fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
    | succ M ih =>
      intro hex'
      by_cases hprev : ∃ t ≤ M, (relCyclic A_F W1 v t).mem (matVec (matPow A_F t) v)
      · rcases ih hprev with ⟨s, hsM, hsm, hsmin⟩
        exact ⟨s, Nat.le_succ_of_le hsM, hsm, hsmin⟩
      · rcases hex' with ⟨t, ht, hmem⟩
        have hteq : t = M + 1 := by
          apply Classical.byContradiction; intro hne; exact hprev ⟨t, by omega, hmem⟩
        subst hteq
        exact ⟨M + 1, Nat.le_refl _, hmem, fun s hs hsm => hprev ⟨s, by omega, hsm⟩⟩
  rcases hmin k hex with ⟨s, hsk, hsm, hsmin⟩
  have hs1 : 1 ≤ s := by
    by_cases hs0 : s = 0
    · subst hs0
      rcases hsm with ⟨w, _, hw, ⟨c, rfl⟩, heq⟩
      have hvw : v = w := by
        have h1 : matVec (matPow A_F 0) v = v := matVec_id v
        have h2 : vsum (fun j : Fin 0 => vsmul (c j) (matVec (matPow A_F j.val) v)) = vzero n := rfl
        rw [h1, h2, vadd_zero] at heq; exact heq
      exact False.elim (hv1 (hvw ▸ hw))
    · omega
  exact ⟨s, hs1, hsk, hsm, hsmin⟩

/-- **Universal Covering Jump Bound** (unconditional — NO controllability needed!):
For EVERY linear pair `(A, B)` over EVERY `Field K` with input codimension `r = n - dim(im B)`,
every covering relation `W₁ ≺ W₂` in `I(A, B)` satisfies `dim W₂ - dim W₁ ≤ max 1 r`! -/
theorem universal_cover_jump_le_codim {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    {W1 W2 : ABInvSub A B} (hcov : abCover W1 W2) :
    dimOf W2.val - dimOf W1.val ≤ max 1 (n - dimOf (imSub B)) := by
  let r := n - dimOf (imSub B)
  apply Classical.byContradiction; intro hgt
  have hk2 : 2 ≤ dimOf W2.val - dimOf W1.val := by omega
  have hkr : r < dimOf W2.val - dimOf W1.val := by omega
  -- By Grassmann, `dim(W2 ∩ im B) ≥ dim W2 - r > dim W1 ≥ dim(W1 ∩ im B)`!
  have hg := grassmann_dim W2.val (imSub B)
  have hsum_le : dimOf (addSub W2.val (imSub B)) ≤ n := dimOf_le_n _
  have h1_le : dimOf (interSub W1.val (imSub B)) ≤ dimOf W1.val := dimOf_mono (fun _ hx => hx.1)
  have hlt_inter : dimOf (interSub W1.val (imSub B)) < dimOf (interSub W2.val (imSub B)) := by
    have hB_le : dimOf (imSub B) ≤ n := dimOf_le_n _
    omega
  -- Therefore `(W2 ∩ im B) \ W1` is nonempty!
  have hex_b : ∃ b : Vec K n, W2.val.mem b ∧ (imSub B).mem b ∧ ¬ W1.val.mem b := by
    apply Classical.byContradiction; intro hnone
    have hsub : subLE (interSub W2.val (imSub B)) (interSub W1.val (imSub B)) := fun x hx =>
      ⟨Classical.byContradiction fun hn => hnone ⟨x, hx.1, hx.2, hn⟩, hx.2⟩
    have hle := dimOf_mono hsub; omega
  rcases hex_b with ⟨b, hb2, hbB, hb1⟩
  -- Pick a common friend `F` of `W1 ⊆ W2`:
  rcases exists_common_friend A B hcov.1.1 W1.property W2.property with ⟨F, hF1, hF2⟩
  let A_F := matAdd A (matMul B F)
  -- Find minimal cyclic degree `s` of `b` mod `W1` under `A_F`:
  rcases exists_min_cyclic_deg A_F hcov.1.1 hF2 hb2 hb1 with ⟨s, hs1, hsk, hsm, hsmin⟩
  by_cases hslt : s < dimOf W2.val - dimOf W1.val
  · -- Case A: `S_s = relCyclic A_F W1 b s` strictly splits `W1 ⊂ S_s ⊂ W2`!
    let S : Subspace K n := relCyclic A_F W1.val b s
    have hS_inv : IsABInv A B S := (isABInv_iff_friend A B S).mpr ⟨F, relCyclic_inv_of_closed hF1 b hsm⟩
    let Sab : ABInvSub A B := ⟨S, hS_inv⟩
    have hW1_S : abLE W1 Sab := fun x hx => ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
    have hS_W2 : abLE Sab W2 := relCyclic_le_of_inv hcov.1.1 hF2 hb2 s
    have hS_ne1 : Sab ≠ W1 := fun heq => by
      have hbS : S.mem b := by
        refine ⟨vzero n, b, W1.val.zero_mem, ?_, (vzero_add b).symm⟩
        have hsp := inSpan_self (fun j : Fin s => matVec (matPow A_F j.val) b) ⟨0, by omega⟩
        rw [matPow, matVec_id] at hsp; exact hsp
      rw [show S = W1.val from congrArg Subtype.val heq] at hbS
      exact hb1 hbS
    have hS_ne2 : Sab ≠ W2 := fun heq => by
      have hdim := relCyclic_dim_le A_F W1.val b s
      have hSeq : relCyclic A_F W1.val b s = W2.val := congrArg Subtype.val heq
      rw [hSeq] at hdim
      have h12 := dimOf_mono hcov.1.1
      omega
    rcases hcov.2 Sab hW1_S hS_W2 with h | h
    · exact hS_ne1 h
    · exact hS_ne2 h
  · -- Case B: `s = dim W2 - dim W1 ≥ 2`! Use the 3-line magic vector
    -- `y = A_F^{s-1} b - ∑_{j=1}^{s-1} c_j A_F^{j-1} b` with `A_F y = w1 + c_0 b ∈ W1 + im B`!
    have hs_eq : s = dimOf W2.val - dimOf W1.val := by omega
    have hs2 : 2 ≤ s := by omega
    rcases hsm with ⟨w1, _, hw1, ⟨c, hceq⟩, heq⟩
    let y : Vec K n := vsub (matVec (matPow A_F (s - 1)) b)
      (vsum (fun j : Fin (s - 1) => vsmul (c ⟨j.val + 1, by have := j.isLt; omega⟩) (matVec (matPow A_F j.val) b)))
    have hy2 : W2.val.mem y := by
      have hpow : ∀ t : Nat, W2.val.mem (matVec (matPow A_F t) b) := fun t => by
        induction t with
        | zero => rw [matPow, matVec_id]; exact hb2
        | succ t' ih => rw [matPow_succ_vec]; exact hF2 _ ih
      exact W2.val.sub_mem (hpow (s - 1)) (W2.val.vsum_mem _ (fun j => W2.val.smul_mem _ (hpow j.val)))
    have hy_not1 : ¬ W1.val.mem y := by
      intro hy1
      apply hsmin (s - 1) (by omega)
      refine ⟨y, _, hy1, ⟨fun j => c ⟨j.val + 1, by have := j.isLt; omega⟩, rfl⟩, ?_⟩
      dsimp only [y, vsub]
      rw [vadd_assoc, vneg_add, vadd_zero]
    -- Compute `A_F y = w1 + c_0 • b ∈ W1 + im B`:
    have hAFy : (addSub W1.val (imSub B)).mem (matVec A_F y) := by
      refine ⟨w1, vsmul (c ⟨0, by omega⟩) b, hw1, (imSub B).smul_mem _ hbB, ?_⟩
      dsimp only [y, vsub]
      rw [matVec_add, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, matVec_vsum, ← matPow_succ_vec]
      have hs1_eq : s - 1 + 1 = s := by omega
      rw [hs1_eq, heq, ← hceq]
      -- Split `∑_{j < s} c_j A_F^j b` into `j = 0` plus `j = k + 1`:
      have hsplit : vsum (fun j : Fin s => vsmul (c j) (matVec (matPow A_F j.val) b)) =
          vadd (vsmul (c ⟨0, by omega⟩) b)
               (vsum (fun k : Fin (s - 1) => vsmul (c ⟨k.val + 1, by have := k.isLt; omega⟩)
                                                   (matVec (matPow A_F (k.val + 1)) b))) := by
        funext i; dsimp only [vsum, vsmul, vadd]
        have h0 : matVec (matPow A_F 0) b = b := matVec_id b
        have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (f : Fin a1 → K),
            finSum f = finSum (fun k : Fin a2 => f ⟨k.val, hab ▸ k.isLt⟩) := by intro a1 a2 hab f; subst hab; rfl
        rw [hcast s ((s - 1) + 1) (by omega), finSum_succ_head]
        congr 1
        · simp only [h0]
      rw [hsplit]
      have hterm : vsum (fun k : Fin (s - 1) => matVec A_F (vsmul (c ⟨k.val + 1, by have := k.isLt; omega⟩) (matVec (matPow A_F k.val) b))) =
          vsum (fun k : Fin (s - 1) => vsmul (c ⟨k.val + 1, by have := k.isLt; omega⟩) (matVec (matPow A_F (k.val + 1)) b)) := by
        funext i; dsimp only [vsum]; apply finSum_congr; intro k
        rw [matVec_smul, ← matPow_succ_vec]
      rw [hterm, vadd_assoc, vadd_assoc, vadd_neg, vadd_zero]
    -- Therefore `U := W1 + K y` lies in `I(A, B)` and strictly splits `W1 ⊂ U ⊂ W2`!
    let U : Subspace K n := addSub W1.val (lineSub y)
    have hU_inv : IsABInv A B U := by
      rintro x ⟨w, _, hw, ⟨a, rfl⟩, rfl⟩
      -- `A(w + a y) = A_F w + a (A_F y) - B F (w + a y) ∈ W1 + (W1 + im B) + im B ⊆ U + im B`!
      rcases hAFy with ⟨w', b', hw', hb', hAFy_eq⟩
      refine ⟨vadd (matVec A_F w) (vsmul a w'),
              vadd (vsmul a b') (vneg (matVec B (matVec F (vadd w (vsmul a y))))),
              ⟨vadd (matVec A_F w) (vsmul a w'), vzero n, W1.val.add_mem (hF1 w hw) (W1.val.smul_mem a hw'),
               (lineSub y).zero_mem, (vadd_zero _).symm⟩,
              (imSub B).add_mem ((imSub B).smul_mem a hb') ((imSub B).neg_mem ⟨matVec F _, rfl⟩), ?_⟩
      have hAF_decomp : matVec A (vadd w (vsmul a y)) =
          vadd (matVec A_F (vadd w (vsmul a y))) (vneg (matVec B (matVec F (vadd w (vsmul a y))))) := by
        dsimp only [A_F]
        rw [matVec_matAdd, matVec_mul, vadd_assoc, vadd_neg, vadd_zero]
      rw [hAF_decomp, matVec_add, matVec_smul, hAFy_eq, vsmul_add]
      funext i; dsimp only [vadd]
      rw [fadd_assoc, fadd_assoc, fadd_assoc]
    let Uab : ABInvSub A B := ⟨U, hU_inv⟩
    have hW1_U : abLE W1 Uab := fun x hx => ⟨x, vzero n, hx, (lineSub y).zero_mem, (vadd_zero x).symm⟩
    have hU_W2 : abLE Uab W2 := by
      rintro x ⟨w, _, hw, ⟨a, rfl⟩, rfl⟩; exact W2.val.add_mem (hcov.1.1 w hw) (W2.val.smul_mem a hy2)
    have hdimU : dimOf U = dimOf W1.val + 1 := hasDim_add_line hy_not1
    have hU_ne1 : Uab ≠ W1 := fun heq => by
      have := congrArg (fun X => dimOf X.val) heq; change dimOf U = dimOf W1.val at this; omega
    have hU_ne2 : Uab ≠ W2 := fun heq => by
      have := congrArg (fun X => dimOf X.val) heq; change dimOf U = dimOf W2.val at this; omega
    rcases hcov.2 Uab hW1_U hU_W2 with h | h
    · exact hU_ne1 h
    · exact hU_ne2 h

/-- **Irreducible Minimal Polynomial Witness on Large Covers**:
If `W₁ ≺ W₂` in `I(A, B)` has `d := dim W₂ - dim W₁ ≥ 2`, then `2 ≤ d ≤ n - dim(im B)` AND `K`
has a monic irreducible polynomial `p : Poly K` of exact degree `d`! -/
theorem cover_jump_ge2_implies_irred_poly {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    {W1 W2 : ABInvSub A B} (hcov : abCover W1 W2) (hd2 : 2 ≤ dimOf W2.val - dimOf W1.val) :
    dimOf W2.val - dimOf W1.val ≤ n - dimOf (imSub B) ∧
    ∃ p : Poly K, IsMonicIrred p (dimOf W2.val - dimOf W1.val) := by
  have hle_r : dimOf W2.val - dimOf W1.val ≤ n - dimOf (imSub B) := by
    have := universal_cover_jump_le_codim A B hcov; omega
  refine ⟨hle_r, ?_⟩
  let d := dimOf W2.val - dimOf W1.val
  -- Pick any `v ∈ W₂ \ W₁` and a common friend `F`:
  have hex_v : ∃ v : Vec K n, W2.val.mem v ∧ ¬ W1.val.mem v := by
    apply Classical.byContradiction; intro hnone
    have hsub : subLE W2.val W1.val := fun x hx => Classical.byContradiction fun hn => hnone ⟨x, hx, hn⟩
    have := dimOf_mono hsub; omega
  rcases hex_v with ⟨v, hv2, hv1⟩
  rcases exists_common_friend A B hcov.1.1 W1.property W2.property with ⟨F, hF1, hF2⟩
  let A_F := matAdd A (matMul B F)
  rcases exists_min_cyclic_deg A_F hcov.1.1 hF2 hv2 hv1 with ⟨s, hs1, hsd, hsm, hsmin⟩
  -- Since `W1 ≺ W2` is a cover and `W1 ⊂ relCyclic s ⊆ W2`, we MUST have `s = d`!
  have hs_eq : s = d := by
    let S : Subspace K n := relCyclic A_F W1.val v s
    have hS_inv : IsABInv A B S := (isABInv_iff_friend A B S).mpr ⟨F, relCyclic_inv_of_closed hF1 v hsm⟩
    let Sab : ABInvSub A B := ⟨S, hS_inv⟩
    have hW1_S : abLE W1 Sab := fun x hx => ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
    have hS_W2 : abLE Sab W2 := relCyclic_le_of_inv hcov.1.1 hF2 hv2 s
    have hS_ne1 : Sab ≠ W1 := fun heq => by
      have hvS : S.mem v := by
        refine ⟨vzero n, v, W1.val.zero_mem, ?_, (vzero_add v).symm⟩
        have hsp := inSpan_self (fun j : Fin s => matVec (matPow A_F j.val) v) ⟨0, by omega⟩
        rw [matPow, matVec_id] at hsp; exact hsp
      rw [show S = W1.val from congrArg Subtype.val heq] at hvS; exact hv1 hvS
    have hS_eq2 : Sab = W2 := by
      rcases hcov.2 Sab hW1_S hS_W2 with h | h
      · exact False.elim (hS_ne1 h)
      · exact h
    have hdim := relCyclic_dim_le A_F W1.val v s
    have hSeq : relCyclic A_F W1.val v s = W2.val := congrArg Subtype.val hS_eq2
    rw [hSeq] at hdim
    have h12 := dimOf_mono hcov.1.1
    omega
  rcases hsm with ⟨w1, _, hw1, ⟨c, hceq⟩, heq⟩
  let p : Poly K := monicPolyFromSub c
  have hp_monic : IsMonicDeg p s := monicPolyFromSub_isMonicDeg c
  have hp_ann : W1.val.mem (polyEvalMat A_F p v) := by
    dsimp only [p]
    rw [polyEvalMat_monicPolyFromSub, heq, ← hceq]
    have : vsub (vadd w1 (vsum fun j : Fin s => vsmul (c j) (matVec (matPow A_F j.val) v)))
                (vsum fun j : Fin s => vsmul (c j) (matVec (matPow A_F j.val) v)) = w1 := by
      dsimp only [vsub]; rw [vadd_assoc, vadd_neg, vadd_zero]
    rw [this]; exact hw1
  have hsplit_monic : ∀ (q : Poly K) (dq : Nat), IsMonicDeg q dq → q = q.take dq ++ [fone] := by
    intro q dq hq
    have hlen : (q.take dq ++ [fone]).length = q.length := by
      rw [List.length_append, List.length_take, hq.1]; simp
    apply poly_eq_of_len_and_coeff hlen.symm; intro i
    by_cases hi : i < dq
    · have h1 : ∀ (l : Poly K) (k j : Nat), k ≤ l.length → j < k → polyCoeff (l.take k ++ [fone]) j = polyCoeff l j := by
        intro l; induction l with
        | nil => intro k j hk hj; simp at hk; omega
        | cons a l ihl =>
          intro k j hk hj; cases k with
          | zero => omega
          | succ k' => cases j with | zero => rfl | succ j' => exact ihl k' j' (by simp at hk; omega) (by omega)
      exact (h1 q dq i (by rw [hq.1]; omega) hi).symm
    · by_cases hi2 : i = dq
      · rw [hi2]
        have hlast := polyCoeff_last hq.2; rw [hq.1, Nat.add_sub_cancel] at hlast
        have h2 : ∀ (l : Poly K) (k : Nat), k ≤ l.length → polyCoeff (l.take k ++ [fone]) k = fone := by
          intro l; induction l with
          | nil => intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; rw [hk0]; rfl
          | cons a l ihl => intro k hk; cases k with | zero => rfl | succ k' => exact ihl k' (by simp at hk; omega)
        rw [hlast, h2 q dq (by rw [hq.1]; omega)]
      · rw [polyCoeff_ge_length (by rw [hq.1]; omega), polyCoeff_ge_length (by rw [hlen, hq.1]; omega)]
  refine ⟨p, ?_⟩
  dsimp only [d] at hs_eq
  rw [← hs_eq]
  refine ⟨hp_monic, by omega, ?_⟩
  intro q h d1 d2 hq hh hd1 hd2 hmul
  have hdeg_sum : d1 + d2 = s := by
    have hqm := polyMul_monic hq hh
    rw [hmul, polyTrim_of_monic hp_monic] at hqm
    have := hqm.1; rw [hp_monic.1] at this; omega
  let w : Vec K n := polyEvalMat A_F q v
  have hw2 : W2.val.mem w := polyEvalMat_preserves_subspace A_F W2.val hF2 q v hv2
  have hw_not1 : ¬ W1.val.mem w := by
    intro hw1'
    apply hsmin d1 (by omega)
    have hq_split := hsplit_monic q d1 hq
    have hw_eq : w = vadd (polyEvalMat A_F (q.take d1) v) (matVec (matPow A_F d1) v) := by
      have : polyEvalMat A_F q v = polyEvalMat A_F (q.take d1 ++ [fone]) v := congrArg (fun l => polyEvalMat A_F l v) hq_split
      rw [polyEvalMat_append_monic, List.length_take, hq.1, Nat.min_eq_left (by omega)] at this
      exact this
    have hspan := polyEvalMat_in_span A_F (q.take d1) v
    have htake_len : (q.take d1).length = d1 := by rw [List.length_take, hq.1]; omega
    rcases hspan with ⟨cq, hcq⟩
    refine ⟨w, vneg (polyEvalMat A_F (q.take d1) v), hw1', ?_, ?_⟩
    · refine ⟨fun j => fneg (cq ⟨j.val, htake_len.symm ▸ j.isLt⟩), ?_⟩
      funext i; rw [← hcq]; dsimp only [vsum, vsmul, vneg]
      have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (f : Fin a1 → K),
          finSum f = finSum (fun t : Fin a2 => f ⟨t.val, hab ▸ t.isLt⟩) := by intro a1 a2 hab f; subst hab; rfl
      rw [finSum_congr (fun j => fneg_mul _ _), finSum_neg, hcast d1 (q.take d1).length htake_len.symm]
    · rw [hw_eq, vadd_comm (polyEvalMat A_F (q.take d1) v), vadd_assoc, vadd_neg, vadd_zero]
  have hh_ann : W1.val.mem (polyEvalMat A_F h w) := by
    dsimp only [w]
    rw [← polyEvalMat_polyMul]
    have hcomm : polyTrim (polyMul h q) = polyTrim (polyMul q h) := by
      apply polyTrim_eq_of_coeff; intro i
      rw [polyCoeff_polyMul, polyCoeff_polyMul]
      have hrev : ∀ (m : Nat) (f : Fin (m + 1) → K),
          finSum f = finSum (fun j : Fin (m + 1) => f ⟨m - j.val, by have := j.isLt; omega⟩) := by
        intro m f
        have h1 : ∀ j : Fin (m + 1), f j =
            finSum (fun k : Fin (m + 1) => if k = ⟨m - j.val, by have := j.isLt; omega⟩ then f j else fzero) := fun j =>
          (finSum_single _ _).symm
        rw [finSum_congr h1, finSum_comm]
        apply finSum_congr; intro k
        have h2 : ∀ j : Fin (m + 1),
            (if k = ⟨m - j.val, by have := j.isLt; omega⟩ then f j else fzero) =
            if j = ⟨m - k.val, by have := k.isLt; omega⟩ then f ⟨m - k.val, by have := k.isLt; omega⟩ else fzero := fun j => by
          by_cases hj : j = ⟨m - k.val, by have := k.isLt; omega⟩
          · subst hj
            have hkeq : (⟨m - (m - k.val), by have := k.isLt; omega⟩ : Fin (m + 1)) = k :=
              Fin.ext (by dsimp; have := k.isLt; omega)
            rw [hkeq]; simp only [↓reduceIte]
          · have hjv : j.val ≠ m - k.val := fun h => hj (Fin.ext h)
            have hkne : k ≠ ⟨m - j.val, by have := j.isLt; omega⟩ := fun h => hjv (by
              have := congrArg Fin.val h; dsimp at this; have := j.isLt; have := k.isLt; omega)
            simp only [hj, hkne, ↓reduceIte]
        rw [finSum_congr h2, finSum_single]
      rw [hrev i]
      apply finSum_congr; intro j
      have hsub : i - (i - j.val) = j.val := by have := j.isLt; omega
      rw [hsub, fmul_comm]
    rw [polyEvalMat_eq_of_trim A_F hcomm v, hmul]
    exact hp_ann
  have hclosed : (relCyclic A_F W1.val w d2).mem (matVec (matPow A_F d2) w) := by
    have hh_split := hsplit_monic h d2 hh
    have hhw_eq : polyEvalMat A_F h w = vadd (polyEvalMat A_F (h.take d2) w) (matVec (matPow A_F d2) w) := by
      have : polyEvalMat A_F h w = polyEvalMat A_F (h.take d2 ++ [fone]) w := congrArg (fun l => polyEvalMat A_F l w) hh_split
      rw [polyEvalMat_append_monic, List.length_take, hh.1, Nat.min_eq_left (by omega)] at this
      exact this
    have htake_len : (h.take d2).length = d2 := by rw [List.length_take, hh.1]; omega
    rcases polyEvalMat_in_span A_F (h.take d2) w with ⟨ch, hch⟩
    refine ⟨polyEvalMat A_F h w, vneg (polyEvalMat A_F (h.take d2) w), hh_ann, ?_, ?_⟩
    · refine ⟨fun j => fneg (ch ⟨j.val, htake_len.symm ▸ j.isLt⟩), ?_⟩
      funext i; rw [← hch]; dsimp only [vsum, vsmul, vneg]
      have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (f : Fin a1 → K),
          finSum f = finSum (fun t : Fin a2 => f ⟨t.val, hab ▸ t.isLt⟩) := by intro a1 a2 hab f; subst hab; rfl
      rw [finSum_congr (fun j => fneg_mul _ _), finSum_neg, hcast d2 (h.take d2).length htake_len.symm]
    · rw [hhw_eq, vadd_comm (polyEvalMat A_F (h.take d2) w), vadd_assoc, vadd_neg, vadd_zero]
  let S2 : Subspace K n := relCyclic A_F W1.val w d2
  have hS2_inv : IsABInv A B S2 := (isABInv_iff_friend A B S2).mpr ⟨F, relCyclic_inv_of_closed hF1 w hclosed⟩
  let S2ab : ABInvSub A B := ⟨S2, hS2_inv⟩
  have hW1_S2 : abLE W1 S2ab := fun x hx => ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
  have hS2_W2 : abLE S2ab W2 := relCyclic_le_of_inv hcov.1.1 hF2 hw2 d2
  have hS2_ne1 : S2ab ≠ W1 := fun heq => by
    have hwS : S2.mem w := by
      refine ⟨vzero n, w, W1.val.zero_mem, ?_, (vzero_add w).symm⟩
      have hsp := inSpan_self (fun j : Fin d2 => matVec (matPow A_F j.val) w) ⟨0, by omega⟩
      rw [matPow, matVec_id] at hsp; exact hsp
    rw [show S2 = W1.val from congrArg Subtype.val heq] at hwS; exact hw_not1 hwS
  have hS2_ne2 : S2ab ≠ W2 := fun heq => by
    have hdim := relCyclic_dim_le A_F W1.val w d2
    have hSeq : relCyclic A_F W1.val w d2 = W2.val := congrArg Subtype.val heq
    rw [hSeq] at hdim
    have h12 := dimOf_mono hcov.1.1; omega
  rcases hcov.2 S2ab hW1_S2 hS2_W2 with h | h
  · exact hS2_ne1 h
  · exact hS2_ne2 h

/-- Every interval `[U, V]` (`U ≤ V`) in `I(A, B)` has at least one maximal chain of length
`≤ dim V - dim U`. -/
theorem exists_maxChain_in_interval {n m : Nat} (A : Mat K n n) (B : Mat K n m) :
    ∀ (gap : Nat) (U V : ABInvSub A B), abLE U V → dimOf V.val - dimOf U.val ≤ gap →
      ∃ (k : Nat) (c : Fin (k + 1) → ABInvSub A B), k ≤ dimOf V.val - dimOf U.val ∧ IsMaxChain U V c := by
  intro gap; induction gap with
  | zero =>
    intro U V hle hgap
    have heq : U = V := abInvSub_ext (eq_of_subLE_of_dimOf_eq hle (by have := dimOf_mono hle; omega))
    subst heq
    exact ⟨0, fun _ => U, Nat.zero_le _, rfl, rfl, fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ g ih =>
    intro U V hle hgap
    by_cases heq : U = V
    · subst heq
      exact ⟨0, fun _ => U, Nat.zero_le _, rfl, rfl, fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
    · by_cases hcov : abCover U V
      · refine ⟨1, fun i => if i.val = 0 then U else V, ?_, rfl, rfl, fun i => ?_⟩
        · have hlt := dimOf_strict_mono ⟨hle, fun h => heq (abInvSub_ext h)⟩; omega
        · have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; omega)
          subst hi; exact hcov
      · -- There exists a strictly intermediate `W` (`U < W < V`)!
        have hex : ∃ W : ABInvSub A B, abLE U W ∧ abLE W V ∧ W ≠ U ∧ W ≠ V := by
          apply Classical.byContradiction; intro hnone
          apply hcov; refine ⟨⟨hle, fun h => heq (abInvSub_ext h)⟩, fun W hUW hWV => ?_⟩
          by_cases h1 : W = U
          · exact Or.inl h1
          · right; exact Classical.byContradiction fun h2 => hnone ⟨W, hUW, hWV, h1, h2⟩
        rcases hex with ⟨W, hUW, hWV, hWU, hWVne⟩
        have hlt1 := dimOf_strict_mono ⟨hUW, fun h => hWU (abInvSub_ext h).symm⟩
        have hlt2 := dimOf_strict_mono ⟨hWV, fun h => hWVne (abInvSub_ext h)⟩
        rcases ih U W hUW (by omega) with ⟨k1, c1, hk1, hmc1⟩
        rcases ih W V hWV (by omega) with ⟨k2, c2, hk2, hmc2⟩
        let c : Fin (k1 + k2 + 1) → ABInvSub A B := fun i =>
          if hi : i.val ≤ k1 then c1 ⟨i.val, by omega⟩ else c2 ⟨i.val - k1, by have := i.isLt; omega⟩
        refine ⟨k1 + k2, c, by omega, ?_, ?_, ?_⟩
        · dsimp only [c]; simp only [Nat.zero_le, ↓reduceDIte]; exact hmc1.1
        · dsimp only [c]
          by_cases hk2_0 : k2 = 0
          · subst hk2_0; simp only [Nat.add_zero, Nat.le_refl, ↓reduceDIte]
            have hWV' : W = V := hmc2.1.symm.trans hmc2.2.1
            rw [hmc1.2.1, hWV']
          · have hnot : ¬ (k1 + k2 ≤ k1) := by omega
            simp only [hnot, ↓reduceDIte]
            have hidx : (⟨k1 + k2 - k1, by omega⟩ : Fin (k2 + 1)) = ⟨k2, Nat.lt_succ_self k2⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact hmc2.2.1
        · intro i
          by_cases hi1 : i.val < k1
          · dsimp only [c]
            have h1 : i.castSucc.val ≤ k1 := by simp; omega
            have h2 : i.succ.val ≤ k1 := by simp; omega
            simp only [h1, h2, ↓reduceDIte]
            exact hmc1.2.2 ⟨i.val, hi1⟩
          · dsimp only [c]
            have h2 : ¬ (i.succ.val ≤ k1) := by simp; omega
            simp only [h2, ↓reduceDIte]
            by_cases hi_eq : i.val = k1
            · have h1 : i.castSucc.val ≤ k1 := by simp; omega
              simp only [h1, ↓reduceDIte]
              have heq1 : c1 ⟨i.castSucc.val, by omega⟩ = W := by
                have : (⟨i.castSucc.val, by omega⟩ : Fin (k1 + 1)) = ⟨k1, Nat.lt_succ_self k1⟩ := Fin.ext (by simp [hi_eq])
                rw [this]; exact hmc1.2.1
              have heq2 : c2 ⟨i.succ.val - k1, by omega⟩ = c2 ⟨1, by have := i.isLt; omega⟩ := by
                congr 1; apply Fin.ext; simp [hi_eq]
              rw [heq1, heq2, ← hmc2.1]
              exact hmc2.2.2 ⟨0, by have := i.isLt; omega⟩
            · have h1 : ¬ (i.castSucc.val ≤ k1) := by simp; omega
              simp only [h1, ↓reduceDIte]
              have hstep : (⟨i.succ.val - k1, by have := i.isLt; omega⟩ : Fin (k2 + 1)) =
                  (⟨i.val - k1, by have := i.isLt; omega⟩ : Fin k2).succ := Fin.ext (by simp; omega)
              have hprev : (⟨i.castSucc.val - k1, by have := i.isLt; omega⟩ : Fin (k2 + 1)) =
                  (⟨i.val - k1, by have := i.isLt; omega⟩ : Fin k2).castSucc := Fin.ext (by simp)
              rw [hprev, hstep]; exact hmc2.2.2 ⟨i.val - k1, by have := i.isLt; omega⟩

/-- **Birkhoff's Upper-Semimodular ⇒ Graded Theorem** for finite-height lattices (`I(A, B)`):
If `I(A, B)` is upper semimodular, then for EVERY interval `[U, V]` all maximal chains have identical length! -/
theorem usm_implies_graded_interval {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (husm : IsUpperSemimodular A B) :
    ∀ (k1 : Nat) (k2 : Nat) (U V : ABInvSub A B)
      (c1 : Fin (k1 + 1) → ABInvSub A B) (c2 : Fin (k2 + 1) → ABInvSub A B),
      IsMaxChain U V c1 → IsMaxChain U V c2 → k1 = k2 := by
  intro k1; induction k1 with
  | zero =>
    intro k2 U V c1 c2 h1 h2
    have hUV : U = V := h1.1.symm.trans h1.2.1
    subst hUV
    cases k2 with
    | zero => rfl
    | succ t =>
      have hmono : ∀ j : Fin (t + 2), dimOf U.val + j.val ≤ dimOf (c2 j).val := by
        intro j; induction j using Fin.inductionOn with
        | zero =>
          have h0 : (0 : Fin (t + 2)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
          rw [h0, h2.1]; simp
        | succ i ihi =>
          have hcov := h2.2.2 i
          have hlt := dimOf_strict_mono hcov.1
          simp only [Fin.val_succ, Fin.val_castSucc] at ihi ⊢; omega
      have hbad := hmono ⟨t + 1, Nat.lt_succ_self _⟩
      rw [h2.2.1] at hbad; dsimp at hbad; omega
  | succ k ih =>
    intro k2 U V c1 c2 h1 h2
    cases k2 with
    | zero =>
      have hUV : U = V := h2.1.symm.trans h2.2.1
      subst hUV
      have hmono : ∀ j : Fin (k + 2), dimOf U.val + j.val ≤ dimOf (c1 j).val := by
        intro j; induction j using Fin.inductionOn with
        | zero =>
          have h0 : (0 : Fin (k + 2)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
          rw [h0, h1.1]; simp
        | succ i ihi =>
          have hlt := dimOf_strict_mono (h1.2.2 i).1
          simp only [Fin.val_succ, Fin.val_castSucc] at ihi ⊢; omega
      have hbad := hmono ⟨k + 1, Nat.lt_succ_self _⟩
      rw [h1.2.1] at hbad; dsimp at hbad; omega
    | succ l =>
      let a := c1 ⟨1, by omega⟩
      let b := c2 ⟨1, by omega⟩
      have hUa : abCover U a := by rw [← h1.1]; exact h1.2.2 ⟨0, Nat.zero_lt_succ k⟩
      have hUb : abCover U b := by rw [← h2.1]; exact h2.2.2 ⟨0, Nat.zero_lt_succ l⟩
      let c1' : Fin (k + 1) → ABInvSub A B := fun i => c1 i.succ
      let c2' : Fin (l + 1) → ABInvSub A B := fun i => c2 i.succ
      have hmc1' : IsMaxChain a V c1' := ⟨rfl, h1.2.1, fun i => h1.2.2 i.succ⟩
      have hmc2' : IsMaxChain b V c2' := ⟨rfl, h2.2.1, fun i => h2.2.2 i.succ⟩
      by_cases hab : a = b
      · rw [← hab] at hmc2'
        have := ih l a V c1' c2' hmc1' hmc2'
        omega
      · have hmeet : abMeet a b = U := by
          have hU_m : abLE U (abMeet a b) := (abMeet_spec a b).2.2 U hUa.1.1 hUb.1.1
          rcases hUa.2 (abMeet a b) hU_m (abMeet_spec a b).1 with h | h
          · exact h
          · exfalso
            have hab_le : abLE a b := by rw [← h]; exact (abMeet_spec a b).2.1
            rcases hUb.2 a hUa.1.1 hab_le with h' | h'
            · exact hUa.1.2 (congrArg Subtype.val h').symm
            · exact hab h'
        have hcov_a : abCover (abMeet a b) a := by rw [hmeet]; exact hUa
        have hcov_b : abCover (abMeet a b) b := by rw [hmeet]; exact hUb
        rcases husm a b hcov_a hcov_b with ⟨haJ, hbJ⟩
        let J := abJoin a b
        have hJV : abLE J V := by
          have haV : abLE a V := by
            have hle_all : ∀ j : Fin (k + 1), abLE a (c1' j) := fun j => by
              induction j using Fin.inductionOn with
              | zero => intro _ hx; exact hx
              | succ i ihi => exact fun x hx => (hmc1'.2.2 i).1.1 x (ihi x hx)
            rw [← hmc1'.2.1]; exact hle_all ⟨k, Nat.lt_succ_self k⟩
          have hbV : abLE b V := by
            have hle_all : ∀ j : Fin (l + 1), abLE b (c2' j) := fun j => by
              induction j using Fin.inductionOn with
              | zero => intro _ hx; exact hx
              | succ i ihi => exact fun x hx => (hmc2'.2.2 i).1.1 x (ihi x hx)
            rw [← hmc2'.2.1]; exact hle_all ⟨l, Nat.lt_succ_self l⟩
          exact (abJoin_spec a b).2.2 V haV hbV
        rcases exists_maxChain_in_interval A B n J V hJV (by have := dimOf_le_n V.val; omega) with ⟨p, cp, _, hmcp⟩
        let ca : Fin (p + 2) → ABInvSub A B := fun i => if hi : i.val = 0 then a else cp ⟨i.val - 1, by have := i.isLt; omega⟩
        let cb : Fin (p + 2) → ABInvSub A B := fun i => if hi : i.val = 0 then b else cp ⟨i.val - 1, by have := i.isLt; omega⟩
        have hmca : IsMaxChain a V ca := by
          refine ⟨rfl, ?_, fun i => ?_⟩
          · dsimp only [ca]; simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            exact hmcp.2.1
          · by_cases hi : i.val = 0
            · dsimp only [ca]
              have h0 : i.castSucc.val = 0 := by simp [hi]
              have h1' : i.succ.val ≠ 0 := by simp
              simp only [h0, h1', ↓reduceDIte]
              have heq0 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext (by simp [hi])
              rw [heq0, hmcp.1]; exact haJ
            · dsimp only [ca]
              have h0 : i.castSucc.val ≠ 0 := by simp [hi]
              have h1' : i.succ.val ≠ 0 := by simp
              simp only [h0, h1', ↓reduceDIte]
              have heq1 : (⟨i.castSucc.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) =
                  (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin p).castSucc := Fin.ext (by simp)
              have heq2 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) =
                  (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin p).succ := Fin.ext (by simp; omega)
              rw [heq1, heq2]; exact hmcp.2.2 ⟨i.val - 1, by have := i.isLt; omega⟩
        have hmcb : IsMaxChain b V cb := by
          refine ⟨rfl, ?_, fun i => ?_⟩
          · dsimp only [cb]; simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            exact hmcp.2.1
          · by_cases hi : i.val = 0
            · dsimp only [cb]
              have h0 : i.castSucc.val = 0 := by simp [hi]
              have h1' : i.succ.val ≠ 0 := by simp
              simp only [h0, h1', ↓reduceDIte]
              have heq0 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext (by simp [hi])
              rw [heq0, hmcp.1]; exact hbJ
            · dsimp only [cb]
              have h0 : i.castSucc.val ≠ 0 := by simp [hi]
              have h1' : i.succ.val ≠ 0 := by simp
              simp only [h0, h1', ↓reduceDIte]
              have heq1 : (⟨i.castSucc.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) =
                  (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin p).castSucc := Fin.ext (by simp)
              have heq2 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (p + 1)) =
                  (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin p).succ := Fin.ext (by simp; omega)
              rw [heq1, heq2]; exact hmcp.2.2 ⟨i.val - 1, by have := i.isLt; omega⟩
        have hkp : k = p + 1 := ih (p + 1) a V c1' ca hmc1' hmca
        have hlp : p + 1 = l := by
          have hcb_ih : ∀ (k' : Nat) (hk' : k' = p + 1),
              (∀ l' (U' V' : ABInvSub A B) (x1 : Fin (k' + 1) → ABInvSub A B) (x2 : Fin (l' + 1) → ABInvSub A B),
                IsMaxChain U' V' x1 → IsMaxChain U' V' x2 → k' = l') → p + 1 = l := by
            intro k' hk' hfn; subst hk'; exact hfn l b V cb c2' hmcb hmc2'
          exact hcb_ih k hkp ih
        omega

theorem usm_implies_graded {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (husm : IsUpperSemimodular A B) : IsGraded A B :=
  fun k1 k2 c1 c2 h1 h2 => usm_implies_graded_interval A B husm k1 k2 (abBot A B) (abTop A B) c1 c2 h1 h2

/-- **Main Theorem 2 (`universal_cover_jump_and_converse_grading_criterion`)**:
For EVERY linear pair `(A, B)` over EVERY `Field K` (without requiring controllability!):
1. Every cover `W₁ ≺ W₂` in `I(A, B)` satisfies `dim W₂ - dim W₁ ≤ max 1 (n - dim(im B))`;
2. Every cover with `d := dim W₂ - dim W₁ ≥ 2` satisfies `2 ≤ d ≤ n - dim(im B)` and produces a
   monic irreducible polynomial `p ∈ K[t]` of exact degree `d`;
3. Upper semimodularity unconditionally implies gradedness (Birkhoff's chain theorem);
4. **Unconditional Converse Criterion**: If `K` has NO monic irreducible polynomial of degree `d`
   with `2 ≤ d ≤ n - dim(im B)`, then EVERY cover in `I(A, B)` has `Δdim = 1`, hence `I(A, B)` is
   upper semimodular and graded of uniform height `n`! -/
theorem universal_cover_jump_and_converse_grading_criterion {n m : Nat}
    (A : Mat K n n) (B : Mat K n m) :
    (∀ W1 W2 : ABInvSub A B, abCover W1 W2 → dimOf W2.val - dimOf W1.val ≤ max 1 (n - dimOf (imSub B))) ∧
    (∀ W1 W2 : ABInvSub A B, abCover W1 W2 → 2 ≤ dimOf W2.val - dimOf W1.val →
      dimOf W2.val - dimOf W1.val ≤ n - dimOf (imSub B) ∧
      ∃ p : Poly K, IsMonicIrred p (dimOf W2.val - dimOf W1.val)) ∧
    (IsUpperSemimodular A B → IsGraded A B) ∧
    ((∀ (d : Nat) (p : Poly K), 2 ≤ d → d ≤ n - dimOf (imSub B) → ¬ IsMonicIrred p d) →
      AllCoversDimOne A B ∧ IsUpperSemimodular A B ∧ IsGraded A B) := by
  refine ⟨fun _ _ hcov => universal_cover_jump_le_codim A B hcov,
          fun _ _ hcov hd2 => cover_jump_ge2_implies_irred_poly A B hcov hd2,
          fun husm => usm_implies_graded A B husm,
          fun hnoirred => ?_⟩
  have hdim1 : AllCoversDimOne A B := by
    intro W1 W2 hcov
    have hlt := dimOf_strict_mono hcov.1
    by_cases hge2 : 2 ≤ dimOf W2.val - dimOf W1.val
    · rcases cover_jump_ge2_implies_irred_poly A B hcov hge2 with ⟨hle_r, p, hp⟩
      exact False.elim (hnoirred _ p hge2 hle_r hp)
    · omega
  have h := allCoversDimOne_implies_usm_and_graded A B hdim1
  exact ⟨hdim1, h.1, h.2.1⟩

/-!
================================================================================
SECTION 4: CONTROLLABILITY, COMPLEMENT REDUCTION, HEYMANN'S LEMMA,
           CONTROL-CANONICAL POLE PLACEMENT & THEOREM 3
================================================================================
-/

/-- Kalman controllability of `(A, B)`: the only `A`-invariant subspace containing `im(B)` is `K^n`. -/
def IsControllable {n m : Nat} (A : Mat K n n) (B : Mat K n m) : Prop :=
  ∀ W : Subspace K n, (∀ x, W.mem x → W.mem (matVec A x)) → subLE (imSub B) W → W = topSub n

/-- Single-input controllability of `(A, b)`: `b, A b, ..., A^{n-1} b` form a basis of `K^n`. -/
def IsSingleInputControllable {n : Nat} (A : Mat K n n) (b : Vec K n) : Prop :=
  LinIndep (fun j : Fin n => matVec (matPow A j.val) b)

/-- `n` linearly independent vectors in `K^n` automatically form a basis of `topSub n`. -/
theorem basis_top_of_linIndep {n : Nat} {v : Fin n → Vec K n} (hli : LinIndep v) :
    IsBasis (topSub n) v := by
  refine ⟨hli, fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩
  apply Classical.byContradiction; intro hnot
  have hle := linIndep_le_ambient (linIndep_snoc hli hnot)
  omega

/-- Feedback invariance of controllability: `(A, B)` is controllable iff `(A + BF, B)` is. -/
theorem isControllable_feedback_iff {n m : Nat} (A : Mat K n n) (B : Mat K n m) (F : Mat K m n) :
    IsControllable (matAdd A (matMul B F)) B ↔ IsControllable A B := by
  constructor
  · intro hc W hA hB
    apply hc W _ hB
    intro x hx
    rw [matVec_matAdd, matVec_mul]
    exact W.add_mem (hA x hx) (hB _ ⟨matVec F x, rfl⟩)
  · intro hc W hAF hB
    apply hc W _ hB
    intro x hx
    have h1 := hAF x hx
    rw [matVec_matAdd, matVec_mul] at h1
    have h2 : matVec A x = vsub (vadd (matVec A x) (matVec B (matVec F x))) (matVec B (matVec F x)) := by
      dsimp only [vsub]; rw [vadd_assoc, vadd_neg, vadd_zero]
    rw [h2]
    exact W.sub_mem h1 (hB _ ⟨matVec F x, rfl⟩)

/-- **Heymann's Feedback Cyclization Lemma** (valid over EVERY `Field K`, including `F_2`!):
For any controllable pair `(A, B)` on `K^r` (`r ≥ 1`) and any nonzero `b = B u ∈ im(B)`, there
exists a state feedback `X : Mat K m r` such that `(A + B X, b)` is single-input controllable! -/
theorem heymann_lemma {r m : Nat} (hr : 1 ≤ r) (A : Mat K r r) (B : Mat K r m)
    (hctrl : IsControllable A B) {u : Vec K m} (hbu : matVec B u ≠ vzero r) :
    ∃ X : Mat K m r, IsSingleInputControllable (matAdd A (matMul B X)) (matVec B u) := by
  let b := matVec B u
  -- Helper: from any `(X, k)` with `b, A_X b, ..., A_X^{k-1} b` linearly independent (`1 ≤ k ≤ r`),
  -- by induction on `gap = r - k` we reach `k = r`!
  have hstep : ∀ (gap : Nat) (k : Nat) (X : Mat K m r),
      1 ≤ k → k + gap = r →
      LinIndep (fun j : Fin k => matVec (matPow (matAdd A (matMul B X)) j.val) b) →
      ∃ X' : Mat K m r, IsSingleInputControllable (matAdd A (matMul B X')) b := by
    intro gap; induction gap with
    | zero =>
      intro k X _ hkr hli
      have hkeq : k = r := by omega
      subst hkeq; exact ⟨X, hli⟩
    | succ g ih =>
      intro k X hk1 hkr hli
      let AX := matAdd A (matMul B X)
      let vk : Fin k → Vec K r := fun j => matVec (matPow AX j.val) b
      let Vk : Subspace K r := spanSub vk
      by_cases hmem : Vk.mem (matVec (matPow AX k) b)
      · -- `Vk` is `AX`-invariant and strictly smaller than `topSub r` (`dim Vk = k < r`)!
        have hVk_inv : ∀ x, Vk.mem x → Vk.mem (matVec AX x) := by
          rintro x ⟨c, rfl⟩
          rw [matVec_vsum]
          apply Vk.vsum_mem; intro j
          rw [matVec_smul]
          apply Vk.smul_mem
          have hpow : matVec AX (matVec (matPow AX j.val) b) = matVec (matPow AX (j.val + 1)) b :=
            (matPow_succ_vec AX j.val b).symm
          rw [hpow]
          by_cases hlt : j.val + 1 < k
          · exact inSpan_self vk ⟨j.val + 1, hlt⟩
          · have heq : j.val + 1 = k := by have := j.isLt; omega
            rw [heq]; exact hmem
        have hVk_ne_top : Vk ≠ topSub r := fun heq => by
          have h1 : dimOf Vk = k := dimOf_eq ⟨vk, hli, fun _ => Iff.rfl⟩
          rw [heq, dimOf_top] at h1; omega
        have hctrlX : IsControllable AX B := (isControllable_feedback_iff A B X).mpr hctrl
        have hnotB : ¬ subLE (imSub B) Vk := fun hsub => hVk_ne_top (hctrlX Vk hVk_inv hsub)
        have hex_u' : ∃ u' : Vec K m, ¬ Vk.mem (matVec B u') := by
          apply Classical.byContradiction; intro hnone
          apply hnotB; rintro x ⟨u', rfl⟩
          exact Classical.byContradiction fun hn => hnone ⟨u', hn⟩
        rcases hex_u' with ⟨u', hu'⟩
        -- Extend `vk` to a basis of `K^r` and define `ΔX` sending `vk (k - 1) ↦ u'` and all other basis vectors to `0`!
        rcases extend_linIndep_to_basis (topSub r) (r - k) k vk (by omega) hli (fun _ => trivial) with ⟨t, vAll, hbAll, hpref⟩
        have htot : k + t = r := hasDim_unique ⟨vAll, hbAll⟩ (hasDim_top r)
        let bR : Fin r → Vec K r := fun j => vAll ⟨j.val, by have := j.isLt; omega⟩
        have hbR : IsBasis (topSub r) bR := by
          refine ⟨fun c hc j => ?_, fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩
          · have hc' : vsum (fun s : Fin (k + t) => vsmul (c ⟨s.val, by have := s.isLt; omega⟩) (vAll s)) = vzero r := by
              funext i; have hci := congrFun hc i; dsimp only [vsum, vsmul, bR, vzero] at hci ⊢
              have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (f : Fin a1 → K),
                  finSum f = finSum (fun s : Fin a2 => f ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab f; subst hab; rfl
              rw [hcast r (k + t) htot.symm] at hci; exact hci
            exact hbAll.1 _ hc' ⟨j.val, by have := j.isLt; omega⟩
          · rcases (hbAll.2 x).mp trivial with ⟨c, rfl⟩
            refine ⟨fun j => c ⟨j.val, by have := j.isLt; omega⟩, ?_⟩
            funext i; dsimp only [vsum, vsmul, bR]
            have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (f : Fin a1 → K),
                finSum f = finSum (fun s : Fin a2 => f ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab f; subst hab; rfl
            rw [hcast r (k + t) htot.symm]
        rcases exists_mat_on_basis bR hbR (fun j => if j.val = k - 1 then u' else vzero m) with ⟨dX, hdX⟩
        let X1 : Mat K m r := matAdd X dX
        let AX1 : Mat K r r := matAdd A (matMul B X1)
        have hAX1_eq : ∀ x : Vec K r, matVec AX1 x = vadd (matVec AX x) (matVec B (matVec dX x)) := fun x => by
          dsimp only [AX1, AX, X1]
          rw [matVec_matAdd, matVec_matAdd, matVec_mul, matVec_mul, matVec_matAdd, matVec_add, vadd_assoc]
        -- Check `AX1^j b = AX^j b = vk j` for all `j < k`!
        have hpow_same : ∀ j : Nat, j < k → matVec (matPow AX1 j) b = matVec (matPow AX j) b := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ s ihs =>
            intro hs
            rw [matPow_succ_vec, matPow_succ_vec, ihs (by omega), hAX1_eq]
            have hbs : bR ⟨s, by omega⟩ = vk ⟨s, by omega⟩ := hpref ⟨s, by omega⟩
            change vadd (matVec AX (vk ⟨s, by omega⟩)) (matVec B (matVec dX (vk ⟨s, by omega⟩))) = _
            rw [← hbs, hdX]
            have hne : s ≠ k - 1 := by omega
            simp only [hne, ↓reduceIte, matVec_zero, vadd_zero, hbs]; rfl
        -- And `AX1^k b = AX^k b + B u' ∉ Vk`!
        have hpow_k : matVec (matPow AX1 k) b = vadd (matVec (matPow AX k) b) (matVec B u') := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv => lhs; rw [hk_eq]
          rw [matPow_succ_vec, hpow_same (k - 1) (by omega), hAX1_eq]
          have hbs : bR ⟨k - 1, by omega⟩ = vk ⟨k - 1, by omega⟩ := hpref ⟨k - 1, by omega⟩
          change vadd (matVec AX (vk ⟨k - 1, by omega⟩)) (matVec B (matVec dX (vk ⟨k - 1, by omega⟩))) = _
          rw [← hbs, hdX]
          simp only [↓reduceIte, hbs]
          congr 1
          dsimp only [vk]; rw [← matPow_succ_vec, ← hk_eq]
        have hnot_k : ¬ InSpan vk (matVec (matPow AX1 k) b) := by
          intro hin
          apply hu'
          have hbu_eq : matVec B u' = vsub (matVec (matPow AX1 k) b) (matVec (matPow AX k) b) := by
            rw [hpow_k]; dsimp only [vsub]; rw [vadd_comm (matVec (matPow AX k) b), vadd_assoc, vadd_neg, vadd_zero]
          rw [hbu_eq]; exact Vk.sub_mem hin hmem
        have hli1 : LinIndep (fun j : Fin (k + 1) => matVec (matPow AX1 j.val) b) := by
          have hsnoc := linIndep_snoc hli hnot_k
          intro c hc j
          apply hsnoc c _ j
          rw [← hc]; funext i; dsimp only [vsum, vsmul]
          apply finSum_congr; intro t
          by_cases ht : t.val < k
          · simp only [ht, ↓reduceDIte]; rw [hpow_same t.val ht]
          · have hteq : t.val = k := by have := t.isLt; omega
            simp only [ht, ↓reduceDIte]; rw [hteq]
        exact ih (k + 1) X1 (by omega) (by omega) hli1
      · -- `AX^k b ∉ Vk` ALREADY! Just extend `k → k + 1` with the SAME `X`!
        have hli1 : LinIndep (fun j : Fin (k + 1) => matVec (matPow AX j.val) b) := by
          have hsnoc := linIndep_snoc hli hmem
          intro c hc j
          apply hsnoc c _ j
          rw [← hc]; funext i; dsimp only [vsum, vsmul]
          apply finSum_congr; intro t
          by_cases ht : t.val < k
          · simp only [ht, ↓reduceDIte]; rfl
          · have hteq : t.val = k := by have := t.isLt; omega
            simp only [ht, ↓reduceDIte]; rw [hteq]
        exact ih (k + 1) X (by omega) (by omega) hli1
  -- Start with `X = 0, k = 1`: `b ≠ 0` is linearly independent!
  have hli1 : LinIndep (fun j : Fin 1 => matVec (matPow (matAdd A (matMul B (fun _ _ => fzero))) j.val) b) := by
    intro c hc j
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := j.isLt; omega)
    subst hj
    apply Classical.byContradiction; intro hnz
    apply hbu
    have hc0 : vsmul (c ⟨0, Nat.zero_lt_succ 0⟩) b = vzero r := by
      funext i; have hci := congrFun hc i
      dsimp only [vsum, vsmul, vzero] at hci ⊢
      simp only [finSum, fzero_add, matPow, matVec_id] at hci
      exact hci
    calc b = vsmul fone b := (vone_smul b).symm
      _ = vsmul (fmul (finv (c ⟨0, Nat.zero_lt_succ 0⟩)) (c ⟨0, Nat.zero_lt_succ 0⟩)) b := by rw [finv_mul hnz]
      _ = vsmul (finv (c ⟨0, Nat.zero_lt_succ 0⟩)) (vsmul (c ⟨0, Nat.zero_lt_succ 0⟩) b) := (vsmul_smul _ _ _).symm
      _ = vzero r := by rw [hc0, vsmul_zero]
  exact hstep (r - 1) 1 (fun _ _ => fzero) (Nat.le_refl 1) (by omega) hli1

/-- Control-canonical basis recursion `eBack 0 = b`, `eBack (k+1) = A (eBack k) - c_{r-1-k} • b`. -/
def ctrlCanonVec {r : Nat} (A : Mat K r r) (b : Vec K r) (c : Fin r → K) : Nat → Vec K r
  | 0 => b
  | k + 1 => vsub (matVec A (ctrlCanonVec A b c k)) (vsmul (if hk : k < r then c ⟨r - 1 - k, by omega⟩ else fzero) b)

/-- **Control-Canonical Pole Placement over EVERY `Field K`**:
Given a single-input controllable pair `(A, b)` on `K^r` (`r ≥ 1`) with `b = B u` and ANY monic
polynomial `f` of degree `r`, there exists a rank-1 feedback `ΔX : Mat K m r` such that
`T := A + B ΔX` satisfies:
1. `(T, b)` is STILL single-input controllable (cyclic basis `b, T b, ..., T^{r-1} b`); AND
2. `f(T) b = 0`! -/
theorem control_canonical_pole_placement {r m : Nat} (hr : 1 ≤ r) (A : Mat K r r) (B : Mat K r m)
    (u : Vec K m) (hsic : IsSingleInputControllable A (matVec B u))
    (f : Poly K) (hf : IsMonicDeg f r) :
    ∃ dX : Mat K m r,
      let T := matAdd A (matMul B dX)
      IsSingleInputControllable T (matVec B u) ∧
      polyEvalMat T f (matVec B u) = vzero r ∧
      ∀ x : Vec K r, ∃ a : K, matVec dX x = vsmul a u := by
  let b := matVec B u
  let v : Fin r → Vec K r := fun j => matVec (matPow A j.val) b
  have hbv : IsBasis (topSub r) v := basis_top_of_linIndep hsic
  rcases (hbv.2 (matVec (matPow A r) b)).mp trivial with ⟨c, hc⟩
  let d : Fin r → K := fun j => fneg (polyCoeff f j.val)
  let eBack : Nat → Vec K r := ctrlCanonVec A b c
  have heBack_exp : ∀ k : Nat, (hk : k < r) →
      eBack k = vsub (matVec (matPow A k) b)
        (vsum (fun j : Fin k => vsmul (c ⟨r - k + j.val, by have := j.isLt; omega⟩) (matVec (matPow A j.val) b))) := by
    intro k; induction k with
    | zero =>
      intro _; dsimp only [eBack, ctrlCanonVec, vsub]; rw [matPow, matVec_id]
      have hz : vsum (fun j : Fin 0 => vsmul (c ⟨r - 0 + j.val, by have := j.isLt; omega⟩) (matVec (matPow A j.val) b)) = vzero r := rfl
      rw [hz]; funext i; dsimp only [vadd, vneg, vzero]; rw [fneg_zero, fadd_zero]
    | succ t ih =>
      intro ht
      dsimp only [eBack, ctrlCanonVec]
      have hlt : t < r := by omega
      simp only [hlt, ↓reduceDIte]
      change vsub (matVec A (eBack t)) _ = _
      rw [ih hlt]
      dsimp only [vsub]
      rw [matVec_add, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, matVec_vsum, ← matPow_succ_vec]
      rw [vadd_assoc]; congr 1
      funext i; dsimp only [vadd, vneg, vsum, vsmul]
      rw [finSum_succ_head (fun j : Fin (t + 1) => fmul (c ⟨r - (t + 1) + j.val, by have := j.isLt; omega⟩) (matVec (matPow A j.val) b i))]
      rw [fneg_add_distrib, fadd_comm]
      congr 1
      · congr 1
        have hidx : (⟨r - 1 - t, by omega⟩ : Fin r) = ⟨r - (t + 1) + 0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx, matPow, matVec_id]
      · congr 1
        apply finSum_congr; intro j
        rw [matVec_smul, ← matPow_succ_vec]
        have hidx : (⟨r - t + j.val, by have := j.isLt; omega⟩ : Fin r) = ⟨r - (t + 1) + (j.val + 1), by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; rfl
  have hAe_last : matVec A (eBack (r - 1)) = vsmul (c ⟨0, by omega⟩) b := by
    rw [heBack_exp (r - 1) (by omega)]
    dsimp only [vsub]
    rw [matVec_add, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, matVec_vsum, ← matPow_succ_vec]
    have hr1 : r - 1 + 1 = r := by omega
    rw [hr1, ← hc]
    funext i; dsimp only [vadd, vneg, vsum, vsmul, v]
    have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
        finSum g = finSum (fun t : Fin a2 => g ⟨t.val, hab ▸ t.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
    rw [hcast r ((r - 1) + 1) (by omega), finSum_succ_head]
    have h0 : matVec (matPow A 0) b = b := matVec_id b
    have htail : finSum (fun j : Fin (r - 1) => matVec A (vsmul (c ⟨r - (r - 1) + j.val, by have := j.isLt; omega⟩) (matVec (matPow A j.val) b)) i) =
        finSum (fun j : Fin (r - 1) => fmul (c ⟨j.val + 1, by have := j.isLt; omega⟩) (matVec (matPow A (j.val + 1)) b i)) := by
      apply finSum_congr; intro j
      rw [matVec_smul, ← matPow_succ_vec]
      have hidx : (⟨r - (r - 1) + j.val, by have := j.isLt; omega⟩ : Fin r) = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; rfl
    rw [htail, fadd_assoc]
    simp only [Fin.val_succ]
    rw [fadd_neg, fadd_zero]
    change fmul (c ⟨0, by omega⟩) (matVec (matPow A 0) b i) = _
    rw [h0]
  -- `e := fun k : Fin r => eBack k.val` is linearly independent (hence a basis of `K^r`)!
  let e : Fin r → Vec K r := fun k => eBack k.val
  have he_li : LinIndep e := by
    -- By backward induction on `j = r - 1, ..., 0`, coefficient `α j = 0`:
    intro α hα
    have hzero_from : ∀ (s : Nat) (j : Fin r), r - s ≤ j.val → α j = fzero := by
      intro s; induction s with
      | zero => intro j hj; have := j.isLt; omega
      | succ m ihm =>
        intro j hj
        by_cases hgt : r - m ≤ j.val
        · exact ihm j hgt
        · have hj_eq : j.val = r - (m + 1) := by omega
          -- Every `k > j` has `α k = 0`, and every `eBack k` (`k ≤ j`) lies in `span(v_0, ..., v_j)` with `v_j` coeff `1` only at `k = j`!
          -- Expand `∑_{k < r} α k • eBack k = 0` in the `v`-basis: `α j • v_j` is the unique `v_j`-component!
          have hcomb : InSpan (fun t : Fin j.val => v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩) (vsmul (α j) (v j)) := by
            -- Rewrite `∑_{k < r} α k • eBack k = 0` as `α j • v_j = -(terms in span(v_0, ..., v_{j-1}))`!
            let S : Subspace K r := spanSub (fun t : Fin j.val => v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩)
            have he_lt_S : ∀ k : Fin r, k.val < j.val → S.mem (e k) := fun k hk => by
              dsimp only [e]; rw [heBack_exp k.val k.isLt]
              apply S.sub_mem
              · exact inSpan_self (fun t : Fin j.val => v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩) ⟨k.val, hk⟩
              · apply S.vsum_mem; intro t
                apply S.smul_mem
                exact inSpan_self (fun t' : Fin j.val => v ⟨t'.val, Nat.lt_trans t'.isLt j.isLt⟩) ⟨t.val, by have := t.isLt; omega⟩
            have he_j_diff : S.mem (vsub (v j) (e j)) := by
              dsimp only [e]; rw [heBack_exp j.val j.isLt]
              have hsub : vsub (v j) (vsub (v j) (vsum (fun t : Fin j.val => vsmul (c ⟨r - j.val + t.val, by have := t.isLt; omega⟩) (v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩)))) =
                  vsum (fun t : Fin j.val => vsmul (c ⟨r - j.val + t.val, by have := t.isLt; omega⟩) (v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩)) := by
                funext i; dsimp only [vsub, vadd, vneg]
                rw [fneg_add_distrib, fneg_neg, ← fadd_assoc, fadd_neg, fzero_add]
              rw [hsub]
              exact ⟨fun t => c ⟨r - j.val + t.val, by have := t.isLt; omega⟩, rfl⟩
            have hsum_in_S : S.mem (vsmul (α j) (e j)) := by
              have hsum0 : S.mem (vsum (fun k : Fin r => if k = j then vzero r else vsmul (α k) (e k))) := by
                apply S.vsum_mem; intro k
                by_cases hkj : k = j
                · simp only [hkj, ↓reduceIte]; exact S.zero_mem
                · simp only [hkj, ↓reduceIte]
                  by_cases hlt : k.val < j.val
                  · exact S.smul_mem (α k) (he_lt_S k hlt)
                  · have hgt' : r - m ≤ k.val := by have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h); omega
                    rw [ihm k hgt', vzero_smul]; exact S.zero_mem
              have heq_neg : vsmul (α j) (e j) = vneg (vsum (fun k : Fin r => if k = j then vzero r else vsmul (α k) (e k))) := by
                funext i; have hci := congrFun hα i; dsimp only [vsum, vsmul, vneg, vzero] at hci ⊢
                have hsplit : finSum (fun k : Fin r => fmul (α k) (e k i)) =
                    fadd (fmul (α j) (e j i)) (finSum (fun k : Fin r => if k = j then fzero else fmul (α k) (e k i))) := by
                  have h1 : ∀ k : Fin r, fmul (α k) (e k i) =
                      fadd (if k = j then fmul (α j) (e j i) else fzero)
                           (if k = j then fzero else fmul (α k) (e k i)) := fun k => by
                    by_cases h : k = j
                    · subst h; simp only [↓reduceIte, fadd_zero]
                    · simp only [h, ↓reduceIte, fzero_add]
                  rw [finSum_congr h1, finSum_add, finSum_single]
                rw [hsplit] at hci
                have hcongr : finSum (fun k : Fin r => (if k = j then vzero r else vsmul (α k) (e k)) i) =
                    finSum (fun k : Fin r => if k = j then fzero else fmul (α k) (e k i)) := by
                  apply finSum_congr; intro k; by_cases h : k = j <;> simp [h, vzero, vsmul]
                rw [hcongr]
                apply fadd_left_cancel (a := finSum (fun k : Fin r => if k = j then fzero else fmul (α k) (e k i)))
                rw [fadd_neg, fadd_comm]; exact hci
              rw [heq_neg]; exact S.neg_mem hsum0
            have hadd : vsmul (α j) (v j) = vadd (vsmul (α j) (vsub (v j) (e j))) (vsmul (α j) (e j)) := by
              rw [← vsmul_add]; congr 1; dsimp only [vsub]; rw [vadd_assoc, vneg_add, vadd_zero]
            rw [hadd]; exact S.add_mem (S.smul_mem (α j) he_j_diff) hsum_in_S
          rcases hcomb with ⟨γ, hγ⟩
          -- Use `hsic : LinIndep v` to read off `α j = 0`!
          let coeff : Fin r → K := fun k =>
            if hk : k = j then α j
            else if hlt : k.val < j.val then fneg (γ ⟨k.val, hlt⟩)
            else fzero
          have hdep : vsum (fun k : Fin r => vsmul (coeff k) (v k)) = vzero r := by
            funext i; dsimp only [vsum, vsmul, vzero]
            have hsplit : finSum (fun k : Fin r => fmul (coeff k) (v k i)) =
                fadd (fmul (α j) (v j i))
                     (finSum (fun k : Fin r => if hlt : k.val < j.val then fneg (fmul (γ ⟨k.val, hlt⟩) (v k i)) else fzero)) := by
              have h1 : ∀ k : Fin r, fmul (coeff k) (v k i) =
                  fadd (if k = j then fmul (α j) (v j i) else fzero)
                       (if hlt : k.val < j.val then fneg (fmul (γ ⟨k.val, hlt⟩) (v k i)) else fzero) := fun k => by
                dsimp only [coeff]
                by_cases hk : k = j
                · subst hk; simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, fadd_zero]
                · simp only [hk, ↓reduceDIte, ↓reduceIte, fzero_add]
                  by_cases hlt : k.val < j.val
                  · simp only [hlt, ↓reduceDIte, fneg_mul]
                  · simp only [hlt, ↓reduceDIte, fzero_mul]
              rw [finSum_congr h1, finSum_add, finSum_single]
            rw [hsplit]
            have hsum_lt : finSum (fun k : Fin r => if hlt : k.val < j.val then fneg (fmul (γ ⟨k.val, hlt⟩) (v k i)) else fzero) =
                fneg (fmul (α j) (v j i)) := by
              have hγi := congrFun hγ i; dsimp only [vsum, vsmul] at hγi
              rw [← hγi, ← finSum_neg]
              -- Match `finSum` over `Fin r` restricted to `< j.val` with `finSum` over `Fin j.val`:
              have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
                  finSum g = finSum (fun t : Fin a2 => g ⟨t.val, hab ▸ t.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
              rw [hcast r (j.val + (r - j.val)) (by have := j.isLt; omega), finSum_add_split]
              have h1 : ∀ t : Fin j.val,
                  (if hlt : (⟨t.val, by have := t.isLt; have := j.isLt; omega⟩ : Fin r).val < j.val
                   then fneg (fmul (γ ⟨t.val, hlt⟩) (v ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩ i)) else fzero) =
                  fneg (fmul (γ t) (v ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩ i)) := fun t => by
                simp only [t.isLt, ↓reduceDIte]
              have h2 : ∀ t : Fin (r - j.val),
                  (if hlt : (⟨j.val + t.val, by have := t.isLt; omega⟩ : Fin r).val < j.val
                   then fneg (fmul (γ ⟨j.val + t.val, hlt⟩) (v ⟨j.val + t.val, by have := t.isLt; omega⟩ i)) else fzero) = fzero := fun t => by
                have hnot : ¬ (j.val + t.val < j.val) := by omega
                simp only [hnot, ↓reduceDIte]
              rw [finSum_congr h1, finSum_congr h2, finSum_zero, fadd_zero]
            rw [hsum_lt, fadd_neg]
          have hcj := hsic coeff hdep j
          dsimp only [coeff] at hcj; simp only [↓reduceDIte] at hcj; exact hcj
    intro j; exact hzero_from r j (by simp)
  have hbe : IsBasis (topSub r) e := basis_top_of_linIndep he_li
  -- Define rank-1 feedback `dX` on basis `e`: `dX (e k) = (d_{r-1-k} - c_{r-1-k}) • u`!
  rcases exists_mat_on_basis e hbe (fun k => vsmul (fsub (d ⟨r - 1 - k.val, by omega⟩) (c ⟨r - 1 - k.val, by omega⟩)) u) with ⟨dX, hdX⟩
  let T : Mat K r r := matAdd A (matMul B dX)
  -- Check `T (e k)` for `k < r - 1` and `k = r - 1`:
  have hTe_lt : ∀ k : Nat, (hk : k + 1 < r) →
      matVec T (eBack k) = vadd (eBack (k + 1)) (vsmul (d ⟨r - 1 - k, by omega⟩) b) := by
    intro k hk
    dsimp only [T]
    rw [matVec_matAdd, matVec_mul]
    have hek : eBack k = e ⟨k, by omega⟩ := rfl
    rw [hek, hdX ⟨k, by omega⟩, matVec_smul]
    change vadd (matVec A (eBack k)) (vsmul (fsub (d ⟨r - 1 - k, by omega⟩) (c ⟨r - 1 - k, by omega⟩)) b) = _
    dsimp only [eBack, ctrlCanonVec]
    have hkr : k < r := by omega
    simp only [hkr, ↓reduceDIte]
    funext i; dsimp only [vadd, vsub, vsmul, vneg, fsub, d]
    rw [fadd_mul, fneg_mul, fneg_mul, fadd_comm (fneg (fmul (polyCoeff f _) (b i))), ← fadd_assoc]
  have hTe_last : matVec T (eBack (r - 1)) = vsmul (d ⟨0, by omega⟩) b := by
    dsimp only [T]
    rw [matVec_matAdd, matVec_mul]
    have hek : eBack (r - 1) = e ⟨r - 1, by omega⟩ := rfl
    rw [hek, hdX ⟨r - 1, by omega⟩, matVec_smul]
    change vadd (matVec A (eBack (r - 1))) (vsmul (fsub (d ⟨r - 1 - (r - 1), by omega⟩) (c ⟨r - 1 - (r - 1), by omega⟩)) b) = _
    rw [hAe_last]
    have hfin : (⟨r - 1 - (r - 1), by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]
    funext i; dsimp only [vadd, vsmul, fsub, d]
    rw [fadd_mul, fneg_mul, fneg_mul, fadd_comm (fneg (fmul (polyCoeff f _) (b i))), ← fadd_assoc, fadd_neg, fzero_add]
  have hTpow : ∀ k : Nat, k < r →
      matVec (matPow T k) b = vadd (eBack k)
        (vsum (fun j : Fin k => vsmul (d ⟨r - 1 - j.val, by have := j.isLt; omega⟩) (matVec (matPow T (k - 1 - j.val)) b))) := by
    intro k; induction k with
    | zero =>
      intro _; rw [matPow, matVec_id]; dsimp only [eBack, ctrlCanonVec]
      have hz : vsum (fun j : Fin 0 => vsmul (d ⟨r - 1 - j.val, by have := j.isLt; omega⟩) (matVec (matPow T (0 - 1 - j.val)) b)) = vzero r := rfl
      rw [hz, vadd_zero]
    | succ t ih =>
      intro ht
      rw [matPow_succ_vec, ih (by omega), matVec_add, hTe_lt t ht, matVec_vsum, vadd_assoc]
      congr 1
      funext i; dsimp only [vadd, vsum, vsmul]
      simp only [finSum, fadd_comm (fmul (d ⟨r - 1 - t, by omega⟩) (b i))]
      congr 1
      · apply finSum_congr; intro j
        rw [matVec_smul, ← matPow_succ_vec]
        have hidx : t - 1 - j.val + 1 = t + 1 - 1 - j.val := by have := j.isLt; omega
        rw [hidx]; rfl
      · have h0 : t + 1 - 1 - t = 0 := by omega
        rw [h0, matPow, matVec_id]
  have hTr : matVec (matPow T r) b = vsum (fun j : Fin r => vsmul (d j) (matVec (matPow T j.val) b)) := by
    have hTr_step : matVec (matPow T r) b = matVec T (matVec (matPow T (r - 1)) b) := by
      have h := matPow_succ_vec T (r - 1) b
      have hpow_eq : matPow T (r - 1 + 1) = matPow T r := congrArg (matPow T) (by omega)
      rw [hpow_eq] at h; exact h
    rw [hTr_step, hTpow (r - 1) (by omega), matVec_add, hTe_last, matVec_vsum]
    -- Reverse `finSum` order: `j ↦ r - 1 - j`!
    funext i; dsimp only [vadd, vsum, vsmul]
    have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
        finSum g = finSum (fun t : Fin a2 => g ⟨t.val, hab ▸ t.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
    rw [hcast r ((r - 1) + 1) (by omega), finSum_succ_head]
    congr 1
    · rw [matPow, matVec_id]
    · -- `∑_{j < r - 1} d_{r-1-j} T^{r-1-j} b = ∑_{k < r - 1} d_{k+1} T^{k+1} b` by reversing index `j ↦ (r - 2) - j`!
      have hterm : finSum (fun j : Fin (r - 1) => matVec T (vsmul (d ⟨r - 1 - j.val, by have := j.isLt; omega⟩) (matVec (matPow T (r - 1 - 1 - j.val)) b)) i) =
          finSum (fun j : Fin (r - 1) => fmul (d ⟨r - 1 - j.val, by have := j.isLt; omega⟩) (matVec (matPow T (r - 1 - j.val)) b i)) := by
        apply finSum_congr; intro j
        rw [matVec_smul, ← matPow_succ_vec]
        have hidx : r - 1 - 1 - j.val + 1 = r - 1 - j.val := by have := j.isLt; omega
        rw [hidx]; rfl
      rw [hterm]
      have hrev : ∀ (m : Nat) (g : Fin m → K),
          finSum g = finSum (fun k : Fin m => g ⟨m - 1 - k.val, by have := k.isLt; omega⟩) := by
        intro m g
        have h1 : ∀ j : Fin m, g j =
            finSum (fun k : Fin m => if k = ⟨m - 1 - j.val, by have := j.isLt; omega⟩ then g j else fzero) := fun j =>
          (finSum_single _ _).symm
        rw [finSum_congr h1, finSum_comm]
        apply finSum_congr; intro k
        have h2 : ∀ j : Fin m,
            (if k = ⟨m - 1 - j.val, by have := j.isLt; omega⟩ then g j else fzero) =
            if j = ⟨m - 1 - k.val, by have := k.isLt; omega⟩ then g ⟨m - 1 - k.val, by have := k.isLt; omega⟩ else fzero := fun j => by
          by_cases hj : j = ⟨m - 1 - k.val, by have := k.isLt; omega⟩
          · subst hj
            have hkeq : (⟨m - 1 - (m - 1 - k.val), by have := k.isLt; omega⟩ : Fin m) = k :=
              Fin.ext (by dsimp; have := k.isLt; omega)
            rw [hkeq]; simp only [↓reduceIte]
          · have hjv : j.val ≠ m - 1 - k.val := fun h => hj (Fin.ext h)
            have hkne : k ≠ ⟨m - 1 - j.val, by have := j.isLt; omega⟩ := fun h => hjv (by
              have := congrArg Fin.val h; dsimp at this; have := j.isLt; have := k.isLt; omega)
            simp only [hj, hkne, ↓reduceIte]
        rw [finSum_congr h2, finSum_single]
      rw [hrev (r - 1)]
      apply finSum_congr; intro k
      have hidx : r - 1 - (r - 1 - 1 - k.val) = k.val + 1 := by have := k.isLt; omega
      have hfin : (⟨r - 1 - (r - 1 - 1 - k.val), by have := k.isLt; omega⟩ : Fin r) = ⟨k.val + 1, by have := k.isLt; omega⟩ :=
        Fin.ext hidx
      rw [hfin, hidx]; rfl
  -- Show `f = monicPolyFromSub d`, so `polyEvalMat T f b = T^r b - ∑ d_j T^j b = 0`!
  have hf_eq : f = monicPolyFromSub d := by
    have hmon := monicPolyFromSub_isMonicDeg d
    apply poly_eq_of_len_and_coeff (by rw [hf.1, hmon.1])
    intro i
    by_cases hi : i < r
    · have hcoeff_of : ∀ {k : Nat} (g : Fin k → K) (j : Nat) (hj : j < k),
          polyCoeff (polyOfCoeffs g ++ [fone]) j = g ⟨j, hj⟩ := by
        intro k; induction k with
        | zero => intro _ j hj; omega
        | succ t ih =>
          intro g j hj
          cases j with
          | zero => rfl
          | succ j' => exact ih (fun s => g s.succ) j' (by omega)
      dsimp only [monicPolyFromSub]
      rw [hcoeff_of (fun j : Fin r => fneg (d j)) i hi]
      dsimp only [d]; rw [fneg_neg]
    · by_cases hi2 : i = r
      · rw [hi2]
        have h1 := polyCoeff_last hf.2; rw [hf.1, Nat.add_sub_cancel] at h1
        have h2 := polyCoeff_last hmon.2; rw [hmon.1, Nat.add_sub_cancel] at h2
        rw [h1, h2]
      · rw [polyCoeff_ge_length (by rw [hf.1]; omega), polyCoeff_ge_length (by rw [hmon.1]; omega)]
  have hfT : polyEvalMat T f b = vzero r := by
    rw [hf_eq, polyEvalMat_monicPolyFromSub, hTr]
    funext i; exact fadd_neg _
  -- Show `T^0 b, ..., T^{r-1} b` span `topSub r` (since `eBack k ∈ span(T^0 b, ..., T^k b)`), hence are linearly independent!
  have hTspan : ∀ k : Fin r, InSpan (fun j : Fin r => matVec (matPow T j.val) b) (e k) := fun k => by
    let S := spanSub (fun j : Fin r => matVec (matPow T j.val) b)
    have he_eq : e k = vsub (matVec (matPow T k.val) b)
        (vsum (fun j : Fin k.val => vsmul (d ⟨r - 1 - j.val, by have := j.isLt; have := k.isLt; omega⟩)
                                          (matVec (matPow T (k.val - 1 - j.val)) b))) := by
      dsimp only [e]; rw [hTpow k.val k.isLt]
      dsimp only [vsub]; rw [vadd_assoc, vadd_neg, vadd_zero]
    rw [he_eq]
    apply S.sub_mem (inSpan_self _ k)
    apply S.vsum_mem; intro j
    apply S.smul_mem
    exact inSpan_self _ ⟨k.val - 1 - j.val, by have := k.isLt; omega⟩
  have hTsic : IsSingleInputControllable T b := by
    -- Any `r` vectors spanning `K^r` are linearly independent (by Steinitz exchange)!
    let w : Fin r → Vec K r := fun j => matVec (matPow T j.val) b
    have hspAll : ∀ x : Vec K r, InSpan w x := fun x => by
      rcases (hbe.2 x).mp trivial with ⟨α, rfl⟩
      exact (spanSub w).vsum_mem _ (fun k => (spanSub w).smul_mem (α k) (hTspan k))
    intro α hα j0
    apply Classical.byContradiction; intro hnz
    -- Eliminate `w j0` to span `K^r` with `r - 1` vectors, contradicting `linIndep_le_span` on `e`!
    let skip : Fin (r - 1) → Fin r := fun k =>
      if hk : k.val < j0.val then ⟨k.val, Nat.lt_trans hk j0.isLt⟩
      else ⟨k.val + 1, by have := k.isLt; omega⟩
    let w' : Fin (r - 1) → Vec K r := fun k => w (skip k)
    have hmem_j0 : InSpan w' (w j0) := by
      refine ⟨fun k => fneg (fmul (finv (α j0)) (α (skip k))), ?_⟩
      funext i; have hi := congrFun hα i; dsimp only [vsum, vsmul, w', vzero] at hi ⊢
      have hsplit : finSum (fun j : Fin r => fmul (α j) (w j i)) =
          fadd (fmul (α j0) (w j0 i)) (finSum (fun k : Fin (r - 1) => fmul (α (skip k)) (w (skip k) i))) := by
        have h1 : ∀ j : Fin r, fmul (α j) (w j i) =
            fadd (if j = j0 then fmul (α j0) (w j0 i) else fzero)
                 (if j = j0 then fzero else fmul (α j) (w j i)) := fun j => by
          by_cases h : j = j0
          · subst h; simp only [↓reduceIte, fadd_zero]
          · simp only [h, ↓reduceIte, fzero_add]
        rw [finSum_congr h1, finSum_add, finSum_single]
        congr 1
        have hskip_ne : ∀ k : Fin (r - 1), skip k ≠ j0 := fun k h => by
          dsimp only [skip] at h; split at h
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
        have hskip_inj : ∀ k1 k2 : Fin (r - 1), skip k1 = skip k2 → k1 = k2 := fun k1 k2 h => by
          dsimp only [skip] at h; split at h <;> split at h
          · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        have h2 : ∀ k : Fin (r - 1), fmul (α (skip k)) (w (skip k) i) =
            finSum (fun j : Fin r => if j = skip k then (if j = j0 then fzero else fmul (α j) (w j i)) else fzero) := fun k => by
          have hc' : ∀ j : Fin r, (if j = skip k then (if j = j0 then fzero else fmul (α j) (w j i)) else fzero) =
              if j = skip k then fmul (α (skip k)) (w (skip k) i) else fzero := fun j => by
            by_cases h : j = skip k
            · subst h; simp only [hskip_ne k, ↓reduceIte]
            · simp only [h, ↓reduceIte]
          rw [finSum_congr hc', finSum_single]
        rw [finSum_congr h2, finSum_comm]
        apply finSum_congr; intro j
        by_cases hj : j = j0
        · rw [hj]; simp only [↓reduceIte]
          rw [finSum_congr (fun k => by split <;> rfl), finSum_zero]
        · simp only [hj, ↓reduceIte]
          have hne_v : j.val ≠ j0.val := fun h => hj (Fin.ext h)
          let kj : Fin (r - 1) := if hlt : j.val < j0.val then ⟨j.val, by have := j0.isLt; omega⟩
                                  else ⟨j.val - 1, by have := j.isLt; omega⟩
          have hskj : skip kj = j := by
            dsimp only [skip, kj]
            by_cases hlt : j.val < j0.val
            · simp only [hlt, ↓reduceDIte]
            · have hnot : ¬ (j.val - 1 < j0.val) := by omega
              simp only [hlt, hnot, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          have h3 : ∀ k : Fin (r - 1), (if j = skip k then fmul (α j) (w j i) else fzero) =
              if k = kj then fmul (α j) (w j i) else fzero := fun k => by
            by_cases hk : k = kj
            · subst hk; rw [hskj]; simp only [↓reduceIte]
            · have hne2 : j ≠ skip k := fun h => hk (hskip_inj k kj (h.symm.trans hskj.symm))
              simp only [hk, hne2, ↓reduceIte]
          rw [finSum_congr h3, finSum_single]
      rw [hsplit] at hi
      have hneg_eq : fmul (α j0) (w j0 i) = fneg (finSum (fun k : Fin (r - 1) => fmul (α (skip k)) (w (skip k) i))) := by
        apply fadd_left_cancel (a := finSum (fun k : Fin (r - 1) => fmul (α (skip k)) (w (skip k) i)))
        rw [fadd_neg, fadd_comm]; exact hi
      calc finSum (fun k : Fin (r - 1) => fmul (fneg (fmul (finv (α j0)) (α (skip k)))) (w (skip k) i))
          = finSum (fun k : Fin (r - 1) => fmul (fneg (finv (α j0))) (fmul (α (skip k)) (w (skip k) i))) :=
              finSum_congr (fun k => by rw [fneg_mul, fneg_mul, fmul_assoc])
        _ = fmul (fneg (finv (α j0))) (finSum (fun k : Fin (r - 1) => fmul (α (skip k)) (w (skip k) i))) :=
              finSum_mul_left _ _
        _ = fmul (finv (α j0)) (fneg (finSum (fun k : Fin (r - 1) => fmul (α (skip k)) (w (skip k) i)))) := by
              rw [fneg_mul, fmul_neg]
        _ = fmul (finv (α j0)) (fmul (α j0) (w j0 i)) := by rw [← hneg_eq]
        _ = w j0 i := by rw [← fmul_assoc, finv_mul hnz, fone_mul]
    have hsp' : ∀ k : Fin r, InSpan w' (e k) := fun k => by
      rcases hspAll (e k) with ⟨β, hβ⟩
      rw [← hβ]
      apply (spanSub w').vsum_mem; intro j
      apply (spanSub w').smul_mem
      by_cases hj : j = j0
      · subst hj; exact hmem_j0
      · have hne_v : j.val ≠ j0.val := fun h => hj (Fin.ext h)
        let kj : Fin (r - 1) := if hlt : j.val < j0.val then ⟨j.val, by have := j0.isLt; omega⟩
                                else ⟨j.val - 1, by have := j.isLt; omega⟩
        have hskj : skip kj = j := by
          dsimp only [skip, kj]
          by_cases hlt : j.val < j0.val
          · simp only [hlt, ↓reduceDIte]
          · have hnot : ¬ (j.val - 1 < j0.val) := by omega
            simp only [hlt, hnot, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        rw [← hskj]; exact inSpan_self w' kj
    have hle := linIndep_le_span (r - 1) r e w' he_li hsp'
    omega
  refine ⟨dX, hTsic, hfT, fun x => ?_⟩
  rcases (hbe.2 x).mp trivial with ⟨α, rfl⟩
  rw [matVec_vsum]
  refine ⟨finSum (fun k : Fin r => fmul (α k) (fsub (d ⟨r - 1 - k.val, by omega⟩) (c ⟨r - 1 - k.val, by omega⟩))), ?_⟩
  funext i; dsimp only [vsum, vsmul]
  rw [← finSum_mul_right]
  apply finSum_congr; intro k
  rw [matVec_smul, hdX k]; dsimp only [vsmul]; rw [fmul_assoc]

/-! ### Complement Reduction `K^n = W₀ ⊕ im(B)` and Irreducible-Atom Construction -/

/-- **Complement Reduction Package**: For any controllable `(A, B)` on `K^n` with `mB = dim(im B)`
and `r = n - mB ≥ 1`, there exists an explicit direct-sum decomposition `K^n = W₀ ⊕ im(B)` with
basis `(w_0, ..., w_{r-1}, b_0, ..., b_{mB-1})`, coordinate maps `iotaW : K^r → K^n`,
`iotaB : K^{mB} → K^n`, `projW : K^n → K^r`, `projB : K^n → K^{mB}`, reduced controllable pair
`(A11, A12)` on `K^r`, and for every `X : Mat K mB r`, the complement subspace
`W_X = { iotaW(w) + iotaB(X w) }` lies in `I(A, B)` and satisfies:
`∀ U ⊆ W_X, IsABInv A B U ↔ (A11 + A12 X) preserves projW(U)`! -/
structure ComplementReduction {n m : Nat} (A : Mat K n n) (B : Mat K n m) (r mB : Nat) where
  hr_eq : r + mB = n
  iotaW : Mat K n r
  iotaB : Mat K n mB
  projW : Mat K r n
  projB : Mat K mB n
  projW_iotaW : matMul projW iotaW = matId r
  projW_iotaB : ∀ u : Vec K mB, matVec projW (matVec iotaB u) = vzero r
  projB_iotaW : ∀ w : Vec K r, matVec projB (matVec iotaW w) = vzero mB
  projB_iotaB : matMul projB iotaB = matId mB
  recon : ∀ x : Vec K n, vadd (matVec iotaW (matVec projW x)) (matVec iotaB (matVec projB x)) = x
  imB_eq : ∀ x : Vec K n, (imSub B).mem x ↔ ∃ u : Vec K mB, matVec iotaB u = x
  A11 : Mat K r r
  A12 : Mat K r mB
  A11_def : A11 = matMul projW (matMul A iotaW)
  A12_def : A12 = matMul projW (matMul A iotaB)

/-- Construct the exact complement reduction for ANY linear pair `(A, B)`. -/
theorem exists_complement_reduction {n m : Nat} (A : Mat K n n) (B : Mat K n m) :
    Nonempty (ComplementReduction A B (n - dimOf (imSub B)) (dimOf (imSub B))) := by
  let mB := dimOf (imSub B)
  let r := n - mB
  have hmB_le : mB ≤ n := dimOf_le_n (imSub B)
  rcases dimOf_spec (imSub B) with ⟨bB, hliB, hspB⟩
  rcases extend_linIndep_to_basis (topSub n) r mB bB (by omega) hliB (fun _ => trivial) with ⟨k, vAll, hbAll, hpref⟩
  have htot : mB + k = n := hasDim_unique ⟨vAll, hbAll⟩ (hasDim_top n)
  have hkr : k = r := by omega
  -- Reorder basis as `(w_0, ..., w_{r-1}, b_0, ..., b_{mB-1})`!
  let bW : Fin r → Vec K n := fun j => vAll ⟨mB + j.val, by have := j.isLt; omega⟩
  let bTot : Fin n → Vec K n := fun t =>
    if ht : t.val < r then bW ⟨t.val, ht⟩ else bB ⟨t.val - r, by have := t.isLt; omega⟩
  have hbTot : IsBasis (topSub n) bTot := by
    -- Bijection `perm : Fin n → Fin (mB + k)` swapping the two blocks!
    let perm : Fin n → Fin (mB + k) := fun t =>
      if ht : t.val < r then ⟨mB + t.val, by omega⟩ else ⟨t.val - r, by have := t.isLt; omega⟩
    let invP : Fin (mB + k) → Fin n := fun s =>
      if hs : s.val < mB then ⟨r + s.val, by omega⟩ else ⟨s.val - mB, by have := s.isLt; omega⟩
    have hpi : ∀ s, perm (invP s) = s := fun s => by
      dsimp only [perm, invP]
      by_cases hs : s.val < mB
      · have hnot : ¬ (r + s.val < r) := by omega
        simp only [hs, hnot, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · have hlt : s.val - mB < r := by have := s.isLt; omega
        simp only [hs, hlt, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    have hip : ∀ t, invP (perm t) = t := fun t => by
      dsimp only [perm, invP]
      by_cases ht : t.val < r
      · have hnot : ¬ (mB + t.val < mB) := by omega
        simp only [ht, hnot, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · have hlt : t.val - r < mB := by have := t.isLt; omega
        simp only [ht, hlt, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    have hb_eq : ∀ t : Fin n, bTot t = vAll (perm t) := fun t => by
      dsimp only [bTot, perm, bW]
      by_cases ht : t.val < r
      · simp only [ht, ↓reduceDIte]
      · simp only [ht, ↓reduceDIte]; exact (hpref ⟨t.val - r, by have := t.isLt; omega⟩).symm
    have hsum_perm : ∀ (f : Fin (mB + k) → K), finSum (fun t : Fin n => f (perm t)) = finSum f := fun f => by
      have h1 : ∀ t : Fin n, f (perm t) = finSum (fun s : Fin (mB + k) => if s = perm t then f s else fzero) := fun t => by
        have hc : ∀ s : Fin (mB + k), (if s = perm t then f s else fzero) = if s = perm t then f (perm t) else fzero := fun s => by
          by_cases h : s = perm t
          · subst h; simp only [↓reduceIte]
          · simp only [h, ↓reduceIte]
        rw [finSum_congr hc, finSum_single]
      rw [finSum_congr h1, finSum_comm]
      apply finSum_congr; intro s
      have h2 : ∀ t : Fin n, (if s = perm t then f s else fzero) = if t = invP s then f s else fzero := fun t => by
        by_cases ht : t = invP s
        · subst ht; rw [hpi s]; simp only [↓reduceIte]
        · have hne : s ≠ perm t := fun h => ht (by rw [← hip t, ← h])
          simp only [ht, hne, ↓reduceIte]
      rw [finSum_congr h2, finSum_single]
    refine ⟨fun c hc t => ?_, fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩
    · have hc' : vsum (fun s : Fin (mB + k) => vsmul (c (invP s)) (vAll s)) = vzero n := by
        funext i; have hi := congrFun hc i; dsimp only [vsum, vsmul, vzero] at hi ⊢
        rw [← hsum_perm (fun s => fmul (c (invP s)) (vAll s i))]
        rw [← hi]; apply finSum_congr; intro t; rw [hip t, hb_eq t]
      have hz := hbAll.1 _ hc' (perm t); rw [hip t] at hz; exact hz
    · rcases (hbAll.2 x).mp trivial with ⟨c, rfl⟩
      refine ⟨fun t => c (perm t), ?_⟩
      funext i; dsimp only [vsum, vsmul]
      rw [← hsum_perm (fun s => fmul (c s) (vAll s i))]
      apply finSum_congr; intro t; rw [hb_eq t]
  let iotaW : Mat K n r := fun i j => bW j i
  let iotaB : Mat K n mB := fun i j => bB j i
  rcases exists_mat_on_basis bTot hbTot (fun t => if ht : t.val < r then vbasis ⟨t.val, ht⟩ else vzero r) with ⟨projW, hprojW⟩
  rcases exists_mat_on_basis bTot hbTot (fun t => if ht : t.val < r then vzero mB else vbasis ⟨t.val - r, by have := t.isLt; omega⟩) with ⟨projB, hprojB⟩
  have hiotaW_col : ∀ j : Fin r, matVec iotaW (vbasis j) = bW j := fun j => matVec_vbasis iotaW j
  have hiotaB_col : ∀ j : Fin mB, matVec iotaB (vbasis j) = bB j := fun j => matVec_vbasis iotaB j
  have hprojW_bW : ∀ j : Fin r, matVec projW (bW j) = vbasis j := fun j => by
    have h1 : bW j = bTot ⟨j.val, by have := j.isLt; omega⟩ := by dsimp only [bTot]; simp only [j.isLt, ↓reduceDIte]
    rw [h1, hprojW]; simp only [j.isLt, ↓reduceDIte]
  have hprojW_bB : ∀ j : Fin mB, matVec projW (bB j) = vzero r := fun j => by
    have h1 : bB j = bTot ⟨r + j.val, by have := j.isLt; omega⟩ := by
      dsimp only [bTot]; have hnot : ¬ (r + j.val < r) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg bB (Fin.ext (Nat.add_sub_cancel_left r j.val).symm)
    rw [h1, hprojW]; dsimp only; have hnot : ¬ (r + j.val < r) := by omega
    split; exact False.elim (hnot ‹_›); rfl
  have hprojB_bW : ∀ j : Fin r, matVec projB (bW j) = vzero mB := fun j => by
    have h1 : bW j = bTot ⟨j.val, by have := j.isLt; omega⟩ := by dsimp only [bTot]; simp only [j.isLt, ↓reduceDIte]
    rw [h1, hprojB]; simp only [j.isLt, ↓reduceDIte]
  have hprojB_bB : ∀ j : Fin mB, matVec projB (bB j) = vbasis j := fun j => by
    have h1 : bB j = bTot ⟨r + j.val, by have := j.isLt; omega⟩ := by
      dsimp only [bTot]; have hnot : ¬ (r + j.val < r) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg bB (Fin.ext (Nat.add_sub_cancel_left r j.val).symm)
    rw [h1, hprojB]; dsimp only; have hnot : ¬ (r + j.val < r) := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg vbasis (Fin.ext (Nat.add_sub_cancel_left r j.val))
  refine ⟨{
    hr_eq := by omega
    iotaW := iotaW
    iotaB := iotaB
    projW := projW
    projB := projB
    projW_iotaW := by
      funext i j
      have h := congrFun (by rw [matVec_mul, hiotaW_col j, hprojW_bW j] : matVec (matMul projW iotaW) (vbasis j) = vbasis j) i
      rw [matVec_vbasis] at h; exact h
    projW_iotaB := fun u => by
      have hu : matVec iotaB u = vsum (fun j : Fin mB => vsmul (u j) (bB j)) := by
        funext i; dsimp only [matVec, iotaB, vsum, vsmul]; exact finSum_congr (fun j => fmul_comm _ _)
      rw [hu, matVec_vsum]
      funext i; dsimp only [vsum, vzero]
      rw [finSum_congr (fun j => by rw [matVec_smul, hprojW_bB j, vsmul_zero])]; exact finSum_zero _
    projB_iotaW := fun w => by
      have hw : matVec iotaW w = vsum (fun j : Fin r => vsmul (w j) (bW j)) := by
        funext i; dsimp only [matVec, iotaW, vsum, vsmul]; exact finSum_congr (fun j => fmul_comm _ _)
      rw [hw, matVec_vsum]
      funext i; dsimp only [vsum, vzero]
      rw [finSum_congr (fun j => by rw [matVec_smul, hprojB_bW j, vsmul_zero])]; exact finSum_zero _
    projB_iotaB := by
      funext i j
      have h := congrFun (by rw [matVec_mul, hiotaB_col j, hprojB_bB j] : matVec (matMul projB iotaB) (vbasis j) = vbasis j) i
      rw [matVec_vbasis] at h; exact h
    recon := fun x => by
      rcases (hbTot.2 x).mp trivial with ⟨c, rfl⟩
      rw [matVec_vsum, matVec_vsum, matVec_vsum, matVec_vsum]
      funext i; dsimp only [vadd, vsum]
      rw [← finSum_add]
      apply finSum_congr; intro t
      rw [matVec_smul, matVec_smul, matVec_smul, matVec_smul]
      dsimp only [bTot]
      by_cases ht : t.val < r
      · simp only [ht, ↓reduceDIte]
        rw [hprojW_bW, hprojB_bW, matVec_zero, vsmul_zero, hiotaW_col]; dsimp only [vsmul, vzero]; rw [fadd_zero]
      · simp only [ht, ↓reduceDIte]
        rw [hprojW_bB, hprojB_bB, matVec_zero, vsmul_zero, hiotaB_col]; dsimp only [vsmul, vzero]; rw [fzero_add]
    imB_eq := fun x => by
      rw [hspB x]; constructor
      · rintro ⟨u, rfl⟩; refine ⟨u, ?_⟩
        funext i; dsimp only [matVec, iotaB, vsum, vsmul]; exact finSum_congr (fun j => fmul_comm _ _)
      · rintro ⟨u, rfl⟩; refine ⟨u, ?_⟩
        funext i; dsimp only [matVec, iotaB, vsum, vsmul]; exact finSum_congr (fun j => fmul_comm _ _)
    A11 := matMul projW (matMul A iotaW)
    A12 := matMul projW (matMul A iotaB)
    A11_def := rfl
    A12_def := rfl
  }⟩

/-- **Complement Reduction Controllability Lemma**: If `(A, B)` is controllable on `K^n`, then the
reduced pair `(A11, A12)` on `K^r` is controllable! -/
theorem complement_reduction_controllable {n m r mB : Nat} {A : Mat K n n} {B : Mat K n m}
    (cr : ComplementReduction A B r mB) (hctrl : IsControllable A B) :
    IsControllable cr.A11 cr.A12 := by
  intro S hSinv hSim
  -- Lift `S` to `W := { x ∈ K^n : projW x ∈ S }`!
  let W : Subspace K n := preimSub cr.projW S
  have hW_B : subLE (imSub B) W := fun x hx => by
    rcases (cr.imB_eq x).mp hx with ⟨u, rfl⟩
    change S.mem (matVec cr.projW (matVec cr.iotaB u))
    rw [cr.projW_iotaB u]; exact S.zero_mem
  have hW_inv : ∀ x, W.mem x → W.mem (matVec A x) := fun x hx => by
    change S.mem (matVec cr.projW (matVec A x))
    have hrec := cr.recon x
    rw [← hrec, matVec_add, matVec_add]
    have h1 : matVec cr.projW (matVec A (matVec cr.iotaW (matVec cr.projW x))) = matVec cr.A11 (matVec cr.projW x) := by
      rw [cr.A11_def, matVec_mul, matVec_mul]
    have h2 : matVec cr.projW (matVec A (matVec cr.iotaB (matVec cr.projB x))) = matVec cr.A12 (matVec cr.projB x) := by
      rw [cr.A12_def, matVec_mul, matVec_mul]
    rw [h1, h2]
    exact S.add_mem (hSinv _ hx) (hSim _ ⟨matVec cr.projB x, rfl⟩)
  have hWtop : W = topSub n := hctrl W hW_inv hW_B
  apply Subspace.ext; intro w; constructor
  · intro _; trivial
  · intro _
    have hmem : W.mem (matVec cr.iotaW w) := by rw [hWtop]; trivial
    change S.mem (matVec cr.projW (matVec cr.iotaW w)) at hmem
    rw [← matVec_mul, cr.projW_iotaW, matVec_id] at hmem
    exact hmem

/-- Graph lift `liftX cr X S := { iotaW(w) + iotaB(X w) : w ∈ S }` of a subspace `S ≤ K^r` into
the complement `W_X = liftX cr X (topSub r)` of `im(B)`. -/
def liftX {n m r mB : Nat} {A : Mat K n n} {B : Mat K n m}
    (cr : ComplementReduction A B r mB) (X : Mat K mB r) (S : Subspace K r) : Subspace K n where
  mem x := S.mem (matVec cr.projW x) ∧ matVec cr.projB x = matVec X (matVec cr.projW x)
  zero_mem := ⟨by rw [matVec_zero]; exact S.zero_mem, by rw [matVec_zero, matVec_zero, matVec_zero]⟩
  add_mem := fun hx hy => ⟨by rw [matVec_add]; exact S.add_mem hx.1 hy.1,
                           by rw [matVec_add, matVec_add, matVec_add, hx.2, hy.2]⟩
  smul_mem := fun c _ hx => ⟨by rw [matVec_smul]; exact S.smul_mem c hx.1,
                             by rw [matVec_smul, matVec_smul, matVec_smul, hx.2]⟩

/-- **Exact Lift Correspondence**: For EVERY `X : Mat K mB r` and EVERY `S ≤ K^r`:
1. `dim(liftX cr X S) = dim(S)`;
2. `liftX cr X S ∈ I(A, B) ↔ (A11 + A12 X) S ⊆ S`;
3. Every subspace `U ⊆ liftX cr X S` equals `liftX cr X (projW(U))`! -/
theorem liftX_correspondence {n m r mB : Nat} {A : Mat K n n} {B : Mat K n m}
    (cr : ComplementReduction A B r mB) (X : Mat K mB r) (S : Subspace K r) :
    (dimOf (liftX cr X S) = dimOf S) ∧
    (IsABInv A B (liftX cr X S) ↔ ∀ w : Vec K r, S.mem w → S.mem (matVec (matAdd cr.A11 (matMul cr.A12 X)) w)) := by
  let liftVec : Vec K r → Vec K n := fun w => vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X w))
  have hprojW_lift : ∀ w, matVec cr.projW (liftVec w) = w := fun w => by
    dsimp only [liftVec]; rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero]
  have hprojB_lift : ∀ w, matVec cr.projB (liftVec w) = matVec X w := fun w => by
    dsimp only [liftVec]; rw [matVec_add, cr.projB_iotaW, ← matVec_mul, cr.projB_iotaB, matVec_id, vzero_add]
  have hlift_proj : ∀ x, (liftX cr X S).mem x → liftVec (matVec cr.projW x) = x := fun x hx => by
    dsimp only [liftVec]; rw [← hx.2, cr.recon x]
  have hlift_add : ∀ w1 w2, liftVec (vadd w1 w2) = vadd (liftVec w1) (liftVec w2) := fun w1 w2 => by
    dsimp only [liftVec]; rw [matVec_add, matVec_add, matVec_add]
    funext i; dsimp only [vadd]
    rw [fadd_assoc, ← fadd_assoc (matVec cr.iotaW w2 i), fadd_comm (matVec cr.iotaW w2 i), fadd_assoc, ← fadd_assoc]
  have hlift_smul : ∀ c w, liftVec (vsmul c w) = vsmul c (liftVec w) := fun c w => by
    dsimp only [liftVec]; rw [matVec_smul, matVec_smul, matVec_smul, vsmul_add]
  have hlift_vsum : ∀ {k : Nat} (f : Fin k → Vec K r), liftVec (vsum f) = vsum (fun j => liftVec (f j)) := by
    intro k f; funext i; dsimp only [liftVec, vadd, vsum]
    rw [matVec_vsum, matVec_vsum, matVec_vsum]; dsimp only [vsum]; rw [← finSum_add]
  constructor
  · -- Dimension equality: map basis of `S` via `liftVec`!
    rcases dimOf_spec S with ⟨v, hli, hsp⟩
    apply dimOf_eq
    refine ⟨fun j => liftVec (v j), ?_, fun x => ?_⟩
    · intro c hc j
      apply hli c _ j
      have h1 := congrArg (matVec cr.projW) hc
      rw [matVec_vsum, matVec_zero] at h1
      rw [← h1]; funext i; dsimp only [vsum]
      apply finSum_congr; intro t; rw [matVec_smul, hprojW_lift]
    · constructor
      · intro hx
        rcases (hsp (matVec cr.projW x)).mp hx.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [← hlift_proj x hx, ← hc, hlift_vsum]
        funext i; dsimp only [vsum]; apply finSum_congr; intro j; rw [hlift_smul]
      · rintro ⟨c, rfl⟩
        have hsum_eq : vsum (fun j => vsmul (c j) (liftVec (v j))) = liftVec (vsum (fun j => vsmul (c j) (v j))) := by
          rw [hlift_vsum]; funext i; dsimp only [vsum]; apply finSum_congr; intro j; rw [hlift_smul]
        rw [hsum_eq]
        exact ⟨by rw [hprojW_lift]; exact (hsp _).mpr ⟨c, rfl⟩, by rw [hprojW_lift, hprojB_lift]⟩
  · -- `(A, B)`-invariance correspondence!
    constructor
    · intro hinv w hw
      have hlw : (liftX cr X S).mem (liftVec w) := ⟨by rw [hprojW_lift]; exact hw, by rw [hprojW_lift, hprojB_lift]⟩
      rcases hinv (liftVec w) hlw with ⟨y, b', hy, hb', heq⟩
      rcases (cr.imB_eq b').mp hb' with ⟨u, hu⟩
      rw [← hu] at heq
      have hp := congrArg (matVec cr.projW) heq
      rw [matVec_add cr.projW y (matVec cr.iotaB u), cr.projW_iotaB u, vadd_zero] at hp
      have hA_lift : matVec cr.projW (matVec A (liftVec w)) = matVec (matAdd cr.A11 (matMul cr.A12 X)) w := by
        dsimp only [liftVec]
        rw [matVec_add, matVec_add, matVec_matAdd, matVec_mul, cr.A11_def, cr.A12_def,
            matVec_mul, matVec_mul, matVec_mul, matVec_mul]
      rw [← hA_lift, hp]; exact hy.1
    · intro hT x hx
      let w := matVec cr.projW x
      let Tw := matVec (matAdd cr.A11 (matMul cr.A12 X)) w
      have hTw_S : S.mem Tw := hT w hx.1
      have hproj_Ax : matVec cr.projW (matVec A x) = Tw := by
        rw [← hlift_proj x hx]
        dsimp only [liftVec, Tw, w]
        rw [matVec_add, matVec_add, matVec_matAdd, matVec_mul, cr.A11_def, cr.A12_def,
            matVec_mul, matVec_mul, matVec_mul, matVec_mul]
      refine ⟨liftVec Tw, matVec cr.iotaB (vsub (matVec cr.projB (matVec A x)) (matVec X Tw)),
              ⟨by rw [hprojW_lift]; exact hTw_S, by rw [hprojW_lift, hprojB_lift]⟩,
              (cr.imB_eq _).mpr ⟨_, rfl⟩, ?_⟩
      dsimp only [liftVec]
      rw [← hproj_Ax, vadd_assoc, ← matVec_add]
      have hsub : vadd (matVec X (matVec cr.projW (matVec A x))) (vsub (matVec cr.projB (matVec A x)) (matVec X (matVec cr.projW (matVec A x)))) =
          matVec cr.projB (matVec A x) := by
        dsimp only [vsub]; rw [vadd_comm (matVec cr.projB _), ← vadd_assoc, vadd_neg, vzero_add]
      rw [hsub, cr.recon]

/-- Pullback subspace `projWImg cr X U := { w ∈ K^r : iotaW(w) + iotaB(X w) ∈ U }`. -/
def projWImg {n m r mB : Nat} {A : Mat K n n} {B : Mat K n m}
    (cr : ComplementReduction A B r mB) (X : Mat K mB r) (U : Subspace K n) : Subspace K r where
  mem w := U.mem (vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X w)))
  zero_mem := by rw [matVec_zero, matVec_zero, matVec_zero, vadd_zero]; exact U.zero_mem
  add_mem := fun {w1 w2} h1 h2 => by
    have heq : vadd (matVec cr.iotaW (vadd w1 w2)) (matVec cr.iotaB (matVec X (vadd w1 w2))) =
        vadd (vadd (matVec cr.iotaW w1) (matVec cr.iotaB (matVec X w1)))
             (vadd (matVec cr.iotaW w2) (matVec cr.iotaB (matVec X w2))) := by
      rw [matVec_add, matVec_add, matVec_add]; funext i; dsimp only [vadd]
      rw [fadd_assoc, ← fadd_assoc (matVec cr.iotaW w2 i), fadd_comm (matVec cr.iotaW w2 i), fadd_assoc, ← fadd_assoc]
    rw [heq]; exact U.add_mem h1 h2
  smul_mem := fun c _ h1 => by
    rw [matVec_smul, matVec_smul, matVec_smul, ← vsmul_add]; exact U.smul_mem c h1

/-- Every subspace `U ⊆ liftX cr X S` is itself `liftX cr X (projWImg cr X U)`. -/
theorem sub_liftX_eq_liftX {n m r mB : Nat} {A : Mat K n n} {B : Mat K n m}
    (cr : ComplementReduction A B r mB) (X : Mat K mB r) {S : Subspace K r}
    {U : Subspace K n} (hU : subLE U (liftX cr X S)) :
    subLE (projWImg cr X U) S ∧ U = liftX cr X (projWImg cr X U) := by
  refine ⟨fun w hw => ?_, ?_⟩
  · have h1 := (hU _ hw).1
    rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero] at h1
    exact h1
  · apply Subspace.ext; intro x; constructor
    · intro hx
      have hxL := hU x hx
      refine ⟨?_, hxL.2⟩
      change U.mem (vadd (matVec cr.iotaW (matVec cr.projW x)) (matVec cr.iotaB (matVec X (matVec cr.projW x))))
      rw [← hxL.2, cr.recon x]; exact hx
    · rintro ⟨hmem, hB⟩
      change U.mem (vadd (matVec cr.iotaW (matVec cr.projW x)) (matVec cr.iotaB (matVec X (matVec cr.projW x)))) at hmem
      rw [← hB, cr.recon x] at hmem; exact hmem

/-- **Explicit Length-`n` Maximal Chain** for ANY controllable `(A, B)` over ANY `Field K`! -/
theorem exists_length_n_maxChain {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hctrl : IsControllable A B) :
    ∃ c : Fin (n + 1) → ABInvSub A B, IsMaxChain (abBot A B) (abTop A B) c := by
  rcases exists_complement_reduction A B with ⟨cr⟩
  let mB := dimOf (imSub B)
  let r := n - mB
  have hr_eq : r + mB = n := cr.hr_eq
  -- Build an explicit flag of `r + 1` subspaces `S_0 ⊂ ... ⊂ S_r = K^r` in `K^r` invariant under some `T = A11 + A12 X`!
  have hflag_r : ∃ (X : Mat K mB r) (S : Fin (r + 1) → Subspace K r),
      S ⟨0, Nat.zero_lt_succ r⟩ = botSub r ∧ S ⟨r, Nat.lt_succ_self r⟩ = topSub r ∧
      (∀ j : Fin r, subLE (S j.castSucc) (S j.succ)) ∧
      (∀ j : Fin (r + 1), dimOf (S j) = j.val) ∧
      (∀ j : Fin (r + 1), ∀ w, (S j).mem w → (S j).mem (matVec (matAdd cr.A11 (matMul cr.A12 X)) w)) := by
    by_cases hr0 : r = 0
    · refine ⟨fun _ _ => fzero, fun _ => botSub r, rfl, ?_, fun j => False.elim (by have := j.isLt; omega),
              fun j => by dsimp only; have hj : j.val = 0 := by have := j.isLt; omega
                          rw [dimOf_bot]; exact hj.symm,
              fun _ w hw => by rw [show w = vzero r from hw, matVec_zero]; rfl⟩
      apply Subspace.ext; intro w; constructor
      · intro _; trivial
      · intro _; change w = vzero r; funext i; exact False.elim (by have := i.isLt; omega)
    · have hr1 : 1 ≤ r := by omega
      have hctrl_r := complement_reduction_controllable cr hctrl
      -- Find a nonzero vector `b1 = A12 u` (exists since `r ≥ 1` and `(A11, A12)` is controllable!):
      have hex_u : ∃ u : Vec K mB, matVec cr.A12 u ≠ vzero r := by
        apply Classical.byContradiction; intro hnone
        have hbot : botSub r = topSub r := hctrl_r (botSub r)
          (fun x hx => by rw [show x = vzero r from hx, matVec_zero]; rfl)
          (by rintro x ⟨u, rfl⟩; exact Classical.byContradiction fun hnz => hnone ⟨u, hnz⟩)
        have hd := congrArg dimOf hbot
        rw [dimOf_bot, dimOf_top] at hd; omega
      rcases hex_u with ⟨u, hu⟩
      rcases heymann_lemma hr1 cr.A11 cr.A12 hctrl_r hu with ⟨X0, hsic0⟩
      -- Place all poles at `0`: `f(t) = t^r = polyShiftPow r [fone]`!
      let fNil : Poly K := polyShiftPow r [fone]
      have hfNil : IsMonicDeg fNil r := ⟨by dsimp only [fNil]; rw [polyShiftPow_length]; simp,
                                         polyShiftPow_getLast? r (by simp)⟩
      rcases control_canonical_pole_placement hr1 (matAdd cr.A11 (matMul cr.A12 X0)) cr.A12 u hsic0 fNil hfNil with ⟨dX, hsicT, hTnil, _⟩
      let X : Mat K mB r := matAdd X0 dX
      let T : Mat K r r := matAdd cr.A11 (matMul cr.A12 X)
      have hTeq : T = matAdd (matAdd cr.A11 (matMul cr.A12 X0)) (matMul cr.A12 dX) := by
        funext i j; dsimp only [T, X, matAdd, matMul]
        rw [fadd_assoc]; congr 1
        rw [← finSum_add]; apply finSum_congr; intro t; exact fmul_add _ _ _
      rw [← hTeq] at hsicT hTnil
      let b1 := matVec cr.A12 u
      have hTr0 : matVec (matPow T r) b1 = vzero r := by
        rw [polyEvalMat_polyShiftPow, polyEvalMat_one] at hTnil; exact hTnil
      -- Flag `S j := span(T^{r-j} b1, ..., T^{r-1} b1)` (`0 ≤ j ≤ r`)!
      let S : Fin (r + 1) → Subspace K r := fun j =>
        spanSub (fun t : Fin j.val => matVec (matPow T (r - j.val + t.val)) b1)
      have hS_dim : ∀ j : Fin (r + 1), dimOf (S j) = j.val := fun j => by
        apply dimOf_eq
        refine ⟨fun t : Fin j.val => matVec (matPow T (r - j.val + t.val)) b1, ?_, fun _ => Iff.rfl⟩
        intro α hα t0
        let β : Fin r → K := fun k =>
          if hk : r - j.val ≤ k.val then α ⟨k.val - (r - j.val), by have := k.isLt; omega⟩ else fzero
        have hβ0 : vsum (fun k : Fin r => vsmul (β k) (matVec (matPow T k.val) b1)) = vzero r := by
          funext i; have hi := congrFun hα i; dsimp only [vsum, vsmul, vzero] at hi ⊢
          have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
              finSum g = finSum (fun s : Fin a2 => g ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
          rw [hcast r ((r - j.val) + j.val) (by have := j.isLt; omega), finSum_add_split]
          have h1 : ∀ s : Fin (r - j.val),
              fmul (β ⟨s.val, by have := s.isLt; omega⟩) (matVec (matPow T s.val) b1 i) = fzero := fun s => by
            dsimp only [β]; have hnot : ¬ (r - j.val ≤ s.val) := by have := s.isLt; omega
            simp only [hnot, ↓reduceDIte, fzero_mul]
          have h2 : ∀ s : Fin j.val,
              fmul (β ⟨r - j.val + s.val, by have := s.isLt; have := j.isLt; omega⟩)
                   (matVec (matPow T (r - j.val + s.val)) b1 i) =
              fmul (α s) (matVec (matPow T (r - j.val + s.val)) b1 i) := fun s => by
            dsimp only [β]; have hge : r - j.val ≤ r - j.val + s.val := Nat.le_add_right _ _
            simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
          rw [finSum_congr h1, finSum_zero, fzero_add, finSum_congr h2, hi]
        have hz := hsicT β hβ0 ⟨r - j.val + t0.val, by have := t0.isLt; have := j.isLt; omega⟩
        dsimp only [β] at hz
        have hge : r - j.val ≤ r - j.val + t0.val := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left] at hz
        exact hz
      refine ⟨X, S, ?_, ?_, ?_, hS_dim, ?_⟩
      · exact (dimOf_eq_zero_iff _).mp (hS_dim ⟨0, Nat.zero_lt_succ r⟩)
      · exact (dimOf_eq_n_iff _).mp (hS_dim ⟨r, Nat.lt_succ_self r⟩)
      · intro j x hx
        rcases hx with ⟨c, rfl⟩
        apply (S j.succ).vsum_mem; intro t
        apply (S j.succ).smul_mem
        have ht : t.val < j.val := t.isLt
        have hidx : r - j.val + t.val = r - (j.val + 1) + (t.val + 1) := by have := j.isLt; omega
        change (S j.succ).mem (matVec (matPow T (r - j.val + t.val)) b1)
        rw [hidx]
        exact inSpan_self (fun s : Fin (j.val + 1) => matVec (matPow T (r - (j.val + 1) + s.val)) b1) ⟨t.val + 1, by omega⟩
      · intro j x hx
        rcases hx with ⟨c, rfl⟩
        rw [matVec_vsum]
        apply (S j).vsum_mem; intro t
        rw [matVec_smul]
        apply (S j).smul_mem
        rw [← matPow_succ_vec]
        by_cases hlt : t.val + 1 < j.val
        · have hidx : r - j.val + t.val + 1 = r - j.val + (t.val + 1) := by omega
          rw [hidx]; exact inSpan_self _ ⟨t.val + 1, hlt⟩
        · have heq : r - j.val + t.val + 1 = r := by have := t.isLt; have := j.isLt; omega
          rw [heq, hTr0]; exact (S j).zero_mem
  rcases hflag_r with ⟨X, S, hS0, hSr, hSmono, hSdim, hSinv⟩
  -- Extend `liftX cr X (topSub r)` to `topSub n` by adding `iotaB (vbasis j)` one at a time (`0 ≤ j ≤ mB`)!
  let WtopX : Subspace K n := liftX cr X (topSub r)
  let Bstep : Fin (mB + 1) → Subspace K n := fun k =>
    addSub WtopX (spanSub (fun j : Fin k.val => matVec cr.iotaB (vbasis ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩)))
  have hWtop_add_B : ∀ y : Vec K n, (addSub WtopX (imSub B)).mem y := fun y => by
    let w := matVec cr.projW y
    let lw := vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X w))
    refine ⟨lw, matVec cr.iotaB (vsub (matVec cr.projB y) (matVec X w)),
            ⟨trivial, by dsimp only [lw]
                         rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB,
                             vadd_zero, vzero_add, ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id,
                             ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩,
            (cr.imB_eq _).mpr ⟨_, rfl⟩, ?_⟩
    dsimp only [lw]; rw [vadd_assoc, ← matVec_add]
    have hsub : vadd (matVec X w) (vsub (matVec cr.projB y) (matVec X w)) = matVec cr.projB y := by
      dsimp only [vsub]; rw [vadd_comm (matVec cr.projB y), ← vadd_assoc, vadd_neg, vzero_add]
    rw [hsub, cr.recon y]
  have hBstep_inv : ∀ k : Fin (mB + 1), IsABInv A B (Bstep k) := fun k x _ => by
    rcases hWtop_add_B (matVec A x) with ⟨u, b', hu, hb', heq⟩
    exact ⟨u, b', ⟨u, vzero n, hu, (spanSub _).zero_mem, (vadd_zero u).symm⟩, hb', heq⟩
  have hBstep_dim : ∀ k : Fin (mB + 1), dimOf (Bstep k) = r + k.val := by
    intro k
    have hdim_step : ∀ j : Nat, (hj : j ≤ mB) →
        dimOf (Bstep ⟨j, Nat.lt_succ_of_le hj⟩) = r + j := by
      intro j; induction j with
      | zero =>
        intro _
        have heq : Bstep ⟨0, Nat.zero_lt_succ mB⟩ = WtopX := by
          apply Subspace.ext; intro x; constructor
          · rintro ⟨u, _, hu, ⟨c, rfl⟩, rfl⟩
            have hz : vsum (fun t : Fin 0 => vsmul (c t) (matVec cr.iotaB (vbasis ⟨t.val, False.elim (Nat.not_lt_zero _ t.isLt)⟩))) = vzero n := rfl
            rw [hz, vadd_zero]; exact hu
          · intro hx; exact ⟨x, vzero n, hx, (spanSub _).zero_mem, (vadd_zero x).symm⟩
        rw [heq, (liftX_correspondence cr X (topSub r)).1, dimOf_top, Nat.add_zero]
      | succ t ih =>
        intro ht
        let vNew := matVec cr.iotaB (vbasis ⟨t, ht⟩)
        have hnot : ¬ (Bstep ⟨t, by omega⟩).mem vNew := by
          rintro ⟨u, _, hu, ⟨c, rfl⟩, heq⟩
          have hpw := congrArg (matVec cr.projW) heq
          dsimp only [vNew] at hpw
          rw [cr.projW_iotaB, matVec_add, matVec_vsum] at hpw
          have hsumW : vsum (fun j : Fin t => matVec cr.projW (vsmul (c j) (matVec cr.iotaB (vbasis ⟨j.val, by have := j.isLt; omega⟩)))) = vzero r := by
            funext i; dsimp only [vsum, vzero]
            rw [finSum_congr (fun j => by rw [matVec_smul, cr.projW_iotaB, vsmul_zero])]; exact finSum_zero _
          rw [hsumW, vadd_zero] at hpw
          have huB : matVec cr.projB u = vzero mB := by rw [hu.2, ← hpw, matVec_zero]
          have hpb := congrArg (matVec cr.projB) heq
          dsimp only [vNew] at hpb
          rw [← matVec_mul, cr.projB_iotaB, matVec_id, matVec_add, huB, vzero_add, matVec_vsum] at hpb
          have ht_coord := congrFun hpb ⟨t, ht⟩
          dsimp only [vbasis, vsum] at ht_coord
          simp only [↓reduceIte] at ht_coord
          have hz : finSum (fun j : Fin t => matVec cr.projB (vsmul (c j) (matVec cr.iotaB (vbasis ⟨j.val, by have := j.isLt; omega⟩))) ⟨t, ht⟩) = fzero := by
            have h0 : ∀ j : Fin t, matVec cr.projB (vsmul (c j) (matVec cr.iotaB (vbasis ⟨j.val, by have := j.isLt; omega⟩))) ⟨t, ht⟩ = fzero := fun j => by
              rw [matVec_smul, ← matVec_mul, cr.projB_iotaB, matVec_id]
              have hne : (⟨t, ht⟩ : Fin mB) ≠ ⟨j.val, by have := j.isLt; omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; have := j.isLt; omega
              dsimp only [vsmul, vbasis]
              simp only [hne, ↓reduceIte, fmul_zero]
            rw [finSum_congr h0, finSum_zero]
          rw [hz] at ht_coord
          exact fzero_ne_one ht_coord.symm
        have hstep : Bstep ⟨t + 1, Nat.lt_succ_of_le ht⟩ = addSub (Bstep ⟨t, by omega⟩) (lineSub vNew) := by
          apply Subspace.ext; intro x; constructor
          · rintro ⟨u, _, hu, ⟨c, rfl⟩, rfl⟩
            refine ⟨vadd u (vsum (fun j : Fin t => vsmul (c j.castSucc) (matVec cr.iotaB (vbasis ⟨j.val, by have := j.isLt; omega⟩)))),
                    vsmul (c ⟨t, Nat.lt_succ_self t⟩) vNew,
                    ⟨u, _, hu, ⟨fun j => c j.castSucc, rfl⟩, rfl⟩,
                    ⟨c ⟨t, Nat.lt_succ_self t⟩, rfl⟩, ?_⟩
            funext i; dsimp only [vadd, vsum, vsmul, vNew]; simp only [finSum, fadd_assoc]; rfl
          · rintro ⟨_, _, ⟨u, _, hu, ⟨c, rfl⟩, rfl⟩, ⟨a, rfl⟩, rfl⟩
            refine ⟨u, vsum (fun j : Fin (t + 1) => vsmul (if hj : j.val < t then c ⟨j.val, hj⟩ else a)
                                                          (matVec cr.iotaB (vbasis ⟨j.val, by have := j.isLt; omega⟩))),
                    hu, ⟨fun j => if hj : j.val < t then c ⟨j.val, hj⟩ else a, rfl⟩, ?_⟩
            funext i; dsimp only [vadd, vsum, vsmul, vNew]; simp only [finSum, fadd_assoc]
            congr 1; congr 1
            · apply finSum_congr; intro j; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
            · simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [hstep, hasDim_add_line hnot, ih (by omega)]; omega
    exact hdim_step k.val (Nat.le_of_lt_succ k.isLt)
  -- Stitch the `r` steps in `WtopX` and the `mB` steps in `Bstep` into a length-`n` maximal chain!
  let chain : Fin (n + 1) → ABInvSub A B := fun i =>
    if hi : i.val ≤ r then
      ⟨liftX cr X (S ⟨i.val, by omega⟩), (liftX_correspondence cr X (S ⟨i.val, by omega⟩)).2.mpr (hSinv ⟨i.val, by omega⟩)⟩
    else
      ⟨Bstep ⟨i.val - r, by have := i.isLt; omega⟩, hBstep_inv ⟨i.val - r, by have := i.isLt; omega⟩⟩
  have hchain_dim : ∀ i : Fin (n + 1), dimOf (chain i).val = i.val := fun i => by
    dsimp only [chain]
    by_cases hi : i.val ≤ r
    · simp only [hi, ↓reduceDIte]
      rw [(liftX_correspondence cr X (S ⟨i.val, by omega⟩)).1, hSdim ⟨i.val, by omega⟩]
    · simp only [hi, ↓reduceDIte]
      rw [hBstep_dim ⟨i.val - r, by have := i.isLt; omega⟩]; dsimp; omega
  refine ⟨chain, ?_, ?_, ?_⟩
  · apply abInvSub_ext
    dsimp only [chain, abBot]; simp only [Nat.zero_le, ↓reduceDIte]
    exact (dimOf_eq_zero_iff _).mp (by rw [(liftX_correspondence cr X _).1, hSdim ⟨0, Nat.zero_lt_succ r⟩])
  · apply abInvSub_ext
    exact (dimOf_eq_n_iff _).mp (hchain_dim ⟨n, Nat.lt_succ_self n⟩)
  · intro i
    apply abCover_of_dim_succ
    · dsimp only [chain]
      by_cases h1 : i.val + 1 ≤ r
      · have h0 : i.castSucc.val ≤ r := by simp; omega
        have h1' : i.succ.val ≤ r := by simp; omega
        simp only [h0, h1', ↓reduceDIte]
        intro x hx
        have hmono := hSmono ⟨i.val, by omega⟩
        exact ⟨hmono _ hx.1, hx.2⟩
      · have h1' : ¬ (i.succ.val ≤ r) := by simp; omega
        simp only [h1', ↓reduceDIte]
        by_cases h0 : i.val = r
        · have h0' : i.castSucc.val ≤ r := by simp [h0]
          simp only [h0', ↓reduceDIte]
          intro x hx
          exact ⟨x, vzero n, ⟨trivial, hx.2⟩, (spanSub _).zero_mem, (vadd_zero x).symm⟩
        · have h0' : ¬ (i.castSucc.val ≤ r) := by simp; omega
          simp only [h0', ↓reduceDIte]
          rintro x ⟨u, _, hu, ⟨c, rfl⟩, rfl⟩
          refine ⟨u, _, hu, ⟨fun j => if hj : j.val < i.val - r then c ⟨j.val, hj⟩ else fzero, ?_⟩, rfl⟩
          funext t; dsimp only [vsum, vsmul]
          have hsucc_eq : i.succ.val - r = (i.val - r) + 1 := by simp; omega
          have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
              finSum g = finSum (fun s : Fin a2 => g ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
          rw [hcast (i.succ.val - r) ((i.val - r) + 1) hsucc_eq]
          simp only [finSum, Nat.lt_irrefl, ↓reduceDIte, fzero_mul, fadd_zero]
          apply finSum_congr; intro j; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
    · rw [hchain_dim i.succ, hchain_dim i.castSucc]; simp

/-- **Irreducible-Atom Construction & Non-Graded / Non-USM Obstruction**:
For ANY controllable `(A, B)` over ANY `Field K` with `r = n - dim(im B) ≥ 2`, if `K` has a
monic irreducible polynomial `p` of degree `d` with `2 ≤ d ≤ r`, then:
1. `I(A, B)` contains an explicit **`d`-dimensional atom** `W_p` (`abAtom W_p ∧ dimOf W_p = d`);
2. `I(A, B)` has BOTH a maximal chain of exact length `n` AND a maximal chain of length `≤ n - d + 1 < n`;
3. `I(A, B)` is **NEITHER graded NOR upper semimodular**! -/
theorem irreducible_atom_obstruction {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hctrl : IsControllable A B) {d : Nat} {p : Poly K}
    (hd2 : 2 ≤ d) (hdr : d ≤ n - dimOf (imSub B)) (hp : IsMonicIrred p d) :
    (∃ Wp : ABInvSub A B, abAtom Wp ∧ dimOf Wp.val = d) ∧
    (∃ c1 : Fin (n + 1) → ABInvSub A B, IsMaxChain (abBot A B) (abTop A B) c1) ∧
    (∃ (k : Nat) (c2 : Fin (k + 1) → ABInvSub A B), k ≤ n - d + 1 ∧ k < n ∧ IsMaxChain (abBot A B) (abTop A B) c2) ∧
    ¬ IsGraded A B ∧ ¬ IsUpperSemimodular A B := by
  rcases exists_complement_reduction A B with ⟨cr⟩
  let mB := dimOf (imSub B)
  let r := n - mB
  have hr1 : 1 ≤ r := by omega
  have hctrl_r := complement_reduction_controllable cr hctrl
  -- Pick nonzero `b1 = A12 u`:
  have hex_u : ∃ u : Vec K mB, matVec cr.A12 u ≠ vzero r := by
    apply Classical.byContradiction; intro hnone
    have hbot : botSub r = topSub r := hctrl_r (botSub r)
      (fun x hx => by rw [show x = vzero r from hx, matVec_zero]; rfl)
      (by rintro x ⟨u, rfl⟩; exact Classical.byContradiction fun hnz => hnone ⟨u, hnz⟩)
    have hd := congrArg dimOf hbot; rw [dimOf_bot, dimOf_top] at hd; omega
  rcases hex_u with ⟨u, hu⟩
  rcases heymann_lemma hr1 cr.A11 cr.A12 hctrl_r hu with ⟨X0, hsic0⟩
  -- Place poles at `f(t) = t^{r - d} * p(t) = polyShiftPow (r - d) p`!
  let f : Poly K := polyShiftPow (r - d) p
  have hf : IsMonicDeg f r := by
    refine ⟨?_, ?_⟩
    · dsimp only [f]; rw [polyShiftPow_length, hp.1.1]; omega
    · dsimp only [f]; rw [polyShiftPow_getLast? (r - d) (fun h => by have := hp.1.1; rw [h] at this; simp at this)]
      exact hp.1.2
  rcases control_canonical_pole_placement hr1 (matAdd cr.A11 (matMul cr.A12 X0)) cr.A12 u hsic0 f hf with ⟨dX, hsicT, hfT, _⟩
  let X : Mat K mB r := matAdd X0 dX
  let T : Mat K r r := matAdd cr.A11 (matMul cr.A12 X)
  have hTeq : T = matAdd (matAdd cr.A11 (matMul cr.A12 X0)) (matMul cr.A12 dX) := by
    funext i j; dsimp only [T, X, matAdd, matMul]
    rw [fadd_assoc]; congr 1; rw [← finSum_add]; apply finSum_congr; intro t; exact fmul_add _ _ _
  rw [← hTeq] at hsicT hfT
  let b1 := matVec cr.A12 u
  let w0 : Vec K r := matVec (matPow T (r - d)) b1
  have hp_w0 : polyEvalMat T p w0 = vzero r := by
    dsimp only [w0]; rw [← polyEvalMat_polyShiftPow]; exact hfT
  -- Define `Sp := span(w0, T w0, ..., T^{d-1} w0) ≤ K^r`!
  let basisSp : Fin d → Vec K r := fun j => matVec (matPow T j.val) w0
  let Sp : Subspace K r := spanSub basisSp
  have hbasisSp_eq : ∀ j : Fin d, basisSp j = matVec (matPow T (r - d + j.val)) b1 := fun j => by
    dsimp only [basisSp, w0]; rw [← matPow_add_vec, Nat.add_comm]
  have hliSp : LinIndep basisSp := by
    intro α hα j0
    let β : Fin r → K := fun k =>
      if hk : r - d ≤ k.val then α ⟨k.val - (r - d), by have := k.isLt; omega⟩ else fzero
    have hβ0 : vsum (fun k : Fin r => vsmul (β k) (matVec (matPow T k.val) b1)) = vzero r := by
      funext i; have hi := congrFun hα i; dsimp only [vsum, vsmul, vzero] at hi ⊢
      have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
          finSum g = finSum (fun s : Fin a2 => g ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
      rw [hcast r ((r - d) + d) (by omega), finSum_add_split]
      have h1 : ∀ s : Fin (r - d), fmul (β ⟨s.val, by have := s.isLt; omega⟩) (matVec (matPow T s.val) b1 i) = fzero := fun s => by
        dsimp only [β]; have hnot : ¬ (r - d ≤ s.val) := by have := s.isLt; omega
        simp only [hnot, ↓reduceDIte, fzero_mul]
      have h2 : ∀ s : Fin d, fmul (β ⟨r - d + s.val, by have := s.isLt; omega⟩) (matVec (matPow T (r - d + s.val)) b1 i) =
          fmul (α s) (basisSp s i) := fun s => by
        dsimp only [β]; have hge : r - d ≤ r - d + s.val := Nat.le_add_right _ _
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, hbasisSp_eq s]
      rw [finSum_congr h1, finSum_zero, fzero_add, finSum_congr h2, hi]
    have hz := hsicT β hβ0 ⟨r - d + j0.val, by have := j0.isLt; omega⟩
    dsimp only [β] at hz
    have hge : r - d ≤ r - d + j0.val := Nat.le_add_right _ _
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left] at hz
    exact hz
  have hdimSp : dimOf Sp = d := dimOf_eq ⟨basisSp, hliSp, fun _ => Iff.rfl⟩
  -- `Sp` is `T`-invariant (since `p(T) w0 = 0` expresses `T^d w0 ∈ Sp`!):
  have hSp_inv : ∀ w, Sp.mem w → Sp.mem (matVec T w) := by
    have hTd_in_Sp : Sp.mem (matVec (matPow T d) w0) := by
      have hp_split : p = p.take d ++ [fone] := by
        have hlen : (p.take d ++ [fone]).length = p.length := by rw [List.length_append, List.length_take, hp.1.1]; simp
        apply poly_eq_of_len_and_coeff hlen.symm; intro i
        by_cases hi : i < d
        · have h1 : ∀ (l : Poly K) (k j : Nat), k ≤ l.length → j < k → polyCoeff (l.take k ++ [fone]) j = polyCoeff l j := by
            intro l; induction l with
            | nil => intro k j hk _; simp at hk; omega
            | cons a l ihl => intro k j hk hj; cases k with | zero => omega | succ k' => cases j with | zero => rfl | succ j' => exact ihl k' j' (by simp at hk; omega) (by omega)
          exact (h1 p d i (by rw [hp.1.1]; omega) hi).symm
        · by_cases hi2 : i = d
          · rw [hi2]
            have hlast := polyCoeff_last hp.1.2; rw [hp.1.1, Nat.add_sub_cancel] at hlast
            have h2 : ∀ (l : Poly K) (k : Nat), k ≤ l.length → polyCoeff (l.take k ++ [fone]) k = fone := by
              intro l; induction l with
              | nil => intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; rw [hk0]; rfl
              | cons a l ihl => intro k hk; cases k with | zero => rfl | succ k' => exact ihl k' (by simp at hk; omega)
            rw [hlast, h2 p d (by rw [hp.1.1]; omega)]
          · rw [polyCoeff_ge_length (by rw [hp.1.1]; omega), polyCoeff_ge_length (by rw [hlen, hp.1.1]; omega)]
      have hpw_eq : vzero r = vadd (polyEvalMat T (p.take d) w0) (matVec (matPow T d) w0) := by
        rw [← hp_w0]; conv => lhs; rw [hp_split]
        rw [polyEvalMat_append_monic, List.length_take, hp.1.1, Nat.min_eq_left (by omega)]
      have htd_eq : matVec (matPow T d) w0 = vneg (polyEvalMat T (p.take d) w0) := by
        funext i; have hi := congrFun hpw_eq i; dsimp only [vadd, vneg, vzero] at hi ⊢
        apply fadd_left_cancel (a := polyEvalMat T (p.take d) w0 i)
        rw [fadd_neg]; exact hi.symm
      rw [htd_eq]; apply Sp.neg_mem
      have htake_len : (p.take d).length = d := by rw [List.length_take, hp.1.1]; omega
      rcases polyEvalMat_in_span T (p.take d) w0 with ⟨cp, hcp⟩
      refine ⟨fun j => cp ⟨j.val, htake_len.symm ▸ j.isLt⟩, ?_⟩
      rw [← hcp]; funext i; dsimp only [vsum, vsmul, basisSp]
      have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
          finSum g = finSum (fun s : Fin a2 => g ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
      rw [hcast d (p.take d).length htake_len.symm]
    rintro w ⟨c, rfl⟩
    rw [matVec_vsum]
    apply Sp.vsum_mem; intro j
    rw [matVec_smul]; apply Sp.smul_mem
    dsimp only [basisSp]; rw [← matPow_succ_vec]
    by_cases hlt : j.val + 1 < d
    · exact inSpan_self basisSp ⟨j.val + 1, hlt⟩
    · have heq : j.val + 1 = d := by have := j.isLt; omega
      rw [heq]; exact hTd_in_Sp
  -- Lift `Sp` to `Wp := liftX cr X Sp ∈ I(A, B)` of exact dimension `d`!
  let Wp : ABInvSub A B := ⟨liftX cr X Sp, (liftX_correspondence cr X Sp).2.mpr hSp_inv⟩
  have hdimWp : dimOf Wp.val = d := by dsimp only [Wp]; rw [(liftX_correspondence cr X Sp).1, hdimSp]
  -- Prove `Wp` is an ATOM in `I(A, B)` via Bézout's identity for irreducible `p`!
  have hWp_atom : abAtom Wp := by
    refine ⟨⟨fun x hx => by rw [show x = vzero n from hx]; exact Wp.val.zero_mem, fun heq => by
      have hd := congrArg dimOf heq; dsimp only [abBot] at hd; rw [dimOf_bot, hdimWp] at hd; omega⟩, ?_⟩
    intro U _ hUWp
    rcases sub_liftX_eq_liftX cr X hUWp with ⟨hSU_Sp, hU_eq⟩
    let SU : Subspace K r := projWImg cr X U.val
    have hSU_inv : ∀ w, SU.mem w → SU.mem (matVec T w) :=
      (liftX_correspondence cr X SU).2.mp (hU_eq ▸ U.property)
    by_cases hSU0 : SU = botSub r
    · left; apply abInvSub_ext; rw [hU_eq]
      change liftX cr X SU = botSub n; rw [hSU0]
      exact (dimOf_eq_zero_iff _).mp (by rw [(liftX_correspondence cr X (botSub r)).1, dimOf_bot])
    · right
      -- Pick a nonzero vector `v ∈ SU ⊆ Sp`!
      have hex_v : ∃ v : Vec K r, SU.mem v ∧ v ≠ vzero r := by
        apply Classical.byContradiction; intro hnone
        apply hSU0; apply Subspace.ext; intro v; constructor
        · intro hv; exact Classical.byContradiction fun hnz => hnone ⟨v, hv, hnz⟩
        · intro hv; rw [show v = vzero r from hv]; exact SU.zero_mem
      rcases hex_v with ⟨v, hvSU, hvne⟩
      rcases hSU_Sp v hvSU with ⟨cv, hcv⟩
      let q0 : Poly K := polyOfCoeffs cv
      let q : Poly K := polyTrim q0
      have hqv : polyEvalMat T q w0 = v := by
        dsimp only [q, q0]; rw [polyTrim_eval, polyEvalMat_polyOfCoeffs]; exact hcv
      have hqne : q ≠ [] := by
        intro hnil; apply hvne; rw [← hqv, hnil]; rfl
      have hqlen : q.length ≤ d := Nat.le_trans (polyTrim_length_le q0) (by dsimp only [q0]; rw [polyOfCoeffs_length])
      have hqtrim : q = polyTrim q := polyTrim_eq_of_coeff (fun i => (polyCoeff_polyTrim q0 i).symm)
      rcases poly_bezout_of_irred hp d q hqtrim hqne hqlen (Nat.le_refl d) with ⟨up, rp, hbez⟩
      have hw0_in_SU : SU.mem w0 := by
        have h1 := hbez T w0
        rw [polyEvalMat_polyMul, polyEvalMat_polyMul, hqv, hp_w0, polyEvalMat_zero_vec, vadd_zero] at h1
        rw [← h1]; exact polyEvalMat_preserves_subspace T SU hSU_inv up v hvSU
      have hSp_le_SU : subLE Sp SU := by
        rintro y ⟨cy, rfl⟩
        apply SU.vsum_mem; intro j; apply SU.smul_mem
        dsimp only [basisSp]
        have hpow_SU : ∀ t : Nat, SU.mem (matVec (matPow T t) w0) := fun t => by
          induction t with
          | zero => rw [matPow, matVec_id]; exact hw0_in_SU
          | succ s ihs => rw [matPow_succ_vec]; exact hSU_inv _ ihs
        exact hpow_SU j.val
      have hSU_eq : SU = Sp := Subspace.ext (fun y => ⟨hSU_Sp y, hSp_le_SU y⟩)
      apply abInvSub_ext; rw [hU_eq]; change liftX cr X SU = liftX cr X Sp; rw [hSU_eq]
  -- Chain 1 of exact length `n`, Chain 2 starting `0 ≺ Wp ≺ ... ≺ top` of length `≤ n - d + 1 < n`!
  rcases exists_length_n_maxChain A B hctrl with ⟨c1, hc1⟩
  rcases exists_maxChain_in_interval A B (n - d) Wp (abTop A B) (fun _ _ => trivial)
    (by dsimp only [abTop]; rw [dimOf_top, hdimWp]) with ⟨k2, ck2, hk2_le, hmc2⟩
  let c2 : Fin (k2 + 2) → ABInvSub A B := fun i =>
    if hi : i.val = 0 then abBot A B else ck2 ⟨i.val - 1, by have := i.isLt; omega⟩
  have hmc_short : IsMaxChain (abBot A B) (abTop A B) c2 := by
    refine ⟨rfl, ?_, fun i => ?_⟩
    · dsimp only [c2]; simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; exact hmc2.2.1
    · by_cases hi : i.val = 0
      · dsimp only [c2]
        have h0 : i.castSucc.val = 0 := by simp [hi]
        have h1' : i.succ.val ≠ 0 := by simp
        simp only [h0, h1', ↓reduceDIte]
        have heq0 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (k2 + 1)) = ⟨0, Nat.zero_lt_succ k2⟩ := Fin.ext (by simp [hi])
        rw [heq0, hmc2.1]; exact hWp_atom
      · dsimp only [c2]
        have h0 : i.castSucc.val ≠ 0 := by simp [hi]
        have h1' : i.succ.val ≠ 0 := by simp
        simp only [h0, h1', ↓reduceDIte]
        have heq1 : (⟨i.castSucc.val - 1, by have := i.isLt; omega⟩ : Fin (k2 + 1)) =
            (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin k2).castSucc := Fin.ext (by simp)
        have heq2 : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (k2 + 1)) =
            (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin k2).succ := Fin.ext (by simp; omega)
        rw [heq1, heq2]; exact hmc2.2.2 ⟨i.val - 1, by have := i.isLt; omega⟩
  have hk2_le' : k2 ≤ n - d := by dsimp only [abTop] at hk2_le; rw [dimOf_top, hdimWp] at hk2_le; exact hk2_le
  have hnotGraded : ¬ IsGraded A B := fun hgr => by
    have heq := hgr n (k2 + 1) c1 c2 hc1 hmc_short
    omega
  have hnotUSM : ¬ IsUpperSemimodular A B := fun husm => hnotGraded (usm_implies_graded A B husm)
  exact ⟨⟨Wp, hWp_atom, hdimWp⟩, ⟨c1, hc1⟩, ⟨k2 + 1, c2, by omega, by omega, hmc_short⟩, hnotGraded, hnotUSM⟩

/-- **Main Theorem 3 (`heymann_pole_placement_and_irreducible_atom_obstruction`)**:
Over ANY `Field K` (including `F_2`):
1. Heymann's Lemma: every controllable `(A, B)` on `K^r` (`r ≥ 1`) with nonzero `B u` has a
   feedback `X` making `(A + B X, B u)` single-input controllable;
2. Control-Canonical Pole Placement: every single-input controllable `(A, B u)` has rank-1
   feedback `ΔX` assigning ANY monic degree-`r` polynomial `f` while preserving single-input controllability;
3. Irreducible-Atom Obstruction: for any controllable `(A, B)` on `K^n` and any monic irreducible
   polynomial `p` of degree `d` with `2 ≤ d ≤ n - dim(im B)`, `I(A, B)` has a `d`-dimensional atom,
   maximal chains of distinct lengths `n` and `≤ n - d + 1 < n`, and is neither graded nor upper semimodular! -/
theorem heymann_pole_placement_and_irreducible_atom_obstruction :
    (∀ (r m : Nat), 1 ≤ r → ∀ (A : Mat K r r) (B : Mat K r m), IsControllable A B →
      ∀ (u : Vec K m), matVec B u ≠ vzero r →
        ∃ X : Mat K m r, IsSingleInputControllable (matAdd A (matMul B X)) (matVec B u)) ∧
    (∀ (r m : Nat), 1 ≤ r → ∀ (A : Mat K r r) (B : Mat K r m) (u : Vec K m),
      IsSingleInputControllable A (matVec B u) →
      ∀ (f : Poly K), IsMonicDeg f r →
        ∃ dX : Mat K m r,
          IsSingleInputControllable (matAdd A (matMul B dX)) (matVec B u) ∧
          polyEvalMat (matAdd A (matMul B dX)) f (matVec B u) = vzero r) ∧
    (∀ (n m d : Nat) (A : Mat K n n) (B : Mat K n m) (p : Poly K),
      IsControllable A B → 2 ≤ d → d ≤ n - dimOf (imSub B) → IsMonicIrred p d →
        (∃ Wp : ABInvSub A B, abAtom Wp ∧ dimOf Wp.val = d) ∧
        ¬ IsGraded A B ∧ ¬ IsUpperSemimodular A B) :=
  ⟨fun _ _ hr A B hc _ hbu => heymann_lemma hr A B hc hbu,
   fun _ _ hr A B u hs f hf =>
     let ⟨dX, h1, h2, _⟩ := control_canonical_pole_placement hr A B u hs f hf; ⟨dX, h1, h2⟩,
   fun _ _ _ A B _ hc hd2 hdr hp =>
     let ⟨h1, _, _, h4, h5⟩ := irreducible_atom_obstruction A B hc hd2 hdr hp; ⟨h1, h4, h5⟩⟩

/-!
================================================================================
SECTION 5: CODIMENSION-0/1 PUNCTURED PG, NON-ATOMISTIC & N_5 OBSTRUCTIONS FOR
           ALL r ≥ 2, AND GRAND CROWN THEOREM 4 (3-TIER TRICHOTOMY)
================================================================================
-/

/-- `r = 0` (`dim(im B) = n`): `I(A, B) = Sub(K^n)` is modular, lower/upper semimodular, geometric, graded. -/
theorem codim0_full_subspace_lattice {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hr0 : n - dimOf (imSub B) = 0) :
    (∀ W : Subspace K n, IsABInv A B W) ∧
    IsModular A B ∧ IsLowerSemimodular A B ∧ IsUpperSemimodular A B ∧
    IsAtomistic A B ∧ IsGeometric A B ∧ IsGraded A B := by
  have him : imSub B = topSub n := (dimOf_eq_n_iff _).mp (by have := dimOf_le_n (imSub B); omega)
  have hall : ∀ W : Subspace K n, IsABInv A B W := fun W x _ =>
    ⟨vzero n, matVec A x, W.zero_mem, by rw [him]; trivial, (vzero_add _).symm⟩
  have hmeet : ∀ U V : ABInvSub A B, (abMeet U V).val = interSub U.val V.val := fun U V =>
    (vStar_eq_self_iff A B (interSub U.val V.val)).mpr (hall _)
  have hcov1 : AllCoversDimOne A B := fun U V hcov => by
    have hlt := dimOf_strict_mono hcov.1
    by_cases h1 : dimOf V.val = dimOf U.val + 1
    · exact h1
    · exfalso
      -- Pick `x ∈ V \ U`; `U + K x ∈ I(A, B)` has dim `dim U + 1 < dim V`, contradicting `abCover U V`!
      have hex : ∃ x : Vec K n, V.val.mem x ∧ ¬ U.val.mem x := by
        apply Classical.byContradiction; intro hnone
        have hsub : subLE V.val U.val := fun x hx => Classical.byContradiction fun hn => hnone ⟨x, hx, hn⟩
        have := dimOf_mono hsub; omega
      rcases hex with ⟨x, hxV, hxU⟩
      let W : ABInvSub A B := ⟨addSub U.val (lineSub x), hall _⟩
      have hUW : abLE U W := fun y hy => ⟨y, vzero n, hy, (lineSub x).zero_mem, (vadd_zero y).symm⟩
      have hWV : abLE W V := by rintro y ⟨u, _, hu, ⟨a, rfl⟩, rfl⟩; exact V.val.add_mem (hcov.1.1 u hu) (V.val.smul_mem a hxV)
      have hdW : dimOf W.val = dimOf U.val + 1 := hasDim_add_line hxU
      rcases hcov.2 W hUW hWV with h | h
      · have := congrArg (fun X => dimOf X.val) h; omega
      · have := congrArg (fun X => dimOf X.val) h; omega
  have hmod : IsModular A B := by
    intro X Y Z hXZ
    apply abInvSub_ext; dsimp only [abJoin]; rw [hmeet, hmeet]
    apply Subspace.ext; intro v; constructor
    · rintro ⟨x, w, hx, ⟨hy, hz⟩, rfl⟩
      exact ⟨⟨x, w, hx, hy, rfl⟩, Z.val.add_mem (hXZ x hx) hz⟩
    · rintro ⟨⟨x, y, hx, hy, rfl⟩, hxz⟩
      have hyz : Z.val.mem y := by
        have : y = vsub (vadd x y) x := by dsimp only [vsub]; rw [vadd_comm x y, vadd_assoc, vadd_neg, vadd_zero]
        rw [this]; exact Z.val.sub_mem hxz (hXZ x hx)
      exact ⟨x, y, hx, ⟨hy, hyz⟩, rfl⟩
  have hlsm : IsLowerSemimodular A B := by
    intro U V hU hV
    have hdU := hcov1 _ _ hU
    have hdV := hcov1 _ _ hV
    have hgr := grassmann_dim U.val V.val
    rw [← hmeet U V] at hgr
    exact ⟨abCover_of_dim_succ (abMeet_spec U V).1 (by dsimp only [abJoin] at hdU hdV; omega),
           abCover_of_dim_succ (abMeet_spec U V).2.1 (by dsimp only [abJoin] at hdU hdV; omega)⟩
  have hatom : IsAtomistic A B := by
    intro W U h x hx
    by_cases hx0 : x = vzero n
    · rw [hx0]; exact U.val.zero_mem
    · let L : ABInvSub A B := ⟨lineSub x, hall _⟩
      have hLdim : dimOf L.val = 1 := by
        have h1 : lineSub x = addSub (botSub n) (lineSub x) := by
          apply Subspace.ext; intro y; constructor
          · intro hy; exact ⟨vzero n, y, rfl, hy, (vzero_add y).symm⟩
          · rintro ⟨u, v, hu, hv, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hv
        change dimOf (lineSub x) = 1
        rw [h1, hasDim_add_line hx0, dimOf_bot]
      have hLatom : abAtom L := abCover_of_dim_succ (fun y hy => by rw [show y = vzero n from hy]; exact L.val.zero_mem)
        (by dsimp only [abBot]; rw [dimOf_bot, hLdim])
      have hLW : abLE L W := by rintro y ⟨c, rfl⟩; exact W.val.smul_mem c hx
      exact h L hLatom hLW x ⟨fone, (vone_smul x).symm⟩
  have husm_gr := allCoversDimOne_implies_usm_and_graded A B hcov1
  exact ⟨hall, hmod, hlsm, husm_gr.1, hatom, ⟨hatom, husm_gr.1⟩, husm_gr.2.1⟩

/-- **Codimension-1 Punctured Projective Geometry Theorem (`r = 1`)**:
For any controllable `(A, B)` over any `Field K` with `r = n - dim(im B) = 1`:
Let `H = im(B)` (`dim H = n - 1`) and `KH = H ∩ A⁻¹(H)`. Then:
1. `dim KH = n - 2`;
2. `W ∈ I(A, B) ↔ (¬ subLE W H ∨ subLE W KH)`;
3. `I(A, B)` is atomistic, upper semimodular (hence geometric), and graded of height `n`;
4. If `n = 2` (`mB = 1`), `I(A, B)` is BOTH modular and lower semimodular;
5. If `n ≥ 3`, `I(A, B)` is NEITHER modular NOR lower semimodular (explicit `N_5` pentagon)! -/
theorem codim1_punctured_pg_structure {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hctrl : IsControllable A B) (hr1 : n - dimOf (imSub B) = 1) :
    let H := imSub B
    let KH := interSub H (preimSub A H)
    dimOf H = n - 1 ∧ dimOf KH = n - 2 ∧
    (∀ W : Subspace K n, IsABInv A B W ↔ (¬ subLE W H ∨ subLE W KH)) ∧
    IsAtomistic A B ∧ IsUpperSemimodular A B ∧ IsGeometric A B ∧ IsGraded A B ∧
    (n = 2 → IsModular A B ∧ IsLowerSemimodular A B) ∧
    (3 ≤ n → ¬ IsModular A B ∧ ¬ IsLowerSemimodular A B) := by
  intro H KH
  have hn1 : 1 ≤ n := by omega
  have hdimH : dimOf H = n - 1 := by have := dimOf_le_n H; dsimp only [H] at this ⊢; omega
  -- Controllability forces `∃ y ∈ H, A y ∉ H` (else `H` is `A`-invariant containing `H`, forcing `H = topSub n`)!
  have hex_y : ∃ y : Vec K n, H.mem y ∧ ¬ H.mem (matVec A y) := by
    apply Classical.byContradiction; intro hnone
    have hHinv : ∀ x, H.mem x → H.mem (matVec A x) := fun x hx =>
      Classical.byContradiction fun hn => hnone ⟨x, hx, hn⟩
    have hHtop : H = topSub n := hctrl H hHinv (fun _ hx => hx)
    rw [hHtop, dimOf_top] at hdimH; omega
  rcases hex_y with ⟨y0, hy0H, hy0_not⟩
  -- Since `dim H = n - 1` and `A y0 ∉ H`, `H + K (A y0) = topSub n`, so every `v ∈ K^n` writes uniquely as `h + c • (A y0)`!
  have hHy0_top : addSub H (lineSub (matVec A y0)) = topSub n := by
    apply (dimOf_eq_n_iff _).mp
    rw [hasDim_add_line hy0_not, hdimH]; omega
  -- Hence `H = KH + K y0`, giving `dim KH = dim H - 1 = n - 2`!
  have hH_eq_KH_y0 : addSub KH (lineSub y0) = H := by
    apply Subspace.ext; intro h; constructor
    · rintro ⟨k, _, hk, ⟨c, rfl⟩, rfl⟩; exact H.add_mem hk.1 (H.smul_mem c hy0H)
    · intro hh
      have hmem : (addSub H (lineSub (matVec A y0))).mem (matVec A h) := by rw [hHy0_top]; trivial
      rcases hmem with ⟨h', _, hh', ⟨c, rfl⟩, heq⟩
      refine ⟨vsub h (vsmul c y0), vsmul c y0, ⟨H.sub_mem hh (H.smul_mem c hy0H), ?_⟩, ⟨c, rfl⟩, ?_⟩
      · change H.mem (matVec A (vsub h (vsmul c y0)))
        dsimp only [vsub]; rw [matVec_add, vneg_eq_smul, matVec_smul, ← vneg_eq_smul, matVec_smul, heq, vadd_assoc, vadd_neg, vadd_zero]
        exact hh'
      · dsimp only [vsub]; rw [vadd_assoc, vneg_add, vadd_zero]
  have hy0_notKH : ¬ KH.mem y0 := fun h => hy0_not h.2
  have hdimKH : dimOf KH = n - 2 := by
    have h1 := hasDim_add_line hy0_notKH
    rw [hH_eq_KH_y0, hdimH] at h1; omega
  -- Exact Punctured-PG characterization: `IsABInv A B W ↔ (¬ subLE W H ∨ subLE W KH)`!
  have hiff : ∀ W : Subspace K n, IsABInv A B W ↔ (¬ subLE W H ∨ subLE W KH) := fun W => by
    constructor
    · intro hW
      by_cases hWH : subLE W H
      · right; intro x hx
        refine ⟨hWH x hx, ?_⟩
        rcases hW x hx with ⟨w, h, hw, hh, heq⟩
        change H.mem (matVec A x); rw [heq]; exact H.add_mem (hWH w hw) hh
      · exact Or.inl hWH
    · rintro (hnot | hKH)
      · -- `W ⊄ H`, so `dim(W + H) = n`, hence `W + H = topSub n`!
        have hex_x : ∃ x : Vec K n, W.mem x ∧ ¬ H.mem x := by
          apply Classical.byContradiction; intro hnone
          apply hnot; intro x hx; exact Classical.byContradiction fun hn => hnone ⟨x, hx, hn⟩
        rcases hex_x with ⟨x, hxW, hxH⟩
        have htop : addSub H (lineSub x) = topSub n := (dimOf_eq_n_iff _).mp (by rw [hasDim_add_line hxH, hdimH]; omega)
        intro w _
        have hmem : (addSub H (lineSub x)).mem (matVec A w) := by rw [htop]; trivial
        rcases hmem with ⟨h, _, hh, ⟨c, rfl⟩, heq⟩
        exact ⟨vsmul c x, h, W.smul_mem c hxW, hh, by rw [heq, vadd_comm]⟩
      · intro x hx
        exact ⟨vzero n, matVec A x, W.zero_mem, (hKH x hx).2, (vzero_add _).symm⟩
  -- Every cover has `Δdim = 1` by Theorem 2 (since `r = 1`, no `d ≥ 2` has `d ≤ 1`!), hence USM & Graded!
  have hcov1 : AllCoversDimOne A B := fun U V hcov => by
    have hlt := dimOf_strict_mono hcov.1
    have hle := universal_cover_jump_le_codim A B hcov
    have : n - dimOf (imSub B) = 1 := hr1
    omega
  have husm_gr := allCoversDimOne_implies_usm_and_graded A B hcov1
  -- Helper: any 1-dim line `lineSub v` (`v ≠ 0`) with `¬ H.mem v ∨ KH.mem v` is an atom in `I(A, B)`!
  have hline_atom : ∀ (v : Vec K n), v ≠ vzero n → (¬ H.mem v ∨ KH.mem v) →
      ∃ L : ABInvSub A B, L.val = lineSub v ∧ abAtom L := fun v hv hvok => by
    have hLinv : IsABInv A B (lineSub v) := (hiff (lineSub v)).mpr (by
      rcases hvok with hnot | hKH
      · left; intro hsub; exact hnot (hsub v ⟨fone, (vone_smul v).symm⟩)
      · right; rintro y ⟨c, rfl⟩; exact KH.smul_mem c hKH)
    have hLdim : dimOf (lineSub v) = 1 := by
      have h1 : lineSub v = addSub (botSub n) (lineSub v) := by
        apply Subspace.ext; intro y; constructor
        · intro hy; exact ⟨vzero n, y, rfl, hy, (vzero_add y).symm⟩
        · rintro ⟨u, w, hu, hw, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hw
      rw [h1, hasDim_add_line hv, dimOf_bot]
    exact ⟨⟨lineSub v, hLinv⟩, rfl,
      abCover_of_dim_succ (fun y hy => by rw [show y = vzero n from hy]; exact (lineSub v).zero_mem)
                          (by dsimp only [abBot]; rw [dimOf_bot, hLdim])⟩
  -- Atomisticity!
  have hatom : IsAtomistic A B := by
    intro W U hW_atoms x hxW
    by_cases hx0 : x = vzero n
    · rw [hx0]; exact U.val.zero_mem
    · rcases (hiff W.val).mp W.property with hnotH | hKH
      · by_cases hxH : H.mem x
        · -- Pick `z ∈ W \ H`; then BOTH `z ∉ H` AND `z + x ∉ H` lie in `W`, so their lines are atoms `≤ W`!
          have hex_z : ∃ z : Vec K n, W.val.mem z ∧ ¬ H.mem z := by
            apply Classical.byContradiction; intro hnone
            apply hnotH; intro z hz; exact Classical.byContradiction fun hn => hnone ⟨z, hz, hn⟩
          rcases hex_z with ⟨z, hzW, hzH⟩
          have hz0 : z ≠ vzero n := fun h => hzH (h ▸ H.zero_mem)
          have hzxH : ¬ H.mem (vadd z x) := fun h => hzH (by
            have : z = vsub (vadd z x) x := by dsimp only [vsub]; rw [vadd_assoc, vadd_neg, vadd_zero]
            rw [this]; exact H.sub_mem h hxH)
          have hzx0 : vadd z x ≠ vzero n := fun h => hzxH (h ▸ H.zero_mem)
          rcases hline_atom z hz0 (Or.inl hzH) with ⟨Lz, hLz_eq, hLz_at⟩
          rcases hline_atom (vadd z x) hzx0 (Or.inl hzxH) with ⟨Lzx, hLzx_eq, hLzx_at⟩
          have hzU : U.val.mem z := hW_atoms Lz hLz_at
            (fun y hy => by rw [hLz_eq] at hy; rcases hy with ⟨c, rfl⟩; exact W.val.smul_mem c hzW)
            z (by rw [hLz_eq]; exact ⟨fone, (vone_smul z).symm⟩)
          have hzxU : U.val.mem (vadd z x) := hW_atoms Lzx hLzx_at
            (fun y hy => by rw [hLzx_eq] at hy; rcases hy with ⟨c, rfl⟩; exact W.val.smul_mem c (W.val.add_mem hzW hxW))
            (vadd z x) (by rw [hLzx_eq]; exact ⟨fone, (vone_smul _).symm⟩)
          have hx_eq : x = vsub (vadd z x) z := by dsimp only [vsub]; rw [vadd_comm z x, vadd_assoc, vadd_neg, vadd_zero]
          rw [hx_eq]; exact U.val.sub_mem hzxU hzU
        · rcases hline_atom x hx0 (Or.inl hxH) with ⟨Lx, hLx_eq, hLx_at⟩
          exact hW_atoms Lx hLx_at
            (fun y hy => by rw [hLx_eq] at hy; rcases hy with ⟨c, rfl⟩; exact W.val.smul_mem c hxW)
            x (by rw [hLx_eq]; exact ⟨fone, (vone_smul x).symm⟩)
      · rcases hline_atom x hx0 (Or.inr (hKH x hxW)) with ⟨Lx, hLx_eq, hLx_at⟩
        exact hW_atoms Lx hLx_at
          (fun y hy => by rw [hLx_eq] at hy; rcases hy with ⟨c, rfl⟩; exact W.val.smul_mem c hxW)
          x (by rw [hLx_eq]; exact ⟨fone, (vone_smul x).symm⟩)
  -- Height-2 case `n = 2`: modular & lower semimodular!
  have hn2_mod : n = 2 → IsModular A B ∧ IsLowerSemimodular A B := fun hn2 => by
    constructor
    · intro X Y Z hXZ
      have hdX : dimOf X.val ≤ 2 := by rw [← hn2]; exact dimOf_le_n X.val
      have hdZ : dimOf Z.val ≤ 2 := by rw [← hn2]; exact dimOf_le_n Z.val
      have hleXZ : dimOf X.val ≤ dimOf Z.val := dimOf_mono hXZ
      by_cases hX0 : dimOf X.val = 0
      · have hXb : X = abBot A B := abInvSub_ext ((dimOf_eq_zero_iff _).mp hX0)
        subst hXb; apply abInvSub_ext; apply Subspace.ext; intro v
        dsimp only [abJoin, abMeet, abBot]
        have hbot_add : ∀ W : Subspace K n, addSub (botSub n) W = W := fun W => by
          apply Subspace.ext; intro w; constructor
          · rintro ⟨a, b, ha, hb, rfl⟩; rw [show a = vzero n from ha, vzero_add]; exact hb
          · intro hw; exact ⟨vzero n, w, rfl, hw, (vzero_add w).symm⟩
        rw [hbot_add, hbot_add]
      · by_cases hZ2 : dimOf Z.val = 2
        · have hZt : Z = abTop A B := abInvSub_ext ((dimOf_eq_n_iff _).mp (by omega))
          subst hZt; apply abInvSub_ext
          have htop_meet : ∀ W : ABInvSub A B, (abMeet W (abTop A B)).val = W.val := fun W => by
            dsimp only [abMeet, abTop]
            have hint : interSub W.val (topSub n) = W.val := Subspace.ext (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩)
            rw [hint]; exact (vStar_eq_self_iff A B W.val).mpr W.property
          rw [htop_meet (abJoin X Y)]; dsimp only [abJoin]; rw [htop_meet Y]
        · have hXZ_eq : X = Z := abInvSub_ext (eq_of_subLE_of_dimOf_eq hXZ (by omega))
          subst hXZ_eq; apply abInvSub_ext
          have h1 : abJoin X (abMeet Y X) = X := abInvSub_ext (eq_of_subLE_of_dimOf_eq
            ((abJoin_spec X (abMeet Y X)).2.2 X (fun _ h => h) (abMeet_spec Y X).2.1)
            (Nat.le_antisymm (dimOf_mono ((abJoin_spec X (abMeet Y X)).2.2 X (fun _ h => h) (abMeet_spec Y X).2.1))
                             (dimOf_mono (abJoin_spec X (abMeet Y X)).1)))
          have h2 : abMeet (abJoin X Y) X = X := abInvSub_ext (eq_of_subLE_of_dimOf_eq (abMeet_spec _ X).2.1
            (Nat.le_antisymm (dimOf_mono (abMeet_spec _ X).2.1)
                             (dimOf_mono ((abMeet_spec _ X).2.2 X (abJoin_spec X Y).1 (fun _ h => h)))))
          rw [h1, h2]
    · intro U V hU hV
      have hdU := hcov1 _ _ hU
      have hdV := hcov1 _ _ hV
      have hdJ : dimOf (abJoin U V).val ≤ 2 := by rw [← hn2]; exact dimOf_le_n _
      by_cases hUV : U = V
      · subst hUV
        have hJ : abJoin U U = U := abInvSub_ext (Subspace.ext (fun x =>
          ⟨by rintro ⟨a, b, ha, hb, rfl⟩; exact U.val.add_mem ha hb,
           fun hx => ⟨x, vzero n, hx, U.val.zero_mem, (vadd_zero x).symm⟩⟩))
        rw [hJ] at hU; exact False.elim (hU.1.2 rfl)
      · have hdimU : dimOf U.val = 1 := by
          have : dimOf U.val < dimOf (abJoin U V).val := by omega
          by_cases h0 : dimOf U.val = 0
          · have hUb : U = abBot A B := abInvSub_ext ((dimOf_eq_zero_iff _).mp h0)
            have hVb : V = abBot A B := abInvSub_ext ((dimOf_eq_zero_iff _).mp (by omega))
            exact False.elim (hUV (hUb.trans hVb.symm))
          · omega
        have hdimM : dimOf (abMeet U V).val = 0 := by
          have hle := dimOf_mono (abMeet_spec U V).1
          by_cases heq : dimOf (abMeet U V).val = dimOf U.val
          · have hMU : abMeet U V = U := abInvSub_ext (eq_of_subLE_of_dimOf_eq (abMeet_spec U V).1 heq)
            have hUV_le : abLE U V := by rw [← hMU]; exact (abMeet_spec U V).2.1
            exact False.elim (hUV (abInvSub_ext (eq_of_subLE_of_dimOf_eq hUV_le (by omega))))
          · omega
        exact ⟨abCover_of_dim_succ (abMeet_spec U V).1 (by omega),
               abCover_of_dim_succ (abMeet_spec U V).2.1 (by omega)⟩
  -- `n ≥ 3`: explicit pentagon `N_5` refuting BOTH modularity AND lower semimodularity!
  have hn3_nonmod : 3 ≤ n → ¬ IsModular A B ∧ ¬ IsLowerSemimodular A B := fun hn3 => by
    -- Pick `x ∉ H`, `y0 ∈ H \ KH`, `z ∈ KH \ {0}`!
    have hex_x : ∃ x : Vec K n, ¬ H.mem x := by
      apply Classical.byContradiction; intro hnone
      have hHtop : H = topSub n := Subspace.ext (fun v => ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hn => hnone ⟨v, hn⟩⟩)
      rw [hHtop, dimOf_top] at hdimH; omega
    have hex_z : ∃ z : Vec K n, KH.mem z ∧ z ≠ vzero n := by
      apply Classical.byContradiction; intro hnone
      have hKH0 : KH = botSub n := Subspace.ext (fun v =>
        ⟨fun hv => Classical.byContradiction fun hnz => hnone ⟨v, hv, hnz⟩,
         fun hv => by rw [show v = vzero n from hv]; exact KH.zero_mem⟩)
      rw [hKH0, dimOf_bot] at hdimKH; omega
    rcases hex_x with ⟨x, hxH⟩
    rcases hex_z with ⟨z, hzKH, hzne⟩
    have hzH : H.mem z := hzKH.1
    have hxzH : ¬ H.mem (vadd x z) := fun h => hxH (by
      have : x = vsub (vadd x z) z := by dsimp only [vsub]; rw [vadd_assoc, vadd_neg, vadd_zero]
      rw [this]; exact H.sub_mem h hzH)
    let A1s : Subspace K n := lineSub x
    let A2s : Subspace K n := addSub (lineSub x) (lineSub y0)
    let C1s : Subspace K n := addSub (lineSub (vadd x z)) (lineSub y0)
    have hA1_inv : IsABInv A B A1s := (hiff A1s).mpr (Or.inl fun h => hxH (h x ⟨fone, (vone_smul x).symm⟩))
    have hA2_inv : IsABInv A B A2s := (hiff A2s).mpr (Or.inl fun h => hxH (h x ⟨x, vzero n, ⟨fone, (vone_smul x).symm⟩, (lineSub y0).zero_mem, (vadd_zero x).symm⟩))
    have hC1_inv : IsABInv A B C1s := (hiff C1s).mpr (Or.inl fun h => hxzH (h (vadd x z) ⟨vadd x z, vzero n, ⟨fone, (vone_smul _).symm⟩, (lineSub y0).zero_mem, (vadd_zero _).symm⟩))
    let A1 : ABInvSub A B := ⟨A1s, hA1_inv⟩
    let A2 : ABInvSub A B := ⟨A2s, hA2_inv⟩
    let C1 : ABInvSub A B := ⟨C1s, hC1_inv⟩
    have hA1_A2 : abLE A1 A2 := fun v hv => ⟨v, vzero n, hv, (lineSub y0).zero_mem, (vadd_zero v).symm⟩
    -- Compute `A2 ∩ C1 = lineSub y0`!
    have hinter : interSub A2s C1s = lineSub y0 := by
      apply Subspace.ext; intro v; constructor
      · rintro ⟨⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩, ⟨_, _, ⟨c, rfl⟩, ⟨d, rfl⟩, heq⟩⟩
        -- `a x + b y0 = c (x + z) + d y0 ⇒ (a - c) x = c z + (d - b) y0 ∈ H ⇒ a = c ⇒ c z = (b - d) y0`!
        have hac : a = c := by
          apply Classical.byContradiction; intro hne
          have hdiff : fsub a c ≠ fzero := fun h => hne (fsub_eq_zero h)
          apply hxH
          have hax : vsmul (fsub a c) x = vadd (vsmul c z) (vsmul (fsub d b) y0) := by
            funext i; have hi := congrFun heq i
            dsimp only [vadd, vsmul, fsub] at hi ⊢
            rw [fmul_add] at hi
            rw [fadd_mul, fneg_mul, fadd_mul, fneg_mul]
            apply fadd_left_cancel (a := fadd (fmul c (x i)) (fmul b (y0 i)))
            have hL : fadd (fadd (fmul c (x i)) (fmul b (y0 i))) (fadd (fmul a (x i)) (fneg (fmul c (x i)))) =
                fadd (fmul a (x i)) (fmul b (y0 i)) := by
              rw [fadd_assoc, ← fadd_assoc (fmul b (y0 i)), fadd_comm (fmul b (y0 i)) (fmul a (x i)),
                  fadd_assoc (fmul a (x i)), ← fadd_assoc (fmul c (x i)), fadd_comm (fmul c (x i)) (fmul a (x i)),
                  fadd_assoc (fmul a (x i)), ← fadd_assoc (fmul c (x i)), fadd_comm (fmul c (x i)) (fmul b (y0 i)),
                  fadd_assoc (fmul b (y0 i)), fadd_neg, fadd_zero]
            have hR : fadd (fadd (fmul c (x i)) (fmul b (y0 i)))
                           (fadd (fmul c (z i)) (fadd (fmul d (y0 i)) (fneg (fmul b (y0 i))))) =
                fadd (fadd (fmul c (x i)) (fmul c (z i))) (fmul d (y0 i)) := by
              rw [fadd_assoc, ← fadd_assoc (fmul b (y0 i)), fadd_comm (fmul b (y0 i)) (fmul c (z i)),
                  fadd_assoc (fmul c (z i)), ← fadd_assoc (fmul b (y0 i)), fadd_comm (fmul b (y0 i)) (fmul d (y0 i)),
                  fadd_assoc (fmul d (y0 i)), fadd_neg, fadd_zero, ← fadd_assoc]
            rw [hL, hR]; exact hi
          have hx_eq : x = vsmul (finv (fsub a c)) (vadd (vsmul c z) (vsmul (fsub d b) y0)) := by
            rw [← hax, vsmul_smul, finv_mul hdiff, vone_smul]
          rw [hx_eq]; exact H.smul_mem _ (H.add_mem (H.smul_mem c hzH) (H.smul_mem _ hy0H))
        subst hac
        -- Now `a z = (b - d) y0`: since `z ∈ KH` and `y0 ∉ KH`, `b - d = 0` AND `a = 0`!
        have hcz : vsmul a z = vsmul (fsub b d) y0 := by
          funext i; have hi := congrFun heq i; dsimp only [vadd, vsmul, fsub] at hi ⊢
          rw [fmul_add, fadd_assoc] at hi
          have h1 := fadd_left_cancel hi
          rw [fadd_mul, fneg_mul]
          apply fadd_left_cancel (a := fmul d (y0 i))
          rw [fadd_comm (fmul d (y0 i)) (fmul a (z i)), ← h1, fadd_comm (fmul b (y0 i)), ← fadd_assoc, fadd_neg, fzero_add]
        have hbd : b = d := by
          apply Classical.byContradiction; intro hne
          have hdiff : fsub b d ≠ fzero := fun h => hne (fsub_eq_zero h)
          apply hy0_notKH
          have hy_eq : y0 = vsmul (finv (fsub b d)) (vsmul a z) := by rw [hcz, vsmul_smul, finv_mul hdiff, vone_smul]
          rw [hy_eq]; exact KH.smul_mem _ (KH.smul_mem a hzKH)
        subst hbd
        have ha0 : a = fzero := by
          rw [fsub_self, vzero_smul] at hcz
          apply Classical.byContradiction; intro hnz
          apply hzne
          calc z = vsmul fone z := (vone_smul z).symm
            _ = vsmul (fmul (finv a) a) z := by rw [finv_mul hnz]
            _ = vsmul (finv a) (vsmul a z) := (vsmul_smul _ _ _).symm
            _ = vzero n := by rw [hcz, vsmul_zero]
        rw [ha0, vzero_smul, vzero_add]; exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩
        exact ⟨⟨vzero n, vsmul b y0, (lineSub x).zero_mem, ⟨b, rfl⟩, (vzero_add _).symm⟩,
               ⟨vzero n, vsmul b y0, (lineSub _).zero_mem, ⟨b, rfl⟩, (vzero_add _).symm⟩⟩
    -- Since `y0 ∈ H \ KH`, `lineSub y0 ∉ I(A, B)`, so `A2 ∧_I C1 = botSub n`!
    have hmeet_bot : abMeet A2 C1 = abBot A B := by
      apply abInvSub_ext; dsimp only [abMeet, abBot]; rw [hinter]
      apply (dimOf_eq_zero_iff _).mp
      have hle : subLE (vStar A B (lineSub y0)) (lineSub y0) := vStar_le A B _
      have hy0ne : y0 ≠ vzero n := fun h => hy0_notKH (h ▸ KH.zero_mem)
      have hdim_y0 : dimOf (lineSub y0) = 1 := by
        have h1 : lineSub y0 = addSub (botSub n) (lineSub y0) := Subspace.ext (fun v =>
          ⟨fun hv => ⟨vzero n, v, rfl, hv, (vzero_add v).symm⟩,
           by rintro ⟨u, w, hu, hw, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hw⟩)
        rw [h1, hasDim_add_line hy0ne, dimOf_bot]
      have hne_eq : vStar A B (lineSub y0) ≠ lineSub y0 := fun heq => by
        have hinv := (vStar_eq_self_iff A B (lineSub y0)).mp heq
        rcases (hiff (lineSub y0)).mp hinv with hnot | hKH
        · exact hnot (by rintro v ⟨c, rfl⟩; exact H.smul_mem c hy0H)
        · exact hy0_notKH (hKH y0 ⟨fone, (vone_smul y0).symm⟩)
      have hlt := dimOf_strict_mono ⟨hle, hne_eq⟩
      omega
    -- And `A1 ∨ C1 = A2 ∨ C1` (since `y0 ∈ C1 ⊆ A1 + C1` and `x ∈ A1 ⊆ A1 + C1`)!
    have hjoin_eq : abJoin A1 C1 = abJoin A2 C1 := by
      apply abInvSub_ext; apply Subspace.ext; intro v; constructor
      · rintro ⟨a, c, ha, hc, rfl⟩; exact ⟨a, c, hA1_A2 a ha, hc, rfl⟩
      · rintro ⟨_, c, ⟨u, w, hu, hw, rfl⟩, hc, rfl⟩
        exact ⟨u, vadd w c, hu, C1s.add_mem ⟨vzero n, w, (lineSub _).zero_mem, hw, (vzero_add w).symm⟩ hc, vadd_assoc _ _ _⟩
    -- Yet `A1 ≠ A2` (since `y0 ∈ A2 \ A1`, as `y0 ∈ H` and `x ∉ H`)!
    have hy0_notA1 : ¬ A1s.mem y0 := by
      rintro ⟨c, hc⟩
      by_cases hc0 : c = fzero
      · rw [hc0, vzero_smul] at hc; exact hy0_notKH (hc ▸ KH.zero_mem)
      · apply hxH
        have hx_eq : x = vsmul (finv c) y0 := by rw [hc, vsmul_smul, finv_mul hc0, vone_smul]
        rw [hx_eq]; exact H.smul_mem _ hy0H
    have hA1_ne_A2 : A1 ≠ A2 := fun heq => hy0_notA1 (by
      have hy0A2 : A2s.mem y0 := ⟨vzero n, y0, (lineSub x).zero_mem, ⟨fone, (vone_smul y0).symm⟩, (vzero_add y0).symm⟩
      have heq' : A1s = A2s := congrArg Subtype.val heq
      rw [← heq'] at hy0A2; exact hy0A2)
    -- Compute dimensions: `dim A1 = 1, dim A2 = 2, dim C1 = 2, dim(A2 ∨ C1) = 3`!
    have hx0 : x ≠ vzero n := fun h => hxH (h ▸ H.zero_mem)
    have hdimA1 : dimOf A1s = 1 := by
      have h1 : A1s = addSub (botSub n) (lineSub x) := Subspace.ext (fun v =>
        ⟨fun hv => ⟨vzero n, v, rfl, hv, (vzero_add v).symm⟩,
         by rintro ⟨u, w, hu, hw, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hw⟩)
      rw [h1, hasDim_add_line hx0, dimOf_bot]
    have hdimA2 : dimOf A2s = 2 := by dsimp only [A2s]; rw [hasDim_add_line hy0_notA1, hdimA1]
    have hy0_notLxz : ¬ (lineSub (vadd x z)).mem y0 := by
      rintro ⟨c, hc⟩
      by_cases hc0 : c = fzero
      · rw [hc0, vzero_smul] at hc; exact hy0_notKH (hc ▸ KH.zero_mem)
      · apply hxzH
        have : vadd x z = vsmul (finv c) y0 := by rw [hc, vsmul_smul, finv_mul hc0, vone_smul]
        rw [this]; exact H.smul_mem _ hy0H
    have hxz0 : vadd x z ≠ vzero n := fun h => hxzH (h ▸ H.zero_mem)
    have hdimLxz : dimOf (lineSub (vadd x z)) = 1 := by
      have h1 : lineSub (vadd x z) = addSub (botSub n) (lineSub (vadd x z)) := Subspace.ext (fun v =>
        ⟨fun hv => ⟨vzero n, v, rfl, hv, (vzero_add v).symm⟩,
         by rintro ⟨u, w, hu, hw, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hw⟩)
      rw [h1, hasDim_add_line hxz0, dimOf_bot]
    have hdimC1 : dimOf C1s = 2 := by dsimp only [C1s]; rw [hasDim_add_line hy0_notLxz, hdimLxz]
    have hdimJ : dimOf (abJoin A2 C1).val = 3 := by
      have hg := grassmann_dim A2s C1s
      rw [hinter] at hg
      have hy0ne : y0 ≠ vzero n := fun h => hy0_notKH (h ▸ KH.zero_mem)
      have hdim_y0 : dimOf (lineSub y0) = 1 := by
        have h1 : lineSub y0 = addSub (botSub n) (lineSub y0) := Subspace.ext (fun v =>
          ⟨fun hv => ⟨vzero n, v, rfl, hv, (vzero_add v).symm⟩,
           by rintro ⟨u, w, hu, hw, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hw⟩)
        rw [h1, hasDim_add_line hy0ne, dimOf_bot]
      dsimp only [abJoin, A2, C1]; omega
    constructor
    · -- Refute `IsModular`: `A1 ∨ (C1 ∧_I A2) = A1 ≠ A2 = (A1 ∨ C1) ∧_I A2`!
      intro hmod
      have hm := hmod A1 C1 A2 hA1_A2
      have hmeet_comm : abMeet C1 A2 = abBot A B := by
        have h1 : interSub C1s A2s = interSub A2s C1s := Subspace.ext (fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
        apply abInvSub_ext; dsimp only [abMeet]; rw [h1]; exact congrArg Subtype.val hmeet_bot
      rw [hmeet_comm, hjoin_eq] at hm
      have hL : abJoin A1 (abBot A B) = A1 := abInvSub_ext (Subspace.ext (fun v =>
        ⟨by rintro ⟨a, b, ha, hb, rfl⟩; rw [show b = vzero n from hb, vadd_zero]; exact ha,
         fun hv => ⟨v, vzero n, hv, rfl, (vadd_zero v).symm⟩⟩))
      have hR : abMeet (abJoin A2 C1) A2 = A2 := abInvSub_ext (eq_of_subLE_of_dimOf_eq (abMeet_spec _ A2).2.1
        (Nat.le_antisymm (dimOf_mono (abMeet_spec _ A2).2.1)
                         (dimOf_mono ((abMeet_spec _ A2).2.2 A2 (abJoin_spec A2 C1).1 (fun _ h => h)))))
      rw [hL, hR] at hm
      exact hA1_ne_A2 hm
    · -- Refute `IsLowerSemimodular`: `A2 ≺ A2 ∨ C1` and `C1 ≺ A2 ∨ C1`, yet `A2 ∧_I C1 = bot ⊀ A2`!
      intro hlsm
      have hcovA2 : abCover A2 (abJoin A2 C1) := abCover_of_dim_succ (abJoin_spec A2 C1).1 (by rw [hdimJ]; exact hdimA2 ▸ rfl)
      have hcovC1 : abCover C1 (abJoin A2 C1) := abCover_of_dim_succ (abJoin_spec A2 C1).2.1 (by rw [hdimJ]; exact hdimC1 ▸ rfl)
      have hbad := (hlsm A2 C1 hcovA2 hcovC1).1
      rw [hmeet_bot] at hbad
      rcases hbad.2 A1 (fun v hv => by rw [show v = vzero n from hv]; exact A1s.zero_mem) hA1_A2 with h | h
      · have := congrArg (fun X => dimOf X.val) h; dsimp only [abBot] at this; rw [dimOf_bot] at this; change dimOf A1s = 0 at this; omega
      · exact hA1_ne_A2 h
  exact ⟨hdimH, hdimKH, hiff, hatom, husm_gr.1, ⟨hatom, husm_gr.1⟩, husm_gr.2.1, hn2_mod, hn3_nonmod⟩

/-- **6-Line Bézout Coprimality of `t^a` and `(t - 1)^b`** over ANY `Field K`! -/
theorem bezout_pow_t_and_t_sub_one {n : Nat} (A : Mat K n n) :
    ∀ (s : Nat) (a b : Nat), a + b ≤ s →
      ∀ x : Vec K n,
        matVec (matPow A a) x = vzero n →
        polyEvalMat A (Nat.rec [fone] (fun _ acc => polyMul [fneg fone, fone] acc) b) x = vzero n →
        x = vzero n := by
  let pSub1 : Nat → Poly K := fun b => Nat.rec [fone] (fun _ acc => polyMul [fneg fone, fone] acc) b
  have hpSub1_succ : ∀ b y, polyEvalMat A (pSub1 (b + 1)) y = vsub (matVec A (polyEvalMat A (pSub1 b) y)) (polyEvalMat A (pSub1 b) y) := fun b y => by
    change polyEvalMat A (polyMul [fneg fone, fone] (pSub1 b)) y = _
    rw [polyEvalMat_polyMul]
    dsimp only [polyEvalMat, vsub]
    rw [vone_smul, vadd_zero, vadd_comm, ← vneg_eq_smul]
  intro s; induction s with
  | zero =>
    intro a b hab x ha _
    have ha0 : a = 0 := by omega
    subst ha0; rw [matPow, matVec_id] at ha; exact ha
  | succ m ih =>
    intro a b hab x ha hb
    cases a with
    | zero => rw [matPow, matVec_id] at ha; exact ha
    | succ a' =>
      cases b with
      | zero => change polyEvalMat A [fone] x = vzero n at hb; rw [polyEvalMat_one] at hb; exact hb
      | succ b' =>
        have hAx0 : matVec A x = vzero n := by
          apply ih a' (b' + 1) (by omega) (matVec A x)
          · rw [← matVec_mul (matPow A a') A x]; exact ha
          · rw [polyEvalMat_matVec_comm, hb, matVec_zero]
        have hAmx0 : vsub (matVec A x) x = vzero n := by
          apply ih (a' + 1) b' (by omega) (vsub (matVec A x) x)
          · dsimp only [vsub]; rw [matVec_add, vneg_eq_smul, matVec_smul, ← vneg_eq_smul]
            have h1 : matVec (matPow A (a' + 1)) (matVec A x) = vzero n := by
              rw [← matVec_mul (matPow A (a' + 1)) A x]
              change matVec (matPow A (a' + 2)) x = vzero n
              rw [matPow_succ_vec, ha, matVec_zero]
            rw [h1, ha, vzero_add]; funext i; exact fneg_zero
          · have hcomm : polyEvalMat A (pSub1 b') (vsub (matVec A x) x) =
                vsub (matVec A (polyEvalMat A (pSub1 b') x)) (polyEvalMat A (pSub1 b') x) := by
              dsimp only [vsub]
              rw [polyEvalMat_add_vec, vneg_eq_smul, polyEvalMat_smul_vec, ← vneg_eq_smul, polyEvalMat_matVec_comm]
            rw [hcomm, ← hpSub1_succ b' x]; exact hb
        rw [hAx0] at hAmx0
        funext i; have hi := congrFun hAmx0 i
        dsimp only [vsub, vadd, vneg, vzero] at hi ⊢
        rw [fzero_add] at hi
        rw [← fneg_neg (x i), hi, fneg_zero]

/-- **Universal Codimension-`≥ 2` Obstructions (`r ≥ 2`, controllable `(A, B)`)** over EVERY `Field K`
(including algebraically closed fields!):
1. `I(A, B)` is **NOT atomistic** (and hence NOT geometric) — witnessed by the 2-dim Jordan subspace `W_2`;
2. `I(A, B)` is **NEITHER modular NOR lower semimodular** — witnessed by the explicit pentagon
   `N_5 = {0, A_{r-1}, A_r, C_r, V_*}` built from `f0(t) = t^r` and `f1(t) = (t - 1)^r`! -/
theorem codim_ge2_non_atomistic_and_non_modular {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hctrl : IsControllable A B) (hr2 : 2 ≤ n - dimOf (imSub B)) :
    ¬ IsAtomistic A B ∧ ¬ IsGeometric A B ∧ ¬ IsModular A B ∧ ¬ IsLowerSemimodular A B := by
  rcases exists_complement_reduction A B with ⟨cr⟩
  let mB := dimOf (imSub B)
  let r := n - mB
  have hr1 : 1 ≤ r := by omega
  have hctrl_r := complement_reduction_controllable cr hctrl
  have hex_u : ∃ u : Vec K mB, matVec cr.A12 u ≠ vzero r := by
    apply Classical.byContradiction; intro hnone
    have hbot : botSub r = topSub r := hctrl_r (botSub r)
      (fun x hx => by rw [show x = vzero r from hx, matVec_zero]; rfl)
      (by rintro x ⟨u, rfl⟩; exact Classical.byContradiction fun hnz => hnone ⟨u, hnz⟩)
    have hd := congrArg dimOf hbot; rw [dimOf_bot, dimOf_top] at hd; omega
  rcases hex_u with ⟨u, hu⟩
  rcases heymann_lemma hr1 cr.A11 cr.A12 hctrl_r hu with ⟨Xbase, hsicBase⟩
  let Abase := matAdd cr.A11 (matMul cr.A12 Xbase)
  let b1 := matVec cr.A12 u
  -- Pole placement #1: `f0(t) = t^r`!
  let f0 : Poly K := polyShiftPow r [fone]
  have hf0 : IsMonicDeg f0 r := ⟨by dsimp only [f0]; rw [polyShiftPow_length]; simp, polyShiftPow_getLast? r (by simp)⟩
  rcases control_canonical_pole_placement hr1 Abase cr.A12 u hsicBase f0 hf0 with ⟨dX0, hsic0, hf0_eq, hdX0_u⟩
  let X0 : Mat K mB r := matAdd Xbase dX0
  let T0 : Mat K r r := matAdd cr.A11 (matMul cr.A12 X0)
  have hT0_eq : T0 = matAdd Abase (matMul cr.A12 dX0) := by
    funext i j; dsimp only [T0, Abase, X0, matAdd, matMul]
    rw [fadd_assoc]; congr 1; rw [← finSum_add]; apply finSum_congr; intro t; exact fmul_add _ _ _
  rw [← hT0_eq] at hsic0 hf0_eq
  have hT0r : matVec (matPow T0 r) b1 = vzero r := by
    rw [polyEvalMat_polyShiftPow, polyEvalMat_one] at hf0_eq; exact hf0_eq
  -- PART 1: Non-atomisticity via `S2 = span(T0^{r-2} b1, T0^{r-1} b1)` and `L1 = span(T0^{r-1} b1)`!
  let e1 : Vec K r := matVec (matPow T0 (r - 1)) b1
  let e2 : Vec K r := matVec (matPow T0 (r - 2)) b1
  have hT0_e1 : matVec T0 e1 = vzero r := by
    dsimp only [e1]; rw [← matPow_succ_vec]
    have hpow : matPow T0 (r - 1 + 1) = matPow T0 r := congrArg (matPow T0) (by omega)
    rw [hpow]; exact hT0r
  have hT0_e2 : matVec T0 e2 = e1 := by
    dsimp only [e2, e1]; rw [← matPow_succ_vec]
    have hpow : matPow T0 (r - 2 + 1) = matPow T0 (r - 1) := congrArg (matPow T0) (by omega)
    rw [hpow]
  have he12_li : ∀ a b : K, vadd (vsmul a e1) (vsmul b e2) = vzero r → a = fzero ∧ b = fzero := by
    intro a b hab
    let c : Fin r → K := fun j =>
      if j.val = r - 1 then a else if j.val = r - 2 then b else fzero
    have hdep : vsum (fun j : Fin r => vsmul (c j) (matVec (matPow T0 j.val) b1)) = vzero r := by
      funext i; have hi := congrFun hab i; dsimp only [vsum, vsmul, vadd, vzero] at hi ⊢
      have hsplit : ∀ j : Fin r, fmul (c j) (matVec (matPow T0 j.val) b1 i) =
          fadd (if j = ⟨r - 1, by omega⟩ then fmul a (e1 i) else fzero)
               (if j = ⟨r - 2, by omega⟩ then fmul b (e2 i) else fzero) := fun j => by
        dsimp only [c]
        by_cases h1 : j = ⟨r - 1, by omega⟩
        · subst h1; have hne : (⟨r - 1, by omega⟩ : Fin r) ≠ ⟨r - 2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte, fadd_zero]; rfl
        · by_cases h2 : j = ⟨r - 2, by omega⟩
          · subst h2; have hne1 : r - 2 ≠ r - 1 := by omega
            simp only [h1, hne1, ↓reduceIte, fzero_add]; rfl
          · have hne1 : j.val ≠ r - 1 := fun h => h1 (Fin.ext h)
            have hne2 : j.val ≠ r - 2 := fun h => h2 (Fin.ext h)
            simp only [h1, h2, hne1, hne2, ↓reduceIte, fzero_mul, fzero_add]
      rw [finSum_congr hsplit, finSum_add, finSum_single, finSum_single]; exact hi
    have ha0 := hsic0 c hdep ⟨r - 1, by omega⟩
    have hb0 := hsic0 c hdep ⟨r - 2, by omega⟩
    dsimp only [c] at ha0 hb0
    have hne : r - 2 ≠ r - 1 := by omega
    simp only [hne, ↓reduceIte] at ha0 hb0
    exact ⟨ha0, hb0⟩
  let S1 : Subspace K r := lineSub e1
  let S2 : Subspace K r := addSub (lineSub e1) (lineSub e2)
  have hS1_inv : ∀ w, S1.mem w → S1.mem (matVec T0 w) := by
    rintro w ⟨a, rfl⟩; rw [matVec_smul, hT0_e1, vsmul_zero]; exact S1.zero_mem
  have hS2_inv : ∀ w, S2.mem w → S2.mem (matVec T0 w) := by
    rintro w ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩
    rw [matVec_add, matVec_smul, matVec_smul, hT0_e1, hT0_e2, vsmul_zero, vzero_add]
    exact ⟨vsmul b e1, vzero r, ⟨b, rfl⟩, (lineSub e2).zero_mem, (vadd_zero _).symm⟩
  let W1 : ABInvSub A B := ⟨liftX cr X0 S1, (liftX_correspondence cr X0 S1).2.mpr hS1_inv⟩
  let W2 : ABInvSub A B := ⟨liftX cr X0 S2, (liftX_correspondence cr X0 S2).2.mpr hS2_inv⟩
  have hnotAtom : ¬ IsAtomistic A B := by
    intro hatom
    have hle : abLE W2 W1 := hatom W2 W1 (fun a hat haW2 => by
      rcases sub_liftX_eq_liftX cr X0 haW2 with ⟨hSa_S2, ha_eq⟩
      let Sa := projWImg cr X0 a.val
      have hSa_inv : ∀ w, Sa.mem w → Sa.mem (matVec T0 w) :=
        (liftX_correspondence cr X0 Sa).2.mp (ha_eq ▸ a.property)
      -- Since `a` is an atom `≤ W2`, `Sa` is a minimal nonzero `T0`-invariant subspace of `S2`!
      -- If `Sa` contained any `a0 e1 + b0 e2` with `b0 ≠ 0`, then `T0(...) = b0 e1 ∈ Sa ⇒ e1 ∈ Sa ⇒ S1 ⊂ Sa ⊆ S2`,
      -- forcing `W1 ⊂ a`, contradicting `abAtom a`! Thus `Sa ⊆ S1`, hence `a ≤ W1`!
      have hSa_S1 : subLE Sa S1 := by
        intro w hw
        rcases hSa_S2 w hw with ⟨_, _, ⟨α, rfl⟩, ⟨β, rfl⟩, rfl⟩
        by_cases hβ : β = fzero
        · rw [hβ, vzero_smul, vadd_zero]; exact ⟨α, rfl⟩
        · exfalso
          have he1_Sa : Sa.mem e1 := by
            have hTw : Sa.mem (matVec T0 (vadd (vsmul α e1) (vsmul β e2))) := hSa_inv _ hw
            rw [matVec_add, matVec_smul, matVec_smul, hT0_e1, hT0_e2, vsmul_zero, vzero_add] at hTw
            have : e1 = vsmul (finv β) (vsmul β e1) := by rw [vsmul_smul, finv_mul hβ, vone_smul]
            rw [this]; exact Sa.smul_mem _ hTw
          have hS1_Sa : subLE S1 Sa := by rintro y ⟨c, rfl⟩; exact Sa.smul_mem c he1_Sa
          have hW1_a : abLE W1 a := fun x hx => by
            rw [ha_eq]; exact ⟨hS1_Sa _ hx.1, hx.2⟩
          rcases hat.2 W1 (fun x hx => by rw [show x = vzero n from hx]; exact W1.val.zero_mem) hW1_a with h1 | h2
          · have he10 : e1 = vzero r := by
              have hmem : W1.val.mem (vadd (matVec cr.iotaW e1) (matVec cr.iotaB (matVec X0 e1))) :=
                ⟨by rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero]; exact ⟨fone, (vone_smul e1).symm⟩,
                 by rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
                        ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩
              rw [show W1.val = botSub n from congrArg Subtype.val h1] at hmem
              have hp := congrArg (matVec cr.projW) hmem
              rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero, matVec_zero] at hp
              exact hp
            have h := he12_li fone fzero (by rw [he10, vsmul_zero, vzero_smul, vzero_add])
            exact fzero_ne_one h.1.symm
          · -- `W1 = a`, so `vadd (vsmul α e1) (vsmul β e2) ∈ S1`, contradicting `β ≠ 0`!
            have hSa_eq : Sa = S1 := by
              apply Subspace.ext; intro y; constructor
              · intro hy
                have hmem : a.val.mem (vadd (matVec cr.iotaW y) (matVec cr.iotaB (matVec X0 y))) := hy
                rw [← congrArg Subtype.val h2] at hmem
                have h1 := hmem.1
                rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero] at h1
                exact h1
              · exact hS1_Sa y
            rcases (hSa_eq ▸ hw : S1.mem (vadd (vsmul α e1) (vsmul β e2))) with ⟨γ, hγ⟩
            have h0 : vadd (vsmul (fsub α γ) e1) (vsmul β e2) = vzero r := by
              funext i; have hi := congrFun hγ i; dsimp only [vadd, vsmul, fsub, vzero] at hi ⊢
              rw [fadd_mul, fneg_mul, fadd_assoc, fadd_comm (fneg (fmul γ (e1 i))), ← fadd_assoc, hi, fadd_neg]
            exact hβ (he12_li (fsub α γ) β h0).2
      intro x hx; rw [ha_eq] at hx; exact ⟨hSa_S1 _ hx.1, hx.2⟩)
    -- `W2 ≤ W1` forces `e2 ∈ S1`, contradicting `he12_li`!
    have he2W2 : W2.val.mem (vadd (matVec cr.iotaW e2) (matVec cr.iotaB (matVec X0 e2))) :=
      ⟨by rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero]
          exact ⟨vzero r, e2, (lineSub e1).zero_mem, ⟨fone, (vone_smul e2).symm⟩, (vzero_add e2).symm⟩,
       by rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
              ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩
    have he2W1 := (hle _ he2W2).1
    rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero] at he2W1
    rcases he2W1 with ⟨γ, hγ⟩
    have h0 : vadd (vsmul (fneg γ) e1) (vsmul fone e2) = vzero r := by
      rw [vone_smul, hγ]; funext i; dsimp only [vadd, vsmul, vzero]; rw [fneg_mul, fneg_add]
    exact fzero_ne_one (he12_li (fneg γ) fone h0).2.symm
  -- PART 2: Explicit pentagon `N_5 = {0, A_{r-1}, A_r, C_r, V_*}` via `f1(t) = (t - 1)^r`!
  let pSub1 : Nat → Poly K := fun k => Nat.rec [fone] (fun _ acc => polyMul [fneg fone, fone] acc) k
  have hpSub1_monic : ∀ k : Nat, IsMonicDeg (polyTrim (pSub1 k)) k := by
    intro k; induction k with
    | zero =>
      dsimp only [pSub1, IsMonicDeg]
      have htr : polyTrim ([fone] : Poly K) = [fone] := polyTrim_of_monic (d := 0) ⟨rfl, rfl⟩
      change List.length (polyTrim ([fone] : Poly K)) = 0 + 1 ∧ List.getLast? (polyTrim ([fone] : Poly K)) = some fone
      rw [htr]; exact ⟨rfl, rfl⟩
    | succ t ih =>
      have hlin : IsMonicDeg ([fneg fone, fone] : Poly K) 1 := ⟨rfl, rfl⟩
      have hmul := polyMul_monic hlin ih
      have htr : polyTrim (polyMul [fneg fone, fone] (polyTrim (pSub1 t))) = polyTrim (pSub1 (t + 1)) := by
        apply polyTrim_eq_of_coeff; intro i
        change polyCoeff (polyMul [fneg fone, fone] (polyTrim (pSub1 t))) i = polyCoeff (polyMul [fneg fone, fone] (pSub1 t)) i
        rw [polyCoeff_polyMul, polyCoeff_polyMul]
        apply finSum_congr; intro j; rw [polyCoeff_polyTrim]
      rw [htr] at hmul; rw [Nat.add_comm 1 t] at hmul; exact hmul
  let f1 : Poly K := polyTrim (pSub1 r)
  have hf1 : IsMonicDeg f1 r := hpSub1_monic r
  rcases control_canonical_pole_placement hr1 Abase cr.A12 u hsicBase f1 hf1 with ⟨dX1, hsic1, hf1_eq, hdX1_u⟩
  let X1 : Mat K mB r := matAdd Xbase dX1
  let T1 : Mat K r r := matAdd cr.A11 (matMul cr.A12 X1)
  have hT1_eq : T1 = matAdd Abase (matMul cr.A12 dX1) := by
    funext i j; dsimp only [T1, Abase, X1, matAdd, matMul]
    rw [fadd_assoc]; congr 1; rw [← finSum_add]; apply finSum_congr; intro t; exact fmul_add _ _ _
  rw [← hT1_eq] at hsic1 hf1_eq
  -- `T0^r w = 0` and `(T1 - I)^r w = 0` for EVERY `w ∈ K^r`!
  have hT0_all : ∀ w : Vec K r, matVec (matPow T0 r) w = vzero r := fun w => by
    rcases ((basis_top_of_linIndep hsic0).2 w).mp trivial with ⟨α, rfl⟩
    rw [matVec_vsum]
    funext i; dsimp only [vsum, vzero]
    have hz : ∀ j : Fin r, matVec (matPow T0 r) (vsmul (α j) (matVec (matPow T0 j.val) b1)) i = fzero := fun j => by
      rw [matVec_smul, ← matPow_add_vec, Nat.add_comm, matPow_add_vec, hT0r, matVec_zero, vsmul_zero]; rfl
    rw [finSum_congr hz, finSum_zero]
  have hT1_all : ∀ w : Vec K r, polyEvalMat T1 (pSub1 r) w = vzero r := fun w => by
    have hb1_0 : polyEvalMat T1 (pSub1 r) b1 = vzero r := by rw [← polyTrim_eval]; exact hf1_eq
    rcases ((basis_top_of_linIndep hsic1).2 w).mp trivial with ⟨α, rfl⟩
    have hsum : ∀ {k : Nat} (g : Fin k → Vec K r), polyEvalMat T1 (pSub1 r) (vsum g) = vsum (fun j => polyEvalMat T1 (pSub1 r) (g j)) := by
      intro k; induction k with
      | zero => intro _; exact polyEvalMat_zero_vec T1 (pSub1 r)
      | succ t iht =>
        intro g
        have hsp : vsum g = vadd (vsum (fun j : Fin t => g j.castSucc)) (g ⟨t, Nat.lt_succ_self t⟩) := rfl
        rw [hsp, polyEvalMat_add_vec, iht]; rfl
    rw [hsum]
    funext i; dsimp only [vsum, vzero]
    have hz : ∀ j : Fin r, polyEvalMat T1 (pSub1 r) (vsmul (α j) (matVec (matPow T1 j.val) b1)) i = fzero := fun j => by
      rw [polyEvalMat_smul_vec]
      have hcomm : ∀ t : Nat, polyEvalMat T1 (pSub1 r) (matVec (matPow T1 t) b1) = matVec (matPow T1 t) (polyEvalMat T1 (pSub1 r) b1) := by
        intro t; induction t with
        | zero => simp only [matPow, matVec_id]
        | succ s ihs => rw [matPow_succ_vec, polyEvalMat_matVec_comm, ihs, ← matPow_succ_vec]
      rw [hcomm j.val, hb1_0, matVec_zero, vsmul_zero]; rfl
    rw [finSum_congr hz, finSum_zero]
  -- For every `w ∈ K^r`, `(X1 - X0) w = α • u` for some `α : K`!
  have hXdiff_u : ∀ w : Vec K r, ∃ a : K, vsub (matVec X1 w) (matVec X0 w) = vsmul a u := fun w => by
    rcases hdX1_u w with ⟨a1, ha1⟩
    rcases hdX0_u w with ⟨a0, ha0⟩
    refine ⟨fsub a1 a0, ?_⟩
    dsimp only [X1, X0, vsub]
    rw [matVec_matAdd, matVec_matAdd, ha1, ha0]
    funext i; dsimp only [vadd, vneg, vsmul, fsub]
    rw [fneg_add_distrib, fadd_assoc, fadd_comm (fmul a1 (u i)), fadd_assoc, ← fadd_assoc (matVec Xbase w i),
        fadd_neg, fzero_add, fadd_mul, fneg_mul, fadd_comm]
  let vB : Vec K n := matVec cr.iotaB u
  let S_rm1 : Subspace K r := spanSub (fun j : Fin (r - 1) => matVec (matPow T0 (j.val + 1)) b1)
  have hS_rm1_inv : ∀ w, S_rm1.mem w → S_rm1.mem (matVec T0 w) := by
    rintro w ⟨c, rfl⟩; rw [matVec_vsum]
    apply S_rm1.vsum_mem; intro j; rw [matVec_smul]; apply S_rm1.smul_mem
    rw [← matPow_succ_vec]
    by_cases hlt : j.val + 1 < r - 1
    · exact inSpan_self _ ⟨j.val + 1, hlt⟩
    · have heq : j.val + 1 + 1 = r := by have := j.isLt; omega
      rw [heq, hT0r]; exact S_rm1.zero_mem
  have hS_rm1_dim : dimOf S_rm1 = r - 1 := by
    apply dimOf_eq; refine ⟨fun j : Fin (r - 1) => matVec (matPow T0 (j.val + 1)) b1, ?_, fun _ => Iff.rfl⟩
    intro α hα j0
    let β : Fin r → K := fun k => if hk : k.val = 0 then fzero else α ⟨k.val - 1, by have := k.isLt; omega⟩
    have hβ0 : vsum (fun k : Fin r => vsmul (β k) (matVec (matPow T0 k.val) b1)) = vzero r := by
      funext i; have hi := congrFun hα i; dsimp only [vsum, vsmul, vzero] at hi ⊢
      have hcast : ∀ (a1 a2 : Nat) (hab : a1 = a2) (g : Fin a1 → K),
          finSum g = finSum (fun s : Fin a2 => g ⟨s.val, hab ▸ s.isLt⟩) := by intro a1 a2 hab g; subst hab; rfl
      rw [hcast r ((r - 1) + 1) (by omega), finSum_succ_head]
      have h0 : β ⟨0, by omega⟩ = fzero := by dsimp only [β]; simp
      rw [h0, fzero_mul, fzero_add]
      rw [← hi]; apply finSum_congr; intro j; dsimp only [β]; simp
    have hz := hsic0 β hβ0 ⟨j0.val + 1, by have := j0.isLt; omega⟩
    dsimp only [β] at hz; simp at hz; exact hz
  let A_rm1 : ABInvSub A B := ⟨liftX cr X0 S_rm1, (liftX_correspondence cr X0 S_rm1).2.mpr hS_rm1_inv⟩
  let A_r : ABInvSub A B := ⟨liftX cr X0 (topSub r), (liftX_correspondence cr X0 (topSub r)).2.mpr (fun _ _ => trivial)⟩
  let C_r : ABInvSub A B := ⟨liftX cr X1 (topSub r), (liftX_correspondence cr X1 (topSub r)).2.mpr (fun _ _ => trivial)⟩
  have hArm1_Ar : abLE A_rm1 A_r := fun _ hx => ⟨trivial, hx.2⟩
  -- `e1 = T0^{r-1} b1 ∈ S_rm1` satisfies `e1 ≠ 0` and `(X1 - X0) e1 = α* • u` with `α* ≠ 0`!
  have he1_Srm1 : S_rm1.mem e1 := by
    have h1 := inSpan_self (fun j : Fin (r - 1) => matVec (matPow T0 (j.val + 1)) b1) ⟨r - 2, by omega⟩
    have hidx : r - 2 + 1 = r - 1 := by omega
    rw [hidx] at h1; exact h1
  rcases hXdiff_u e1 with ⟨αStar, hαStar⟩
  have hαStar_ne : αStar ≠ fzero := by
    intro h0
    rw [h0, vzero_smul] at hαStar
    have hXeq : matVec X1 e1 = matVec X0 e1 := by
      funext i; have hi := congrFun hαStar i; dsimp only [vsub, vadd, vneg, vzero] at hi
      exact fsub_eq_zero hi
    have hT1e1 : matVec T1 e1 = vzero r := by
      have hTeq : matVec T1 e1 = matVec T0 e1 := by
        dsimp only [T1, T0]; rw [matVec_matAdd, matVec_matAdd, matVec_mul, matVec_mul, hXeq]
      rw [hTeq]; exact hT0_e1
    have he10 : e1 = vzero r :=
      bezout_pow_t_and_t_sub_one T1 (1 + r) 1 r (Nat.le_refl _) e1 (by rw [matPow_succ_vec, matPow, matVec_id]; exact hT1e1) (hT1_all e1)
    exact fzero_ne_one (he12_li fone fzero (by rw [he10, vsmul_zero, vzero_smul, vzero_add])).1.symm
  -- Hence `vB ∈ A_rm1 + C_r`, so `A_rm1 ∨ C_r = A_r ∨ C_r = addSub A_r (lineSub vB)`!
  have hvB_in_join : (addSub A_rm1.val C_r.val).mem vB := by
    let lx0 := vadd (matVec cr.iotaW e1) (matVec cr.iotaB (matVec X0 e1))
    let lx1 := vadd (matVec cr.iotaW e1) (matVec cr.iotaB (matVec X1 e1))
    have hlx0 : A_rm1.val.mem lx0 :=
      ⟨by dsimp only [lx0]; rw [matVec_add, ← matVec_mul, cr.projW_iotaW, matVec_id, cr.projW_iotaB, vadd_zero]; exact he1_Srm1,
       by dsimp only [lx0]; rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
                                ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩
    have hlx1 : C_r.val.mem lx1 :=
      ⟨trivial,
       by dsimp only [lx1]; rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
                                ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩
    have hmatVec_neg : ∀ {a1 a2 : Nat} (M : Mat K a1 a2) (y : Vec K a2), matVec M (vneg y) = vneg (matVec M y) := fun M y => by
      rw [vneg_eq_smul, matVec_smul, ← vneg_eq_smul]
    have hdiff_eq : vsub lx1 lx0 = vsmul αStar vB := by
      dsimp only [lx1, lx0, vB]
      rw [← matVec_smul, ← hαStar]
      dsimp only [vsub]; rw [matVec_add, hmatVec_neg]
      funext i; dsimp only [vadd, vneg]
      rw [fneg_add_distrib, fadd_assoc, fadd_comm (matVec cr.iotaB (matVec X1 e1) i), fadd_assoc,
          ← fadd_assoc (matVec cr.iotaW e1 i), fadd_neg, fzero_add, fadd_comm]
    have hvB_eq : vB = vsmul (finv αStar) (vsub lx1 lx0) := by rw [hdiff_eq, vsmul_smul, finv_mul hαStar_ne, vone_smul]
    rw [hvB_eq]
    exact (addSub A_rm1.val C_r.val).smul_mem _ (by
      exact ⟨vneg lx0, lx1, A_rm1.val.neg_mem hlx0, hlx1, vadd_comm _ _⟩)
  have hjoin_eq_Vstar : abJoin A_rm1 C_r = abJoin A_r C_r ∧ (abJoin A_r C_r).val = addSub A_r.val (lineSub vB) := by
    have hmatVec_neg : ∀ {a1 a2 : Nat} (M : Mat K a1 a2) (y : Vec K a2), matVec M (vneg y) = vneg (matVec M y) := fun M y => by
      rw [vneg_eq_smul, matVec_smul, ← vneg_eq_smul]
    have hCr_le_Vstar : subLE C_r.val (addSub A_r.val (lineSub vB)) := fun x hx => by
      let w := matVec cr.projW x
      rcases hXdiff_u w with ⟨a, ha⟩
      refine ⟨vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X0 w)), vsmul a vB,
              ⟨trivial, by rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
                               ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩,
              ⟨a, rfl⟩, ?_⟩
      dsimp only [vB]; rw [← matVec_smul, ← ha, vadd_assoc, ← matVec_add]
      have h1 : vadd (matVec X0 w) (vsub (matVec X1 w) (matVec X0 w)) = matVec X1 w := by
        dsimp only [vsub]; rw [vadd_comm (matVec X1 w), ← vadd_assoc, vadd_neg, vzero_add]
      rw [h1, ← hx.2, cr.recon x]
    have hAr_le_Arm1Cr : subLE A_r.val (addSub A_rm1.val C_r.val) := fun x hx => by
      let w := matVec cr.projW x
      rcases hXdiff_u w with ⟨a, ha⟩
      let lx1 := vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X1 w))
      have hlx1 : C_r.val.mem lx1 :=
        ⟨trivial, by dsimp only [lx1]; rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB,
                                           vadd_zero, vzero_add, ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id,
                                           ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id]⟩
      have hx_eq : x = vsub lx1 (vsmul a vB) := by
        dsimp only [lx1, vB, vsub]
        rw [← matVec_smul, ← ha, ← hmatVec_neg, vadd_assoc, ← matVec_add]
        have h1 : vadd (matVec X1 w) (vneg (vsub (matVec X1 w) (matVec X0 w))) = matVec X0 w := by
          funext i; dsimp only [vsub, vadd, vneg]
          rw [fneg_add_distrib, fneg_neg, ← fadd_assoc, fadd_neg, fzero_add]
        rw [h1, ← hx.2, cr.recon x]
      rw [hx_eq]
      exact (addSub A_rm1.val C_r.val).sub_mem ⟨vzero n, lx1, A_rm1.val.zero_mem, hlx1, (vzero_add _).symm⟩
        ((addSub A_rm1.val C_r.val).smul_mem a hvB_in_join)
    have h1 : abJoin A_rm1 C_r = abJoin A_r C_r := abInvSub_ext (Subspace.ext (fun x =>
      ⟨by rintro ⟨u1, c1, hu1, hc1, rfl⟩; exact ⟨u1, c1, hArm1_Ar u1 hu1, hc1, rfl⟩,
       by rintro ⟨u1, c1, hu1, hc1, rfl⟩
          exact (addSub A_rm1.val C_r.val).add_mem (hAr_le_Arm1Cr u1 hu1) ⟨vzero n, c1, A_rm1.val.zero_mem, hc1, (vzero_add _).symm⟩⟩))
    have h2 : (abJoin A_r C_r).val = addSub A_r.val (lineSub vB) := Subspace.ext (fun x =>
      ⟨by rintro ⟨u1, c1, hu1, hc1, rfl⟩
          exact (addSub A_r.val (lineSub vB)).add_mem ⟨u1, vzero n, hu1, (lineSub vB).zero_mem, (vadd_zero _).symm⟩ (hCr_le_Vstar c1 hc1),
       by rintro ⟨u1, _, hu1, ⟨a, rfl⟩, rfl⟩
          have hvB_in : (addSub A_r.val C_r.val).mem vB := by
            have h1' : addSub A_rm1.val C_r.val = addSub A_r.val C_r.val := congrArg Subtype.val h1
            rw [← h1']; exact hvB_in_join
          exact (addSub A_r.val C_r.val).add_mem ⟨u1, vzero n, hu1, C_r.val.zero_mem, (vadd_zero _).symm⟩
            ((addSub A_r.val C_r.val).smul_mem a hvB_in)⟩)
    exact ⟨h1, h2⟩
  have hmeet_bot : abMeet A_r C_r = abBot A B := by
    apply abInvSub_ext
    let U := abMeet A_r C_r
    have hU_Ar : subLE U.val A_r.val := (abMeet_spec A_r C_r).1
    have hU_Cr : subLE U.val C_r.val := (abMeet_spec A_r C_r).2.1
    rcases sub_liftX_eq_liftX cr X0 hU_Ar with ⟨_, hU_eq⟩
    let S := projWImg cr X0 U.val
    have hS_inv : ∀ w, S.mem w → S.mem (matVec T0 w) := (liftX_correspondence cr X0 S).2.mp (hU_eq ▸ U.property)
    have hS_Xeq : ∀ w, S.mem w → matVec X0 w = matVec X1 w := fun w hw => by
      have hmem : C_r.val.mem (vadd (matVec cr.iotaW w) (matVec cr.iotaB (matVec X0 w))) := hU_Cr _ hw
      have h2 := hmem.2
      rw [matVec_add cr.projB, cr.projB_iotaW, matVec_add cr.projW, cr.projW_iotaB, vadd_zero, vzero_add,
          ← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, ← matVec_mul cr.projW, cr.projW_iotaW, matVec_id] at h2
      exact h2
    have hS_Tpow : ∀ k w, S.mem w → matVec (matPow T0 k) w = matVec (matPow T1 k) w ∧ S.mem (matVec (matPow T0 k) w) := by
      intro k; induction k with
      | zero => intro w hw; exact ⟨rfl, by rw [matPow, matVec_id]; exact hw⟩
      | succ t iht =>
        intro w hw
        rcases iht w hw with ⟨heq, hmem⟩
        have hstep : matVec T0 (matVec (matPow T0 t) w) = matVec T1 (matVec (matPow T0 t) w) := by
          dsimp only [T0, T1]; rw [matVec_matAdd, matVec_matAdd, matVec_mul, matVec_mul, hS_Xeq _ hmem]
        exact ⟨by rw [matPow_succ_vec, matPow_succ_vec, ← heq]; exact hstep,
               by rw [matPow_succ_vec]; exact hS_inv _ hmem⟩
    have hS_poly : ∀ (q : Poly K) (w : Vec K r), S.mem w → polyEvalMat T0 q w = polyEvalMat T1 q w := by
      intro q; induction q with
      | nil => intro _ _; rfl
      | cons a q ihq =>
        intro w hw
        dsimp only [polyEvalMat]
        have h1 : matVec T0 w = matVec T1 w := by
          have := (hS_Tpow 1 w hw).1; rw [matPow_succ_vec, matPow, matVec_id, matPow_succ_vec, matPow, matVec_id] at this; exact this
        rw [h1, ihq (matVec T1 w) (h1 ▸ hS_inv w hw)]
    have hS_bot : S = botSub r := Subspace.ext (fun w => ⟨fun hw => by
      exact bezout_pow_t_and_t_sub_one T0 (r + r) r r (Nat.le_refl _) w (hT0_all w) (by rw [hS_poly (pSub1 r) w hw]; exact hT1_all w),
      fun hw => by rw [show w = vzero r from hw]; exact S.zero_mem⟩)
    change U.val = botSub n
    rw [hU_eq]; change liftX cr X0 S = botSub n; rw [hS_bot]
    exact (dimOf_eq_zero_iff _).mp (by rw [(liftX_correspondence cr X0 (botSub r)).1, dimOf_bot])
  -- Check `vB ∉ A_r` (since `projW vB = 0`, so `vB ∈ A_r → projB vB = 0 → u = 0`, contradicting `hu`!)
  have hvB_notAr : ¬ A_r.val.mem vB := fun h => by
    have h2 := h.2
    dsimp only [vB] at h2
    rw [← matVec_mul cr.projB, cr.projB_iotaB, matVec_id, cr.projW_iotaB, matVec_zero] at h2
    exact hu (by rw [h2, matVec_zero])
  have hdimAr : dimOf A_r.val = r := by dsimp only [A_r]; rw [(liftX_correspondence cr X0 (topSub r)).1, dimOf_top]
  have hdimCr : dimOf C_r.val = r := by dsimp only [C_r]; rw [(liftX_correspondence cr X1 (topSub r)).1, dimOf_top]
  have hdimArm1 : dimOf A_rm1.val = r - 1 := by dsimp only [A_rm1]; rw [(liftX_correspondence cr X0 S_rm1).1, hS_rm1_dim]
  have hdimJ : dimOf (abJoin A_r C_r).val = r + 1 := by
    rw [hjoin_eq_Vstar.2, hasDim_add_line hvB_notAr, hdimAr]
  have hArm1_ne_Ar : A_rm1 ≠ A_r := fun h => by
    have := congrArg (fun X => dimOf X.val) h; omega
  refine ⟨hnotAtom, fun hg => hnotAtom hg.1, ?_, ?_⟩
  · -- Refute `IsModular`: `A_{r-1} ∨ (C_r ∧_I A_r) = A_{r-1} ≠ A_r = (A_{r-1} ∨ C_r) ∧_I A_r`!
    intro hmod
    have hm := hmod A_rm1 C_r A_r hArm1_Ar
    have hmeet_comm : abMeet C_r A_r = abBot A B := by
      have h1 : interSub C_r.val A_r.val = interSub A_r.val C_r.val := Subspace.ext (fun _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
      apply abInvSub_ext; dsimp only [abMeet]; rw [h1]; exact congrArg Subtype.val hmeet_bot
    rw [hmeet_comm, hjoin_eq_Vstar.1] at hm
    have hL : abJoin A_rm1 (abBot A B) = A_rm1 := abInvSub_ext (Subspace.ext (fun v =>
      ⟨by rintro ⟨a, b, ha, hb, rfl⟩; rw [show b = vzero n from hb, vadd_zero]; exact ha,
       fun hv => ⟨v, vzero n, hv, rfl, (vadd_zero v).symm⟩⟩))
    have hR : abMeet (abJoin A_r C_r) A_r = A_r := abInvSub_ext (eq_of_subLE_of_dimOf_eq (abMeet_spec _ A_r).2.1
      (Nat.le_antisymm (dimOf_mono (abMeet_spec _ A_r).2.1)
                       (dimOf_mono ((abMeet_spec _ A_r).2.2 A_r (abJoin_spec A_r C_r).1 (fun _ h => h)))))
    rw [hL, hR] at hm
    exact hArm1_ne_Ar hm
  · -- Refute `IsLowerSemimodular`: `A_r ≺ A_r ∨ C_r` and `C_r ≺ A_r ∨ C_r`, yet `A_r ∧_I C_r = bot ⊀ A_r`!
    intro hlsm
    have hcovA : abCover A_r (abJoin A_r C_r) := abCover_of_dim_succ (abJoin_spec A_r C_r).1 (by omega)
    have hcovC : abCover C_r (abJoin A_r C_r) := abCover_of_dim_succ (abJoin_spec A_r C_r).2.1 (by omega)
    have hbad := (hlsm A_r C_r hcovA hcovC).1
    rw [hmeet_bot] at hbad
    rcases hbad.2 A_rm1 (fun v hv => by rw [show v = vzero n from hv]; exact A_rm1.val.zero_mem) hArm1_Ar with h | h
    · have := congrArg (fun X => dimOf X.val) h; dsimp only [abBot] at this; rw [dimOf_bot] at this; omega
    · exact hArm1_ne_Ar h

/-- **Main Theorem 4 (`controlled_invariant_lattice_field_dichotomy_and_trichotomy`)**:
THE GRAND 3-TIER CLASSIFICATION FOR CONTROLLABLE LINEAR SYSTEMS `(A, B)` OVER ANY `Field K`!
Let `mB = dim(im B)` and `r = n - mB` be the input codimension. Then:
1. **Tier 1 (Modularity & Lower Semimodularity)**:
   `(IsModular A B ↔ IsLowerSemimodular A B) ∧ (IsModular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1))`;
2. **Tier 2 (Geometric / Matroidal Lattice)**:
   `IsGeometric A B ↔ r ≤ 1` (and `IsAtomistic A B ↔ r ≤ 1`!);
3. **Tier 3 (Field-Theoretic 4-Way Grading & Upper-Semimodularity Dichotomy)**:
   `IsGraded A B ↔ IsUpperSemimodular A B ↔ AllCoversDimOne A B ↔ (∀ d p, 2 ≤ d → d ≤ r → ¬ IsMonicIrred p d)`. -/
theorem controlled_invariant_lattice_field_dichotomy_and_trichotomy {n m : Nat}
    (A : Mat K n n) (B : Mat K n m) (hctrl : IsControllable A B) :
    let mB := dimOf (imSub B)
    let r := n - mB
    (IsModular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1)) ∧
    (IsLowerSemimodular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1)) ∧
    (IsGeometric A B ↔ r ≤ 1) ∧
    (IsAtomistic A B ↔ r ≤ 1) ∧
    (IsGraded A B ↔ IsUpperSemimodular A B) ∧
    (IsUpperSemimodular A B ↔ AllCoversDimOne A B) ∧
    (AllCoversDimOne A B ↔ ∀ (d : Nat) (p : Poly K), 2 ≤ d → d ≤ r → ¬ IsMonicIrred p d) := by
  intro mB r
  have hmB_le : mB ≤ n := dimOf_le_n (imSub B)
  -- Tier 1 & Tier 2 by trichotomy on `r = 0`, `r = 1`, `r ≥ 2`:
  have hmod_iff : IsModular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1) := by
    constructor
    · intro hmod
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · by_cases hr1 : r = 1
        · rcases codim1_punctured_pg_structure A B hctrl hr1 with ⟨_, _, _, _, _, _, _, _, hge3⟩
          by_cases hn3 : 3 ≤ n
          · exact False.elim ((hge3 hn3).1 hmod)
          · by_cases hn2 : n = 2
            · exact Or.inr ⟨hn2, by omega⟩
            · exfalso
              have hB0 : imSub B = botSub n := (dimOf_eq_zero_iff _).mp (by omega)
              have htop : botSub n = topSub n := hctrl (botSub n)
                (fun x hx => by rw [show x = vzero n from hx, matVec_zero]; rfl)
                (by rw [hB0]; exact fun _ h => h)
              have hd := congrArg dimOf htop; rw [dimOf_bot, dimOf_top] at hd; omega
        · exact False.elim ((codim_ge2_non_atomistic_and_non_modular A B hctrl (by omega)).2.2.1 hmod)
    · rintro (hr0 | ⟨hn2, hm1⟩)
      · exact (codim0_full_subspace_lattice A B hr0).2.1
      · exact ((codim1_punctured_pg_structure A B hctrl (by omega)).2.2.2.2.2.2.2.1 hn2).1
  have hlsm_iff : IsLowerSemimodular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1) := by
    constructor
    · intro hlsm
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · by_cases hr1 : r = 1
        · rcases codim1_punctured_pg_structure A B hctrl hr1 with ⟨_, _, _, _, _, _, _, _, hge3⟩
          by_cases hn3 : 3 ≤ n
          · exact False.elim ((hge3 hn3).2 hlsm)
          · by_cases hn2 : n = 2
            · exact Or.inr ⟨hn2, by omega⟩
            · exfalso
              have hB0 : imSub B = botSub n := (dimOf_eq_zero_iff _).mp (by omega)
              have htop : botSub n = topSub n := hctrl (botSub n)
                (fun x hx => by rw [show x = vzero n from hx, matVec_zero]; rfl)
                (by rw [hB0]; exact fun _ h => h)
              have hd := congrArg dimOf htop; rw [dimOf_bot, dimOf_top] at hd; omega
        · exact False.elim ((codim_ge2_non_atomistic_and_non_modular A B hctrl (by omega)).2.2.2 hlsm)
    · rintro (hr0 | ⟨hn2, hm1⟩)
      · exact (codim0_full_subspace_lattice A B hr0).2.2.1
      · exact ((codim1_punctured_pg_structure A B hctrl (by omega)).2.2.2.2.2.2.2.1 hn2).2
  have hgeom_iff : IsGeometric A B ↔ r ≤ 1 := by
    constructor
    · intro hg
      by_cases hr1 : r ≤ 1
      · exact hr1
      · exact False.elim ((codim_ge2_non_atomistic_and_non_modular A B hctrl (by omega)).2.1 hg)
    · intro hr1
      by_cases hr0 : r = 0
      · exact (codim0_full_subspace_lattice A B hr0).2.2.2.2.2.1
      · exact (codim1_punctured_pg_structure A B hctrl (by omega)).2.2.2.2.2.1
  have hatom_iff : IsAtomistic A B ↔ r ≤ 1 := by
    constructor
    · intro ha
      by_cases hr1 : r ≤ 1
      · exact hr1
      · exact False.elim ((codim_ge2_non_atomistic_and_non_modular A B hctrl (by omega)).1 ha)
    · intro hr1
      by_cases hr0 : r = 0
      · exact (codim0_full_subspace_lattice A B hr0).2.2.2.2.1
      · exact (codim1_punctured_pg_structure A B hctrl (by omega)).2.2.2.1
  -- Tier 3: 4-way equivalence cycle!
  have h1_to_2 : (∀ (d : Nat) (p : Poly K), 2 ≤ d → d ≤ r → ¬ IsMonicIrred p d) → AllCoversDimOne A B :=
    fun h => ((universal_cover_jump_and_converse_grading_criterion A B).2.2.2 h).1
  have h2_to_3 : AllCoversDimOne A B → IsUpperSemimodular A B :=
    fun h => (allCoversDimOne_implies_usm_and_graded A B h).1
  have h3_to_4 : IsUpperSemimodular A B → IsGraded A B :=
    fun h => usm_implies_graded A B h
  have h4_to_1 : IsGraded A B → ∀ (d : Nat) (p : Poly K), 2 ≤ d → d ≤ r → ¬ IsMonicIrred p d :=
    fun hgr d p hd2 hdr hp => (irreducible_atom_obstruction A B hctrl hd2 hdr hp).2.2.2.1 hgr
  exact ⟨hmod_iff, hlsm_iff, hgeom_iff, hatom_iff,
         ⟨fun h => h2_to_3 (h1_to_2 (h4_to_1 h)), h3_to_4⟩,
         ⟨fun h => h1_to_2 (h4_to_1 (h3_to_4 h)), h2_to_3⟩,
         ⟨fun h => h4_to_1 (h3_to_4 (h2_to_3 h)), h1_to_2⟩⟩

-- ============================================================================
-- SECTION 6: FINITE-POSET MÖBIUS THEORY & CODIM-1 PUNCTURED PG (THEOREM 5)
-- ============================================================================

/-- Classical boolean decider that never shadows `Decidable` instances used by `omega`. -/
noncomputable def cdec (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

theorem cdec_eq_true {p : Prop} : cdec p = true ↔ p := by
  unfold cdec; exact @decide_eq_true_iff p (Classical.propDecidable p)

theorem cdec_eq_false {p : Prop} : cdec p = false ↔ ¬ p := by
  unfold cdec; exact @decide_eq_false_iff_not p (Classical.propDecidable p)

theorem cdec_true {p : Prop} (h : p) : cdec p = true := cdec_eq_true.mpr h
theorem cdec_false {p : Prop} (h : ¬ p) : cdec p = false := cdec_eq_false.mpr h

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → K) :
    finSum f = fadd (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩) := rfl

theorem vsum_vbasis {n k : Nat} (v : Fin k → Vec K n) (j : Fin k) :
    vsum (fun i => vsmul (vbasis j i) (v i)) = v j := by
  funext r; dsimp only [vsum, vsmul, vbasis]
  have h : (fun i : Fin k => fmul (if i = j then fone else fzero) (v i r)) =
      (fun i : Fin k => if i = j then v j r else fzero) := by
    funext i; by_cases hij : i = j
    · subst hij; simp [fone_mul]
    · simp [hij, fzero_mul]
  rw [h]; exact finSum_single j (v j r)

theorem eq_of_le_of_dim_eq {n : Nat} {U V : Subspace K n}
    (hle : subLE U V) (hdim : dimOf U = dimOf V) : U = V :=
  hasDim_eq_of_subLE hle (dimOf_spec U) (hdim ▸ dimOf_spec V)

theorem dimOf_add_line {n : Nat} (W : Subspace K n) (x : Vec K n) (hx : ¬ W.mem x) :
    dimOf (addSub W (lineSub x)) = dimOf W + 1 :=
  hasDim_add_line hx

/-- Finite cardinality witness for a type `α`: explicit bijection `Fin q ≃ α`. -/
structure FinCard (α : Type) (q : Nat) where
  toFun : Fin q → α
  invFun : α → Fin q
  left_inv : ∀ i : Fin q, invFun (toFun i) = i
  right_inv : ∀ a : α, toFun (invFun a) = a

/-- Finite duplicate-free enumeration of a type `α`. -/
structure FinEnum (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems

theorem nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hbt, hba⟩
    exact hnd.1 (hinj b a hba ▸ hbt)

/-- Recursive sum of an integer-valued function over a list. -/
def listSum {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | a :: t => f a + listSum t f

theorem listSum_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x = g x) :
    listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem listSum_zero {α : Type} (L : List α) : listSum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp [listSum, ih]

theorem listSum_add {α : Type} (L : List α) (f g : α → Int) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum, ih]; omega

theorem listSum_mul_const {α : Type} (L : List α) (c : Int) (f : α → Int) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum]
  | cons a t ih => simp only [listSum, ih, Int.mul_add]

theorem listSum_const {α : Type} (L : List α) (c : Int) :
    listSum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [listSum]
  | cons _ t ih =>
    simp only [listSum, List.length_cons, ih]
    have h1 : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := Int.natCast_succ t.length
    rw [h1, Int.add_mul, Int.one_mul, Int.add_comm]

theorem listSum_filter_add_not {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    listSum (L.filter p) f + listSum (L.filter (fun x => !p x)) f = listSum L f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, listSum]
      omega
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, listSum]
      omega

theorem listSum_filter_eq_sum_ite {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    listSum (L.filter p) f = listSum L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a with
    | true => simp [hp, listSum, ih]
    | false => simp [hp, listSum, ih]

theorem listSum_erase_mem {α : Type} {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → Int) :
    listSum L f = f a + listSum (L.filter (fun x => cdec (x ≠ a))) f := by
  induction L with
  | nil => cases ha
  | cons b t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ht
    · have hc : cdec (a ≠ a) = false := cdec_false (fun h => h rfl)
      simp only [List.filter_cons, hc, Bool.false_eq_true, ite_false, listSum]
      have hflt : t.filter (fun x => cdec (x ≠ a)) = t := by
        apply List.filter_eq_self.mpr
        intro x hx
        exact cdec_true (fun hxa => hnd.1 (hxa ▸ hx))
      rw [hflt]
    · have hba : b ≠ a := fun h => hnd.1 (h ▸ ht)
      have hc : cdec (b ≠ a) = true := cdec_true hba
      simp only [List.filter_cons, hc, ite_true, listSum]
      rw [ih hnd.2 ht]; omega

/-- Sum over any two duplicate-free lists with identical membership is equal. -/
theorem listSum_eq_of_nodup_equiv {α : Type} {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) (f : α → Int) :
    listSum L₁ f = listSum L₂ f := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((heq b).mpr (List.mem_cons_self ..)))
  | cons a t ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ L₂ := (heq a).mp (List.mem_cons_self ..)
    rw [listSum_erase_mem h2 ha2 f]
    simp only [listSum]
    congr 1
    apply ih h1.2 (h2.filter _)
    intro x
    rw [List.mem_filter, cdec_eq_true]
    constructor
    · intro hxt
      exact ⟨(heq x).mp (List.mem_cons_of_mem a hxt), fun hxa => h1.1 (hxa ▸ hxt)⟩
    · rintro ⟨hx2, hxa⟩
      rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hxt
      · exact False.elim (hxa rfl)
      · exact hxt

/-- Fiber grouping lemma: summing `f` over `L` equals summing over fibers of `g : α → β`. -/
theorem listSum_fiber_group {α β : Type} (L : List α) (M : List β)
    (hM : M.Nodup) (g : α → β) (hg : ∀ a ∈ L, g a ∈ M) (f : α → Int) :
    listSum L f = listSum M (fun b => listSum (L.filter (fun a => cdec (g a = b))) f) := by
  induction L with
  | nil =>
    simp only [listSum, List.filter_nil]
    exact (listSum_zero M).symm
  | cons a t ih =>
    simp only [listSum]
    have hga : g a ∈ M := hg a (List.mem_cons_self ..)
    rw [ih (fun x hx => hg x (List.mem_cons_of_mem a hx))]
    rw [listSum_erase_mem hM hga (fun b => listSum ((a :: t).filter (fun x => cdec (g x = b))) f)]
    rw [listSum_erase_mem hM hga (fun b => listSum (t.filter (fun x => cdec (g x = b))) f)]
    have h1 : listSum ((a :: t).filter (fun x => cdec (g x = g a))) f =
        f a + listSum (t.filter (fun x => cdec (g x = g a))) f := by
      rw [List.filter_cons, cdec_true rfl]; rfl
    have h2 : listSum (M.filter (fun b => cdec (b ≠ g a)))
        (fun b => listSum ((a :: t).filter (fun x => cdec (g x = b))) f) =
        listSum (M.filter (fun b => cdec (b ≠ g a)))
        (fun b => listSum (t.filter (fun x => cdec (g x = b))) f) := by
      apply listSum_congr
      intro b hb
      rw [List.mem_filter, cdec_eq_true] at hb
      have hc : cdec (g a = b) = false := cdec_false (Ne.symm hb.2)
      simp only [List.filter_cons, hc, Bool.false_eq_true, ite_false]
    rw [h1, h2]; omega

/-- Singleton characterization of a duplicate-free list with unique inhabitant `a`. -/
theorem nodup_eq_singleton {α : Type} {L : List α} (hnd : L.Nodup) (a : α)
    (hsub : ∀ x, x ∈ L ↔ x = a) : L = [a] := by
  cases L with
  | nil =>
    have : a ∈ ([] : List α) := (hsub a).mpr rfl
    cases this
  | cons x xs =>
    have hx : x = a := (hsub x).mp (List.mem_cons_self ..)
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy : y = x := (hsub y).mp (List.mem_cons_of_mem x (List.mem_cons_self ..))
      subst hy
      rw [List.nodup_cons] at hnd
      exact False.elim (hnd.1 (List.mem_cons_self ..))

/-- Bijection between two duplicate-free lists forces equal lengths. -/
theorem list_length_eq_of_bij {α β : Type} {L : List α} {M : List β}
    (hL : L.Nodup) (hM : M.Nodup) (φ : α → β)
    (hmap : ∀ a ∈ L, φ a ∈ M)
    (hinj : ∀ a₁ ∈ L, ∀ a₂ ∈ L, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ M, ∃ a ∈ L, φ a = b) :
    L.length = M.length := by
  have hsumL : listSum L (fun _ => (1 : Int)) = (L.length : Int) := by
    rw [listSum_const, Int.mul_one]
  have hsumM : listSum M (fun _ => (1 : Int)) = (M.length : Int) := by
    rw [listSum_const, Int.mul_one]
  have heq : (L.length : Int) = (M.length : Int) := by
    rw [← hsumL, ← hsumM, listSum_fiber_group L M hM φ hmap]
    apply listSum_congr
    intro b hb
    rcases hsurj b hb with ⟨a, haL, hφa⟩
    have hflt : L.filter (fun x => cdec (φ x = b)) = [a] := by
      apply nodup_eq_singleton (hL.filter _) a
      intro x
      rw [List.mem_filter, cdec_eq_true]
      constructor
      · rintro ⟨hxL, hφx⟩; exact hinj x hxL a haL (hφx.trans hφa.symm)
      · rintro rfl; exact ⟨haL, hφa⟩
    rw [hflt]; rfl
  exact Int.ofNat.inj heq

/-- Defining equation of the Möbius function on a finite poset `(elems, le)`. -/
def IsMobiusFn {α : Type} (le : α → α → Prop) (elems : List α) (μ : α → α → Int) : Prop :=
  (∀ x y, ¬ le x y → μ x y = 0) ∧
  (∀ x ∈ elems, ∀ y ∈ elems, le x y →
    listSum (elems.filter (fun z => cdec (le x z ∧ le z y))) (fun z => μ x z) =
      if cdec (x = y) then 1 else 0)

/-- Defining left-recursion from bottom `bot` for `f(y) = μ(bot, y)`. -/
def IsLeftMobiusFrom {α : Type} (le : α → α → Prop) (elems : List α) (bot : α) (f : α → Int) : Prop :=
  ∀ y ∈ elems,
    listSum (elems.filter (fun z => cdec (le z y))) f = if cdec (y = bot) then 1 else 0

/-- Canonical recursive construction of the Möbius function on any ranked finite poset. -/
noncomputable def mobiusByRankAux {α : Type} (le : α → α → Prop) (elems : List α) :
    Nat → α → α → Int
  | 0, x, y => if cdec (x = y) then 1 else 0
  | fuel + 1, x, y =>
    if cdec (x = y) then 1
    else if cdec (le x y) then
      -(listSum (elems.filter (fun z => cdec (le x z ∧ le z y ∧ z ≠ y)))
        (fun z => mobiusByRankAux le elems fuel x z))
    else 0

theorem mobiusByRankAux_eq_of_le_fuel {α : Type} (le : α → α → Prop)
    (rk : α → Nat) (elems : List α)
    (hstrict : ∀ x y, le x y → x ≠ y → rk x < rk y) :
    ∀ (f₁ f₂ : Nat) (x y : α), rk y ≤ f₁ → rk y ≤ f₂ →
      mobiusByRankAux le elems f₁ x y = mobiusByRankAux le elems f₂ x y := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ x y hy1 _
    cases f₂ with
    | zero => rfl
    | succ f₂' =>
      dsimp only [mobiusByRankAux]
      by_cases hxy : x = y
      · simp [cdec_true hxy]
      · simp only [cdec_false hxy, Bool.false_eq_true, ite_false]
        by_cases hle : le x y
        · have hlt := hstrict x y hle hxy; omega
        · simp [cdec_false hle]
  | succ f₁' ih =>
    intro f₂ x y hy1 hy2
    cases f₂ with
    | zero =>
      dsimp only [mobiusByRankAux]
      by_cases hxy : x = y
      · simp [cdec_true hxy]
      · simp only [cdec_false hxy, Bool.false_eq_true, ite_false]
        by_cases hle : le x y
        · have hlt := hstrict x y hle hxy; omega
        · simp [cdec_false hle]
    | succ f₂' =>
      dsimp only [mobiusByRankAux]
      by_cases hxy : x = y
      · simp [cdec_true hxy]
      · simp only [cdec_false hxy, Bool.false_eq_true, ite_false]
        by_cases hle : le x y
        · simp only [cdec_true hle, ite_true]
          congr 1
          apply listSum_congr
          intro z hz
          rw [List.mem_filter, cdec_eq_true] at hz
          have hlt := hstrict z y hz.2.2.1 hz.2.2.2
          exact ih f₂' x z (by omega) (by omega)
        · simp [cdec_false hle]

/-- Canonical Möbius function on any ranked finite poset. -/
noncomputable def mobiusOfRank {α : Type} (le : α → α → Prop) (rk : α → Nat)
    (elems : List α) (x y : α) : Int :=
  mobiusByRankAux le elems (rk y) x y

/-- `mobiusOfRank` satisfies the exact Möbius inversion equation `IsMobiusFn`. -/
theorem mobiusOfRank_spec {α : Type} (le : α → α → Prop) (rk : α → Nat) (elems : List α)
    (hnd : elems.Nodup)
    (hrefl : ∀ x, le x x)
    (hstrict : ∀ x y, le x y → x ≠ y → rk x < rk y) :
    IsMobiusFn le elems (mobiusOfRank le rk elems) := by
  constructor
  · intro x y hnle
    unfold mobiusOfRank
    have hxy : x ≠ y := fun h => hnle (h ▸ hrefl x)
    cases rk y with
    | zero => simp [mobiusByRankAux, cdec_false hxy]
    | succ _ => simp [mobiusByRankAux, cdec_false hxy, cdec_false hnle]
  · intro x hx y hy hle
    by_cases hxy : x = y
    · subst hxy
      rw [cdec_true rfl]; simp only [ite_true]
      have hflt : elems.filter (fun z => cdec (le x z ∧ le z x)) = [x] := by
        apply nodup_eq_singleton (hnd.filter _) x
        intro z; rw [List.mem_filter, cdec_eq_true]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact Classical.byContradiction fun hne => by
            have := hstrict x z h1 (Ne.symm hne)
            have := hstrict z x h2 hne
            omega
        · rintro rfl; exact ⟨hx, hrefl z, hrefl z⟩
      rw [hflt]
      simp only [listSum, Int.add_zero]
      unfold mobiusOfRank
      cases rk x with
      | zero => dsimp only [mobiusByRankAux]; rw [cdec_true rfl]; rfl
      | succ _ => dsimp only [mobiusByRankAux]; rw [cdec_true rfl]; rfl
    · simp only [cdec_false hxy, Bool.false_eq_true, ite_false]
      have hlt : rk x < rk y := hstrict x y hle hxy
      have hk : rk y = (rk y - 1) + 1 := by omega
      have hy_mem : y ∈ elems.filter (fun z => cdec (le x z ∧ le z y)) := by
        rw [List.mem_filter, cdec_eq_true]
        exact ⟨hy, hle, hrefl y⟩
      rw [listSum_erase_mem (hnd.filter _) hy_mem]
      have hflt_eq : (elems.filter (fun z => cdec (le x z ∧ le z y))).filter (fun z => cdec (z ≠ y)) =
          elems.filter (fun z => cdec (le x z ∧ le z y ∧ z ≠ y)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro z _
        by_cases h1 : le x z <;> by_cases h2 : le z y <;> by_cases h3 : z ≠ y
        · simp [cdec_true (And.intro h1 h2), cdec_true h3, cdec_true (And.intro h1 (And.intro h2 h3))]
        · simp [cdec_false h3, cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h3 h.2.2)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h2 h.2), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h2 h.2.1)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h2 h.2), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h2 h.2.1)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h1 h.1), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h1 h.1)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h1 h.1), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h1 h.1)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h1 h.1), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h1 h.1)]
        · simp [cdec_false (fun h : le x z ∧ le z y => h1 h.1), cdec_false (fun h : le x z ∧ le z y ∧ z ≠ y => h1 h.1)]
      rw [hflt_eq]
      have hmy : mobiusOfRank le rk elems x y =
          -(listSum (elems.filter (fun z => cdec (le x z ∧ le z y ∧ z ≠ y)))
            (fun z => mobiusOfRank le rk elems x z)) := by
        unfold mobiusOfRank
        conv => lhs; rw [hk]
        dsimp only [mobiusByRankAux]
        simp only [cdec_false hxy, cdec_true hle, Bool.false_eq_true, ite_false, ite_true]
        congr 1
        apply listSum_congr
        intro z hz
        rw [List.mem_filter, cdec_eq_true] at hz
        have hzy := hstrict z y hz.2.2.1 hz.2.2.2
        exact mobiusByRankAux_eq_of_le_fuel le rk elems hstrict (rk y - 1) (rk z) x z (by omega) (Nat.le_refl _)
      rw [hmy]; omega

/-- Uniqueness of left Möbius values `μ(bot, y)` on any ranked finite poset. -/
theorem leftMobius_unique {α : Type} (le : α → α → Prop) (rk : α → Nat)
    (elems : List α) (hnd : elems.Nodup) (bot : α)
    (hrefl : ∀ x, le x x)
    (hstrict : ∀ x y, le x y → x ≠ y → rk x < rk y)
    (f g : α → Int)
    (hf : IsLeftMobiusFrom le elems bot f)
    (hg : IsLeftMobiusFrom le elems bot g) :
    ∀ y ∈ elems, f y = g y := by
  have hstrong : ∀ m : Nat, ∀ y ∈ elems, rk y ≤ m → f y = g y := by
    intro m; induction m with
    | zero =>
      intro y hy hrk
      have h1 := hf y hy
      have h2 := hg y hy
      have hflt : elems.filter (fun z => cdec (le z y)) = [y] := by
        apply nodup_eq_singleton (hnd.filter _) y
        intro z; rw [List.mem_filter, cdec_eq_true]
        constructor
        · rintro ⟨_, hzy⟩
          exact Classical.byContradiction fun hne => by
            have := hstrict z y hzy hne; omega
        · rintro rfl; exact ⟨hy, hrefl z⟩
      rw [hflt] at h1 h2
      simp only [listSum, Int.add_zero] at h1 h2
      omega
    | succ m ih =>
      intro y hy hrk
      have h1 := hf y hy
      have h2 := hg y hy
      have hym : y ∈ elems.filter (fun z => cdec (le z y)) := by
        rw [List.mem_filter, cdec_eq_true]; exact ⟨hy, hrefl y⟩
      rw [listSum_erase_mem (hnd.filter _) hym f] at h1
      rw [listSum_erase_mem (hnd.filter _) hym g] at h2
      have hrest : listSum ((elems.filter (fun z => cdec (le z y))).filter (fun z => cdec (z ≠ y))) f =
          listSum ((elems.filter (fun z => cdec (le z y))).filter (fun z => cdec (z ≠ y))) g := by
        apply listSum_congr
        intro z hz
        rw [List.mem_filter, List.mem_filter, cdec_eq_true, cdec_eq_true] at hz
        have hlt := hstrict z y hz.1.2 hz.2
        exact ih z hz.1.1 (by omega)
      omega
  intro y hy
  exact hstrong (rk y) y hy (Nat.le_refl _)

/-- `mobiusOfRank le rk elems bot` satisfies `IsLeftMobiusFrom` when `bot` is a minimum. -/
theorem mobiusOfRank_isLeftMobius {α : Type} (le : α → α → Prop) (rk : α → Nat)
    (elems : List α) (hnd : elems.Nodup) (bot : α) (hbot_mem : bot ∈ elems)
    (hbot_le : ∀ x, le bot x)
    (hrefl : ∀ x, le x x)
    (hstrict : ∀ x y, le x y → x ≠ y → rk x < rk y) :
    IsLeftMobiusFrom le elems bot (fun y => mobiusOfRank le rk elems bot y) := by
  have hspec := (mobiusOfRank_spec le rk elems hnd hrefl hstrict).2
  intro y hy
  have h := hspec bot hbot_mem y hy (hbot_le y)
  have hflt : elems.filter (fun z => cdec (le bot z ∧ le z y)) =
      elems.filter (fun z => cdec (le z y)) := by
    apply List.filter_congr
    intro z _
    have hbz := hbot_le z
    by_cases hzy : le z y
    · rw [cdec_true (And.intro hbz hzy), cdec_true hzy]
    · rw [cdec_false (fun hp => hzy hp.2), cdec_false hzy]
  rw [hflt] at h
  by_cases hyb : y = bot
  · subst hyb; rw [cdec_true rfl] at h ⊢; exact h
  · have hby : bot ≠ y := Ne.symm hyb
    simp only [cdec_false hyb, cdec_false hby, Bool.false_eq_true, ite_false] at h ⊢; exact h

/-- Deduplicating a list while preserving membership (using `cdec`). -/
noncomputable def dedupList {α : Type} (L : List α) : List α :=
  match L with
  | [] => []
  | a :: t =>
    let t' := dedupList t
    if cdec (a ∈ t') then t' else a :: t'

theorem dedupList_nodup {α : Type} (L : List α) : (dedupList L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    unfold dedupList
    by_cases h : a ∈ dedupList t
    · simp only [cdec_true h, ite_true]; exact ih
    · simp only [cdec_false h, Bool.false_eq_true, ite_false]; exact List.nodup_cons.mpr ⟨h, ih⟩

theorem mem_dedupList {α : Type} (L : List α) (x : α) : x ∈ dedupList L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupList]
  | cons a t ih =>
    unfold dedupList
    by_cases h : a ∈ dedupList t
    · simp only [cdec_true h, ite_true, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx); exact ih.mp h; exact hx
    · simp only [cdec_false h, Bool.false_eq_true, ite_false, List.mem_cons, ih]

/-- Product enumeration of lists of length `k` over a finite list `L`. -/
def allVecList {α : Type} (L : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    L.flatMap (fun a =>
      (allVecList L k).map (fun v i =>
        if h : i.val < k then v ⟨i.val, h⟩ else a))

theorem allVecList_length {α : Type} (L : List α) (k : Nat) :
    (allVecList L k).length = L.length ^ k := by
  induction k with
  | zero => simp [allVecList]
  | succ k ih =>
    simp only [allVecList, List.length_flatMap]
    have hmap : (L.map (fun a => ((allVecList L k).map (fun v (i : Fin (k + 1)) =>
        if h : i.val < k then v ⟨i.val, h⟩ else a)).length)) =
        L.map (fun _ => L.length ^ k) := by
      apply List.map_congr_left; intro a _; rw [List.length_map, ih]
    rw [hmap]
    have hsum : ∀ (M : List α) (c : Nat), (M.map (fun _ => c)).sum = M.length * c := by
      intro M c; induction M with
      | nil => simp
      | cons _ t iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, iht]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hsum L (L.length ^ k), Nat.pow_succ, Nat.mul_comm]

theorem allVecList_complete {α : Type} {L : List α} (hL : ∀ a : α, a ∈ L) (k : Nat) :
    ∀ v : Fin k → α, v ∈ allVecList L k := by
  induction k with
  | zero =>
    intro v
    simp only [allVecList, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro v
    simp only [allVecList, List.mem_flatMap, List.mem_map]
    refine ⟨v ⟨k, Nat.lt_succ_self k⟩, hL _, fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ih _, ?_⟩
    funext i
    by_cases h : i.val < k
    · simp [h]
    · have hik : i.val = k := by have := i.isLt; omega
      simp only [h, dite_false]
      congr 1; exact Fin.ext hik.symm

theorem allVecList_nodup {α : Type} {L : List α} (hnd : L.Nodup) (k : Nat) :
    (allVecList L k).Nodup := by
  induction k with
  | zero => simp [allVecList]
  | succ k ih =>
    simp only [allVecList]
    have hdisj : ∀ a₁ a₂ : α, a₁ ≠ a₂ →
        ∀ v, v ∈ (allVecList L k).map (fun u (i : Fin (k + 1)) => if h : i.val < k then u ⟨i.val, h⟩ else a₁) →
             v ∉ (allVecList L k).map (fun u (i : Fin (k + 1)) => if h : i.val < k then u ⟨i.val, h⟩ else a₂) := by
      intro a₁ a₂ hne v hv1 hv2
      rw [List.mem_map] at hv1 hv2
      rcases hv1 with ⟨u₁, _, rfl⟩
      rcases hv2 with ⟨u₂, _, heq⟩
      have hlast := congrFun heq ⟨k, Nat.lt_succ_self k⟩
      simp at hlast
      exact hne hlast.symm
    have hmap_nd : ∀ a : α,
        ((allVecList L k).map (fun u (i : Fin (k + 1)) => if h : i.val < k then u ⟨i.val, h⟩ else a)).Nodup := by
      intro a
      exact nodup_map_inj ih (fun u₁ u₂ heq => by
        funext i
        have hi := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        simp [i.isLt] at hi
        exact hi)
    have hflat : ∀ M : List α, M.Nodup →
        (M.flatMap (fun a => (allVecList L k).map (fun v (i : Fin (k + 1)) =>
          if h : i.val < k then v ⟨i.val, h⟩ else a))).Nodup := by
      intro M; induction M with
      | nil => intro _; exact List.nodup_nil
      | cons a t iht =>
        intro hndM
        rw [List.nodup_cons] at hndM
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨hmap_nd a, iht hndM.2, ?_⟩
        rintro v hv1 u hv2 rfl
        rw [List.mem_flatMap] at hv2
        rcases hv2 with ⟨b, hbt, hvb⟩
        have hab : a ≠ b := fun h => hndM.1 (h ▸ hbt)
        exact hdisj a b hab v hv1 hvb
    exact hflat L hnd

/-- `FinCard K q` yields a `FinEnum K` of length `q`. -/
def finEnumOfFinCard {α : Type} {q : Nat} (fc : FinCard α q) : FinEnum α where
  elems := (List.finRange q).map fc.toFun
  nodup := nodup_map_inj (List.nodup_finRange q) (fun i j h => by
    have := congrArg fc.invFun h
    rw [fc.left_inv, fc.left_inv] at this; exact this)
  complete := fun x => by
    rw [List.mem_map]
    exact ⟨fc.invFun x, List.mem_finRange _, fc.right_inv x⟩

theorem finEnumOfFinCard_length {α : Type} {q : Nat} (fc : FinCard α q) :
    (finEnumOfFinCard fc).elems.length = q := by
  simp [finEnumOfFinCard]

/-- `FinCard K q` yields a `FinEnum (Vec K k)` of length `q ^ k`. -/
def finEnumVec {K : Type} {q : Nat} (fc : FinCard K q) (k : Nat) : FinEnum (Vec K k) where
  elems := allVecList (finEnumOfFinCard fc).elems k
  nodup := allVecList_nodup (finEnumOfFinCard fc).nodup k
  complete := allVecList_complete (finEnumOfFinCard fc).complete k

theorem finEnumVec_length {K : Type} {q : Nat} (fc : FinCard K q) (k : Nat) :
    (finEnumVec fc k).elems.length = q ^ k := by
  simp [finEnumVec, allVecList_length, finEnumOfFinCard_length]

/-- Every finite field `K` (`FinCard K q`) gives a `FinEnum (Subspace K n)`. -/
noncomputable def finEnumSubspace {K : Type} [Field K] {q : Nat} (fc : FinCard K q) (n : Nat) :
    FinEnum (Subspace K n) where
  elems := dedupList ((allVecList (finEnumVec fc n).elems n).map (fun tup => spanSub tup))
  nodup := dedupList_nodup _
  complete := fun W => by
    rw [mem_dedupList, List.mem_map]
    have hdle : dimOf W ≤ n := dimOf_le_n W
    rcases (dimOf_spec W) with ⟨v, _, hsp⟩
    let tup : Fin n → Vec K n := fun i =>
      if h : i.val < dimOf W then v ⟨i.val, h⟩ else vzero n
    refine ⟨tup, allVecList_complete (finEnumVec fc n).complete n tup, ?_⟩
    apply Subspace.ext; intro x; constructor
    · rintro ⟨c, rfl⟩
      apply W.vsum_mem
      intro i
      dsimp only [tup]
      by_cases h : i.val < dimOf W
      · simp only [h, dite_true]
        exact W.smul_mem (c i) ((hsp (v ⟨i.val, h⟩)).mpr ⟨vbasis ⟨i.val, h⟩, vsum_vbasis v _⟩)
      · simp only [h, dite_false]
        rw [vsmul_zero]; exact W.zero_mem
    · intro hx
      rcases (hsp x).mp hx with ⟨c, rfl⟩
      refine ⟨fun i => if h : i.val < dimOf W then c ⟨i.val, h⟩ else fzero, ?_⟩
      funext r; dsimp only [vsum, tup]
      have hrw : ∀ (a b : Nat) (hab : a = b) (g : Fin a → K) (g' : Fin b → K),
          (∀ (j : Fin a), g j = g' ⟨j.val, hab ▸ j.isLt⟩) → finSum g = finSum g' := by
        intro a b hab; subst hab; intro g g' hg
        apply finSum_congr; intro j; exact hg j
      have hfin : ∀ (t : Nat),
          finSum (fun i : Fin t => vsmul (if h : i.val < dimOf W then c ⟨i.val, h⟩ else fzero)
            (if h : i.val < dimOf W then v ⟨i.val, h⟩ else vzero n) r) =
          finSum (fun i : Fin (min t (dimOf W)) => vsmul (c ⟨i.val, by omega⟩) (v ⟨i.val, by omega⟩) r) := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          by_cases hlt : t < dimOf W
          · have hmin1 : min (t + 1) (dimOf W) = t + 1 := Nat.min_eq_left (by omega)
            have hmin2 : min t (dimOf W) = t := Nat.min_eq_left (by omega)
            rw [finSum_succ]
            have h1 : vsmul (if h : t < dimOf W then c ⟨t, h⟩ else fzero)
                (if h : t < dimOf W then v ⟨t, h⟩ else vzero n) r =
                vsmul (c ⟨t, hlt⟩) (v ⟨t, hlt⟩) r := by simp [hlt]
            rw [h1, iht]
            rw [hrw (min (t + 1) (dimOf W)) (t + 1) hmin1 _
              (fun i : Fin (t + 1) => vsmul (c ⟨i.val, by omega⟩) (v ⟨i.val, by omega⟩) r) (fun _ => rfl)]
            rw [finSum_succ]
            congr 1
            exact hrw (min t (dimOf W)) t hmin2 _ _ (fun _ => rfl)
          · have hmin1 : min (t + 1) (dimOf W) = dimOf W := Nat.min_eq_right (by omega)
            have hmin2 : min t (dimOf W) = dimOf W := Nat.min_eq_right (by omega)
            rw [finSum_succ, iht]
            have h0 : vsmul (if h : t < dimOf W then c ⟨t, h⟩ else fzero)
                (if h : t < dimOf W then v ⟨t, h⟩ else vzero n) r = fzero := by
              simp [hlt, vsmul, vzero, fzero_mul]
            rw [h0, fadd_zero]
            exact hrw (min t (dimOf W)) (min (t + 1) (dimOf W)) (by omega) _ _ (fun _ => rfl)
      rw [hfin n]
      have hmin : min n (dimOf W) = dimOf W := Nat.min_eq_right hdle
      exact hrw (min n (dimOf W)) (dimOf W) hmin _ _ (fun _ => rfl)

/-- Finite enumeration of `ABInvSub A B` over any finite field `K`. -/
noncomputable def finEnumABInv {K : Type} [Field K] {q : Nat} (fc : FinCard K q)
    {n m : Nat} (A : Mat K n n) (B : Mat K n m) : FinEnum (ABInvSub A B) :=
  let raw := ((finEnumSubspace fc n).elems.filter (fun W => cdec (IsABInv A B W)))
  { elems := raw.pmap (fun W hW => ⟨W, hW⟩) (fun W hW => by
      rw [List.mem_filter, cdec_eq_true] at hW; exact hW.2)
    nodup := by
      have hnd : raw.Nodup := (finEnumSubspace fc n).nodup.filter _
      have hpm : ∀ (L : List (Subspace K n)) (hp : ∀ W ∈ L, IsABInv A B W),
          L.Nodup → (L.pmap (fun W hW => (⟨W, hW⟩ : ABInvSub A B)) hp).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons a t ih =>
          intro hp hnd'
          rw [List.nodup_cons] at hnd'
          simp only [List.pmap_cons, List.nodup_cons]
          refine ⟨?_, ih _ hnd'.2⟩
          intro hmem
          rw [List.mem_pmap] at hmem
          rcases hmem with ⟨b, hbt, hba⟩
          have : b = a := congrArg Subtype.val hba
          exact hnd'.1 (this ▸ hbt)
      exact hpm raw _ hnd
    complete := fun W => by
      rw [List.mem_pmap]
      refine ⟨W.val, ?_, rfl⟩
      rw [List.mem_filter, cdec_eq_true]
      exact ⟨(finEnumSubspace fc n).complete W.val, W.property⟩ }

/-- Canonical Möbius function of the controlled-invariant lattice `I(A, B)`. -/
noncomputable def mobiusABInv {K : Type} [Field K] {q : Nat} (fc : FinCard K q)
    {n m : Nat} (A : Mat K n n) (B : Mat K n m) :
    ABInvSub A B → ABInvSub A B → Int :=
  mobiusOfRank (fun U V => subLE U.val V.val) (fun U => dimOf U.val) (finEnumABInv fc A B).elems

/-- Classical Hall–Weisner–Rota formula: `(-1)^d * q^(d*(d-1)/2)`. -/
def qMobiusSubFormula (q d : Nat) : Int :=
  (if d % 2 = 0 then (1 : Int) else -1) * ((q : Int) ^ (d * (d - 1) / 2))

/-- Exact `r = 1` punctured-PG Möbius formula for `W ⊄ H, W ∩ H ⊄ KH` (`d ≥ 2`). -/
def qMobiusPuncturedPG (q d : Nat) : Int :=
  (if d % 2 = 0 then (1 : Int) else -1) * ((q : Int) ^ (d * (d - 1) / 2 - 1)) * ((q : Int) - 1)

/-- Elementary Nat identity: `(m + 1) * m / 2 = m * (m - 1) / 2 + m`. -/
theorem choose2_succ (m : Nat) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have ha : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hb : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    simp

/-- Fiber-counting lemma: for `H` a hyperplane in `W` (`dim W = d ≥ 1`, `W ⊄ H`) and `M ⊆ W ∩ H`
    of dimension `m`, there are EXACTLY `q^(d - 1 - m)` subspaces `U ⊆ W` with `U ⊄ H` and `U ∩ H = M`. -/
theorem fiber_count_outside_hyperplane {K : Type} [Field K] {q : Nat} (fc : FinCard K q)
    {n : Nat} (W H M : Subspace K n)
    (hW_nH : ¬ subLE W H) (hM_W : subLE M W) (hM_H : subLE M H)
    (hWH_dim : dimOf (interSub W H) + 1 = dimOf W) :
    ((finEnumSubspace fc n).elems.filter
      (fun U => cdec (subLE U W ∧ ¬ subLE U H ∧ interSub U H = M))).length =
      q ^ (dimOf W - 1 - dimOf M) := by
  have hw0_ex : ∃ w0, W.mem w0 ∧ ¬ H.mem w0 :=
    Classical.byContradiction fun h => hW_nH fun x hx =>
      Classical.byContradiction fun hxH => h ⟨x, hx, hxH⟩
  rcases hw0_ex with ⟨w0, hw0W, hw0nH⟩
  have hM_WH : subLE M (interSub W H) := fun x hx => ⟨hM_W x hx, hM_H x hx⟩
  let m := dimOf M
  let d1 := dimOf (interSub W H)
  have hm_le : m ≤ d1 := dimOf_mono hM_WH
  let k := d1 - m
  have hk_eq : k = dimOf W - 1 - dimOf M := by omega
  -- Construct a complement basis `vC : Fin k → Vec K n` of `M` in `W ∩ H`
  have hex_comp : ∃ (vC : Fin k → Vec K n),
      (∀ j : Fin k, (interSub W H).mem (vC j)) ∧
      (∀ (c : Vec K k), M.mem (vsum (fun j => vsmul (c j) (vC j))) → c = vzero k) ∧
      (∀ x, (interSub W H).mem x → ∃ u, M.mem u ∧ ∃ c : Vec K k, x = vadd u (vsum (fun j => vsmul (c j) (vC j)))) := by
    have hstep : ∀ (t : Nat), ∀ (S : Subspace K n), subLE S (interSub W H) → dimOf S + t = d1 →
        ∃ (vC : Fin t → Vec K n),
          (∀ j : Fin t, (interSub W H).mem (vC j)) ∧
          (∀ (c : Vec K t), S.mem (vsum (fun j => vsmul (c j) (vC j))) → c = vzero t) ∧
          (∀ x, (interSub W H).mem x → ∃ u, S.mem u ∧ ∃ c : Vec K t, x = vadd u (vsum (fun j => vsmul (c j) (vC j)))) := by
      intro t; induction t with
      | zero =>
        intro S hS hdim
        have hSeq : S = interSub W H := eq_of_le_of_dim_eq hS (by omega)
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun c _ => by funext i; exact Fin.elim0 i, fun x hx => ?_⟩
        refine ⟨x, hSeq.symm ▸ hx, fun i => Fin.elim0 i, ?_⟩
        have hz : vsum (fun j : Fin 0 => vsmul (Fin.elim0 j) (Fin.elim0 j : Vec K n)) = vzero n := rfl
        rw [hz, vadd_zero]
      | succ t ih =>
        intro S hS hdim
        have hne : S ≠ interSub W H := fun h => by rw [h] at hdim; omega
        have hex : ∃ y, (interSub W H).mem y ∧ ¬ S.mem y :=
          Classical.byContradiction fun h => hne <| Subspace.ext fun x =>
            ⟨hS x, fun hx => Classical.byContradiction fun hxS => h ⟨x, hx, hxS⟩⟩
        rcases hex with ⟨y, hyWH, hynS⟩
        let S' := addSub S (lineSub y)
        have hS'_le : subLE S' (interSub W H) := by
          rintro x ⟨u, _, hu, ⟨a, rfl⟩, rfl⟩
          exact (interSub W H).add_mem (hS u hu) ((interSub W H).smul_mem a hyWH)
        have hS'_dim : dimOf S' = dimOf S + 1 := dimOf_add_line S y hynS
        rcases ih S' hS'_le (by omega) with ⟨vC', hvC'_mem, hvC'_li, hvC'_sp⟩
        let vC : Fin (t + 1) → Vec K n := fun j =>
          if hj : j.val < t then vC' ⟨j.val, hj⟩ else y
        refine ⟨vC, ?_, ?_, ?_⟩
        · intro j; dsimp only [vC]; split; exact hvC'_mem _; exact hyWH
        · intro c hc
          have hsplit : vsum (fun j : Fin (t + 1) => vsmul (c j) (vC j)) =
              vadd (vsum (fun j : Fin t => vsmul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (vC' j)))
                   (vsmul (c ⟨t, Nat.lt_succ_self t⟩) y) := by
            funext r; dsimp only [vsum, vadd, vC]
            rw [finSum_succ]
            congr 1
            · apply finSum_congr; intro j; simp [j.isLt]
            · simp
          rw [hsplit] at hc
          have hmemS' : S'.mem (vsum (fun j : Fin t => vsmul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (vC' j))) := by
            refine ⟨vadd (vsum (fun j : Fin t => vsmul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (vC' j)))
                         (vsmul (c ⟨t, Nat.lt_succ_self t⟩) y),
                    vsmul (fneg (c ⟨t, Nat.lt_succ_self t⟩)) y, hc, ⟨_, rfl⟩, ?_⟩
            funext r; dsimp only [vadd, vsmul]
            rw [fadd_assoc, fneg_mul, fadd_neg, fadd_zero]
          have hc' : (fun j : Fin t => c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = vzero t :=
            hvC'_li _ hmemS'
          have hsum0 : vsum (fun j : Fin t => vsmul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (vC' j)) = vzero n := by
            funext r; dsimp only [vsum, vzero]
            have : ∀ j : Fin t, vsmul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (vC' j) r = fzero := by
              intro j
              have hcj : c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = fzero := congrFun hc' j
              rw [hcj]; exact fzero_mul _
            rw [finSum_congr this, finSum_zero]
          rw [hsum0, vzero_add] at hc
          have hct : c ⟨t, Nat.lt_succ_self t⟩ = fzero :=
            Classical.byContradiction fun hne0 => by
              have hyS := S.smul_mem (finv (c ⟨t, Nat.lt_succ_self t⟩)) hc
              rw [vsmul_smul, finv_mul hne0, vone_smul] at hyS
              exact hynS hyS
          funext j
          by_cases hj : j.val < t
          · exact congrFun hc' ⟨j.val, hj⟩
          · have hjt : j = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (show j.val = t by have := j.isLt; omega)
            rw [hjt]; exact hct
        · intro x hx
          rcases hvC'_sp x hx with ⟨u', ⟨u, _, huS, ⟨a, rfl⟩, rfl⟩, c', rfl⟩
          refine ⟨u, huS, fun j => if hj : j.val < t then c' ⟨j.val, hj⟩ else a, ?_⟩
          funext r; dsimp only [vadd, vsum, vC]
          rw [finSum_succ]
          have h1 : finSum (fun j : Fin t =>
              vsmul (if hj : j.val < t then c' ⟨j.val, hj⟩ else a)
                    (if hj : j.val < t then vC' ⟨j.val, hj⟩ else y) r) =
              finSum (fun j : Fin t => vsmul (c' j) (vC' j) r) := by
            apply finSum_congr; intro j; simp [j.isLt]
          have h2 : vsmul (if hj : t < t then c' ⟨t, hj⟩ else a)
                          (if hj : t < t then vC' ⟨t, hj⟩ else y) r = vsmul a y r := by simp
          rw [h1, h2, fadd_assoc, fadd_comm (vsmul a y r), ← fadd_assoc]
    exact hstep k M hM_WH (by omega)
  rcases hex_comp with ⟨vC, hvC_WH, hvC_li, hvC_sp⟩
  let φ : Vec K k → Subspace K n := fun c =>
    addSub M (lineSub (vadd w0 (vsum (fun j => vsmul (c j) (vC j)))))
  have hsum_WH : ∀ c : Vec K k, (interSub W H).mem (vsum (fun j => vsmul (c j) (vC j))) := fun c =>
    (interSub W H).vsum_mem (f := fun j => vsmul (c j) (vC j)) (fun j => (interSub W H).smul_mem (c j) (hvC_WH j))
  have hmap : ∀ c ∈ (finEnumVec fc k).elems,
      φ c ∈ (finEnumSubspace fc n).elems.filter
        (fun U => cdec (subLE U W ∧ ¬ subLE U H ∧ interSub U H = M)) := by
    intro c _
    rw [List.mem_filter, cdec_eq_true]
    refine ⟨(finEnumSubspace fc n).complete (φ c), ?_, ?_, ?_⟩
    · rintro x ⟨u, _, huM, ⟨a, rfl⟩, rfl⟩
      exact W.add_mem (hM_W u huM) (W.smul_mem a (W.add_mem hw0W (hsum_WH c).1))
    · intro hleH
      have hmem : (φ c).mem (vadd w0 (vsum (fun j => vsmul (c j) (vC j)))) :=
        ⟨vzero n, _, M.zero_mem, ⟨fone, by rw [vone_smul]⟩, (vzero_add _).symm⟩
      have hH := hleH _ hmem
      have hw0H : H.mem w0 := by
        have hsub := H.add_mem hH (H.neg_mem (hsum_WH c).2)
        have heq : vadd (vadd w0 (vsum (fun j => vsmul (c j) (vC j))))
            (vneg (vsum (fun j => vsmul (c j) (vC j)))) = w0 := by
          funext r; dsimp only [vadd, vneg]; rw [fadd_assoc, fadd_neg, fadd_zero]
        rw [heq] at hsub; exact hsub
      exact hw0nH hw0H
    · apply Subspace.ext; intro x; constructor
      · rintro ⟨⟨u, _, huM, ⟨a, rfl⟩, rfl⟩, hxH⟩
        by_cases ha : a = fzero
        · rw [ha, vzero_smul, vadd_zero]; exact huM
        · exfalso
          have haw0H : H.mem (vsmul a w0) := by
            have h1 := H.add_mem hxH (H.neg_mem (hM_H u huM))
            have h2 := H.add_mem h1 (H.neg_mem (H.smul_mem a (hsum_WH c).2))
            have heq : vadd (vadd (vadd u (vsmul a (vadd w0 (vsum (fun j => vsmul (c j) (vC j)))))) (vneg u))
                (vneg (vsmul a (vsum (fun j => vsmul (c j) (vC j))))) = vsmul a w0 := by
              funext r; dsimp only [vadd, vsmul, vneg]
              rw [fmul_add, fadd_comm (u r), fadd_assoc _ (u r), fadd_neg, fadd_zero, fadd_assoc, fadd_neg, fadd_zero]
            rw [heq] at h2; exact h2
          have hw0H := H.smul_mem (finv a) haw0H
          rw [vsmul_smul, finv_mul ha, vone_smul] at hw0H
          exact hw0nH hw0H
      · intro hxM
        exact ⟨⟨x, vzero n, hxM, (lineSub _).zero_mem, (vadd_zero x).symm⟩, hM_H x hxM⟩
  have hinj : ∀ c₁ ∈ (finEnumVec fc k).elems, ∀ c₂ ∈ (finEnumVec fc k).elems,
      φ c₁ = φ c₂ → c₁ = c₂ := by
    intro c₁ _ c₂ _ heq
    have hmem1 : (φ c₂).mem (vadd w0 (vsum (fun j => vsmul (c₁ j) (vC j)))) := by
      rw [← heq]; exact ⟨vzero n, _, M.zero_mem, ⟨fone, by rw [vone_smul]⟩, (vzero_add _).symm⟩
    rcases hmem1 with ⟨u, _, huM, ⟨a, rfl⟩, hrel⟩
    have ha1 : a = fone :=
      Classical.byContradiction fun hne => by
        have h1a : fadd fone (fneg a) ≠ fzero := fun h => hne (by
          have := congrArg (fadd a) h
          rw [fadd_zero, fadd_comm fone, ← fadd_assoc, fadd_neg, fzero_add] at this
          exact this.symm)
        have hH : H.mem (vsmul (fadd fone (fneg a)) w0) := by
          have hrhs : vsmul (fadd fone (fneg a)) w0 =
              vadd (vadd u (vsmul a (vsum (fun j => vsmul (c₂ j) (vC j)))))
                   (vneg (vsum (fun j => vsmul (c₁ j) (vC j)))) := by
            funext r
            have hr := congrFun hrel r
            dsimp only [vadd, vsmul, vneg] at hr ⊢
            rw [fmul_add] at hr
            rw [fadd_mul, fone_mul, fneg_mul]
            have hstep := congrArg (fun z => fadd (fadd z (fneg (fmul a (w0 r)))) (fneg (vsum (fun j => vsmul (c₁ j) (vC j)) r))) hr
            have hl : fadd (fadd (fadd (w0 r) (vsum (fun j => vsmul (c₁ j) (vC j)) r)) (fneg (fmul a (w0 r))))
                (fneg (vsum (fun j => vsmul (c₁ j) (vC j)) r)) = fadd (w0 r) (fneg (fmul a (w0 r))) := by
              rw [fadd_assoc (w0 r), fadd_comm (vsum (fun j => vsmul (c₁ j) (vC j)) r), ← fadd_assoc (w0 r),
                  fadd_assoc (fadd (w0 r) (fneg (fmul a (w0 r)))), fadd_neg, fadd_zero]
            have hrr : fadd (fadd (fadd (u r) (fadd (fmul a (w0 r)) (fmul a (vsum (fun j => vsmul (c₂ j) (vC j)) r))))
                (fneg (fmul a (w0 r)))) (fneg (vsum (fun j => vsmul (c₁ j) (vC j)) r)) =
                fadd (fadd (u r) (fmul a (vsum (fun j => vsmul (c₂ j) (vC j)) r)))
                (fneg (vsum (fun j => vsmul (c₁ j) (vC j)) r)) := by
              congr 1
              rw [fadd_comm (fmul a (w0 r)), ← fadd_assoc (u r), fadd_assoc _ (fmul a (w0 r)), fadd_neg, fadd_zero]
            rw [hl, hrr] at hstep; exact hstep
          rw [hrhs]
          exact H.add_mem (H.add_mem (hM_H u huM) (H.smul_mem a (hsum_WH c₂).2)) (H.neg_mem (hsum_WH c₁).2)
        have hw0H := H.smul_mem (finv (fadd fone (fneg a))) hH
        rw [vsmul_smul, finv_mul h1a, vone_smul] at hw0H
        exact hw0nH hw0H
    subst ha1
    rw [vone_smul] at hrel
    have hdiff : vsum (fun j => vsmul (fadd (c₁ j) (fneg (c₂ j))) (vC j)) = u := by
      funext r
      have hr := congrFun hrel r
      dsimp only [vsum, vadd, vsmul] at hr ⊢
      have hlin : finSum (fun j => fmul (fadd (c₁ j) (fneg (c₂ j))) (vC j r)) =
          fadd (finSum (fun j => fmul (c₁ j) (vC j r))) (fneg (finSum (fun j => fmul (c₂ j) (vC j r)))) := by
        have hsub' : (fun j : Fin k => fmul (fadd (c₁ j) (fneg (c₂ j))) (vC j r)) =
            (fun j => fadd (fmul (c₁ j) (vC j r)) (fneg (fmul (c₂ j) (vC j r)))) := by
          funext j; rw [fadd_mul, fneg_mul]
        rw [hsub', finSum_add, finSum_neg]
      rw [hlin]
      have hstep := congrArg (fun z => fadd z (fneg (fadd (w0 r) (finSum (fun j => fmul (c₂ j) (vC j r)))))) hr
      have hneg_add : ∀ x y : K, fneg (fadd x y) = fadd (fneg x) (fneg y) := by
        intro x y
        have h : fadd (fadd x y) (fadd (fneg x) (fneg y)) = fzero := by
          rw [fadd_assoc x y, ← fadd_assoc y, fadd_comm y (fneg x), fadd_assoc (fneg x), fadd_neg, fadd_zero, fadd_neg]
        have h2 := congrArg (fadd (fneg (fadd x y))) h
        rw [fadd_zero, ← fadd_assoc, fneg_add, fzero_add] at h2
        exact h2.symm
      rw [hneg_add] at hstep
      have hl : fadd (fadd (w0 r) (finSum (fun j => fmul (c₁ j) (vC j r))))
          (fadd (fneg (w0 r)) (fneg (finSum (fun j => fmul (c₂ j) (vC j r))))) =
          fadd (finSum (fun j => fmul (c₁ j) (vC j r))) (fneg (finSum (fun j => fmul (c₂ j) (vC j r)))) := by
        rw [fadd_comm (w0 r), fadd_assoc, ← fadd_assoc (w0 r), fadd_neg, fzero_add]
      have hrr : fadd (fadd (u r) (fadd (w0 r) (finSum (fun j => fmul (c₂ j) (vC j r)))))
          (fadd (fneg (w0 r)) (fneg (finSum (fun j => fmul (c₂ j) (vC j r))))) = u r := by
        rw [fadd_assoc (u r), ← hneg_add, fadd_neg, fadd_zero]
      rw [hl, hrr] at hstep; exact hstep
    have h0 : (fun j => fadd (c₁ j) (fneg (c₂ j))) = vzero k := hvC_li _ (hdiff ▸ huM)
    funext j
    have hj := congrFun h0 j
    dsimp only [vzero] at hj
    have := congrArg (fun z => fadd z (c₂ j)) hj
    rw [fadd_assoc, fneg_add, fadd_zero, fzero_add] at this
    exact this
  have hsurj : ∀ U ∈ (finEnumSubspace fc n).elems.filter
      (fun U => cdec (subLE U W ∧ ¬ subLE U H ∧ interSub U H = M)),
      ∃ c ∈ (finEnumVec fc k).elems, φ c = U := by
    intro U hU
    rw [List.mem_filter, cdec_eq_true] at hU
    rcases hU with ⟨_, hUW, hUnH, hUH⟩
    have hx_ex : ∃ x, U.mem x ∧ ¬ H.mem x :=
      Classical.byContradiction fun h => hUnH fun x hx =>
        Classical.byContradiction fun hxH => h ⟨x, hx, hxH⟩
    rcases hx_ex with ⟨x, hxU, hxnH⟩
    have hW_eq : addSub (interSub W H) (lineSub w0) = W := by
      apply eq_of_le_of_dim_eq
      · rintro y ⟨u, _, hu, ⟨a, rfl⟩, rfl⟩; exact W.add_mem hu.1 (W.smul_mem a hw0W)
      · have hnot : ¬ (interSub W H).mem w0 := fun h => hw0nH h.2
        rw [dimOf_add_line _ w0 hnot]; exact hWH_dim
    have hxW : (addSub (interSub W H) (lineSub w0)).mem x := hW_eq.symm ▸ hUW x hxU
    rcases hxW with ⟨h, _, hhWH, ⟨a, rfl⟩, hxeq⟩
    have ha0 : a ≠ fzero := by
      intro h0; subst h0; rw [vzero_smul, vadd_zero] at hxeq
      exact hxnH (hxeq ▸ hhWH.2)
    have hinvx : U.mem (vadd w0 (vsmul (finv a) h)) := by
      have hsm := U.smul_mem (finv a) hxU
      rw [hxeq, vsmul_add, vsmul_smul, finv_mul ha0, vone_smul, vadd_comm] at hsm
      exact hsm
    rcases hvC_sp (vsmul (finv a) h) ((interSub W H).smul_mem (finv a) hhWH) with ⟨u, huM, c, hdec⟩
    refine ⟨c, (finEnumVec fc k).complete c, ?_⟩
    have hle : subLE (φ c) U := by
      have hMU : subLE M U := fun y hy => (hUH ▸ hy).1
      have hvecU : U.mem (vadd w0 (vsum (fun j => vsmul (c j) (vC j)))) := by
        rw [hdec] at hinvx
        have h1 := U.add_mem hinvx (U.neg_mem (hMU u huM))
        have heq : vadd (vadd w0 (vadd u (vsum (fun j => vsmul (c j) (vC j))))) (vneg u) =
            vadd w0 (vsum (fun j => vsmul (c j) (vC j))) := by
          funext r; dsimp only [vadd, vneg]
          rw [fadd_comm (u r), ← fadd_assoc (w0 r), fadd_assoc, fadd_neg, fadd_zero]
        rw [heq] at h1; exact h1
      rintro y ⟨m0, _, hm0, ⟨b, rfl⟩, rfl⟩
      exact U.add_mem (hMU m0 hm0) (U.smul_mem b hvecU)
    have hdim_phi : dimOf (φ c) = dimOf M + 1 := by
      apply dimOf_add_line
      intro hmem
      have hH := hM_H _ hmem
      have hw0H : H.mem w0 := by
        have h1 := H.add_mem hH (H.neg_mem (hsum_WH c).2)
        have heq : vadd (vadd w0 (vsum (fun j => vsmul (c j) (vC j))))
            (vneg (vsum (fun j => vsmul (c j) (vC j)))) = w0 := by
          funext r; dsimp only [vadd, vneg]; rw [fadd_assoc, fadd_neg, fadd_zero]
        rw [heq] at h1; exact h1
      exact hw0nH hw0H
    have hdim_U : dimOf U = dimOf M + 1 := by
      have hgr := grassmann_dim U H
      have hadd_le : subLE (addSub U H) (addSub W H) := by
        rintro y ⟨u', h', hu', hh', rfl⟩; exact ⟨u', h', hUW u' hu', hh', rfl⟩
      have hWH_add : dimOf (addSub W H) = dimOf H + 1 := by
        have hgrW := grassmann_dim W H; omega
      have hUH_gt : dimOf H < dimOf (addSub U H) := by
        have hleH : subLE H (addSub U H) := fun y hy => ⟨vzero n, y, U.zero_mem, hy, (vzero_add y).symm⟩
        have hne : H ≠ addSub U H := fun h => hUnH (fun y hy => h.symm ▸ ⟨y, vzero n, hy, H.zero_mem, (vadd_zero y).symm⟩)
        have hdle := dimOf_mono hleH
        have hdne : dimOf H ≠ dimOf (addSub U H) := fun h => hne (eq_of_le_of_dim_eq hleH h)
        omega
      have hd_add : dimOf (addSub U H) = dimOf H + 1 := by
        have := dimOf_mono hadd_le; omega
      rw [hUH, hd_add] at hgr; omega
    exact eq_of_le_of_dim_eq hle (by omega)
  have hlen := list_length_eq_of_bij (finEnumVec fc k).nodup ((finEnumSubspace fc n).nodup.filter _)
    φ hmap hinj hsurj
  rw [finEnumVec_length] at hlen
  rw [← hlen, hk_eq]

/-- Hall–Weisner–Rota identity on `Sub(K^n)`: `∑_{U ⊆ W} (-1)^(dim U) q^(dim U choose 2) = δ_{0, dim W}`. -/
theorem hall_weisner_rota_sum {K : Type} [Field K] {q : Nat} (fc : FinCard K q) {n : Nat} :
    ∀ (d : Nat) (W : Subspace K n), dimOf W = d →
      listSum ((finEnumSubspace fc n).elems.filter (fun U => cdec (subLE U W)))
        (fun U => qMobiusSubFormula q (dimOf U)) =
        if d = 0 then 1 else 0 := by
  intro d; induction d with
  | zero =>
    intro W hW0
    have hWbot : W = botSub n := (dimOf_eq_zero_iff W).mp hW0
    subst hWbot
    have hflt : (finEnumSubspace fc n).elems.filter (fun U => cdec (subLE U (botSub n))) = [botSub n] := by
      apply nodup_eq_singleton ((finEnumSubspace fc n).nodup.filter _) (botSub n)
      intro U; rw [List.mem_filter, cdec_eq_true]
      constructor
      · rintro ⟨_, hle⟩
        apply Subspace.ext; intro x; constructor
        · exact hle x
        · intro hx; rw [show x = vzero n from hx]; exact U.zero_mem
      · rintro rfl; exact ⟨(finEnumSubspace fc n).complete _, fun _ h => h⟩
    rw [hflt]
    simp [listSum, qMobiusSubFormula, dimOf_bot]
  | succ d' ih =>
    intro W hWd
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
    rcases dimOf_spec W with ⟨v, hv_li, hv_sp⟩
    let v' : Fin d' → Vec K n := fun i => v ⟨i.val, by omega⟩
    let H : Subspace K n := spanSub v'
    have hv'_li : LinIndep v' := by
      intro c hc
      let cFull : Vec K (dimOf W) := fun i =>
        if h : i.val < d' then c ⟨i.val, h⟩ else fzero
      have hfull : vsum (fun i => vsmul (cFull i) (v i)) = vzero n := by
        funext r; dsimp only [vsum, vzero] at hc ⊢
        have hstep : finSum (fun i : Fin (dimOf W) => vsmul (cFull i) (v i) r) =
            finSum (fun i : Fin d' => vsmul (c i) (v' i) r) := by
          have hrw : ∀ (a b : Nat) (hab : a = b) (g : Fin a → K) (g' : Fin b → K),
              (∀ (j : Fin a), g j = g' ⟨j.val, hab ▸ j.isLt⟩) → finSum g = finSum g' := by
            intro a b hab; subst hab; intro g g' hg
            apply finSum_congr; intro j; exact hg j
          rw [hrw (dimOf W) (d' + 1) hWd _ (fun i : Fin (d' + 1) =>
            vsmul (if h : i.val < d' then c ⟨i.val, h⟩ else fzero) (v ⟨i.val, by omega⟩) r)
            (fun j => rfl)]
          rw [finSum_succ]
          have hlast : vsmul (if h : d' < d' then c ⟨d', h⟩ else fzero) (v ⟨d', by omega⟩) r = fzero := by
            simp [vsmul, fzero_mul]
          rw [hlast, fadd_zero]
          apply finSum_congr; intro j; simp [j.isLt, v']
        rw [hstep]; exact congrFun hc r
      have hcFull := hv_li cFull hfull
      intro j
      have hj := hcFull ⟨j.val, by omega⟩
      dsimp only [cFull] at hj
      simp [j.isLt] at hj; exact hj
    have hH_dim : dimOf H = d' := dimOf_eq ⟨v', hv'_li, fun _ => Iff.rfl⟩
    have hH_le_W : subLE H W := by
      rintro x ⟨c, rfl⟩
      apply W.vsum_mem; intro j
      exact W.smul_mem (c j) ((hv_sp (v' j)).mpr ⟨vbasis ⟨j.val, by omega⟩, vsum_vbasis v _⟩)
    have hW_nH : ¬ subLE W H := fun hle => by
      have := dimOf_mono hle; omega
    have hWH_eq : interSub W H = H := by
      apply Subspace.ext; intro x; constructor
      · exact fun h => h.2
      · intro hx; exact ⟨hH_le_W x hx, hx⟩
    let L_W := (finEnumSubspace fc n).elems.filter (fun U => cdec (subLE U W))
    have hsplit := listSum_filter_add_not L_W (fun U => cdec (subLE U H))
      (fun U => qMobiusSubFormula q (dimOf U))
    rw [← hsplit]
    have hpart1_eq : L_W.filter (fun U => cdec (subLE U H)) =
        (finEnumSubspace fc n).elems.filter (fun U => cdec (subLE U H)) := by
      dsimp only [L_W]; rw [List.filter_filter]
      apply List.filter_congr; intro U _
      by_cases h1 : subLE U H
      · have h2 : subLE U W := fun x hx => hH_le_W x (h1 x hx)
        simp [cdec_true h1, cdec_true h2]
      · simp [cdec_false h1]
    let L_out := L_W.filter (fun U => !cdec (subLE U H))
    let L_H := (finEnumSubspace fc n).elems.filter (fun M => cdec (subLE M H))
    have hgroup : listSum L_out (fun U => qMobiusSubFormula q (dimOf U)) =
        listSum L_H (fun M => listSum (L_out.filter (fun U => cdec (interSub U H = M)))
          (fun U => qMobiusSubFormula q (dimOf U))) := by
      apply listSum_fiber_group L_out L_H ((finEnumSubspace fc n).nodup.filter _) (fun U => interSub U H)
      intro U _
      rw [List.mem_filter, cdec_eq_true]
      exact ⟨(finEnumSubspace fc n).complete _, fun _ h => h.2⟩
    have hfiber_val : ∀ M ∈ L_H,
        listSum (L_out.filter (fun U => cdec (interSub U H = M)))
          (fun U => qMobiusSubFormula q (dimOf U)) =
        -((q : Int) ^ d') * qMobiusSubFormula q (dimOf M) := by
      intro M hM
      rw [List.mem_filter, cdec_eq_true] at hM
      have hM_H : subLE M H := hM.2
      have hM_W : subLE M W := fun x hx => hH_le_W x (hM_H x hx)
      have hdim_fiber : ∀ U ∈ L_out.filter (fun U => cdec (interSub U H = M)),
          dimOf U = dimOf M + 1 := by
        intro U hU
        rw [List.mem_filter, List.mem_filter, List.mem_filter] at hU
        have hUW : subLE U W := cdec_eq_true.mp hU.1.1.2
        have hUnH : ¬ subLE U H := cdec_eq_false.mp (by
          have := hU.1.2; cases hc : cdec (subLE U H) <;> simp [hc] at this ⊢)
        have hUH : interSub U H = M := cdec_eq_true.mp hU.2
        have hgr := grassmann_dim U H
        have hadd_W : addSub U H = W := by
          apply eq_of_le_of_dim_eq
          · rintro x ⟨u, h, hu, hh, rfl⟩; exact W.add_mem (hUW u hu) (hH_le_W h hh)
          · have hH_le_add : subLE H (addSub U H) := fun x hx => ⟨vzero n, x, U.zero_mem, hx, (vzero_add x).symm⟩
            have hne : H ≠ addSub U H := fun h => hUnH (fun x hx => h.symm ▸ ⟨x, vzero n, hx, H.zero_mem, (vadd_zero x).symm⟩)
            have hgt : dimOf H < dimOf (addSub U H) := by
              have h1 := dimOf_mono hH_le_add
              have h2 : dimOf H ≠ dimOf (addSub U H) := fun h => hne (eq_of_le_of_dim_eq hH_le_add h)
              omega
            have hle : dimOf (addSub U H) ≤ dimOf W := dimOf_mono (by
              rintro x ⟨u, h, hu, hh, rfl⟩; exact W.add_mem (hUW u hu) (hH_le_W h hh))
            omega
        rw [hadd_W, hUH, hWd, hH_dim] at hgr; omega
      have hcongr : listSum (L_out.filter (fun U => cdec (interSub U H = M)))
          (fun U => qMobiusSubFormula q (dimOf U)) =
          listSum (L_out.filter (fun U => cdec (interSub U H = M)))
          (fun _ => qMobiusSubFormula q (dimOf M + 1)) := by
        apply listSum_congr; intro U hU; rw [hdim_fiber U hU]
      rw [hcongr, listSum_const]
      have hflt_eq : L_out.filter (fun U => cdec (interSub U H = M)) =
          (finEnumSubspace fc n).elems.filter (fun U => cdec (subLE U W ∧ ¬ subLE U H ∧ interSub U H = M)) := by
        dsimp only [L_out, L_W]; rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr; intro U _
        by_cases h1 : subLE U W <;> by_cases h2 : subLE U H <;> by_cases h3 : interSub U H = M
        · simp [cdec_true h1, cdec_true h2, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h.2.1 h2)]
        · simp [cdec_true h1, cdec_true h2, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h.2.1 h2)]
        · simp [cdec_true h1, cdec_false h2, cdec_true h3, cdec_true (And.intro h1 (And.intro h2 h3))]
        · simp [cdec_true h1, cdec_false h2, cdec_false h3, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h3 h.2.2)]
        · simp [cdec_false h1, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
        · simp [cdec_false h1, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
        · simp [cdec_false h1, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
        · simp [cdec_false h1, cdec_false (fun h : subLE U W ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
      rw [hflt_eq, fiber_count_outside_hyperplane fc W H M hW_nH hM_W hM_H (by rw [hWH_eq, hH_dim, hWd])]
      have hm_le : dimOf M ≤ d' := by have := dimOf_mono hM_H; omega
      have hexp : dimOf W - 1 - dimOf M + (dimOf M + 1) * dimOf M / 2 =
          d' + dimOf M * (dimOf M - 1) / 2 := by
        rw [choose2_succ]; omega
      dsimp only [qMobiusSubFormula]
      have hsign : (if (dimOf M + 1) % 2 = 0 then (1 : Int) else -1) =
          -(if dimOf M % 2 = 0 then (1 : Int) else -1) := by
        have : dimOf M % 2 = 0 ∨ dimOf M % 2 = 1 := by omega
        rcases this with h | h <;> simp [h, Nat.add_mod]
      rw [hsign]
      have hpow_nat : ((q ^ (dimOf W - 1 - dimOf M) : Nat) : Int) = (q : Int) ^ (dimOf W - 1 - dimOf M) :=
        Int.natCast_pow q _
      rw [hpow_nat]
      have hpow_mul : (q : Int) ^ (dimOf W - 1 - dimOf M) * (q : Int) ^ ((dimOf M + 1) * dimOf M / 2) =
          (q : Int) ^ d' * (q : Int) ^ (dimOf M * (dimOf M - 1) / 2) := by
        rw [← Int.pow_add, ← Int.pow_add, hexp]
      have h1 : (q : Int) ^ (dimOf W - 1 - dimOf M) *
          (-(if dimOf M % 2 = 0 then (1 : Int) else -1) * (q : Int) ^ ((dimOf M + 1) * dimOf M / 2)) =
          -(if dimOf M % 2 = 0 then (1 : Int) else -1) *
          ((q : Int) ^ (dimOf W - 1 - dimOf M) * (q : Int) ^ ((dimOf M + 1) * dimOf M / 2)) := by
        rw [Int.mul_left_comm]
      rw [Nat.add_sub_cancel, h1, hpow_mul, Int.neg_mul, Int.neg_mul, Int.mul_left_comm (a := (q : Int) ^ d')]
    rw [hpart1_eq, hgroup, listSum_congr L_H _ _ hfiber_val, listSum_mul_const]
    have hIH := ih H hH_dim
    dsimp only [L_H] at *
    rw [hIH]
    cases d' with
    | zero => simp
    | succ _ => simp

/-- **THEOREM 5 (`codim1_punctured_pg_and_exact_mobius_formula`)**:
    For EVERY controllable `(A, B)` of input codimension `r = n - dim(im B) = 1` (`n ≥ 2`) over
    EVERY finite field `K` (`|K| = q`), the controlled-invariant lattice `I(A, B)` is the punctured
    projective geometry `PG(n-1, q) \ (H \ K_H)` and its exact Möbius function from `0` to EVERY
    `W ∈ I(A, B)` — in particular at the top element `K^n` — is given by the closed formula:
      * `μ_I(0, W) = (-1)^(dim W) q^(dim W choose 2)` if `W ⊆ K_H` or `W ∩ H ⊆ K_H`;
      * `μ_I(0, W) = (-1)^(dim W) q^((dim W choose 2) - 1) (q - 1)` if `W ⊄ H` and `W ∩ H ⊄ K_H`;
      * `μ_I(0, K^n) = (-1)^n q^(n(n-1)/2 - 1) (q - 1)`. -/
theorem codim1_punctured_pg_and_exact_mobius_formula {K : Type} [Field K] {q : Nat}
    (fc : FinCard K q) {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hctrl : IsControllable A B) (hr1 : n - dimOf (imSub B) = 1) (hn2 : 2 ≤ n) :
    ∃ (KH : Subspace K n),
      subLE KH (imSub B) ∧
      dimOf KH = n - 2 ∧
      (∀ W : Subspace K n, IsABInv A B W ↔ (¬ subLE W (imSub B) ∨ subLE W KH)) ∧
      (∀ W : ABInvSub A B,
        mobiusABInv fc A B (abBot A B) W =
          if cdec (¬ subLE W.val (imSub B) ∧ ¬ subLE (interSub W.val (imSub B)) KH) then
            qMobiusPuncturedPG q (dimOf W.val)
          else
            qMobiusSubFormula q (dimOf W.val)) ∧
      mobiusABInv fc A B (abBot A B) (abTop A B) = qMobiusPuncturedPG q n := by
  rcases codim1_punctured_pg_structure A B hctrl hr1 with
    ⟨hH_dim, hKH_dim, hchar, _, _, _, _, _, _⟩
  let H := imSub B
  let KH := interSub (imSub B) (preimSub A (imSub B))
  change dimOf H = n - 1 at hH_dim
  change dimOf KH = n - 2 at hKH_dim
  have hKH_le : subLE KH H := fun _ hx => hx.1
  let fSub : Subspace K n → Int := fun W =>
    if cdec (¬ subLE W H ∧ ¬ subLE (interSub W H) KH) then
      qMobiusPuncturedPG q (dimOf W)
    else
      qMobiusSubFormula q (dimOf W)
  let δ : Subspace K n → Int := fun U =>
    if cdec (¬ subLE U H ∧ ¬ subLE (interSub U H) KH) then
      (if (dimOf U - 1) % 2 = 0 then (1 : Int) else -1) *
        ((q : Int) ^ (dimOf U * (dimOf U - 1) / 2 - 1))
    else 0
  have hcond_dim2 : ∀ U : Subspace K n, ¬ subLE U H ∧ ¬ subLE (interSub U H) KH → 2 ≤ dimOf U := by
    rintro U ⟨hUnH, hUHnKH⟩
    have hUH_pos : 1 ≤ dimOf (interSub U H) :=
      Classical.byContradiction fun h0 => by
        have hbot : interSub U H = botSub n := (dimOf_eq_zero_iff _).mp (by omega)
        apply hUHnKH; rw [hbot]; intro x hx; rw [show x = vzero n from hx]; exact KH.zero_mem
    have hUH_lt : dimOf (interSub U H) < dimOf U := by
      have hle : subLE (interSub U H) U := fun _ h => h.1
      have hne : interSub U H ≠ U := fun h => hUnH (fun x hx => (h.symm ▸ hx).2)
      have h1 := dimOf_mono hle
      have h2 : dimOf (interSub U H) ≠ dimOf U := fun h => hne (eq_of_le_of_dim_eq hle h)
      omega
    omega
  have hf_eq_add : ∀ U : Subspace K n, fSub U = qMobiusSubFormula q (dimOf U) + δ U := by
    intro U
    dsimp only [fSub, δ]
    by_cases hcond : ¬ subLE U H ∧ ¬ subLE (interSub U H) KH
    · simp only [cdec_true hcond, ite_true]
      have hd2 := hcond_dim2 U hcond
      have hpos : 1 ≤ dimOf U * (dimOf U - 1) / 2 := by
        cases hdu : dimOf U with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ k' =>
            have hmul2 : 2 ≤ (k' + 2) * (k' + 1) := Nat.mul_le_mul (by omega : 2 ≤ k' + 2) (by omega : 1 ≤ k' + 1)
            change 1 ≤ (k' + 2) * (k' + 1) / 2
            omega
      dsimp only [qMobiusPuncturedPG, qMobiusSubFormula]
      have hsign : (if (dimOf U - 1) % 2 = 0 then (1 : Int) else -1) =
          -(if dimOf U % 2 = 0 then (1 : Int) else -1) := by
        have : dimOf U % 2 = 0 ∨ dimOf U % 2 = 1 := by omega
        rcases this with h | h
        · have h1 : (dimOf U - 1) % 2 = 1 := by omega
          simp [h, h1]
        · have h1 : (dimOf U - 1) % 2 = 0 := by omega
          simp [h, h1]
      rw [hsign]
      have hpow : (q : Int) ^ (dimOf U * (dimOf U - 1) / 2) =
          (q : Int) ^ (dimOf U * (dimOf U - 1) / 2 - 1) * (q : Int) := by
        have heq : dimOf U * (dimOf U - 1) / 2 = (dimOf U * (dimOf U - 1) / 2 - 1) + 1 := by omega
        conv => lhs; rw [heq]
        exact Int.pow_succ _ _
      rw [hpow]
      let s : Int := if dimOf U % 2 = 0 then 1 else -1
      let p : Int := (q : Int) ^ (dimOf U * (dimOf U - 1) / 2 - 1)
      change s * p * ((q : Int) - 1) = s * (p * (q : Int)) + -s * p
      rw [Int.mul_sub, Int.mul_one, Int.neg_mul, Int.mul_assoc]
      omega
    · simp [cdec_false hcond]
  have hleft_f : IsLeftMobiusFrom (fun U V : ABInvSub A B => subLE U.val V.val)
      (finEnumABInv fc A B).elems (abBot A B) (fun W => fSub W.val) := by
    intro W _
    let L_all := (finEnumSubspace fc n).elems
    have hsum_bridge : listSum ((finEnumABInv fc A B).elems.filter (fun Z => cdec (subLE Z.val W.val)))
        (fun Z => fSub Z.val) =
        listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U))) fSub := by
      have hmap_sum : ∀ (L : List (ABInvSub A B)),
          listSum L (fun Z => fSub Z.val) = listSum (L.map Subtype.val) fSub := by
        intro L; induction L with
        | nil => rfl
        | cons a t ih => simp [listSum, ih]
      rw [hmap_sum]
      apply listSum_eq_of_nodup_equiv
      · exact nodup_map_inj ((finEnumABInv fc A B).nodup.filter _) (fun _ _ h => Subtype.ext h)
      · exact (finEnumSubspace fc n).nodup.filter _
      · intro U
        rw [List.mem_map, List.mem_filter, cdec_eq_true]
        constructor
        · rintro ⟨Z, hZ, rfl⟩
          rw [List.mem_filter, cdec_eq_true] at hZ
          exact ⟨(finEnumSubspace fc n).complete Z.val, hZ.2, Z.property⟩
        · rintro ⟨_, hUW, hinv⟩
          refine ⟨⟨U, hinv⟩, ?_, rfl⟩
          rw [List.mem_filter, cdec_eq_true]
          exact ⟨(finEnumABInv fc A B).complete _, hUW⟩
    rw [hsum_bridge]
    by_cases hWcond : ¬ subLE W.val H ∧ ¬ subLE (interSub W.val H) KH
    · have hWd2 : 2 ≤ dimOf W.val := hcond_dim2 W.val hWcond
      have hWne : W ≠ abBot A B := fun h => by
        have hd := congrArg (fun X : ABInvSub A B => dimOf X.val) h
        dsimp only [abBot] at hd; rw [dimOf_bot] at hd; omega
      simp only [cdec_false hWne, Bool.false_eq_true, ite_false]
      have hsplit1 : listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U))) fSub =
          listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U)))
            (fun U => qMobiusSubFormula q (dimOf U)) +
          listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U))) δ := by
        rw [← listSum_add]
        apply listSum_congr; intro U _; exact hf_eq_add U
      rw [hsplit1]
      have hWH_dim : dimOf (interSub W.val H) + 1 = dimOf W.val := by
        have hgr := grassmann_dim W.val H
        have hadd_top : dimOf (addSub W.val H) = n := by
          have hH_le : subLE H (addSub W.val H) := fun x hx => ⟨vzero n, x, W.val.zero_mem, hx, (vzero_add x).symm⟩
          have hne : H ≠ addSub W.val H := fun h => hWcond.1 (fun x hx => h.symm ▸ ⟨x, vzero n, hx, H.zero_mem, (vadd_zero x).symm⟩)
          have h1 := dimOf_mono hH_le
          have h2 : dimOf H ≠ dimOf (addSub W.val H) := fun h => hne (eq_of_le_of_dim_eq hH_le h)
          have h3 := dimOf_le_n (addSub W.val H)
          omega
        rw [hadd_top, hH_dim] at hgr; omega
      have hWKH_dim : dimOf (interSub W.val KH) + 1 = dimOf (interSub W.val H) := by
        have hWKH_eq : interSub W.val KH = interSub (interSub W.val H) KH := by
          apply Subspace.ext; intro x; constructor
          · rintro ⟨hxW, hxKH⟩; exact ⟨⟨hxW, hKH_le x hxKH⟩, hxKH⟩
          · rintro ⟨⟨hxW, _⟩, hxKH⟩; exact ⟨hxW, hxKH⟩
        rw [hWKH_eq]
        have hgr := grassmann_dim (interSub W.val H) KH
        have hadd_H : addSub (interSub W.val H) KH = H := by
          apply eq_of_le_of_dim_eq
          · rintro x ⟨u, k, hu, hk, rfl⟩; exact H.add_mem hu.2 (hKH_le k hk)
          · have hKH_le_add : subLE KH (addSub (interSub W.val H) KH) :=
              fun x hx => ⟨vzero n, x, (interSub W.val H).zero_mem, hx, (vzero_add x).symm⟩
            have hne : KH ≠ addSub (interSub W.val H) KH := fun h =>
              hWcond.2 (fun x hx => h.symm ▸ ⟨x, vzero n, hx, KH.zero_mem, (vadd_zero x).symm⟩)
            have h1 := dimOf_mono hKH_le_add
            have h2 : dimOf KH ≠ dimOf (addSub (interSub W.val H) KH) := fun h => hne (eq_of_le_of_dim_eq hKH_le_add h)
            have h3 := dimOf_mono (show subLE (addSub (interSub W.val H) KH) H from by
              rintro x ⟨u, k, hu, hk, rfl⟩; exact H.add_mem hu.2 (hKH_le k hk))
            omega
        rw [hadd_H, hH_dim, hKH_dim] at hgr; omega
      let L_W := L_all.filter (fun U => cdec (subLE U W.val))
      have hsum_W_all : listSum L_W (fun U => qMobiusSubFormula q (dimOf U)) = 0 := by
        have h := hall_weisner_rota_sum fc (dimOf W.val) W.val rfl
        have hne0 : dimOf W.val ≠ 0 := by omega
        simp [hne0] at h; exact h
      let L_miss := L_all.filter (fun M => cdec (subLE M (interSub W.val H) ∧ ¬ subLE M KH))
      have hsum_I_plus_miss : listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U)))
          (fun U => qMobiusSubFormula q (dimOf U)) +
          listSum L_miss (fun M => qMobiusSubFormula q (dimOf M)) = 0 := by
        have hsp := listSum_filter_add_not L_W (fun U => cdec (IsABInv A B U))
          (fun U => qMobiusSubFormula q (dimOf U))
        rw [hsum_W_all] at hsp
        have hf1 : L_W.filter (fun U => cdec (IsABInv A B U)) =
            L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U)) := by
          dsimp only [L_W]; rw [List.filter_filter]
          apply List.filter_congr; intro U _
          by_cases h1 : subLE U W.val <;> by_cases h2 : IsABInv A B U
          · simp [cdec_true h1, cdec_true h2, cdec_true (And.intro h1 h2)]
          · simp [cdec_true h1, cdec_false h2, cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h2 h.2)]
          · simp [cdec_false h1, cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1)]
          · simp [cdec_false h1, cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1)]
        have hf2 : L_W.filter (fun U => !cdec (IsABInv A B U)) = L_miss := by
          dsimp only [L_W, L_miss]; rw [List.filter_filter]
          apply List.filter_congr; intro U _
          have hc := hchar U
          by_cases h1 : subLE U W.val <;> by_cases h2 : subLE U H <;> by_cases h3 : subLE U KH
          · have hinv : IsABInv A B U := hc.mpr (Or.inr h3)
            simp [cdec_true h1, cdec_true hinv, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => h.2 h3)]
          · have hninv : ¬ IsABInv A B U := fun h => by
              rcases hc.mp h with h' | h'; exact h' h2; exact h3 h'
            have hleWH : subLE U (interSub W.val H) := fun x hx => ⟨h1 x hx, h2 x hx⟩
            simp [cdec_true h1, cdec_false hninv, cdec_true (And.intro hleWH h3)]
          · have hinv : IsABInv A B U := hc.mpr (Or.inl h2)
            simp [cdec_true h1, cdec_true hinv, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => h.2 h3)]
          · have hinv : IsABInv A B U := hc.mpr (Or.inl h2)
            have hnWH : ¬ subLE U (interSub W.val H) := fun h => h2 (fun x hx => (h x hx).2)
            simp [cdec_true h1, cdec_true hinv, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => hnWH h.1)]
          · have hnWH : ¬ subLE U (interSub W.val H) := fun h => h1 (fun x hx => (h x hx).1)
            simp [cdec_false h1, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => hnWH h.1)]
          · have hnWH : ¬ subLE U (interSub W.val H) := fun h => h1 (fun x hx => (h x hx).1)
            simp [cdec_false h1, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => hnWH h.1)]
          · have hnWH : ¬ subLE U (interSub W.val H) := fun h => h1 (fun x hx => (h x hx).1)
            simp [cdec_false h1, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => hnWH h.1)]
          · have hnWH : ¬ subLE U (interSub W.val H) := fun h => h1 (fun x hx => (h x hx).1)
            simp [cdec_false h1, cdec_false (fun h : subLE U (interSub W.val H) ∧ ¬ subLE U KH => hnWH h.1)]
        rw [hf1, hf2] at hsp; exact hsp
      let L_delta := L_all.filter (fun U => cdec (subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH))
      have hdelta_filt : listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U))) δ =
          listSum L_delta δ := by
        rw [listSum_filter_eq_sum_ite, listSum_filter_eq_sum_ite]
        apply listSum_congr; intro U _
        dsimp only [δ]
        by_cases h1 : subLE U W.val <;> by_cases h2 : subLE U H <;> by_cases h3 : subLE (interSub U H) KH
        · simp [cdec_false (fun h : ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h.1 h2)]
        · simp [cdec_false (fun h : ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h.1 h2)]
        · simp [cdec_false (fun h : ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h.2 h3)]
        · have hinv : IsABInv A B U := (hchar U).mpr (Or.inl h2)
          simp [cdec_true (And.intro h1 hinv), cdec_true (And.intro h1 (And.intro h2 h3)),
                cdec_true (And.intro h2 h3)]
        · simp [cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1),
                cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1)]
        · simp [cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1),
                cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1)]
        · simp [cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1),
                cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1)]
        · simp [cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1),
                cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1)]
      rw [hdelta_filt]
      have hdelta_group : listSum L_delta δ =
          listSum L_miss (fun M => listSum (L_delta.filter (fun U => cdec (interSub U H = M))) δ) := by
        apply listSum_fiber_group L_delta L_miss ((finEnumSubspace fc n).nodup.filter _) (fun U => interSub U H)
        intro U hU
        rw [List.mem_filter, cdec_eq_true] at hU
        rw [List.mem_filter, cdec_eq_true]
        refine ⟨(finEnumSubspace fc n).complete _, fun x hx => ⟨hU.2.1 x hx.1, hx.2⟩, hU.2.2.2⟩
      have hdelta_fiber : ∀ M ∈ L_miss,
          listSum (L_delta.filter (fun U => cdec (interSub U H = M))) δ =
          ((q : Int) ^ (dimOf W.val - 2)) * qMobiusSubFormula q (dimOf M) := by
        intro M hM
        rw [List.mem_filter, cdec_eq_true] at hM
        have hM_W : subLE M W.val := fun x hx => (hM.2.1 x hx).1
        have hM_H : subLE M H := fun x hx => (hM.2.1 x hx).2
        have hM_pos : 1 ≤ dimOf M :=
          Classical.byContradiction fun h0 => by
            have hbot : M = botSub n := (dimOf_eq_zero_iff M).mp (by omega)
            apply hM.2.2; rw [hbot]; intro x hx; rw [show x = vzero n from hx]; exact KH.zero_mem
        have hM_le : dimOf M ≤ dimOf W.val - 1 := by
          have := dimOf_mono hM.2.1; omega
        have hflt_eq : L_delta.filter (fun U => cdec (interSub U H = M)) =
            L_all.filter (fun U => cdec (subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M)) := by
          dsimp only [L_delta]; rw [List.filter_filter]
          apply List.filter_congr; intro U _
          by_cases h1 : subLE U W.val <;> by_cases h2 : subLE U H <;> by_cases h3 : interSub U H = M
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h.2.1 h2),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h.2.1 h2)]
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h.2.1 h2),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h.2.1 h2)]
          · have h4 : ¬ subLE (interSub U H) KH := h3.symm ▸ hM.2.2
            simp [cdec_true h3, cdec_true (And.intro h1 (And.intro h2 h4)), cdec_true (And.intro h1 (And.intro h2 h3))]
          · simp [cdec_false h3, cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h3 h.2.2)]
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
          · simp [cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ ¬ subLE (interSub U H) KH => h1 h.1),
                  cdec_false (fun h : subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M => h1 h.1)]
        rw [hflt_eq]
        have hconst : listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M))) δ =
            listSum (L_all.filter (fun U => cdec (subLE U W.val ∧ ¬ subLE U H ∧ interSub U H = M)))
              (fun _ => (if dimOf M % 2 = 0 then (1 : Int) else -1) *
                ((q : Int) ^ ((dimOf M + 1) * dimOf M / 2 - 1))) := by
          apply listSum_congr; intro U hU
          rw [List.mem_filter, cdec_eq_true] at hU
          have hUnH := hU.2.2.1
          have hUH := hU.2.2.2
          have hUHnKH : ¬ subLE (interSub U H) KH := hUH.symm ▸ hM.2.2
          have hdimU : dimOf U = dimOf M + 1 := by
            have hgr := grassmann_dim U H
            have hadd_n : dimOf (addSub U H) = n := by
              have hH_le : subLE H (addSub U H) := fun x hx => ⟨vzero n, x, U.zero_mem, hx, (vzero_add x).symm⟩
              have hne : H ≠ addSub U H := fun h => hUnH (fun x hx => h.symm ▸ ⟨x, vzero n, hx, H.zero_mem, (vadd_zero x).symm⟩)
              have h1 := dimOf_mono hH_le
              have h2 : dimOf H ≠ dimOf (addSub U H) := fun h => hne (eq_of_le_of_dim_eq hH_le h)
              have h3 := dimOf_le_n (addSub U H)
              omega
            rw [hUH, hadd_n, hH_dim] at hgr; omega
          dsimp only [δ]
          simp only [cdec_true (And.intro hUnH hUHnKH), ite_true, hdimU, Nat.add_sub_cancel]
        rw [hconst, listSum_const, fiber_count_outside_hyperplane fc W.val H M hWcond.1 hM_W hM_H hWH_dim]
        have hpow_nat : ((q ^ (dimOf W.val - 1 - dimOf M) : Nat) : Int) = (q : Int) ^ (dimOf W.val - 1 - dimOf M) :=
          Int.natCast_pow q _
        rw [hpow_nat]
        have hch_ge1 : 1 ≤ (dimOf M + 1) * dimOf M / 2 := by
          rw [choose2_succ]; omega
        have hexp : dimOf W.val - 1 - dimOf M + ((dimOf M + 1) * dimOf M / 2 - 1) =
            (dimOf W.val - 2) + dimOf M * (dimOf M - 1) / 2 := by
          rw [choose2_succ]; omega
        dsimp only [qMobiusSubFormula]
        rw [Int.mul_left_comm (a := (q : Int) ^ (dimOf W.val - 1 - dimOf M)), ← Int.pow_add, hexp,
            Int.pow_add, Int.mul_left_comm]
      rw [hdelta_group, listSum_congr L_miss _ _ hdelta_fiber, listSum_mul_const]
      have hmiss_val : listSum L_miss (fun M => qMobiusSubFormula q (dimOf M)) =
          if dimOf W.val = 2 then -1 else 0 := by
        let L_WH := L_all.filter (fun M => cdec (subLE M (interSub W.val H)))
        have hsp := listSum_filter_add_not L_WH (fun M => cdec (subLE M KH))
          (fun M => qMobiusSubFormula q (dimOf M))
        have hsum_WH : listSum L_WH (fun M => qMobiusSubFormula q (dimOf M)) = 0 := by
          have h := hall_weisner_rota_sum fc (dimOf (interSub W.val H)) (interSub W.val H) rfl
          have hne0 : dimOf (interSub W.val H) ≠ 0 := by omega
          simp [hne0] at h; exact h
        have hflt_KH : L_WH.filter (fun M => cdec (subLE M KH)) =
            L_all.filter (fun M => cdec (subLE M (interSub W.val KH))) := by
          dsimp only [L_WH]; rw [List.filter_filter]
          apply List.filter_congr; intro M _
          by_cases h1 : subLE M (interSub W.val H) <;> by_cases h2 : subLE M KH
          · have h3 : subLE M (interSub W.val KH) := fun x hx => ⟨(h1 x hx).1, h2 x hx⟩
            simp [cdec_true h1, cdec_true h2, cdec_true h3]
          · have h3 : ¬ subLE M (interSub W.val KH) := fun h => h2 (fun x hx => (h x hx).2)
            simp [cdec_true h1, cdec_false h2, cdec_false h3]
          · have h3 : ¬ subLE M (interSub W.val KH) := fun h => h1 (fun x hx => ⟨(h x hx).1, hKH_le x (h x hx).2⟩)
            simp [cdec_false h1, cdec_false h3]
          · have h3 : ¬ subLE M (interSub W.val KH) := fun h => h2 (fun x hx => (h x hx).2)
            simp [cdec_false h1, cdec_false h3]
        have hflt_nKH : L_WH.filter (fun M => !cdec (subLE M KH)) = L_miss := by
          dsimp only [L_WH, L_miss]; rw [List.filter_filter]
          apply List.filter_congr; intro M _
          by_cases h1 : subLE M (interSub W.val H) <;> by_cases h2 : subLE M KH
          · simp [cdec_true h1, cdec_true h2, cdec_false (fun h : subLE M (interSub W.val H) ∧ ¬ subLE M KH => h.2 h2)]
          · simp [cdec_true h1, cdec_false h2, cdec_true (And.intro h1 h2)]
          · simp [cdec_false h1, cdec_false (fun h : subLE M (interSub W.val H) ∧ ¬ subLE M KH => h1 h.1)]
          · simp [cdec_false h1, cdec_false (fun h : subLE M (interSub W.val H) ∧ ¬ subLE M KH => h1 h.1)]
        rw [hsum_WH, hflt_KH, hflt_nKH] at hsp
        have hsum_WKH := hall_weisner_rota_sum fc (dimOf (interSub W.val KH)) (interSub W.val KH) rfl
        rw [hsum_WKH] at hsp
        by_cases hd2 : dimOf W.val = 2
        · have h0 : dimOf (interSub W.val KH) = 0 := by omega
          simp [hd2, h0] at hsp ⊢; omega
        · have hne0 : dimOf (interSub W.val KH) ≠ 0 := by omega
          simp [hd2, hne0] at hsp ⊢; omega
      rw [hmiss_val] at hsum_I_plus_miss ⊢
      by_cases hd2 : dimOf W.val = 2
      · simp [hd2] at hsum_I_plus_miss ⊢; omega
      · simp [hd2] at hsum_I_plus_miss ⊢; omega
    · have hall_in : ∀ U : Subspace K n, subLE U W.val → IsABInv A B U ∧
          ¬ (¬ subLE U H ∧ ¬ subLE (interSub U H) KH) := by
        intro U hUW
        have hW_case : subLE W.val KH ∨ (¬ subLE W.val H ∧ subLE (interSub W.val H) KH) := by
          rcases (hchar W.val).mp W.property with hWnH | hWKH
          · refine Or.inr ⟨hWnH, Classical.byContradiction fun h => hWcond ⟨hWnH, h⟩⟩
          · exact Or.inl hWKH
        rcases hW_case with hWKH | ⟨_, hWH_KH⟩
        · have hUKH : subLE U KH := fun x hx => hWKH x (hUW x hx)
          have hUH : subLE U H := fun x hx => hKH_le x (hUKH x hx)
          exact ⟨(hchar U).mpr (Or.inr hUKH), fun h => h.1 hUH⟩
        · have hUH_KH : subLE (interSub U H) KH := fun x hx => hWH_KH x ⟨hUW x hx.1, hx.2⟩
          by_cases hUH : subLE U H
          · have hUKH : subLE U KH := fun x hx => hUH_KH x ⟨hx, hUH x hx⟩
            exact ⟨(hchar U).mpr (Or.inr hUKH), fun h => h.1 hUH⟩
          · exact ⟨(hchar U).mpr (Or.inl hUH), fun h => h.2 hUH_KH⟩
      have hflt_eq : L_all.filter (fun U => cdec (subLE U W.val ∧ IsABInv A B U)) =
          L_all.filter (fun U => cdec (subLE U W.val)) := by
        apply List.filter_congr; intro U _
        by_cases h1 : subLE U W.val
        · simp [cdec_true h1, cdec_true (And.intro h1 (hall_in U h1).1)]
        · simp [cdec_false h1, cdec_false (fun h : subLE U W.val ∧ IsABInv A B U => h1 h.1)]
      rw [hflt_eq]
      have hcongr : listSum (L_all.filter (fun U => cdec (subLE U W.val))) fSub =
          listSum (L_all.filter (fun U => cdec (subLE U W.val))) (fun U => qMobiusSubFormula q (dimOf U)) := by
        apply listSum_congr; intro U hU
        rw [List.mem_filter, cdec_eq_true] at hU
        dsimp only [fSub]
        simp [cdec_false (hall_in U hU.2).2]
      rw [hcongr, hall_weisner_rota_sum fc (dimOf W.val) W.val rfl]
      by_cases h0 : dimOf W.val = 0
      · have hbot : W = abBot A B := Subtype.ext ((dimOf_eq_zero_iff W.val).mp h0)
        simp [h0, cdec_true hbot]
      · have hne : W ≠ abBot A B := fun h => h0 (by rw [h]; exact dimOf_bot n)
        simp [h0, cdec_false hne]
  have hleft_mob := mobiusOfRank_isLeftMobius
    (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
    (finEnumABInv fc A B).elems (finEnumABInv fc A B).nodup
    (abBot A B) ((finEnumABInv fc A B).complete _)
    (fun X x hx => by rw [show x = vzero n from hx]; exact X.val.zero_mem)
    (fun _ _ h => h)
    (fun X Y hle hne => by
      have hd := dimOf_mono hle
      have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
      omega)
  have hall_eq : ∀ W : ABInvSub A B, mobiusABInv fc A B (abBot A B) W = fSub W.val := fun W =>
    leftMobius_unique (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
      (finEnumABInv fc A B).elems (finEnumABInv fc A B).nodup (abBot A B)
      (fun _ _ h => h)
      (fun X Y hle hne => by
        have hd := dimOf_mono hle
        have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
        omega)
      _ _ hleft_mob hleft_f W ((finEnumABInv fc A B).complete W)
  have htop_val : mobiusABInv fc A B (abBot A B) (abTop A B) = qMobiusPuncturedPG q n := by
    rw [hall_eq (abTop A B)]
    dsimp only [fSub, abTop]
    have h1 : ¬ subLE (topSub n) H := fun h => by have := dimOf_mono h; rw [dimOf_top] at this; omega
    have h2 : ¬ subLE (interSub (topSub n) H) KH := fun h => by
      have heq : interSub (topSub n) H = H := by
        apply Subspace.ext; intro x; constructor
        · exact fun hx => hx.2
        · exact fun hx => ⟨trivial, hx⟩
      rw [heq] at h; have := dimOf_mono h; omega
    simp only [cdec_true (And.intro h1 h2), ite_true, dimOf_top]
  exact ⟨KH, hKH_le, hKH_dim, hchar, hall_eq, htop_val⟩

-- ============================================================================
-- SECTION 7: SINGLE-INPUT POLYNOMIAL DIVISIBILITY ISO & MÖBIUS q - 1 (THEOREM 6)
-- ============================================================================

/-- Divisibility of polynomials in `K[t]` (modulo trailing zeros via `polyTrim`). -/
def polyDiv (g f : Poly K) : Prop :=
  ∃ q : Poly K, polyTrim (polyMul g q) = polyTrim f

/-- Monic polynomials of degree `< n` over `K`. -/
abbrev MonicPolyLt (K : Type) [Field K] (n : Nat) :=
  { p : Poly K // ∃ d, d < n ∧ IsMonicDeg p d }

/-- Degree of a monic polynomial `p ∈ MonicPolyLt K n`. -/
def monicDeg {n : Nat} (p : MonicPolyLt K n) : Nat := p.val.length - 1

theorem monicDeg_spec {n : Nat} (p : MonicPolyLt K n) :
    monicDeg p < n ∧ IsMonicDeg p.val (monicDeg p) := by
  rcases p.property with ⟨d, hd, hmon⟩
  have hdeq : monicDeg p = d := by
    unfold monicDeg; rw [hmon.1]; omega
  rw [hdeq]; exact ⟨hd, hmon⟩

theorem polyMul_comm_trim (a b : Poly K) :
    polyTrim (polyMul a b) = polyTrim (polyMul b a) := by
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyMul, polyCoeff_polyMul]
  have hrev_sum : ∀ (m : Nat) (f : Fin m → K),
      finSum f = finSum (fun j : Fin m => f ⟨m - 1 - j.val, by have := j.isLt; omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      rw [finSum_succ, finSum_succ_head]
      rw [fadd_comm]
      congr 1
      rw [ih (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
      apply finSum_congr; intro j; congr 1
      exact Fin.ext (show m - 1 - j.val = m + 1 - 1 - (j.val + 1) by omega)
  rw [hrev_sum (i + 1)]
  apply finSum_congr; intro j
  dsimp only
  have h1 : i + 1 - 1 - j.val = i - j.val := by omega
  have h2 : i - (i - j.val) = j.val := by have := j.isLt; omega
  rw [h1, h2, fmul_comm]

theorem finSum_pad {k m : Nat} (hkm : k ≤ m) (g : Fin m → K)
    (hg : ∀ t : Fin m, k ≤ t.val → g t = fzero) :
    finSum (fun t : Fin k => g ⟨t.val, by have := t.isLt; omega⟩) = finSum g := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ihm =>
    by_cases hk : k = m + 1
    · subst hk; rfl
    · rw [finSum_succ, hg ⟨m, Nat.lt_succ_self m⟩ (show k ≤ m by omega), fadd_zero]
      exact ihm (by omega) (fun t => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (fun t ht => hg _ ht)

theorem polyMul_assoc_trim (a b c : Poly K) :
    polyTrim (polyMul (polyMul a b) c) = polyTrim (polyMul a (polyMul b c)) := by
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyMul, polyCoeff_polyMul]
  have hl : finSum (fun j : Fin (i + 1) => fmul (polyCoeff (polyMul a b) j.val) (polyCoeff c (i - j.val))) =
      finSum (fun u : Fin (i + 1) => finSum (fun v : Fin (i + 1) =>
        if u.val + v.val ≤ i then fmul (fmul (polyCoeff a u.val) (polyCoeff b v.val)) (polyCoeff c (i - u.val - v.val)) else fzero)) := by
    have hstep : ∀ j : Fin (i + 1),
        fmul (polyCoeff (polyMul a b) j.val) (polyCoeff c (i - j.val)) =
        finSum (fun u : Fin (i + 1) =>
          if u.val ≤ j.val then fmul (fmul (polyCoeff a u.val) (polyCoeff b (j.val - u.val))) (polyCoeff c (i - j.val)) else fzero) := by
      intro j
      rw [polyCoeff_polyMul, ← finSum_mul_right]
      rw [← finSum_pad (k := j.val + 1) (m := i + 1) (by have := j.isLt; omega)
        (fun u : Fin (i + 1) => if u.val ≤ j.val then fmul (fmul (polyCoeff a u.val) (polyCoeff b (j.val - u.val))) (polyCoeff c (i - j.val)) else fzero)
        (fun t ht => by simp [show ¬ t.val ≤ j.val by omega])]
      apply finSum_congr; intro u
      have hu : u.val ≤ j.val := by have := u.isLt; omega
      simp [hu]
    rw [finSum_congr hstep, finSum_comm]
    apply finSum_congr; intro u
    have hre : ∀ (m : Nat) (k : Nat) (hk : k ≤ m) (f : Nat → K),
        finSum (fun j : Fin m => if k ≤ j.val then f (j.val - k) else fzero) =
        finSum (fun v : Fin m => if k + v.val < m then f v.val else fzero) := by
      intro m; induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro k hk f
        by_cases hkm : k = m + 1
        · subst hkm
          have h1 : finSum (fun j : Fin (m + 1) => if m + 1 ≤ j.val then f (j.val - (m + 1)) else fzero) = fzero := by
            rw [finSum_congr (g := fun _ => fzero) (fun j => by have := j.isLt; simp [show ¬ m + 1 ≤ j.val by omega]), finSum_zero]
          have h2 : finSum (fun v : Fin (m + 1) => if m + 1 + v.val < m + 1 then f v.val else fzero) = fzero := by
            rw [finSum_congr (g := fun _ => fzero) (fun v => by simp [show ¬ m + 1 + v.val < m + 1 by omega]), finSum_zero]
          rw [h1, h2]
        · rw [finSum_succ]
          have hstep1 : finSum (fun j : Fin m => if k ≤ j.val then f (j.val - k) else fzero) =
              finSum (fun v : Fin m => if k + v.val < m then f v.val else fzero) := ihm k (by omega) f
          rw [hstep1]
          have hlast_l : (if k ≤ m then f (m - k) else fzero) = f (m - k) := by simp [show k ≤ m by omega]
          rw [hlast_l]
          have hdiff : ∀ v : Fin (m + 1),
              (if k + v.val < m + 1 then f v.val else fzero) =
              fadd (if k + v.val < m then f v.val else fzero) (if v = ⟨m - k, by omega⟩ then f (m - k) else fzero) := by
            intro v
            by_cases hlt : k + v.val < m
            · have hne : v ≠ ⟨m - k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              simp [hlt, show k + v.val < m + 1 by omega, hne, fadd_zero]
            · by_cases heq : k + v.val = m
              · have hveq : v = ⟨m - k, by omega⟩ := Fin.ext (show v.val = m - k by omega)
                have hv_lt : k + v.val < m + 1 := by omega
                have hvv : v.val = m - k := by omega
                have h1 : (if k + v.val < m + 1 then f v.val else fzero) = f (m - k) := by
                  split
                  · exact congrArg f hvv
                  · omega
                have h2 : (if k + v.val < m then f v.val else fzero) = fzero := by
                  split
                  · next h' => exact False.elim (hlt h')
                  · rfl
                have h3 : (if v = ⟨m - k, by omega⟩ then f (m - k) else fzero) = f (m - k) := by
                  split
                  · rfl
                  · next h' => exact False.elim (h' hveq)
                rw [h1, h2, h3, fzero_add]
              · have hne : v ≠ ⟨m - k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                simp [hlt, show ¬ k + v.val < m + 1 by omega, hne, fadd_zero]
          rw [finSum_congr hdiff, finSum_add, finSum_single]
          congr 1
          rw [finSum_succ]
          have hzero : (if k + m < m then f m else fzero) = fzero := by simp [show ¬ k + m < m by omega]
          rw [hzero, fadd_zero]
    have hre_app := hre (i + 1) u.val (by have := u.isLt; omega)
      (fun v => fmul (fmul (polyCoeff a u.val) (polyCoeff b v)) (polyCoeff c (i - (u.val + v))))
    have hl' : finSum (fun j : Fin (i + 1) =>
        if u.val ≤ j.val then fmul (fmul (polyCoeff a u.val) (polyCoeff b (j.val - u.val))) (polyCoeff c (i - j.val)) else fzero) =
        finSum (fun j : Fin (i + 1) =>
        if u.val ≤ j.val then fmul (fmul (polyCoeff a u.val) (polyCoeff b (j.val - u.val))) (polyCoeff c (i - (u.val + (j.val - u.val)))) else fzero) := by
      apply finSum_congr; intro j; by_cases h : u.val ≤ j.val
      · simp only [h, ite_true, Nat.add_sub_cancel' h]
      · simp [h]
    rw [hl', hre_app]
    apply finSum_congr; intro v
    by_cases h : u.val + v.val ≤ i
    · have hlt : u.val + v.val < i + 1 := by omega
      simp only [h, hlt, ite_true, Nat.sub_add_eq]
    · have hnlt : ¬ u.val + v.val < i + 1 := by omega
      simp [h, hnlt]
  have hr : finSum (fun u : Fin (i + 1) => fmul (polyCoeff a u.val) (polyCoeff (polyMul b c) (i - u.val))) =
      finSum (fun u : Fin (i + 1) => finSum (fun v : Fin (i + 1) =>
        if u.val + v.val ≤ i then fmul (fmul (polyCoeff a u.val) (polyCoeff b v.val)) (polyCoeff c (i - u.val - v.val)) else fzero)) := by
    apply finSum_congr; intro u
    rw [polyCoeff_polyMul, ← finSum_mul_left]
    rw [← finSum_pad (k := i - u.val + 1) (m := i + 1) (by have := u.isLt; omega)
      (fun v : Fin (i + 1) => if u.val + v.val ≤ i then fmul (fmul (polyCoeff a u.val) (polyCoeff b v.val)) (polyCoeff c (i - u.val - v.val)) else fzero)
      (fun t ht => by have := u.isLt; simp [show ¬ u.val + t.val ≤ i by omega])]
    apply finSum_congr; intro v
    have hv : u.val + v.val ≤ i := by have := u.isLt; have := v.isLt; omega
    simp only [hv, ite_true, fmul_assoc]
  rw [hl, hr]

theorem polyMul_trim_left (a b : Poly K) :
    polyTrim (polyMul (polyTrim a) b) = polyTrim (polyMul a b) := by
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyMul, polyCoeff_polyMul]
  apply finSum_congr; intro j; rw [polyCoeff_polyTrim]

theorem polyMul_trim_right (a b : Poly K) :
    polyTrim (polyMul a (polyTrim b)) = polyTrim (polyMul a b) := by
  rw [polyMul_comm_trim, polyMul_trim_left, polyMul_comm_trim]

theorem polyMul_add_trim (a b c : Poly K) :
    polyTrim (polyMul a (polyAdd b c)) = polyTrim (polyAdd (polyMul a b) (polyMul a c)) := by
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyAdd, polyCoeff_polyMul, polyCoeff_polyMul, polyCoeff_polyMul, ← finSum_add]
  apply finSum_congr; intro j; rw [polyCoeff_polyAdd, fmul_add]

theorem polyMul_one_trim (a : Poly K) : polyTrim (polyMul a [fone]) = polyTrim a := by
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyMul]
  have hsingle : ∀ j : Fin (i + 1),
      fmul (polyCoeff a j.val) (polyCoeff [fone] (i - j.val)) =
      if j = ⟨i, Nat.lt_succ_self i⟩ then polyCoeff a i else fzero := by
    intro j; by_cases hj : j = ⟨i, Nat.lt_succ_self i⟩
    · subst hj; simp [polyCoeff, fmul_one]
    · have hgt : 1 ≤ i - j.val := by have := j.isLt; have : j.val ≠ i := fun h => hj (Fin.ext h); omega
      have hc0 : polyCoeff ([fone] : Poly K) (i - j.val) = fzero := polyCoeff_ge_length (by simp; omega)
      simp [hj, hc0, fmul_zero]
  rw [finSum_congr hsingle, finSum_single]

theorem polyDiv_refl (a : Poly K) : polyDiv a a :=
  ⟨[fone], polyMul_one_trim a⟩

theorem polyDiv_trans {a b c : Poly K} (hab : polyDiv a b) (hbc : polyDiv b c) :
    polyDiv a c := by
  rcases hab with ⟨q1, hq1⟩
  rcases hbc with ⟨q2, hq2⟩
  refine ⟨polyMul q1 q2, ?_⟩
  rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul a q1), hq1, polyMul_trim_left, hq2]

theorem polyDiv_one (a : Poly K) : polyDiv ([fone] : Poly K) a :=
  ⟨a, by rw [polyMul_comm_trim, polyMul_one_trim]⟩

theorem polyDiv_add {d a b : Poly K} (ha : polyDiv d a) (hb : polyDiv d b) :
    polyDiv d (polyAdd a b) := by
  rcases ha with ⟨q1, hq1⟩; rcases hb with ⟨q2, hq2⟩
  refine ⟨polyAdd q1 q2, ?_⟩
  apply polyTrim_eq_of_coeff; intro i
  rw [polyCoeff_polyMul, polyCoeff_polyAdd]
  have h1 : polyCoeff a i = polyCoeff (polyMul d q1) i := by
    rw [← polyCoeff_polyTrim a, ← hq1, polyCoeff_polyTrim]
  have h2 : polyCoeff b i = polyCoeff (polyMul d q2) i := by
    rw [← polyCoeff_polyTrim b, ← hq2, polyCoeff_polyTrim]
  rw [h1, h2, polyCoeff_polyMul, polyCoeff_polyMul, ← finSum_add]
  apply finSum_congr; intro j; rw [polyCoeff_polyAdd, fmul_add]

theorem polyDiv_mul_right {d a : Poly K} (b : Poly K) (h : polyDiv d a) :
    polyDiv d (polyMul a b) := by
  rcases h with ⟨q, hq⟩
  refine ⟨polyMul q b, ?_⟩
  rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul d q), hq, polyMul_trim_left]

theorem polyCoeff_nil (k : Nat) : polyCoeff ([] : Poly K) k = fzero :=
  polyCoeff_ge_length (by simp)

theorem polyTrim_eq_nil_of_coeff {p : Poly K} (h : ∀ i, polyCoeff p i = fzero) :
    polyTrim p = [] :=
  polyTrim_eq_of_coeff (q := []) (fun i => (h i).trans (polyCoeff_nil i).symm)

theorem polyMul_lead_of_monic {g q : Poly K} {dg : Nat} (hg : IsMonicDeg g dg)
    (cq : K) (hlast_q : q.getLast? = some cq) :
    polyCoeff (polyMul g q) (dg + (q.length - 1)) = cq := by
  have hq_pos : 1 ≤ q.length := by cases q; cases hlast_q; simp
  rw [polyCoeff_polyMul]
  have hs : ∀ j : Fin (dg + (q.length - 1) + 1),
      fmul (polyCoeff g j.val) (polyCoeff q (dg + (q.length - 1) - j.val)) =
      if j = ⟨dg, by omega⟩ then cq else fzero := by
    intro j; by_cases hj : j = ⟨dg, by omega⟩
    · subst hj
      have hg1 : polyCoeff g dg = fone := by
        have := polyCoeff_last hg.2; rw [hg.1, Nat.add_sub_cancel] at this; exact this
      have hq1 : polyCoeff q (dg + (q.length - 1) - dg) = cq := by
        rw [Nat.add_sub_cancel_left]; exact polyCoeff_last hlast_q
      simp only [ite_true, hg1, hq1, fone_mul]
    · simp only [hj, ite_false]
      have hne : j.val ≠ dg := fun h => hj (Fin.ext h)
      by_cases hgt : dg < j.val
      · rw [polyCoeff_ge_length (by rw [hg.1]; omega), fzero_mul]
      · have hge : q.length ≤ dg + (q.length - 1) - j.val := by omega
        rw [polyCoeff_ge_length hge, fmul_zero]
  rw [finSum_congr hs, finSum_single]

/-- Exact quotient of two monic polynomials: if `g | f` with `g` monic deg `dg` and `f` monic deg `df`,
    then `dg ≤ df` and there is a monic `q` of degree `df - dg` with `polyTrim (polyMul g q) = f`. -/
theorem polyDiv_monic_quotient {g f : Poly K} {dg df : Nat}
    (hg : IsMonicDeg g dg) (hf : IsMonicDeg f df) (hdiv : polyDiv g f) :
    dg ≤ df ∧ ∃ q : Poly K, IsMonicDeg q (df - dg) ∧ polyTrim (polyMul g q) = f := by
  rcases hdiv with ⟨q0, hq0⟩
  rw [polyTrim_of_monic hf] at hq0
  let q := polyTrim q0
  have hgq : polyTrim (polyMul g q) = f := by rw [polyMul_trim_right, hq0]
  rcases polyTrim_last_ne_zero q0 with hnil | ⟨cq, hcq, hlast_q⟩
  · exfalso
    have h0 : polyTrim (polyMul g q) = [] := by
      dsimp only [q]; rw [hnil]
      apply polyTrim_eq_nil_of_coeff; intro i; rw [polyCoeff_polyMul]
      have hz : ∀ j : Fin (i + 1), fmul (polyCoeff g j.val) (polyCoeff ([] : Poly K) (i - j.val)) = fzero :=
        fun j => by rw [polyCoeff_nil, fmul_zero]
      rw [finSum_congr hz, finSum_zero]
    rw [h0] at hgq
    have hlen := hf.1; rw [← hgq] at hlen; simp at hlen
  · have hq_pos : 1 ≤ q.length := by
      cases hq : q with
      | nil => dsimp only [q] at hq; rw [hq] at hlast_q; cases hlast_q
      | cons _ _ => simp
    let dq := q.length - 1
    have hlead : polyCoeff (polyMul g q) (dg + dq) = cq :=
      polyMul_lead_of_monic hg cq hlast_q
    have hgt_zero : ∀ i, dg + dq < i → polyCoeff (polyMul g q) i = fzero := by
      intro i hi; rw [polyCoeff_polyMul]
      have hz : ∀ j : Fin (i + 1), fmul (polyCoeff g j.val) (polyCoeff q (i - j.val)) = fzero := by
        intro j; by_cases hle : j.val ≤ dg
        · have hge : q.length ≤ i - j.val := by omega
          rw [polyCoeff_ge_length hge, fmul_zero]
        · rw [polyCoeff_ge_length (by rw [hg.1]; omega), fzero_mul]
      rw [finSum_congr hz, finSum_zero]
    have hlen_f : f.length = dg + dq + 1 := by
      rw [← hgq]
      apply Nat.le_antisymm
      · exact Classical.byContradiction fun hgt => by
          rcases polyTrim_last_ne_zero (polyMul g q) with hnil | ⟨c, hc, hlast⟩
          · rw [hnil] at hgt; simp at hgt
          · have hc1 := polyCoeff_last hlast
            rw [polyCoeff_polyTrim, hgt_zero _ (by omega)] at hc1
            exact hc hc1.symm
      · exact Classical.byContradiction fun hlt => by
          have h0 : polyCoeff (polyTrim (polyMul g q)) (dg + dq) = fzero := polyCoeff_ge_length (by omega)
          rw [polyCoeff_polyTrim, hlead] at h0
          exact hcq h0
    have hdeg_eq : df = dg + dq := by have := hf.1; omega
    have hcq1 : cq = fone := by
      have h1 := polyCoeff_last hf.2
      rw [hf.1, Nat.add_sub_cancel, ← hgq, polyCoeff_polyTrim, hdeg_eq, hlead] at h1
      exact h1
    refine ⟨by omega, q, ⟨by omega, hcq1 ▸ hlast_q⟩, hgq⟩

theorem polyDiv_monic_antisymm {g f : Poly K} {dg df : Nat}
    (hg : IsMonicDeg g dg) (hf : IsMonicDeg f df)
    (h1 : polyDiv g f) (h2 : polyDiv f g) : g = f := by
  rcases polyDiv_monic_quotient hg hf h1 with ⟨hle1, q, hq, hgq⟩
  rcases polyDiv_monic_quotient hf hg h2 with ⟨hle2, _, _, _⟩
  have hq0 : IsMonicDeg q 0 := by
    have : df - dg = 0 := by omega
    rw [this] at hq; exact hq
  have hq_one : q = [fone] := by
    cases q with
    | nil => simp [IsMonicDeg] at hq0
    | cons a t =>
      cases t with
      | nil => have hl := hq0.2; simp at hl; subst hl; rfl
      | cons _ _ => simp [IsMonicDeg] at hq0
  rw [hq_one, polyMul_one_trim, polyTrim_of_monic hg] at hgq
  exact hgq

theorem polyDiv_monic_strict_deg {g f : Poly K} {dg df : Nat}
    (hg : IsMonicDeg g dg) (hf : IsMonicDeg f df)
    (hdiv : polyDiv g f) (hne : g ≠ f) : dg < df := by
  rcases polyDiv_monic_quotient hg hf hdiv with ⟨hle, q, hq, hgq⟩
  exact Classical.byContradiction fun hnot => by
    have hq0 : IsMonicDeg q 0 := by
      have : df - dg = 0 := by omega
      rw [this] at hq; exact hq
    have hq_one : q = [fone] := by
      cases q with
      | nil => simp [IsMonicDeg] at hq0
      | cons a t =>
        cases t with
        | nil => have hl := hq0.2; simp at hl; subst hl; rfl
        | cons _ _ => simp [IsMonicDeg] at hq0
    rw [hq_one, polyMul_one_trim, polyTrim_of_monic hg] at hgq
    exact hne hgq

/-- Cancellation of a monic left factor in `K[t]` (modulo `polyTrim`). -/
theorem polyMul_monic_cancel_trim {e p q : Poly K} {de : Nat} (he : IsMonicDeg e de)
    (heq : polyTrim (polyMul e p) = polyTrim (polyMul e q)) :
    polyTrim p = polyTrim q := by
  let diff := polyTrim (polySub p q)
  have hdiff0 : diff = [] := by
    rcases polyTrim_last_ne_zero (polySub p q) with hnil | ⟨cd, hcd, hlast⟩
    · exact hnil
    · exfalso
      have hlead : polyCoeff (polyMul e diff) (de + (diff.length - 1)) = cd :=
        polyMul_lead_of_monic he cd hlast
      have h0 : polyCoeff (polyMul e diff) (de + (diff.length - 1)) = fzero := by
        rw [polyCoeff_polyMul]
        have hc' : ∀ j : Fin (de + (diff.length - 1) + 1),
            fmul (polyCoeff e j.val) (polyCoeff diff (de + (diff.length - 1) - j.val)) =
            fadd (fmul (polyCoeff e j.val) (polyCoeff p (de + (diff.length - 1) - j.val)))
                 (fneg (fmul (polyCoeff e j.val) (polyCoeff q (de + (diff.length - 1) - j.val)))) := by
          intro j; dsimp only [diff, polySub]
          rw [polyCoeff_polyTrim, polyCoeff_polyAdd, polyCoeff_polyNeg, fmul_add, fmul_neg]
        rw [finSum_congr hc', finSum_add, finSum_neg, ← polyCoeff_polyMul, ← polyCoeff_polyMul]
        have heqc : polyCoeff (polyMul e p) (de + (diff.length - 1)) =
            polyCoeff (polyMul e q) (de + (diff.length - 1)) := by
          rw [← polyCoeff_polyTrim (polyMul e p), heq, polyCoeff_polyTrim]
        rw [heqc, fadd_neg]
      rw [hlead] at h0; exact hcd h0
  apply polyTrim_eq_of_coeff; intro i
  have h0 : polyCoeff diff i = fzero := by rw [hdiff0]; rfl
  dsimp only [diff, polySub] at h0
  rw [polyCoeff_polyTrim, polyCoeff_polyAdd, polyCoeff_polyNeg] at h0
  have := congrArg (fun z => fadd z (polyCoeff q i)) h0
  rw [fadd_assoc, fneg_add, fadd_zero, fzero_add] at this
  exact this

theorem polyMul_monic_cancel_left {g q₁ q₂ : Poly K} {dg dq : Nat}
    (hg : IsMonicDeg g dg) (hq1 : IsMonicDeg q₁ dq) (hq2 : IsMonicDeg q₂ dq)
    (heq : polyTrim (polyMul g q₁) = polyTrim (polyMul g q₂)) : q₁ = q₂ := by
  have h := polyMul_monic_cancel_trim hg heq
  rw [polyTrim_of_monic hq1, polyTrim_of_monic hq2] at h; exact h

theorem polyDiv_cancel_monic {e p q : Poly K} {de : Nat} (he : IsMonicDeg e de)
    (hdiv : polyDiv (polyMul e p) (polyMul e q)) : polyDiv p q := by
  rcases hdiv with ⟨w, hw⟩
  exact ⟨w, polyMul_monic_cancel_trim he (by rw [← polyMul_assoc_trim, hw])⟩

/-- Polynomial Bézout GCD: for any monic `a, b`, there exist a monic `g` and `u, v` with
    `g | a`, `g | b`, and `a*u + b*v = g` (up to `polyTrim`). -/
theorem poly_bezout_gcd :
    ∀ (N : Nat) (a b : Poly K) (da db : Nat), da + db ≤ N →
      IsMonicDeg a da → IsMonicDeg b db →
      ∃ (g : Poly K) (dg : Nat) (u v : Poly K),
        IsMonicDeg g dg ∧ polyDiv g a ∧ polyDiv g b ∧
        polyTrim (polyAdd (polyMul a u) (polyMul b v)) = g := by
  intro N; induction N with
  | zero =>
    intro a b da db hN ha hb
    have hda : da = 0 := by omega
    have hdb : db = 0 := by omega
    subst hda; subst hdb
    have ha1 : a = [fone] := by
      cases a with
      | nil => simp [IsMonicDeg] at ha
      | cons x t => cases t with
        | nil => have := ha.2; simp at this; subst this; rfl
        | cons _ _ => simp [IsMonicDeg] at ha
    subst ha1
    refine ⟨[fone], 0, [fone], [], ⟨rfl, rfl⟩, polyDiv_refl _, polyDiv_one _, ?_⟩
    rw [← polyTrim_of_monic (d := 0) (p := ([fone] : Poly K)) ⟨rfl, rfl⟩]
    apply polyTrim_eq_of_coeff; intro i
    rw [polyCoeff_polyAdd, polyCoeff_polyMul b []]
    have h0 : ∀ j : Fin (i + 1), fmul (polyCoeff b j.val) (polyCoeff ([] : Poly K) (i - j.val)) = fzero :=
      fun j => by rw [polyCoeff_nil, fmul_zero]
    rw [finSum_congr h0, finSum_zero, fadd_zero]
    rw [polyTrim_of_monic (d := 0) (p := ([fone] : Poly K)) ⟨rfl, rfl⟩]
    rw [← polyCoeff_polyTrim (polyMul [fone] [fone]), polyMul_one_trim, polyCoeff_polyTrim]
  | succ N ih =>
    have hstep : ∀ (a b : Poly K) (da db : Nat), da + db ≤ N + 1 → db ≤ da →
        IsMonicDeg a da → IsMonicDeg b db →
        ∃ (g : Poly K) (dg : Nat) (u v : Poly K),
          IsMonicDeg g dg ∧ polyDiv g a ∧ polyDiv g b ∧
          polyTrim (polyAdd (polyMul a u) (polyMul b v)) = g := by
      intro a b da db hN hle ha hb
      rcases poly_euclidean_div (b := b) (db := db) ⟨hb.1, fone, fzero_ne_one.symm, hb.2⟩ a.length a (Nat.le_refl _)
        with ⟨q, r, hr_trim, hr_len, hr_eq⟩
      rcases polyTrim_last_ne_zero r with hnil | ⟨cr, hcr, hlast_r⟩
      · have hr0 : r = [] := hr_trim.trans hnil
        rw [hr0] at hr_eq
        have hba : polyDiv b a := ⟨q, by
          rw [polyMul_comm_trim, hr_eq]
          apply polyTrim_eq_of_coeff; intro i
          rw [polyCoeff_polyAdd, polyCoeff_nil, fadd_zero]⟩
        refine ⟨b, db, [], [fone], hb, hba, polyDiv_refl b, ?_⟩
        rw [← polyTrim_of_monic hb]
        apply polyTrim_eq_of_coeff; intro i
        rw [polyCoeff_polyAdd, polyCoeff_polyMul a []]
        have hz : ∀ j : Fin (i + 1), fmul (polyCoeff a j.val) (polyCoeff ([] : Poly K) (i - j.val)) = fzero :=
          fun j => by rw [polyCoeff_nil, fmul_zero]
        rw [finSum_congr hz, finSum_zero, fzero_add,
            ← polyCoeff_polyTrim (polyMul (polyTrim b) [fone]), polyMul_trim_left, polyMul_one_trim, polyCoeff_polyTrim]
      · rw [← hr_trim] at hlast_r
        have hr_pos : 1 ≤ r.length := by cases r; cases hlast_r; simp
        let dr := r.length - 1
        let r' := polyScale (finv cr) r
        have hr'_monic : IsMonicDeg r' dr := by
          refine ⟨by rw [polyScale_length]; omega, ?_⟩
          rw [polyScale_getLast?, hlast_r]
          simp only [Option.map_some, finv_mul hcr]
        have hdr_lt : dr < db := by omega
        rcases ih b r' db dr (by omega) hb hr'_monic with ⟨g, dg, u', v', hg, hgb, hgr', hbez⟩
        have hr_sub : polyTrim r = polyTrim (polySub a (polyMul q b)) := by
          apply polyTrim_eq_of_coeff; intro i
          have hi : polyCoeff a i = fadd (polyCoeff (polyMul q b) i) (polyCoeff r i) := by
            rw [← polyCoeff_polyTrim a, hr_eq, polyCoeff_polyTrim, polyCoeff_polyAdd]
          dsimp only [polySub]
          rw [polyCoeff_polyAdd, polyCoeff_polyNeg, hi, fadd_comm, ← fadd_assoc, fneg_add, fzero_add]
        have hr'_eq : polyTrim r' = polyTrim (polyAdd (polyMul a [finv cr]) (polyMul b (polyScale (fneg (finv cr)) q))) := by
          apply polyTrim_eq_of_coeff; intro i
          dsimp only [r']; rw [polyCoeff_polyScale, polyCoeff_polyAdd]
          have hri : polyCoeff r i = fadd (polyCoeff a i) (fneg (polyCoeff (polyMul q b) i)) := by
            rw [← polyCoeff_polyTrim r, hr_sub, polyCoeff_polyTrim]; dsimp only [polySub]
            rw [polyCoeff_polyAdd, polyCoeff_polyNeg]
          rw [hri, fmul_add, fmul_neg]
          congr 1
          · rw [polyCoeff_polyMul]
            have hs : ∀ j : Fin (i + 1),
                fmul (polyCoeff a j.val) (polyCoeff [finv cr] (i - j.val)) =
                if j = ⟨i, Nat.lt_succ_self i⟩ then fmul (finv cr) (polyCoeff a i) else fzero := by
              intro j; by_cases hj : j = ⟨i, Nat.lt_succ_self i⟩
              · subst hj; simp [polyCoeff, fmul_comm]
              · have hne : j.val ≠ i := fun h => hj (Fin.ext h)
                have hc0 : polyCoeff ([finv cr] : Poly K) (i - j.val) = fzero :=
                  polyCoeff_ge_length (by have := j.isLt; simp; omega)
                simp [hj, hc0, fmul_zero]
            rw [finSum_congr hs, finSum_single]
          · rw [← polyCoeff_polyTrim (polyMul q b), polyMul_comm_trim, polyCoeff_polyTrim,
                polyCoeff_polyMul, polyCoeff_polyMul, ← finSum_mul_left, ← finSum_neg]
            apply finSum_congr; intro j
            rw [polyCoeff_polyScale, fneg_mul, fmul_neg]
            congr 1
            rw [← fmul_assoc, fmul_comm (finv cr), fmul_assoc]
        have hga : polyDiv g a := by
          have hgr : polyDiv g r := by
            rcases hgr' with ⟨w, hw⟩
            refine ⟨polyScale cr w, ?_⟩
            apply polyTrim_eq_of_coeff; intro i
            rw [polyCoeff_polyMul]
            have h1 : ∀ j : Fin (i + 1), fmul (polyCoeff g j.val) (polyCoeff (polyScale cr w) (i - j.val)) =
                fmul cr (fmul (polyCoeff g j.val) (polyCoeff w (i - j.val))) := by
              intro j; rw [polyCoeff_polyScale, ← fmul_assoc, fmul_comm (polyCoeff g j.val) cr, fmul_assoc]
            rw [finSum_congr h1, finSum_mul_left, ← polyCoeff_polyMul, ← polyCoeff_polyTrim (polyMul g w), hw,
                polyCoeff_polyTrim]; dsimp only [r']; rw [polyCoeff_polyScale, ← fmul_assoc, fmul_inv hcr, fone_mul]
          have hqb : polyDiv g (polyMul q b) := by
            rcases hgb with ⟨w, hw⟩
            refine ⟨polyMul w q, ?_⟩
            rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul g w), hw, polyMul_trim_left, polyMul_comm_trim]
          have hadd := polyDiv_add hqb hgr
          rcases hadd with ⟨w, hw⟩
          exact ⟨w, hw.trans hr_eq.symm⟩
        let u := polyMul [finv cr] v'
        let v := polyAdd u' (polyMul (polyScale (fneg (finv cr)) q) v')
        refine ⟨g, dg, u, v, hg, hga, hgb, ?_⟩
        rw [← hbez]
        have hr'v : polyTrim (polyMul r' v') =
            polyTrim (polyAdd (polyMul (polyMul a [finv cr]) v') (polyMul (polyMul b (polyScale (fneg (finv cr)) q)) v')) := by
          rw [← polyMul_trim_left r', hr'_eq, polyMul_trim_left, polyMul_comm_trim _ v', polyMul_add_trim]
          apply polyTrim_eq_of_coeff; intro k
          rw [polyCoeff_polyAdd, polyCoeff_polyAdd]
          rw [← polyCoeff_polyTrim (polyMul v' (polyMul a [finv cr])), polyMul_comm_trim v', polyCoeff_polyTrim]
          rw [← polyCoeff_polyTrim (polyMul v' (polyMul b (polyScale (fneg (finv cr)) q))), polyMul_comm_trim v', polyCoeff_polyTrim]
        apply polyTrim_eq_of_coeff; intro k
        rw [polyCoeff_polyAdd, polyCoeff_polyAdd]
        rw [← polyCoeff_polyTrim (polyMul r' v'), hr'v, polyCoeff_polyTrim, polyCoeff_polyAdd]
        dsimp only [u, v]
        rw [← polyCoeff_polyTrim (polyMul a (polyMul [finv cr] v')), ← polyMul_assoc_trim, polyCoeff_polyTrim]
        rw [← polyCoeff_polyTrim (polyMul b (polyAdd u' _)), polyMul_add_trim, polyCoeff_polyTrim, polyCoeff_polyAdd]
        rw [← polyCoeff_polyTrim (polyMul b (polyMul _ v')), ← polyMul_assoc_trim, polyCoeff_polyTrim]
        rw [fadd_comm (polyCoeff (polyMul b u') k), ← fadd_assoc,
            fadd_comm (polyCoeff (polyMul (polyMul a [finv cr]) v') k), fadd_assoc]
        rw [← fadd_assoc, fadd_comm]
    intro a b da db hN ha hb
    by_cases hle : db ≤ da
    · exact hstep a b da db hN hle ha hb
    · rcases hstep b a db da (by omega) (by omega) hb ha with ⟨g, dg, u, v, hg, hgb, hga, hbez⟩
      refine ⟨g, dg, v, u, hg, hga, hgb, ?_⟩
      rw [← hbez]; apply polyTrim_eq_of_coeff; intro i
      rw [polyCoeff_polyAdd, polyCoeff_polyAdd, fadd_comm]

/-- Distributivity of the monic divisor lattice `[1, h]` in `K[t]` (proved purely via Bézout!). -/
theorem poly_div_distributive {a b c : Poly K} {da db dc : Nat}
    (ha : IsMonicDeg a da) (hb : IsMonicDeg b db) (hc : IsMonicDeg c dc)
    {m_bc d_ab d_ac m_ab_ac d_a_mbc : Poly K}
    {dm_bc dd_ab dd_ac dm_ab_ac dd_a_mbc : Nat}
    (_hm_bc : IsMonicDeg m_bc dm_bc)
    (hm_bc_spec : polyDiv b m_bc ∧ polyDiv c m_bc ∧ ∀ x, polyDiv b x → polyDiv c x → polyDiv m_bc x)
    (hd_ab : IsMonicDeg d_ab dd_ab)
    (hd_ab_spec : polyDiv d_ab a ∧ polyDiv d_ab b ∧ ∀ x, polyDiv x a → polyDiv x b → polyDiv x d_ab)
    (hd_ac : IsMonicDeg d_ac dd_ac)
    (hd_ac_spec : polyDiv d_ac a ∧ polyDiv d_ac c ∧ ∀ x, polyDiv x a → polyDiv x c → polyDiv x d_ac)
    (hm_ab_ac : IsMonicDeg m_ab_ac dm_ab_ac)
    (hm_ab_ac_spec : polyDiv d_ab m_ab_ac ∧ polyDiv d_ac m_ab_ac ∧ ∀ x, polyDiv d_ab x → polyDiv d_ac x → polyDiv m_ab_ac x)
    (hd_a_mbc : IsMonicDeg d_a_mbc dd_a_mbc)
    (hd_a_mbc_spec : polyDiv d_a_mbc a ∧ polyDiv d_a_mbc m_bc ∧ ∀ x, polyDiv x a → polyDiv x m_bc → polyDiv x d_a_mbc) :
    d_a_mbc = m_ab_ac := by
  have h1 : polyDiv m_ab_ac d_a_mbc := by
    apply hm_ab_ac_spec.2.2
    · exact hd_a_mbc_spec.2.2 d_ab hd_ab_spec.1 (polyDiv_trans hd_ab_spec.2.1 hm_bc_spec.1)
    · exact hd_a_mbc_spec.2.2 d_ac hd_ac_spec.1 (polyDiv_trans hd_ac_spec.2.1 hm_bc_spec.2.1)
  have euclid_lem : ∀ {p q r : Poly K} {dp dq : Nat}, IsMonicDeg p dp → IsMonicDeg q dq →
      (∀ u, polyDiv u p → polyDiv u q → polyDiv u [fone]) →
      polyDiv p (polyMul q r) → polyDiv p r := by
    intro p q r dp dq hp hq hcop hdiv
    rcases poly_bezout_gcd (dp + dq) p q dp dq (Nat.le_refl _) hp hq with ⟨g, dg, u, v, hg, hgp, hgq, hbez⟩
    have hg1 : g = [fone] := polyDiv_monic_antisymm hg ⟨rfl, rfl⟩ (hcop g hgp hgq) (polyDiv_one g)
    rw [hg1] at hbez
    have hsum := polyDiv_add (polyDiv_mul_right (polyMul u r) (polyDiv_refl p)) (polyDiv_mul_right v hdiv)
    rcases hsum with ⟨w, hw⟩
    refine ⟨w, hw.trans ?_⟩
    apply polyTrim_eq_of_coeff; intro i
    have hmul1 : polyTrim (polyMul [fone] r) = polyTrim r := by rw [polyMul_comm_trim, polyMul_one_trim]
    rw [← polyCoeff_polyTrim r, ← hmul1, ← hbez, polyMul_trim_left, polyMul_comm_trim, polyMul_add_trim,
        polyCoeff_polyTrim, polyCoeff_polyAdd, polyCoeff_polyAdd]
    congr 1
    · rw [← polyCoeff_polyTrim (polyMul r _), polyMul_comm_trim, polyMul_assoc_trim, polyCoeff_polyTrim]
    · rw [← polyCoeff_polyTrim (polyMul r _), polyMul_comm_trim r (polyMul q v), polyMul_assoc_trim q v r,
          ← polyMul_trim_right q (polyMul v r), polyMul_comm_trim v r, polyMul_trim_right,
          ← polyMul_assoc_trim q r v, polyCoeff_polyTrim]
  rcases poly_bezout_gcd (db + dc) b c db dc (Nat.le_refl _) hb hc with ⟨g_bc, dg_bc, ub, uc, hg_bc, hg_bc_b, hg_bc_c, hbez_bc⟩
  rcases polyDiv_monic_quotient hg_bc hb hg_bc_b with ⟨_, b', hb', hgb'⟩
  rcases polyDiv_monic_quotient hg_bc hc hg_bc_c with ⟨_, c', hc', hgc'⟩
  have hm_bc_div : polyDiv m_bc (polyMul g_bc (polyMul b' c')) := by
    apply hm_bc_spec.2.2
    · exact ⟨c', by rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul g_bc b'), hgb']⟩
    · exact ⟨b', by rw [← polyMul_trim_right g_bc (polyMul b' c'), polyMul_comm_trim b' c', polyMul_trim_right,
        ← polyMul_assoc_trim, ← polyMul_trim_left (polyMul g_bc c'), hgc']⟩
  rcases poly_bezout_gcd (dd_ab + dd_ac) d_ab d_ac dd_ab dd_ac (Nat.le_refl _) hd_ab hd_ac
    with ⟨e, de, ue1, ue2, he, he_ab, he_ac, hbez_e⟩
  rcases polyDiv_monic_quotient he hd_ab he_ab with ⟨_, d1', hd1', hed1'⟩
  rcases polyDiv_monic_quotient he hd_ac he_ac with ⟨_, d2', hd2', hed2'⟩
  have hd12_cop : ∀ u, polyDiv u d1' → polyDiv u d2' → polyDiv u [fone] := by
    intro u hu1 hu2
    have heu_ab : polyDiv (polyMul e u) d_ab := by
      rcases hu1 with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul u w), hw, polyMul_trim_right, hed1', polyTrim_of_monic hd_ab]⟩
    have heu_ac : polyDiv (polyMul e u) d_ac := by
      rcases hu2 with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul u w), hw, polyMul_trim_right, hed2', polyTrim_of_monic hd_ac]⟩
    have heu_e : polyDiv (polyMul e u) (polyMul e [fone]) := by
      have hs := polyDiv_add (polyDiv_mul_right ue1 heu_ab) (polyDiv_mul_right ue2 heu_ac)
      rcases hs with ⟨w, hw⟩
      exact ⟨w, by rw [hw, hbez_e, polyMul_one_trim, polyTrim_of_monic he]⟩
    exact polyDiv_cancel_monic he heu_e
  have hm_ge : polyDiv (polyMul (polyMul e d1') d2') m_ab_ac := by
    rcases hm_ab_ac_spec.1 with ⟨k, hk⟩
    have hd2'_div : polyDiv d2' (polyMul d1' k) := by
      rcases hm_ab_ac_spec.2.1 with ⟨k2, hk2⟩
      exact ⟨k2, polyMul_monic_cancel_trim he (by
        rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul e d2'), hed2', hk2,
            ← hk, ← hed1', polyMul_trim_left, polyMul_assoc_trim])⟩
    have hd2'_k : polyDiv d2' k := euclid_lem hd2' hd1' (fun u hu2 hu1 => hd12_cop u hu1 hu2) hd2'_div
    rcases hd2'_k with ⟨w, hw⟩
    exact ⟨w, by
      rw [polyMul_assoc_trim, ← polyMul_trim_right (polyMul e d1') (polyMul d2' w), hw, polyMul_trim_right,
          ← polyMul_trim_left (polyMul e d1'), hed1', hk]⟩
  have he_div_a : polyDiv e a := polyDiv_trans he_ab hd_ab_spec.1
  have he_div_b : polyDiv e b := polyDiv_trans he_ab hd_ab_spec.2.1
  have he_div_c : polyDiv e c := polyDiv_trans he_ac hd_ac_spec.2.1
  have he_div_gbc : polyDiv e g_bc := by
    have hs := polyDiv_add (polyDiv_mul_right ub he_div_b) (polyDiv_mul_right uc he_div_c)
    rcases hs with ⟨w, hw⟩
    exact ⟨w, hw.trans (hbez_bc.trans (polyTrim_of_monic hg_bc).symm)⟩
  have he_div_x : polyDiv e d_a_mbc := hd_a_mbc_spec.2.2 e he_div_a (polyDiv_trans he_div_b hm_bc_spec.1)
  rcases polyDiv_monic_quotient he hd_a_mbc he_div_x with ⟨_, x', hx', hex'⟩
  rcases polyDiv_monic_quotient he ha he_div_a with ⟨_, a', ha', hea'⟩
  rcases polyDiv_monic_quotient he hg_bc he_div_gbc with ⟨_, g', hg', heg'⟩
  have hx'_a' : polyDiv x' a' := polyDiv_cancel_monic he (by
    rcases hd_a_mbc_spec.1 with ⟨w, hw⟩
    exact ⟨w, by rw [← polyMul_trim_left (polyMul e x'), hex', hw, polyTrim_of_monic ha, ← hea']⟩)
  have hx'_gbc : polyDiv x' (polyMul g' (polyMul b' c')) := polyDiv_cancel_monic he (by
    rcases polyDiv_trans hd_a_mbc_spec.2.1 hm_bc_div with ⟨w, hw⟩
    exact ⟨w, by
      rw [← polyMul_trim_left (polyMul e x'), hex', hw,
          ← heg', polyMul_trim_left, polyMul_assoc_trim]⟩)
  have hx'_g'_cop : ∀ u, polyDiv u x' → polyDiv u g' → polyDiv u [fone] := by
    intro u hux hug
    have heu_a : polyDiv (polyMul e u) a := by
      rcases polyDiv_trans hux hx'_a' with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul u w), hw, polyMul_trim_right, hea', polyTrim_of_monic ha]⟩
    have heu_gbc : polyDiv (polyMul e u) g_bc := by
      rcases hug with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul u w), hw, polyMul_trim_right, heg', polyTrim_of_monic hg_bc]⟩
    have heu_ab : polyDiv (polyMul e u) d_ab := hd_ab_spec.2.2 _ heu_a (polyDiv_trans heu_gbc hg_bc_b)
    have heu_ac : polyDiv (polyMul e u) d_ac := hd_ac_spec.2.2 _ heu_a (polyDiv_trans heu_gbc hg_bc_c)
    have heu_e : polyDiv (polyMul e u) (polyMul e [fone]) := by
      have hs := polyDiv_add (polyDiv_mul_right ue1 heu_ab) (polyDiv_mul_right ue2 heu_ac)
      rcases hs with ⟨w, hw⟩
      exact ⟨w, by rw [hw, hbez_e, polyMul_one_trim, polyTrim_of_monic he]⟩
    exact polyDiv_cancel_monic he heu_e
  have hx'_b'c' : polyDiv x' (polyMul b' c') := euclid_lem hx' hg' hx'_g'_cop hx'_gbc
  rcases poly_bezout_gcd ((dd_a_mbc - de) + (db - dg_bc)) x' b' (dd_a_mbc - de) (db - dg_bc) (Nat.le_refl _) hx' hb'
    with ⟨u1, du1, ux1, ub1, hu1, hu1_x', hu1_b', hbez_u1⟩
  rcases polyDiv_monic_quotient hu1 hx' hu1_x' with ⟨_, y', hy', hu1y'⟩
  rcases polyDiv_monic_quotient hu1 hb' hu1_b' with ⟨_, b'', hb'', hu1b''⟩
  have hu1_d1' : polyDiv u1 d1' := polyDiv_cancel_monic he (by
    have heu1_a : polyDiv (polyMul e u1) a := by
      rcases polyDiv_trans hu1_x' hx'_a' with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul u1 w), hw, polyMul_trim_right, hea', polyTrim_of_monic ha]⟩
    have heu1_b : polyDiv (polyMul e u1) b := by
      rcases hu1_b' with ⟨w, hw⟩
      rcases he_div_gbc with ⟨w2, hw2⟩
      refine ⟨polyMul w2 w, ?_⟩
      have hre : polyTrim (polyMul (polyMul e u1) (polyMul w2 w)) =
          polyTrim (polyMul (polyMul e w2) (polyMul u1 w)) := by
        rw [polyMul_assoc_trim e u1 (polyMul w2 w), ← polyMul_trim_right e (polyMul u1 (polyMul w2 w)),
            ← polyMul_assoc_trim u1 w2 w, ← polyMul_trim_left (polyMul u1 w2), polyMul_comm_trim u1 w2,
            polyMul_trim_left, polyMul_assoc_trim w2 u1 w, polyMul_trim_right, ← polyMul_assoc_trim e w2 (polyMul u1 w)]
      rw [hre, ← polyMul_trim_left (polyMul e w2), hw2, polyMul_trim_left,
          ← polyMul_trim_right g_bc (polyMul u1 w), hw, polyMul_trim_right, hgb', polyTrim_of_monic hb]
    rcases hd_ab_spec.2.2 _ heu1_a heu1_b with ⟨w, hw⟩
    exact ⟨w, by rw [hw, polyTrim_of_monic hd_ab, ← hed1']⟩)
  have hy'_b''c' : polyDiv y' (polyMul b'' c') := by
    rcases hx'_b'c' with ⟨w, hw⟩
    exact ⟨w, polyMul_monic_cancel_trim hu1 (by
      rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul u1 y'), hu1y', hw,
          ← hu1b'', polyMul_trim_left, polyMul_assoc_trim])⟩
  have hy'_b''_cop : ∀ u, polyDiv u y' → polyDiv u b'' → polyDiv u [fone] := by
    intro u huy hub''
    have hu1u_x' : polyDiv (polyMul u1 u) x' := by
      rcases huy with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right u1 (polyMul u w), hw, polyMul_trim_right, hu1y', polyTrim_of_monic hx']⟩
    have hu1u_b' : polyDiv (polyMul u1 u) b' := by
      rcases hub'' with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right u1 (polyMul u w), hw, polyMul_trim_right, hu1b'', polyTrim_of_monic hb']⟩
    have hu1u_u1 : polyDiv (polyMul u1 u) (polyMul u1 [fone]) := by
      have hs := polyDiv_add (polyDiv_mul_right ux1 hu1u_x') (polyDiv_mul_right ub1 hu1u_b')
      rcases hs with ⟨w, hw⟩
      exact ⟨w, by rw [hw, hbez_u1, polyMul_one_trim, polyTrim_of_monic hu1]⟩
    exact polyDiv_cancel_monic hu1 hu1u_u1
  have hy'_c' : polyDiv y' c' := euclid_lem hy' hb'' hy'_b''_cop hy'_b''c'
  have hy'_d2' : polyDiv y' d2' := polyDiv_cancel_monic he (by
    have hy'_x' : polyDiv y' x' := ⟨u1, by rw [polyMul_comm_trim, hu1y', polyTrim_of_monic hx']⟩
    have hey'_a : polyDiv (polyMul e y') a := by
      rcases polyDiv_trans hy'_x' hx'_a' with ⟨w, hw⟩
      exact ⟨w, by rw [polyMul_assoc_trim, ← polyMul_trim_right e (polyMul y' w), hw, polyMul_trim_right, hea', polyTrim_of_monic ha]⟩
    have hey'_c : polyDiv (polyMul e y') c := by
      rcases hy'_c' with ⟨w, hw⟩
      rcases he_div_gbc with ⟨w2, hw2⟩
      refine ⟨polyMul w2 w, ?_⟩
      have hre : polyTrim (polyMul (polyMul e y') (polyMul w2 w)) =
          polyTrim (polyMul (polyMul e w2) (polyMul y' w)) := by
        rw [polyMul_assoc_trim e y' (polyMul w2 w), ← polyMul_trim_right e (polyMul y' (polyMul w2 w)),
            ← polyMul_assoc_trim y' w2 w, ← polyMul_trim_left (polyMul y' w2), polyMul_comm_trim y' w2,
            polyMul_trim_left, polyMul_assoc_trim w2 y' w, polyMul_trim_right, ← polyMul_assoc_trim e w2 (polyMul y' w)]
      rw [hre, ← polyMul_trim_left (polyMul e w2), hw2, polyMul_trim_left,
          ← polyMul_trim_right g_bc (polyMul y' w), hw, polyMul_trim_right, hgc', polyTrim_of_monic hc]
    rcases hd_ac_spec.2.2 _ hey'_a hey'_c with ⟨w, hw⟩
    exact ⟨w, by rw [hw, polyTrim_of_monic hd_ac, ← hed2']⟩)
  have h2 : polyDiv d_a_mbc m_ab_ac := by
    have hstep : polyDiv d_a_mbc (polyMul (polyMul e d1') d2') := by
      rcases hu1_d1' with ⟨w1, hw1⟩
      rcases hy'_d2' with ⟨w2, hw2⟩
      refine ⟨polyMul w1 w2, ?_⟩
      have hre : polyTrim (polyMul (polyMul e (polyMul u1 y')) (polyMul w1 w2)) =
          polyTrim (polyMul (polyMul e (polyMul u1 w1)) (polyMul y' w2)) := by
        have hmid : polyTrim (polyMul (polyMul u1 y') (polyMul w1 w2)) =
            polyTrim (polyMul (polyMul u1 w1) (polyMul y' w2)) := by
          rw [← polyMul_assoc_trim (polyMul u1 y') w1 w2, ← polyMul_trim_left (polyMul (polyMul u1 y') w1),
              polyMul_assoc_trim u1 y' w1, ← polyMul_trim_right u1 (polyMul y' w1), polyMul_comm_trim y' w1,
              polyMul_trim_right, ← polyMul_assoc_trim u1 w1 y', polyMul_trim_left,
              polyMul_assoc_trim (polyMul u1 w1) y' w2]
        rw [polyMul_assoc_trim e (polyMul u1 y') (polyMul w1 w2),
            ← polyMul_trim_right e (polyMul (polyMul u1 y') (polyMul w1 w2)), hmid,
            polyMul_trim_right, ← polyMul_assoc_trim e (polyMul u1 w1) (polyMul y' w2)]
      rw [← hex', polyMul_trim_left, ← polyMul_trim_left (polyMul e x'),
          ← polyMul_trim_right e x', ← hu1y', polyMul_trim_right, polyMul_trim_right, polyMul_trim_left,
          hre, ← polyMul_trim_left (polyMul e (polyMul u1 w1)), ← polyMul_trim_right e (polyMul u1 w1),
          hw1, polyMul_trim_right, polyMul_trim_left, ← polyMul_trim_right (polyMul e d1') (polyMul y' w2),
          hw2, polyMul_trim_right]
    exact polyDiv_trans hstep hm_ge
  exact polyDiv_monic_antisymm hd_a_mbc hm_ab_ac h2 h1

/-- Canonical Brunovsky left-shift pair `(A0, B0)` for a single input (`n ≥ 1`, `m = 1`):
    `(A0 x)_i = x_{i+1}` for `i < n - 1` and `0` at `i = n - 1`; `B0` has single column `e_{n-1}`. -/
def shiftMat (n : Nat) : Mat K n n := fun i j =>
  if i.val + 1 = j.val then fone else fzero

def shiftB (n : Nat) (_hn : 1 ≤ n) : Mat K n 1 := fun i _ =>
  if i.val = n - 1 then fone else fzero

theorem matVec_shiftMat {n : Nat} (x : Vec K n) (i : Fin n) :
    matVec (shiftMat n) x i =
      if h : i.val + 1 < n then x ⟨i.val + 1, h⟩ else fzero := by
  dsimp only [matVec, shiftMat]
  by_cases h : i.val + 1 < n
  · simp only [h, dite_true]
    have hs : ∀ j : Fin n, fmul (if i.val + 1 = j.val then fone else fzero) (x j) =
        if j = ⟨i.val + 1, h⟩ then x ⟨i.val + 1, h⟩ else fzero := by
      intro j; by_cases hj : j = ⟨i.val + 1, h⟩
      · subst hj; simp [fone_mul]
      · have hne : i.val + 1 ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [hj, hne, fzero_mul]
    rw [finSum_congr hs, finSum_single]
  · simp only [h, dite_false]
    have hz : ∀ j : Fin n, fmul (if i.val + 1 = j.val then fone else fzero) (x j) = fzero := by
      intro j; have hne : i.val + 1 ≠ j.val := by have := j.isLt; omega
      simp [hne, fzero_mul]
    rw [finSum_congr hz, finSum_zero]

/-- Linear recurrence subspace `W_g ⊆ K^n` associated with a monic polynomial `g` of degree `d < n`:
    `x ∈ W_g ↔ ∀ i ≤ n - 1 - d, ∑_{j=0}^d g_j x_{i+j} = 0`. -/
def polyRecSub (n : Nat) (g : Poly K) (d : Nat) (_hd : d < n) : Subspace K n where
  mem x := ∀ i : Nat, (hi : i + d < n) →
    finSum (fun j : Fin (d + 1) => fmul (polyCoeff g j.val) (x ⟨i + j.val, by have := j.isLt; omega⟩)) = fzero
  zero_mem := fun i _ => by
    have hz : ∀ j : Fin (d + 1), fmul (polyCoeff g j.val) (vzero n ⟨i + j.val, by have := j.isLt; omega⟩) = fzero :=
      fun _ => fmul_zero _
    rw [finSum_congr hz, finSum_zero]
  add_mem := fun {x y} hx hy i hi => by
    have hsplit : ∀ j : Fin (d + 1),
        fmul (polyCoeff g j.val) (vadd x y ⟨i + j.val, by have := j.isLt; omega⟩) =
        fadd (fmul (polyCoeff g j.val) (x ⟨i + j.val, by have := j.isLt; omega⟩))
             (fmul (polyCoeff g j.val) (y ⟨i + j.val, by have := j.isLt; omega⟩)) :=
      fun _ => fmul_add _ _ _
    rw [finSum_congr hsplit, finSum_add, hx i hi, hy i hi, fadd_zero]
  smul_mem := fun c {x} hx i hi => by
    have hsc : ∀ j : Fin (d + 1),
        fmul (polyCoeff g j.val) (vsmul c x ⟨i + j.val, by have := j.isLt; omega⟩) =
        fmul c (fmul (polyCoeff g j.val) (x ⟨i + j.val, by have := j.isLt; omega⟩)) := by
      intro j; dsimp only [vsmul]; rw [← fmul_assoc, fmul_comm (polyCoeff g j.val) c, fmul_assoc]
    rw [finSum_congr hsc, finSum_mul_left, hx i hi, fmul_zero]

/-- Extend initial data `u : Vec K d` uniquely to a recurrence sequence in `polyRecSub n g d`. -/
def recExtend (n : Nat) (g : Poly K) (d : Nat) (u : Vec K d) : Nat → K
  | k =>
    if hk : k < d then u ⟨k, hk⟩
    else match d with
      | 0 => fzero
      | d' + 1 =>
        fneg (finSum (fun j : Fin (d' + 1) =>
          fmul (polyCoeff g j.val) (recExtend n g (d' + 1) u (k - (d' + 1) + j.val))))
termination_by k => k
decreasing_by
  have := j.isLt
  omega

theorem recExtend_init (n : Nat) (g : Poly K) (d : Nat) (u : Vec K d) (k : Nat) (hk : k < d) :
    recExtend n g d u k = u ⟨k, hk⟩ := by
  unfold recExtend; simp [hk]

theorem recExtend_step (n : Nat) (g : Poly K) {d : Nat} (hg : IsMonicDeg g d) (u : Vec K d) (i : Nat) :
    finSum (fun j : Fin (d + 1) => fmul (polyCoeff g j.val) (recExtend n g d u (i + j.val))) = fzero := by
  rw [finSum_succ]
  have hgd : polyCoeff g d = fone := by
    have := polyCoeff_last hg.2; rw [hg.1, Nat.add_sub_cancel] at this; exact this
  rw [hgd, fone_mul]
  cases d with
  | zero =>
    have h0 : recExtend n g 0 u (i + 0) = fzero := by
      unfold recExtend; simp
    rw [h0]; exact fadd_zero fzero
  | succ d' =>
    have hnot : ¬ (i + (d' + 1) < d' + 1) := by omega
    have hval : recExtend n g (d' + 1) u (i + (d' + 1)) =
        fneg (finSum (fun j : Fin (d' + 1) =>
          fmul (polyCoeff g j.val) (recExtend n g (d' + 1) u (i + j.val)))) := by
      conv => lhs; unfold recExtend
      simp only [hnot, dite_false, Nat.add_sub_cancel]
    rw [hval, fadd_neg]

theorem polyRecSub_isABInv {n : Nat} (hn : 1 ≤ n) (g : Poly K) {d : Nat} (hd : d < n) (hg : IsMonicDeg g d) :
    IsABInv (shiftMat n) (shiftB n hn) (polyRecSub n g d hd) := by
  intro x hx
  -- Choose `y : K` so `A0 x + y e_{n-1} ∈ polyRecSub n g d`!
  let y : K :=
    match d with
    | 0 => fzero
    | d' + 1 => fneg (finSum (fun j : Fin (d' + 1) =>
        fmul (polyCoeff g j.val) (x ⟨n - (d' + 1) + j.val, by have := j.isLt; omega⟩)))
  let u : Vec K n := vadd (matVec (shiftMat n) x) (vsmul y (matVec (shiftB n hn) (fun _ => fone)))
  have hu_coord : ∀ r : Fin n, u r = if hr : r.val + 1 < n then x ⟨r.val + 1, hr⟩ else y := by
    intro r; dsimp only [u, vadd, vsmul]
    rw [matVec_shiftMat]
    have hB : matVec (shiftB n hn) (fun _ : Fin 1 => (fone : K)) r = if r.val = n - 1 then fone else fzero := by
      dsimp only [matVec, shiftB]
      rw [finSum_succ]; simp [finSum, fzero_add, fmul_one]
    rw [hB]
    by_cases hr : r.val + 1 < n
    · have hne : r.val ≠ n - 1 := by omega
      have h1 : (if r.val = n - 1 then (fone : K) else fzero) = fzero := by
        split
        · next h' => exact False.elim (hne h')
        · rfl
      simp only [hr, dite_true, h1, fmul_zero, fadd_zero]
    · have heq : r.val = n - 1 := by have := r.isLt; omega
      have h1 : (if r.val = n - 1 then (fone : K) else fzero) = fone := by
        split
        · rfl
        · next h' => exact False.elim (h' heq)
      simp only [hr, dite_false, h1, fmul_one, fzero_add]
  have hu_mem : (polyRecSub n g d hd).mem u := by
    intro i hi
    by_cases hlast : i + d + 1 < n
    · have hcongr : ∀ j : Fin (d + 1),
          fmul (polyCoeff g j.val) (u ⟨i + j.val, by have := j.isLt; omega⟩) =
          fmul (polyCoeff g j.val) (x ⟨(i + 1) + j.val, by have := j.isLt; omega⟩) := by
        intro j; rw [hu_coord]
        have hlt : i + j.val + 1 < n := by have := j.isLt; omega
        simp only [hlt, dite_true]; congr 2; exact Fin.ext (show i + j.val + 1 = i + 1 + j.val by omega)
      rw [finSum_congr hcongr]
      exact hx (i + 1) (by omega)
    · have hid : i + d = n - 1 := by omega
      rw [finSum_succ]
      have hgd : polyCoeff g d = fone := by
        have := polyCoeff_last hg.2; rw [hg.1, Nat.add_sub_cancel] at this; exact this
      rw [hgd, fone_mul, hu_coord]
      have hnot : ¬ (i + d + 1 < n) := by omega
      simp only [hnot, dite_false]
      cases d with
      | zero => dsimp only [y]; exact fadd_zero fzero
      | succ d' =>
        have hcongr : ∀ j : Fin (d' + 1),
            fmul (polyCoeff g j.val) (u ⟨i + j.val, by have := j.isLt; omega⟩) =
            fmul (polyCoeff g j.val) (x ⟨n - (d' + 1) + j.val, by have := j.isLt; omega⟩) := by
          intro j; rw [hu_coord]
          have hlt : i + j.val + 1 < n := by have := j.isLt; omega
          simp only [hlt, dite_true]; congr 2; exact Fin.ext (show i + j.val + 1 = n - (d' + 1) + j.val by omega)
        rw [finSum_congr hcongr]; dsimp only [y]; exact fadd_neg _
  refine ⟨u, vsmul (fneg y) (matVec (shiftB n hn) (fun _ : Fin 1 => (fone : K))), hu_mem,
    ⟨fun _ => fneg y, by
      rw [← matVec_smul]; congr 1; funext _; dsimp only [vsmul]; rw [fmul_one]⟩, ?_⟩
  funext r; dsimp only [u, vadd, vsmul]
  rw [fadd_assoc, fneg_mul, fadd_neg, fadd_zero]

theorem polyRecSub_dim {n : Nat} (g : Poly K) {d : Nat} (hd : d < n) (hg : IsMonicDeg g d) :
    dimOf (polyRecSub n g d hd) = d := by
  let v : Fin d → Vec K n := fun k r => recExtend n g d (vbasis k) r.val
  have hv_mem : ∀ k : Fin d, (polyRecSub n g d hd).mem (v k) := fun k i _ =>
    recExtend_step n g hg (vbasis k) i
  have hv_li : LinIndep v := by
    intro c hc k
    have hr := congrFun hc ⟨k.val, by have := k.isLt; omega⟩
    dsimp only [vsum, vzero, vsmul, v] at hr
    have hs : ∀ j : Fin d, fmul (c j) (recExtend n g d (vbasis j) k.val) =
        if j = k then c k else fzero := by
      intro j; rw [recExtend_init n g d (vbasis j) k.val k.isLt]
      dsimp only [vbasis]
      by_cases hjk : j = k
      · subst hjk; simp [fmul_one]
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj, fmul_zero]
    rw [finSum_congr hs, finSum_single] at hr; exact hr
  have hv_sp : ∀ x, (polyRecSub n g d hd).mem x ↔ InSpan v x := by
    intro x; constructor
    · intro hx
      let c : Vec K d := fun k => x ⟨k.val, by have := k.isLt; omega⟩
      refine ⟨c, ?_⟩
      -- Prove `x r = (vsum ...) r` by strong induction on `r.val`!
      have hcoord : ∀ (k : Nat) (hk : k < n),
          x ⟨k, hk⟩ = vsum (fun j => vsmul (c j) (v j)) ⟨k, hk⟩ := by
        intro k; induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          by_cases hkd : k < d
          · dsimp only [vsum, vsmul, v]
            have hs : ∀ j : Fin d, fmul (c j) (recExtend n g d (vbasis j) k) =
                if j = ⟨k, hkd⟩ then x ⟨k, hk⟩ else fzero := by
              intro j; rw [recExtend_init n g d (vbasis j) k hkd]
              dsimp only [vbasis, c]
              by_cases hjk : j = ⟨k, hkd⟩
              · subst hjk; simp [fmul_one]
              · have hkj : (⟨k, hkd⟩ : Fin d) ≠ j := Ne.symm hjk
                simp [hjk, hkj, fmul_zero]
            rw [finSum_congr hs, finSum_single]
          · let i := k - d
            have hid : i + d = k := by omega
            have hx_eq := hx i (by omega)
            have hv_sum_mem : (polyRecSub n g d hd).mem (vsum (fun j => vsmul (c j) (v j))) :=
              (polyRecSub n g d hd).vsum_mem (f := fun j => vsmul (c j) (v j))
                (fun j => (polyRecSub n g d hd).smul_mem (c j) (hv_mem j))
            have hvs_eq := hv_sum_mem i (by omega)
            rw [finSum_succ] at hx_eq hvs_eq
            have hgd : polyCoeff g d = fone := by
              have := polyCoeff_last hg.2; rw [hg.1, Nat.add_sub_cancel] at this; exact this
            rw [hgd, fone_mul] at hx_eq hvs_eq
            have hprev : finSum (fun j : Fin d => fmul (polyCoeff g j.val) (x ⟨i + j.val, by have := j.isLt; omega⟩)) =
                finSum (fun j : Fin d => fmul (polyCoeff g j.val) (vsum (fun t => vsmul (c t) (v t)) ⟨i + j.val, by have := j.isLt; omega⟩)) := by
              apply finSum_congr; intro j
              rw [ih (i + j.val) (by have := j.isLt; omega) (by have := j.isLt; omega)]
            rw [hprev] at hx_eq
            have heq_last : x ⟨i + d, by omega⟩ = vsum (fun t => vsmul (c t) (v t)) ⟨i + d, by omega⟩ := by
              have h1 := congrArg (fadd (fneg (finSum (fun j : Fin d => fmul (polyCoeff g j.val) (vsum (fun t => vsmul (c t) (v t)) ⟨i + j.val, by have := j.isLt; omega⟩))))) (hx_eq.trans hvs_eq.symm)
              rw [← fadd_assoc, ← fadd_assoc, fneg_add, fzero_add, fzero_add] at h1
              exact h1
            have hfin : (⟨k, hk⟩ : Fin n) = ⟨i + d, by omega⟩ := Fin.ext hid.symm
            rw [hfin]; exact heq_last
      funext r; exact (hcoord r.val r.isLt).symm
    · rintro ⟨c, rfl⟩
      exact (polyRecSub n g d hd).vsum_mem (f := fun j => vsmul (c j) (v j))
        (fun j => (polyRecSub n g d hd).smul_mem (c j) (hv_mem j))
  exact dimOf_eq ⟨v, hv_li, hv_sp⟩

/-- Exact order-embedding: `polyDiv g₁ g₂ ↔ subLE (polyRecSub n g₁) (polyRecSub n g₂)`. -/
theorem polyRecSub_le_iff {n : Nat} {g₁ g₂ : Poly K} {d₁ d₂ : Nat}
    (hd₁ : d₁ < n) (hd₂ : d₂ < n) (hg₁ : IsMonicDeg g₁ d₁) (hg₂ : IsMonicDeg g₂ d₂) :
    polyDiv g₁ g₂ ↔ subLE (polyRecSub n g₁ d₁ hd₁) (polyRecSub n g₂ d₂ hd₂) := by
  constructor
  · intro hdiv x hx i hi
    rcases polyDiv_monic_quotient hg₁ hg₂ hdiv with ⟨hdle, q, hq, hgq⟩
    have hcoeff : ∀ k : Fin (d₂ + 1),
        polyCoeff g₂ k.val = finSum (fun j : Fin (k.val + 1) => fmul (polyCoeff g₁ j.val) (polyCoeff q (k.val - j.val))) := by
      intro k; rw [← hgq, polyCoeff_polyTrim, polyCoeff_polyMul]
    have hdouble : finSum (fun k : Fin (d₂ + 1) => fmul (polyCoeff g₂ k.val) (x ⟨i + k.val, by have := k.isLt; omega⟩)) =
        finSum (fun s : Fin (d₂ - d₁ + 1) => fmul (polyCoeff q s.val)
          (finSum (fun r : Fin (d₁ + 1) => fmul (polyCoeff g₁ r.val) (x ⟨(i + s.val) + r.val, by have := s.isLt; have := r.isLt; omega⟩)))) := by
      -- Expand `g₂_k = ∑_{r+s=k} g₁_r q_s`
      have hpad_k : ∀ k : Fin (d₂ + 1),
          fmul (polyCoeff g₂ k.val) (x ⟨i + k.val, by have := k.isLt; omega⟩) =
          finSum (fun s : Fin (d₂ - d₁ + 1) =>
            if s.val ≤ k.val ∧ k.val - s.val ≤ d₁ then
              fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (k.val - s.val)) (x ⟨i + k.val, by have := k.isLt; omega⟩))
            else fzero) := by
        intro k
        rw [hcoeff k, ← finSum_mul_right]
        -- Reindex `j ↦ s = k - j` and pad to `d₂ - d₁ + 1`
        have hstep : ∀ (a : Nat),
            finSum (fun j : Fin (a + 1) => fmul (fmul (polyCoeff g₁ j.val) (polyCoeff q (a - j.val))) (x ⟨i + k.val, by have := k.isLt; omega⟩)) =
            finSum (fun s : Fin (d₂ - d₁ + 1) =>
              if s.val ≤ a ∧ a - s.val ≤ d₁ then
                fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (a - s.val)) (x ⟨i + k.val, by have := k.isLt; omega⟩))
              else fzero) := by
          intro a
          have hrev : finSum (fun j : Fin (a + 1) => fmul (fmul (polyCoeff g₁ j.val) (polyCoeff q (a - j.val))) (x ⟨i + k.val, by have := k.isLt; omega⟩)) =
              finSum (fun s : Fin (a + 1) => fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (a - s.val)) (x ⟨i + k.val, by have := k.isLt; omega⟩))) := by
            have hrv : ∀ (m : Nat) (f : Fin m → K),
                finSum f = finSum (fun j : Fin m => f ⟨m - 1 - j.val, by have := j.isLt; omega⟩) := by
              intro m; induction m with
              | zero => intro _; rfl
              | succ m ih =>
                intro f; rw [finSum_succ, finSum_succ_head, fadd_comm]; congr 1
                rw [ih (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
                apply finSum_congr; intro j; congr 1
                exact Fin.ext (show m - 1 - j.val = m + 1 - 1 - (j.val + 1) by omega)
            rw [hrv (a + 1)]
            apply finSum_congr; intro s; dsimp only
            have h1 : a + 1 - 1 - s.val = a - s.val := by omega
            have h2 : a - (a - s.val) = s.val := by have := s.isLt; omega
            rw [h1, h2, fmul_comm (polyCoeff g₁ _), fmul_assoc]
          rw [hrev]
          have htrunc : ∀ (m₁ m₂ : Nat) (f : Nat → K),
              (∀ t, min m₁ m₂ ≤ t → f t = fzero) →
              finSum (fun t : Fin m₁ => f t.val) = finSum (fun t : Fin m₂ => f t.val) := by
            intro m₁ m₂ f hf
            have hle_eq : ∀ (p q' : Nat) (hpq : p ≤ q'), (∀ t, p ≤ t → f t = fzero) →
                finSum (fun t : Fin p => f t.val) = finSum (fun t : Fin q' => f t.val) := by
              intro p q'; induction q' with
              | zero =>
                intro hpq _
                have hp0 : p = 0 := by omega
                subst hp0; rfl
              | succ q' ihq =>
                intro hpq hfp
                by_cases hp : p = q' + 1
                · subst hp; rfl
                · rw [finSum_succ, hfp q' (by omega), fadd_zero]; exact ihq (by omega) hfp
            rw [← hle_eq (min m₁ m₂) m₁ (Nat.min_le_left ..) hf,
                ← hle_eq (min m₁ m₂) m₂ (Nat.min_le_right ..) hf]
          let f_s : Nat → K := fun s =>
            if s ≤ a ∧ a - s ≤ d₁ then
              fmul (polyCoeff q s) (fmul (polyCoeff g₁ (a - s)) (x ⟨i + k.val, by have := k.isLt; omega⟩))
            else fzero
          have h1 : finSum (fun s : Fin (a + 1) => fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (a - s.val)) (x ⟨i + k.val, by have := k.isLt; omega⟩))) =
              finSum (fun s : Fin (a + 1) => f_s s.val) := by
            apply finSum_congr; intro s; dsimp only [f_s]
            have hsa : s.val ≤ a := by have := s.isLt; omega
            by_cases hle1 : a - s.val ≤ d₁
            · simp only [hsa, hle1, and_self, ite_true]
            · simp only [hsa, hle1, and_false, ite_false]
              rw [polyCoeff_ge_length (p := g₁) (by rw [hg₁.1]; omega), fzero_mul, fmul_zero]
          rw [h1]
          apply htrunc (a + 1) (d₂ - d₁ + 1) f_s
          intro t ht; dsimp only [f_s]
          by_cases hcond : t ≤ a ∧ a - t ≤ d₁
          · have hgt : d₂ - d₁ < t := by omega
            simp only [hcond.1, hcond.2, and_self, ite_true]
            rw [polyCoeff_ge_length (p := q) (by rw [hq.1]; omega), fzero_mul]
          · simp only [hcond, ite_false]
        exact hstep k.val
      rw [finSum_congr hpad_k, finSum_comm]
      apply finSum_congr; intro s
      rw [← finSum_mul_left]
      have hre : ∀ (m : Nat) (g : Nat → K),
          finSum (fun k : Fin (d₂ + 1) => if s.val ≤ k.val ∧ k.val - s.val < m then g (k.val - s.val) else fzero) =
          finSum (fun r : Fin m => if s.val + r.val ≤ d₂ then g r.val else fzero) := by
        intro m; induction m with
        | zero =>
          intro g
          rw [finSum_congr (g := fun _ => fzero) (fun k => by simp), finSum_zero]; rfl
        | succ m ihm =>
          intro g
          conv => rhs; rw [finSum_succ]
          rw [← ihm g]
          have hsplit : ∀ k : Fin (d₂ + 1),
              (if s.val ≤ k.val ∧ k.val - s.val < m + 1 then g (k.val - s.val) else fzero) =
              fadd (if s.val ≤ k.val ∧ k.val - s.val < m then g (k.val - s.val) else fzero)
                   (if k.val = s.val + m then g m else fzero) := by
            intro k
            by_cases hlt : s.val ≤ k.val ∧ k.val - s.val < m
            · have hne : k.val ≠ s.val + m := by omega
              simp [hlt.1, hlt.2, show k.val - s.val < m + 1 by omega, hne, fadd_zero]
            · by_cases heq : k.val = s.val + m
              · have hcond : s.val ≤ k.val ∧ k.val - s.val < m + 1 := by omega
                have hsub : k.val - s.val = m := by omega
                have ha : (if s.val ≤ k.val ∧ k.val - s.val < m + 1 then g (k.val - s.val) else fzero) = g m := by
                  split
                  · exact congrArg g hsub
                  · contradiction
                have hb : (if s.val ≤ k.val ∧ k.val - s.val < m then g (k.val - s.val) else fzero) = fzero := by
                  simp only [hlt, ite_false]
                have hc : (if k.val = s.val + m then g m else fzero) = g m := by simp only [heq, ite_true]
                rw [ha, hb, hc, fzero_add]
              · simp only [hlt, heq, ite_false, fadd_zero]
                split_ifs with hcond
                · omega
                · rfl
          rw [finSum_congr hsplit, finSum_add]
          congr 1
          by_cases hle_d : s.val + m ≤ d₂
          · simp only [hle_d, ite_true]
            have hsn : ∀ k : Fin (d₂ + 1), (if k.val = s.val + m then g m else fzero) =
                if k = ⟨s.val + m, by omega⟩ then g m else fzero := by
              intro k; by_cases hk : k = ⟨s.val + m, by omega⟩
              · subst hk; simp
              · have hne : k.val ≠ s.val + m := fun h => hk (Fin.ext h)
                simp [hk, hne]
            rw [finSum_congr hsn, finSum_single]
          · simp only [hle_d, ite_false]
            rw [finSum_congr (g := fun _ => fzero) (fun k => by have := k.isLt; simp [show k.val ≠ s.val + m by omega]), finSum_zero]
      have hre_app := hre (d₁ + 1) (fun r =>
        if h : i + (s.val + r) < n then fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ r) (x ⟨i + (s.val + r), h⟩)) else fzero)
      have hl_eq : finSum (fun k : Fin (d₂ + 1) =>
          if s.val ≤ k.val ∧ k.val - s.val ≤ d₁ then
            fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (k.val - s.val)) (x ⟨i + k.val, by have := k.isLt; omega⟩))
          else fzero) =
          finSum (fun k : Fin (d₂ + 1) =>
          if s.val ≤ k.val ∧ k.val - s.val < d₁ + 1 then
            if h : i + (s.val + (k.val - s.val)) < n then
              fmul (polyCoeff q s.val) (fmul (polyCoeff g₁ (k.val - s.val)) (x ⟨i + (s.val + (k.val - s.val)), h⟩))
            else fzero
          else fzero) := by
        apply finSum_congr; intro k
        by_cases h : s.val ≤ k.val ∧ k.val - s.val ≤ d₁
        · have hlt : s.val ≤ k.val ∧ k.val - s.val < d₁ + 1 := ⟨h.1, by omega⟩
          have hlt_n : i + (s.val + (k.val - s.val)) < n := by have := k.isLt; omega
          simp only [h.1, h.2, hlt.2, hlt_n, and_self, ite_true, dite_true]
          congr 1; congr 1; congr 1; exact Fin.ext (show i + k.val = i + (s.val + (k.val - s.val)) by omega)
        · have hnlt : ¬ (s.val ≤ k.val ∧ k.val - s.val < d₁ + 1) := by omega
          simp only [h, hnlt, ite_false]
      rw [hl_eq, hre_app]
      apply finSum_congr; intro r
      have hle_d : s.val + r.val ≤ d₂ := by have := s.isLt; have := r.isLt; omega
      have hlt_n : i + (s.val + r.val) < n := by omega
      simp only [hle_d, hlt_n, ite_true, dite_true]
      congr 1; congr 1; congr 1; exact Fin.ext (show i + (s.val + r.val) = i + s.val + r.val by omega)
    rw [hdouble]
    have hz : ∀ s : Fin (d₂ - d₁ + 1),
        fmul (polyCoeff q s.val) (finSum (fun r : Fin (d₁ + 1) =>
          fmul (polyCoeff g₁ r.val) (x ⟨(i + s.val) + r.val, by have := s.isLt; have := r.isLt; omega⟩))) = fzero := by
      intro s; rw [hx (i + s.val) (by have := s.isLt; omega), fmul_zero]
    rw [finSum_congr hz, finSum_zero]
  · intro hle
    have hdle : d₁ ≤ d₂ := by
      have hm := dimOf_mono hle
      rw [polyRecSub_dim g₁ hd₁ hg₁, polyRecSub_dim g₂ hd₂ hg₂] at hm; exact hm
    rcases poly_euclidean_div (b := g₁) (db := d₁) ⟨hg₁.1, fone, fzero_ne_one.symm, hg₁.2⟩ g₂.length g₂ (Nat.le_refl _)
      with ⟨q, r, hr_trim, hr_len, hr_eq⟩
    have hr0 : r = [] := by
      rw [hr_trim]
      apply polyTrim_eq_nil_of_coeff; intro k
      by_cases hk : k < d₁
      · let x : Vec K n := fun t => recExtend n g₁ d₁ (vbasis ⟨k, hk⟩) t.val
        have hx1 : (polyRecSub n g₁ d₁ hd₁).mem x := fun i _ => recExtend_step n g₁ hg₁ (vbasis ⟨k, hk⟩) i
        have hx2 : (polyRecSub n g₂ d₂ hd₂).mem x := hle x hx1
        -- At `i = 0`, `∑_{t=0}^{d₂} g₂_t x_t = 0`, and `q * g₁` annihilates `x` at `i = 0`!
        have hg2_0 := hx2 0 (by omega)
        -- `g₂_t = (q * g₁)_t + r_t` for all `t ≤ d₂`
        have hqg1_0 : finSum (fun t : Fin (d₂ + 1) => fmul (polyCoeff (polyMul q g₁) t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩)) = fzero := by
          -- Note `(q * g₁)` has degree ≤ d₂ since `g₂` has deg `d₂` and `r.length ≤ d₁ ≤ d₂`
          have hq_deg : ∀ s, d₂ - d₁ < s → polyCoeff (polyTrim q) s = fzero := by
            intro s hs
            exact Classical.byContradiction fun hne => by
              rcases polyTrim_last_ne_zero q with hnil | ⟨cq, hcq, hlast_q⟩
              · rw [hnil] at hne; exact hne rfl
              · have hq_gt : d₂ - d₁ < (polyTrim q).length - 1 := by
                  have hlt : ¬ (polyTrim q).length ≤ s := fun h => hne (polyCoeff_ge_length h)
                  omega
                let dq := (polyTrim q).length - 1
                have hlead : polyCoeff (polyMul (polyTrim q) g₁) (dq + d₁) = cq := by
                  rw [polyCoeff_polyMul]
                  have hs1 : ∀ j : Fin (dq + d₁ + 1),
                      fmul (polyCoeff (polyTrim q) j.val) (polyCoeff g₁ (dq + d₁ - j.val)) =
                      if j = ⟨dq, by omega⟩ then cq else fzero := by
                    intro j; by_cases hj : j = ⟨dq, by omega⟩
                    · subst hj
                      have hq1 : polyCoeff (polyTrim q) dq = cq := polyCoeff_last hlast_q
                      have hg11 : polyCoeff g₁ (dq + d₁ - dq) = fone := by
                        rw [Nat.add_sub_cancel_left]
                        have := polyCoeff_last hg₁.2; rw [hg₁.1, Nat.add_sub_cancel] at this; exact this
                      simp only [ite_true, hq1, hg11, fmul_one]
                    · simp only [hj, ite_false]
                      have hne' : j.val ≠ dq := fun h => hj (Fin.ext h)
                      by_cases hgt : dq < j.val
                      · rw [polyCoeff_ge_length (p := polyTrim q) (by dsimp only [dq]; omega), fzero_mul]
                      · rw [polyCoeff_ge_length (p := g₁) (by rw [hg₁.1]; omega), fmul_zero]
                  rw [finSum_congr hs1, finSum_single]
                have hsum0 : polyCoeff (polyAdd (polyMul q g₁) r) (dq + d₁) = fzero := by
                  rw [← polyCoeff_polyTrim (polyAdd (polyMul q g₁) r), ← hr_eq, polyCoeff_polyTrim]
                  exact polyCoeff_ge_length (by rw [hg₂.1]; omega)
                rw [polyCoeff_polyAdd, ← polyCoeff_polyTrim (polyMul q g₁), ← polyMul_trim_left,
                    polyCoeff_polyTrim, hlead, polyCoeff_ge_length (by omega), fadd_zero] at hsum0
                exact hcq hsum0
          -- Now expand `(polyTrim q) * g₁` exactly as above!
          have hcongr_t : ∀ t : Fin (d₂ + 1),
              fmul (polyCoeff (polyMul q g₁) t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩) =
              finSum (fun s : Fin (d₂ - d₁ + 1) =>
                if s.val ≤ t.val ∧ t.val - s.val ≤ d₁ then
                  fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ (t.val - s.val)) (x ⟨0 + t.val, by have := t.isLt; omega⟩))
                else fzero) := by
            intro t
            rw [← polyCoeff_polyTrim (polyMul q g₁), ← polyMul_trim_left, polyCoeff_polyTrim, polyCoeff_polyMul, ← finSum_mul_right]
            have htrunc : ∀ (m₁ m₂ : Nat) (f : Nat → K),
                (∀ u, min m₁ m₂ ≤ u → f u = fzero) →
                finSum (fun u : Fin m₁ => f u.val) = finSum (fun u : Fin m₂ => f u.val) := by
              intro m₁ m₂ f hf
              have hle_eq : ∀ (p q' : Nat) (hpq : p ≤ q'), (∀ u, p ≤ u → f u = fzero) →
                  finSum (fun u : Fin p => f u.val) = finSum (fun u : Fin q' => f u.val) := by
                intro p q'; induction q' with
                | zero =>
                  intro hpq _
                  have hp0 : p = 0 := by omega
                  subst hp0; rfl
                | succ q' ihq =>
                  intro hpq hfp
                  by_cases hp : p = q' + 1
                  · subst hp; rfl
                  · rw [finSum_succ, hfp q' (by omega), fadd_zero]; exact ihq (by omega) hfp
              rw [← hle_eq (min m₁ m₂) m₁ (Nat.min_le_left ..) hf,
                  ← hle_eq (min m₁ m₂) m₂ (Nat.min_le_right ..) hf]
            let f_s : Nat → K := fun s =>
              if s ≤ t.val ∧ t.val - s ≤ d₁ then
                fmul (polyCoeff (polyTrim q) s) (fmul (polyCoeff g₁ (t.val - s)) (x ⟨0 + t.val, by have := t.isLt; omega⟩))
              else fzero
            have h1 : finSum (fun s : Fin (t.val + 1) => fmul (fmul (polyCoeff (polyTrim q) s.val) (polyCoeff g₁ (t.val - s.val))) (x ⟨0 + t.val, by have := t.isLt; omega⟩)) =
                finSum (fun s : Fin (t.val + 1) => f_s s.val) := by
              apply finSum_congr; intro s; dsimp only [f_s]
              have hst : s.val ≤ t.val := by have := s.isLt; omega
              by_cases hle1 : t.val - s.val ≤ d₁
              · simp only [hst, hle1, and_self, ite_true, fmul_assoc]
              · simp only [hst, hle1, and_false, ite_false]
                rw [polyCoeff_ge_length (p := g₁) (by rw [hg₁.1]; omega), fmul_zero, fzero_mul]
            rw [h1]
            apply htrunc (t.val + 1) (d₂ - d₁ + 1) f_s
            intro u hu; dsimp only [f_s]
            by_cases hc : u ≤ t.val ∧ t.val - u ≤ d₁
            · have hgt : d₂ - d₁ < u := by omega
              simp only [hc.1, hc.2, and_self, ite_true, hq_deg u hgt, fzero_mul]
            · simp only [hc, ite_false]
          rw [finSum_congr hcongr_t, finSum_comm]
          have hzero_s : ∀ s : Fin (d₂ - d₁ + 1),
              finSum (fun t : Fin (d₂ + 1) =>
                if s.val ≤ t.val ∧ t.val - s.val ≤ d₁ then
                  fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ (t.val - s.val)) (x ⟨0 + t.val, by have := t.isLt; omega⟩))
                else fzero) = fzero := by
            intro s
            have hre : ∀ (m : Nat) (g : Nat → K),
                finSum (fun t : Fin (d₂ + 1) => if s.val ≤ t.val ∧ t.val - s.val < m then g (t.val - s.val) else fzero) =
                finSum (fun r' : Fin m => if s.val + r'.val ≤ d₂ then g r'.val else fzero) := by
              intro m; induction m with
              | zero => intro g; rw [finSum_congr (g := fun _ => fzero) (fun _ => by simp), finSum_zero]; rfl
              | succ m ihm =>
                intro g; conv => rhs; rw [finSum_succ]
                rw [← ihm g]
                have hsp : ∀ t : Fin (d₂ + 1),
                    (if s.val ≤ t.val ∧ t.val - s.val < m + 1 then g (t.val - s.val) else fzero) =
                    fadd (if s.val ≤ t.val ∧ t.val - s.val < m then g (t.val - s.val) else fzero)
                         (if t.val = s.val + m then g m else fzero) := by
                  intro t; by_cases hlt : s.val ≤ t.val ∧ t.val - s.val < m
                  · simp [hlt.1, hlt.2, show t.val - s.val < m + 1 by omega, show t.val ≠ s.val + m by omega, fadd_zero]
                  · by_cases heq : t.val = s.val + m
                    · have hcond : s.val ≤ t.val ∧ t.val - s.val < m + 1 := by omega
                      have hsub : t.val - s.val = m := by omega
                      have ha : (if s.val ≤ t.val ∧ t.val - s.val < m + 1 then g (t.val - s.val) else fzero) = g m := by
                        split
                        · exact congrArg g hsub
                        · contradiction
                      have hb : (if s.val ≤ t.val ∧ t.val - s.val < m then g (t.val - s.val) else fzero) = fzero := by
                        simp only [hlt, ite_false]
                      have hc : (if t.val = s.val + m then g m else fzero) = g m := by simp only [heq, ite_true]
                      rw [ha, hb, hc, fzero_add]
                    · simp only [hlt, heq, ite_false, fadd_zero]
                      split_ifs with hcond
                      · omega
                      · rfl
                rw [finSum_congr hsp, finSum_add]; congr 1
                by_cases hle_d : s.val + m ≤ d₂
                · simp only [hle_d, ite_true]
                  have hsn : ∀ t : Fin (d₂ + 1), (if t.val = s.val + m then g m else fzero) =
                      if t = ⟨s.val + m, by omega⟩ then g m else fzero := by
                    intro t; by_cases ht : t = ⟨s.val + m, by omega⟩
                    · subst ht; simp
                    · simp [ht, show t.val ≠ s.val + m by intro h; exact ht (Fin.ext h)]
                  rw [finSum_congr hsn, finSum_single]
                · simp only [hle_d, ite_false]
                  rw [finSum_congr (g := fun _ => fzero) (fun t => by have := t.isLt; simp [show t.val ≠ s.val + m by omega]), finSum_zero]
            have hre_app := hre (d₁ + 1) (fun r' =>
              if h : s.val + r' < n then fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ r') (x ⟨s.val + r', h⟩)) else fzero)
            have hl_eq : finSum (fun t : Fin (d₂ + 1) =>
                if s.val ≤ t.val ∧ t.val - s.val ≤ d₁ then
                  fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ (t.val - s.val)) (x ⟨0 + t.val, by have := t.isLt; omega⟩))
                else fzero) =
                finSum (fun t : Fin (d₂ + 1) =>
                if s.val ≤ t.val ∧ t.val - s.val < d₁ + 1 then
                  if h : s.val + (t.val - s.val) < n then
                    fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ (t.val - s.val)) (x ⟨s.val + (t.val - s.val), h⟩))
                  else fzero
                else fzero) := by
              apply finSum_congr; intro t
              by_cases h : s.val ≤ t.val ∧ t.val - s.val ≤ d₁
              · have hlt : s.val ≤ t.val ∧ t.val - s.val < d₁ + 1 := ⟨h.1, by omega⟩
                have hn : s.val + (t.val - s.val) < n := by have := t.isLt; omega
                simp only [h.1, h.2, hlt.2, hn, and_self, ite_true, dite_true]
                congr 1; congr 1; congr 1; exact Fin.ext (show 0 + t.val = s.val + (t.val - s.val) by omega)
              · simp only [h, show ¬ (s.val ≤ t.val ∧ t.val - s.val < d₁ + 1) by omega, ite_false]
            rw [hl_eq, hre_app]
            have hsimp : finSum (fun r' : Fin (d₁ + 1) =>
                if s.val + r'.val ≤ d₂ then
                  if h : s.val + r'.val < n then fmul (polyCoeff (polyTrim q) s.val) (fmul (polyCoeff g₁ r'.val) (x ⟨s.val + r'.val, h⟩)) else fzero
                else fzero) =
                fmul (polyCoeff (polyTrim q) s.val) (finSum (fun r' : Fin (d₁ + 1) =>
                  fmul (polyCoeff g₁ r'.val) (x ⟨s.val + r'.val, by have := s.isLt; have := r'.isLt; omega⟩))) := by
              rw [← finSum_mul_left]
              apply finSum_congr; intro r'
              have h1 : s.val + r'.val ≤ d₂ := by have := s.isLt; have := r'.isLt; omega
              have h2 : s.val + r'.val < n := by omega
              simp only [h1, h2, ite_true, dite_true]
            rw [hsimp, hx1 s.val (by have := s.isLt; omega), fmul_zero]
          rw [finSum_congr hzero_s, finSum_zero]
        -- Subtract `hqg1_0` from `hg2_0` to get `∑_{t=0}^{d₂} r_t x_t = 0`, which equals `r_k`!
        have hr_sum : finSum (fun t : Fin (d₂ + 1) => fmul (polyCoeff r t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩)) = fzero := by
          have hsp : ∀ t : Fin (d₂ + 1),
              fmul (polyCoeff g₂ t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩) =
              fadd (fmul (polyCoeff (polyMul q g₁) t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩))
                   (fmul (polyCoeff r t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩)) := by
            intro t
            have hc : polyCoeff g₂ t.val = fadd (polyCoeff (polyMul q g₁) t.val) (polyCoeff r t.val) := by
              rw [← polyCoeff_polyTrim g₂, hr_eq, polyCoeff_polyTrim, polyCoeff_polyAdd]
            rw [hc, fadd_mul]
          rw [finSum_congr hsp, finSum_add, hqg1_0, fzero_add] at hg2_0
          exact hg2_0
        have hsingle : ∀ t : Fin (d₂ + 1),
            fmul (polyCoeff r t.val) (x ⟨0 + t.val, by have := t.isLt; omega⟩) =
            if t = ⟨k, by omega⟩ then polyCoeff r k else fzero := by
          intro t; by_cases ht : t = ⟨k, by omega⟩
          · subst ht; dsimp only [x]
            rw [Nat.zero_add, recExtend_init n g₁ d₁ (vbasis ⟨k, hk⟩) k hk]
            simp [vbasis, fmul_one]
          · simp only [ht, ite_false]
            by_cases htd : t.val < d₁
            · dsimp only [x]
              rw [Nat.zero_add, recExtend_init n g₁ d₁ (vbasis ⟨k, hk⟩) t.val htd]
              have hne : (⟨t.val, htd⟩ : Fin d₁) ≠ ⟨k, hk⟩ := fun h => ht (Fin.ext (show t.val = k from congrArg Fin.val h))
              simp [vbasis, hne, fmul_zero]
            · rw [polyCoeff_ge_length (by omega), fzero_mul]
        rw [finSum_congr hsingle, finSum_single] at hr_sum
        exact hr_sum
      · exact polyCoeff_ge_length (by omega)
    refine ⟨q, ?_⟩
    rw [polyMul_comm_trim, hr_eq, hr0]
    apply polyTrim_eq_of_coeff; intro i
    rw [polyCoeff_polyAdd, polyCoeff_nil, fadd_zero]

theorem getLast?_append_singleton {α : Type} (L : List α) (a : α) :
    (L ++ [a]).getLast? = some a := by
  induction L with
  | nil => rfl
  | cons _ t ih =>
    cases t with
    | nil => rfl
    | cons _ _ => exact ih

/-- Surjectivity onto proper `(shiftMat n, shiftB n)`-invariant subspaces:
    EVERY proper `W ∈ I(A0, B0)` equals `polyRecSub n g (dimOf W)` for a monic `g` of degree `dimOf W`! -/
theorem proper_abInv_shift_eq_polyRecSub {n : Nat} (hn : 1 ≤ n)
    (W : ABInvSub (shiftMat n) (shiftB n hn)) (hproper : W ≠ abTop (shiftMat n) (shiftB n hn)) :
    ∃ (g : Poly K) (_hg : IsMonicDeg g (dimOf W.val)),
      W.val = polyRecSub n g (dimOf W.val) (by
        have hle := dimOf_le_n W.val
        have hne : dimOf W.val ≠ n := fun h => hproper (Subtype.ext ((dimOf_eq_n_iff W.val).mp h))
        omega) := by
  let d := dimOf W.val
  have hd_lt : d < n := by
    have hle := dimOf_le_n W.val
    have hne : d ≠ n := fun h => hproper (Subtype.ext ((dimOf_eq_n_iff W.val).mp h))
    omega
  rcases (isABInv_iff_friend (shiftMat n) (shiftB n hn) W.val).mp W.property with ⟨F, hF_inv⟩
  let AF := matAdd (shiftMat n) (matMul (shiftB n hn) F)
  have hAF_step : ∀ (x : Vec K n) (i : Fin n) (hi : i.val + 1 < n),
      matVec AF x i = x ⟨i.val + 1, hi⟩ := by
    intro x i hi
    have hadd : matVec AF x i = fadd (matVec (shiftMat n) x i) (matVec (matMul (shiftB n hn) F) x i) := by
      dsimp only [AF, matVec, matAdd]
      rw [← finSum_add]; apply finSum_congr; intro j; exact fadd_mul _ _ _
    rw [hadd, matVec_shiftMat]
    have hB0 : matVec (matMul (shiftB n hn) F) x i = fzero := by
      rw [matVec_mul]; dsimp only [matVec, shiftB]
      rw [finSum_succ]; simp [finSum, show i.val ≠ n - 1 by omega, fzero_mul, fzero_add]
    simp [hi, hB0, fadd_zero]
  have hAF_pow : ∀ (t : Nat) (x : Vec K n) (i : Nat) (hi : i + t < n),
      matVec (matPow AF t) x ⟨i, by omega⟩ = x ⟨i + t, hi⟩ := by
    intro t; induction t with
    | zero => intro x i hi; rw [matPow, matVec_id]; congr 1
    | succ t ih =>
      intro x i hi
      rw [matPow_succ_vec, hAF_step _ _ (show i + 1 < n by omega), ih x (i + 1) (by omega)]
      congr 1; exact Fin.ext (show i + 1 + t = i + (t + 1) by omega)
  have hpi_inj : ∀ x, W.val.mem x → (∀ k : Fin d, x ⟨k.val, by have := k.isLt; omega⟩ = fzero) → x = vzero n := by
    intro x hxW hfirst
    exact Classical.byContradiction fun hne0 => by
      have hex_j : ∃ j : Nat, ∃ hj : j < n, x ⟨j, hj⟩ ≠ fzero ∧ ∀ i : Nat, (hi : i < j) → x ⟨i, by omega⟩ = fzero := by
        have hstep : ∀ (m : Nat), (∃ i : Fin n, i.val < m ∧ x i ≠ fzero) →
            ∃ j : Nat, ∃ hj : j < n, x ⟨j, hj⟩ ≠ fzero ∧ ∀ i : Nat, (hi : i < j) → x ⟨i, by omega⟩ = fzero := by
          intro m; induction m with
          | zero => rintro ⟨i, hi, _⟩; omega
          | succ m ihm =>
            rintro ⟨i, hi, hxi⟩
            by_cases hex : ∃ i' : Fin n, i'.val < m ∧ x i' ≠ fzero
            · exact ihm hex
            · have him : i.val = m :=
                Classical.byContradiction fun h => hex ⟨i, by omega, hxi⟩
              have hmlt : m < n := by have := i.isLt; omega
              have hxm : x ⟨m, hmlt⟩ ≠ fzero := by
                have heq : (⟨m, hmlt⟩ : Fin n) = i := Fin.ext him.symm
                rw [heq]; exact hxi
              refine ⟨m, hmlt, hxm, fun r hr => Classical.byContradiction fun hxr => hex ⟨⟨r, by omega⟩, hr, hxr⟩⟩
        apply hstep n
        exact Classical.byContradiction fun h => hne0 (by
          funext i; exact Classical.byContradiction fun hxi => h ⟨i, i.isLt, hxi⟩)
      rcases hex_j with ⟨j, hj, hxj, hmin⟩
      have hj_ge_d : d ≤ j :=
        Classical.byContradiction fun hlt => hxj (hfirst ⟨j, by omega⟩)
      let vs : Fin (j + 1) → Vec K n := fun t => matVec (matPow AF t.val) x
      have hvs_W : ∀ t : Fin (j + 1), W.val.mem (vs t) := by
        intro t
        have hpow_mem : ∀ k : Nat, W.val.mem (matVec (matPow AF k) x) := by
          intro k; induction k with
          | zero => rw [matPow, matVec_id]; exact hxW
          | succ k ihk => rw [matPow_succ_vec]; exact hF_inv _ ihk
        exact hpow_mem t.val
      have hvs_li : LinIndep vs := by
        intro c hc
        have hback : ∀ (r : Nat) (hr : r ≤ j), c ⟨j - r, by omega⟩ = fzero := by
          intro r; induction r using Nat.strongRecOn with
          | ind r ihr =>
            intro hr
            have hcoord := congrFun hc ⟨r, by omega⟩
            dsimp only [vsum, vsmul, vzero, vs] at hcoord
            have hs : ∀ t : Fin (j + 1), fmul (c t) (matVec (matPow AF t.val) x ⟨r, by omega⟩) =
                if t = ⟨j - r, by omega⟩ then fmul (c ⟨j - r, by omega⟩) (x ⟨j, hj⟩) else fzero := by
              intro t; by_cases ht : t = ⟨j - r, by omega⟩
              · subst ht; simp only [ite_true]
                rw [hAF_pow (j - r) x r (by omega)]
                congr 2; exact Fin.ext (show r + (j - r) = j by omega)
              · simp only [ht, ite_false]
                by_cases hlt : t.val < j - r
                · rw [hAF_pow t.val x r (by omega), hmin (r + t.val) (by omega), fmul_zero]
                · have hgt : j - r < t.val := by
                    have hne : t.val ≠ j - r := fun h => ht (Fin.ext h)
                    omega
                  have hct : c t = fzero := by
                    have heq_t : t = ⟨j - (j - t.val), by have := t.isLt; omega⟩ :=
                      Fin.ext (show t.val = j - (j - t.val) by have := t.isLt; omega)
                    rw [heq_t]; exact ihr (j - t.val) (by omega) (by omega)
                  rw [hct, fzero_mul]
            rw [finSum_congr hs, finSum_single] at hcoord
            rcases fmul_eq_zero_iff.mp hcoord with hc0 | hx0
            · exact hc0
            · exact False.elim (hxj hx0)
        intro t
        have heq_t : t = ⟨j - (j - t.val), by have := t.isLt; omega⟩ :=
          Fin.ext (show t.val = j - (j - t.val) by have := t.isLt; omega)
        rw [heq_t]; exact hback (j - t.val) (by omega)
      have hspan_le : subLE (spanSub vs) W.val := by
        rintro y ⟨c, rfl⟩
        exact W.val.vsum_mem (f := fun t => vsmul (c t) (vs t)) (fun t => W.val.smul_mem (c t) (hvs_W t))
      have hdim_vs : dimOf (spanSub vs) = j + 1 := dimOf_eq ⟨vs, hvs_li, fun _ => Iff.rfl⟩
      have hle := dimOf_mono hspan_le
      omega
  rcases dimOf_spec W.val with ⟨bW, hbW_li, hbW_sp⟩
  let piW : Fin d → Vec K d := fun k i => bW k ⟨i.val, by have := i.isLt; omega⟩
  have hpiW_li : LinIndep piW := by
    intro c hc
    have hmem : W.val.mem (vsum (fun k => vsmul (c k) (bW k))) :=
      W.val.vsum_mem (f := fun k => vsmul (c k) (bW k))
        (fun k => W.val.smul_mem (c k) ((hbW_sp (bW k)).mpr ⟨vbasis k, vsum_vbasis bW k⟩))
    have hfirst : ∀ i : Fin d, vsum (fun k => vsmul (c k) (bW k)) ⟨i.val, by have := i.isLt; omega⟩ = fzero := by
      intro i; exact congrFun hc i
    have h0 := hpi_inj _ hmem hfirst
    exact hbW_li c h0
  have hpiW_top : spanSub piW = topSub d := (dimOf_eq_n_iff _).mp (dimOf_eq ⟨piW, hpiW_li, fun _ => Iff.rfl⟩)
  have hex_wk : ∀ k : Fin d, ∃ w : Vec K n, W.val.mem w ∧
      ∀ i : Fin d, w ⟨i.val, by have := i.isLt; omega⟩ = vbasis k i := by
    intro k
    have hmem : (spanSub piW).mem (vbasis k) := by rw [hpiW_top]; trivial
    rcases hmem with ⟨c, hc⟩
    refine ⟨vsum (fun j => vsmul (c j) (bW j)),
      W.val.vsum_mem (f := fun j => vsmul (c j) (bW j))
        (fun j => W.val.smul_mem (c j) ((hbW_sp (bW j)).mpr ⟨vbasis j, vsum_vbasis bW j⟩)),
      fun i => congrFun hc i⟩
  let wVec : Fin d → Vec K n := fun k => Classical.choose (hex_wk k)
  have hwVec_mem : ∀ k : Fin d, W.val.mem (wVec k) := fun k => (Classical.choose_spec (hex_wk k)).1
  have hwVec_init : ∀ k i : Fin d, wVec k ⟨i.val, by have := i.isLt; omega⟩ = vbasis k i :=
    fun k => (Classical.choose_spec (hex_wk k)).2
  let coeffs : Fin d → K := fun k => fneg (wVec k ⟨d, hd_lt⟩)
  let g : Poly K := polyOfCoeffs coeffs ++ [fone]
  have hg_monic : IsMonicDeg g d := by
    refine ⟨by dsimp only [g]; rw [List.length_append, polyOfCoeffs_length]; simp, ?_⟩
    exact getLast?_append_singleton _ fone
  have hg_coeff : ∀ k : Fin d, polyCoeff g k.val = coeffs k := by
    intro k
    -- Helper: `polyCoeff (polyOfCoeffs c ++ [fone]) k = c k`
    have hpc : ∀ (m : Nat) (c : Fin m → K) (j : Fin m),
        polyCoeff (polyOfCoeffs c ++ [fone]) j.val = c j := by
      intro m; induction m with
      | zero => intro _ j; exact Fin.elim0 j
      | succ m ihm =>
        intro c j
        cases hj : j.val with
        | zero =>
          have hj0 : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj
          subst hj0; rfl
        | succ t =>
          have ht : t < m := by have := j.isLt; omega
          have hjeq : j = ⟨t + 1, Nat.succ_lt_succ ht⟩ := Fin.ext hj
          subst hjeq
          change polyCoeff (polyOfCoeffs (fun r : Fin m => c ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ++ [fone]) t = _
          exact ihm (fun r : Fin m => c ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ⟨t, ht⟩
    exact hpc d coeffs k
  -- Every `x ∈ W` satisfies `x_d + ∑_{k=0}^{d-1} g_k x_k = 0`!
  have hx_at0 : ∀ x, W.val.mem x →
      finSum (fun j : Fin (d + 1) => fmul (polyCoeff g j.val) (x ⟨j.val, by have := j.isLt; omega⟩)) = fzero := by
    intro x hx
    -- `x = ∑_{k=0}^{d-1} x_k wVec k` (same first `d` coordinates, both in `W`, apply `hpi_inj`!)
    let y := vsum (fun k : Fin d => vsmul (x ⟨k.val, by have := k.isLt; omega⟩) (wVec k))
    have hy_mem : W.val.mem y := W.val.vsum_mem (f := fun k : Fin d => vsmul (x ⟨k.val, by have := k.isLt; omega⟩) (wVec k)) (fun k => W.val.smul_mem _ (hwVec_mem k))
    have hxy : x = y := by
      have hdiff0 : vadd x (vneg y) = vzero n := by
        apply hpi_inj _ (W.val.add_mem hx (W.val.neg_mem hy_mem))
        intro i; dsimp only [vadd, vneg, y, vsum, vsmul]
        have hs : ∀ k : Fin d, fmul (x ⟨k.val, by have := k.isLt; omega⟩) (wVec k ⟨i.val, by have := i.isLt; omega⟩) =
            if k = i then x ⟨i.val, by have := i.isLt; omega⟩ else fzero := by
          intro k; rw [hwVec_init k i]; dsimp only [vbasis]
          by_cases hki : k = i
          · subst hki; simp [fmul_one]
          · have hik : i ≠ k := Ne.symm hki; simp [hki, hik, fmul_zero]
        rw [finSum_congr hs, finSum_single, fadd_neg]
      funext r
      have hr := congrFun hdiff0 r; dsimp only [vadd, vneg, vzero] at hr
      have := congrArg (fun z => fadd z (y r)) hr
      rw [fadd_assoc, fneg_add, fadd_zero, fzero_add] at this
      exact this
    rw [finSum_succ]
    have hgd : polyCoeff g d = fone := by
      have := polyCoeff_last hg_monic.2; rw [hg_monic.1, Nat.add_sub_cancel] at this; exact this
    rw [hgd, fone_mul]
    have hxd : x ⟨d, hd_lt⟩ = finSum (fun k : Fin d => fmul (x ⟨k.val, by have := k.isLt; omega⟩) (wVec k ⟨d, hd_lt⟩)) :=
      congrFun hxy ⟨d, hd_lt⟩
    rw [hxd]
    have hneg_sum : finSum (fun k : Fin d => fmul (polyCoeff g k.val) (x ⟨k.val, by have := k.isLt; omega⟩)) =
        fneg (finSum (fun k : Fin d => fmul (x ⟨k.val, by have := k.isLt; omega⟩) (wVec k ⟨d, hd_lt⟩))) := by
      rw [← finSum_neg]
      apply finSum_congr; intro k
      rw [hg_coeff k]; dsimp only [coeffs]; rw [fneg_mul, fmul_comm]
    rw [hneg_sum, fneg_add]
  -- Apply `hx_at0` to `AF^i x ∈ W` for every `i + d < n` to get `W ⊆ polyRecSub n g d`!
  have hW_le : subLE W.val (polyRecSub n g d hd_lt) := by
    intro x hx i hi
    have hpow_mem : ∀ k : Nat, W.val.mem (matVec (matPow AF k) x) := by
      intro k; induction k with
      | zero => rw [matPow, matVec_id]; exact hx
      | succ k ihk => rw [matPow_succ_vec]; exact hF_inv _ ihk
    have h0 := hx_at0 (matVec (matPow AF i) x) (hpow_mem i)
    have hcongr : ∀ j : Fin (d + 1),
        fmul (polyCoeff g j.val) (matVec (matPow AF i) x ⟨j.val, by have := j.isLt; omega⟩) =
        fmul (polyCoeff g j.val) (x ⟨i + j.val, by have := j.isLt; omega⟩) := by
      intro j; rw [hAF_pow i x j.val (by have := j.isLt; omega)]
      congr 2; exact Fin.ext (show j.val + i = i + j.val by omega)
    rw [finSum_congr hcongr] at h0; exact h0
  refine ⟨g, hg_monic, eq_of_le_of_dim_eq hW_le (polyRecSub_dim g hd_lt hg_monic).symm⟩

/-- Finite enumeration of all monic polynomials of exact degree `d` over a finite field `K` (`|K| = q`). -/
def finEnumMonicDeg {q : Nat} (fc : FinCard K q) (d : Nat) :
    FinEnum { p : Poly K // IsMonicDeg p d } :=
  let φ : Vec K d → { p : Poly K // IsMonicDeg p d } := fun c =>
    ⟨polyOfCoeffs c ++ [fone],
      ⟨by rw [List.length_append, polyOfCoeffs_length]; simp,
       getLast?_append_singleton _ fone⟩⟩
  have hpc : ∀ (m : Nat) (c : Fin m → K) (j : Fin m),
      polyCoeff (polyOfCoeffs c ++ [fone]) j.val = c j := by
    intro m; induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ihm =>
      intro c j
      cases hj : j.val with
      | zero => have : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj; subst this; rfl
      | succ t =>
        have ht : t < m := by have := j.isLt; omega
        have : j = ⟨t + 1, Nat.succ_lt_succ ht⟩ := Fin.ext hj; subst this
        exact ihm (fun r : Fin m => c ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ⟨t, ht⟩
  { elems := (finEnumVec fc d).elems.map φ
    nodup := nodup_map_inj (finEnumVec fc d).nodup (fun c₁ c₂ heq => by
      funext j
      have hval := congrArg Subtype.val heq
      have hc := congrArg (fun p => polyCoeff p j.val) hval
      dsimp only [φ] at hc
      rw [hpc d c₁ j, hpc d c₂ j] at hc; exact hc)
    complete := fun p => by
      rw [List.mem_map]
      let c : Vec K d := fun j => polyCoeff p.val j.val
      refine ⟨c, (finEnumVec fc d).complete c, Subtype.ext ?_⟩
      apply poly_eq_of_len_and_coeff
      · dsimp only [φ]; rw [List.length_append, polyOfCoeffs_length, p.property.1]; simp
      · intro i
        by_cases hi : i < d
        · exact hpc d c ⟨i, hi⟩
        · by_cases hid : i = d
          · have h1 : polyCoeff (polyOfCoeffs c ++ [fone]) i = fone := by
              rw [hid]
              have hl : (polyOfCoeffs c ++ [fone]).getLast? = some fone := getLast?_append_singleton _ fone
              have := polyCoeff_last hl
              rw [List.length_append, polyOfCoeffs_length] at this; exact this
            have h2 : polyCoeff p.val i = fone := by
              rw [hid]
              have := polyCoeff_last p.property.2
              rw [p.property.1, Nat.add_sub_cancel] at this; exact this
            exact h1.trans h2.symm
          · rw [polyCoeff_ge_length (by rw [List.length_append, polyOfCoeffs_length]; simp; omega),
                polyCoeff_ge_length (by rw [p.property.1]; omega)] }

theorem finEnumMonicDeg_length {q : Nat} (fc : FinCard K q) (d : Nat) :
    (finEnumMonicDeg fc d).elems.length = q ^ d := by
  dsimp only [finEnumMonicDeg]; rw [List.length_map, finEnumVec_length]

/-- Finite enumeration of `MonicPolyLt K n` over a finite field `K` (`|K| = q`). -/
def finEnumMonicLt {q : Nat} (fc : FinCard K q) (n : Nat) : FinEnum (MonicPolyLt K n) :=
  let L : List (MonicPolyLt K n) :=
    (List.finRange n).flatMap (fun d =>
      (finEnumMonicDeg fc d.val).elems.map (fun p => ⟨p.val, ⟨d.val, d.isLt, p.property⟩⟩))
  { elems := L
    nodup := by
      have hflat : ∀ M : List (Fin n), M.Nodup →
          (M.flatMap (fun d =>
            (finEnumMonicDeg fc d.val).elems.map (fun p =>
              (⟨p.val, ⟨d.val, d.isLt, p.property⟩⟩ : MonicPolyLt K n)))).Nodup := by
        intro M; induction M with
        | nil => intro _; exact List.nodup_nil
        | cons d t ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨nodup_map_inj (finEnumMonicDeg fc d.val).nodup (fun a b h => Subtype.ext (congrArg (fun x : MonicPolyLt K n => x.val) h)),
            ih hnd.2, ?_⟩
          rintro x hx y hy rfl
          rw [List.mem_map] at hx
          rw [List.mem_flatMap] at hy
          rcases hx with ⟨p1, _, rfl⟩
          rcases hy with ⟨d2, hd2, hy2⟩
          rw [List.mem_map] at hy2
          rcases hy2 with ⟨p2, _, hp2⟩
          have hlen1 := p1.property.1
          have hlen2 := p2.property.1
          have hpeq : p2.val = p1.val := congrArg Subtype.val hp2
          rw [hpeq] at hlen2
          have hd_eq : d = d2 := Fin.ext (by omega)
          exact hnd.1 (hd_eq ▸ hd2)
      exact hflat (List.finRange n) (List.nodup_finRange n)
    complete := fun p => by
      rcases p.property with ⟨d, hd, hmon⟩
      dsimp only [L]
      rw [List.mem_flatMap]
      refine ⟨⟨d, hd⟩, List.mem_finRange _, ?_⟩
      rw [List.mem_map]
      exact ⟨⟨p.val, hmon⟩, (finEnumMonicDeg fc d).complete _, rfl⟩ }

/-- Canonical Möbius function on `MonicPolyLt K n` under polynomial divisibility. -/
noncomputable def mobiusPolyLt {q : Nat} (fc : FinCard K q) (n : Nat) :
    MonicPolyLt K n → MonicPolyLt K n → Int :=
  mobiusOfRank (fun g f => polyDiv g.val f.val) monicDeg (finEnumMonicLt fc n).elems

/-- Sum of `μ_{K[t]}(1, g)` over all monic polynomials `g` of exact degree `d` (`d < n`). -/
noncomputable def polyMobiusDegSum {q : Nat} (fc : FinCard K q) (n : Nat) (d : Nat) (hd : d < n) : Int :=
  listSum (finEnumMonicDeg fc d).elems (fun g =>
    mobiusPolyLt fc n ⟨[fone], ⟨0, by omega, ⟨rfl, rfl⟩⟩⟩ ⟨g.val, ⟨d, hd, g.property⟩⟩)

/-- **Polynomial Möbius Vanishing Identity**:
    Over ANY finite field `F_q` (`|K| = q`), the degree-`d` Möbius sum `S(d) = ∑_{deg g = d} μ_{K[t]}(1, g)`
    satisfies `S(0) = 1`, `S(1) = -q`, and `S(d) = 0` for ALL `2 ≤ d < n`! -/
theorem polyMobiusDegSum_values {q : Nat} (fc : FinCard K q) (n : Nat) :
    ∀ (d : Nat) (hd : d < n),
      polyMobiusDegSum fc n d hd = if d = 0 then 1 else if d = 1 then -(q : Int) else 0 := by
  let botP : (hn : 1 ≤ n) → MonicPolyLt K n := fun hn => ⟨[fone], ⟨0, hn, ⟨rfl, rfl⟩⟩⟩
  -- For any `N < n` with `1 ≤ N`, `∑_{d=0}^N S(d) * q^(N - d) = 0`!
  have hconv : ∀ (N : Nat) (hN : N < n) (hN1 : 1 ≤ N),
      listSum (List.finRange (N + 1)) (fun d =>
        polyMobiusDegSum fc n d.val (by have := d.isLt; omega) * ((q : Int) ^ (N - d.val))) = 0 := by
    intro N hN hN1
    have hn1 : 1 ≤ n := by omega
    have hleft := mobiusOfRank_isLeftMobius
      (fun g f : MonicPolyLt K n => polyDiv g.val f.val) monicDeg
      (finEnumMonicLt fc n).elems (finEnumMonicLt fc n).nodup (botP hn1)
      ((finEnumMonicLt fc n).complete _)
      (fun f => polyDiv_one f.val)
      (fun g => polyDiv_refl g.val)
      (fun g f hdiv hne =>
        polyDiv_monic_strict_deg (monicDeg_spec g).2 (monicDeg_spec f).2 hdiv (fun h => hne (Subtype.ext h)))
    -- Sum `∑_{g | f} μ(1, g) = 0` over ALL monic `f` of degree `N`!
    have hzero_all : listSum (finEnumMonicDeg fc N).elems (fun f =>
        listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec (polyDiv g.val f.val)))
          (fun g => mobiusPolyLt fc n (botP hn1) g)) = 0 := by
      have hz : ∀ f ∈ (finEnumMonicDeg fc N).elems,
          listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec (polyDiv g.val f.val)))
            (fun g => mobiusPolyLt fc n (botP hn1) g) = 0 := by
        intro f _
        let f' : MonicPolyLt K n := ⟨f.val, ⟨N, hN, f.property⟩⟩
        have h := hleft f' ((finEnumMonicLt fc n).complete f')
        have hne : f' ≠ botP hn1 := fun heq => by
          have hl := congrArg (fun p : MonicPolyLt K n => p.val.length) heq
          dsimp only [f', botP] at hl; rw [f.property.1] at hl; simp at hl; omega
        rw [cdec_false hne] at h; exact h
      rw [listSum_congr _ _ _ hz, listSum_zero]
    -- Swap the double sum: `∑_{deg f = N} ∑_{g | f} μ(1, g) = ∑_{g ∈ MonicPolyLt} μ(1, g) * |{deg f = N : g | f}|`!
    have hswap : ∀ {α β : Type} (A : List α) (B : List β) (F : α → β → Int),
        listSum A (fun a => listSum B (fun b => F a b)) =
        listSum B (fun b => listSum A (fun a => F a b)) := by
      intro α β A B F; induction A with
      | nil => exact (listSum_zero B).symm
      | cons a t ih => simp only [listSum, ih, ← listSum_add]
    have hswap_app : listSum (finEnumMonicDeg fc N).elems (fun f =>
        listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec (polyDiv g.val f.val)))
          (fun g => mobiusPolyLt fc n (botP hn1) g)) =
        listSum (finEnumMonicLt fc n).elems (fun g =>
          mobiusPolyLt fc n (botP hn1) g *
            (((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length : Int)) := by
      have h1 : listSum (finEnumMonicDeg fc N).elems (fun f =>
          listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec (polyDiv g.val f.val)))
            (fun g => mobiusPolyLt fc n (botP hn1) g)) =
          listSum (finEnumMonicDeg fc N).elems (fun f =>
          listSum (finEnumMonicLt fc n).elems (fun g =>
            if cdec (polyDiv g.val f.val) then mobiusPolyLt fc n (botP hn1) g else 0)) := by
        apply listSum_congr; intro f _; exact listSum_filter_eq_sum_ite _ _ _
      rw [h1, hswap]
      apply listSum_congr; intro g _
      rw [← listSum_filter_eq_sum_ite, listSum_const, Int.mul_comm]
    rw [hswap_app] at hzero_all
    -- For each `g ∈ MonicPolyLt K n`, count `|{deg f = N : g | f}| = if monicDeg g ≤ N then q^(N - monicDeg g) else 0`!
    have hcount : ∀ g : MonicPolyLt K n,
        ((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length =
        if monicDeg g ≤ N then q ^ (N - monicDeg g) else 0 := by
      intro g
      have hgm := (monicDeg_spec g).2
      by_cases hle : monicDeg g ≤ N
      · simp only [hle, ite_true]
        let φ : { h : Poly K // IsMonicDeg h (N - monicDeg g) } → { f : Poly K // IsMonicDeg f N } :=
          fun h => ⟨polyTrim (polyMul g.val h.val), by
            have hm := polyMul_monic hgm h.property
            have heq : monicDeg g + (N - monicDeg g) = N := by omega
            rw [heq] at hm; exact hm⟩
        have hlen := list_length_eq_of_bij
          (M := (finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val)))
          (finEnumMonicDeg fc (N - monicDeg g)).nodup
          ((finEnumMonicDeg fc N).nodup.filter _) φ
          (fun h _ => by
            rw [List.mem_filter, cdec_eq_true]
            refine ⟨(finEnumMonicDeg fc N).complete _, ⟨h.val, ?_⟩⟩
            dsimp only [φ]
            have hm := polyMul_monic hgm h.property
            have heq : monicDeg g + (N - monicDeg g) = N := by omega
            rw [heq] at hm
            rw [polyTrim_of_monic hm])
          (fun h₁ _ h₂ _ heq => Subtype.ext (polyMul_monic_cancel_left hgm h₁.property h₂.property (congrArg Subtype.val heq)))
          (fun f hf => by
            rw [List.mem_filter, cdec_eq_true] at hf
            rcases polyDiv_monic_quotient hgm f.property hf.2 with ⟨_, hq, hq_mon, hq_eq⟩
            exact ⟨⟨hq, hq_mon⟩, (finEnumMonicDeg fc _).complete _, Subtype.ext hq_eq⟩)
        rw [finEnumMonicDeg_length] at hlen; exact hlen.symm
      · simp only [hle, ite_false]
        have hnil : (finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro f _
          simp only [Bool.not_eq_true]
          exact cdec_false (fun hdiv => hle (polyDiv_monic_quotient hgm f.property hdiv).1)
        rw [hnil]; rfl
    -- Group `finEnumMonicLt fc n` by `monicDeg g`!
    have hgroup := listSum_fiber_group (finEnumMonicLt fc n).elems (List.finRange n)
      (List.nodup_finRange n) (fun g => ⟨monicDeg g, (monicDeg_spec g).1⟩)
      (fun _ _ => List.mem_finRange _)
      (fun g => mobiusPolyLt fc n (botP hn1) g *
        (((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length : Int))
    rw [hgroup] at hzero_all
    -- Evaluate each degree-`d` fiber!
    have hfiber : ∀ d : Fin n,
        listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec ((⟨monicDeg g, (monicDeg_spec g).1⟩ : Fin n) = d)))
          (fun g => mobiusPolyLt fc n (botP hn1) g *
            (((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length : Int)) =
        if d.val ≤ N then polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val)) else 0 := by
      intro d
      by_cases hle : d.val ≤ N
      · simp only [hle, ite_true]
        have hconst : listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec ((⟨monicDeg g, (monicDeg_spec g).1⟩ : Fin n) = d)))
            (fun g => mobiusPolyLt fc n (botP hn1) g *
              (((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length : Int)) =
            listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec ((⟨monicDeg g, (monicDeg_spec g).1⟩ : Fin n) = d)))
              (fun g => ((q : Int) ^ (N - d.val)) * mobiusPolyLt fc n (botP hn1) g) := by
          apply listSum_congr; intro g hg
          rw [List.mem_filter, cdec_eq_true] at hg
          have hdg : monicDeg g = d.val := congrArg Fin.val hg.2
          rw [hcount g, hdg]
          simp only [hle, ite_true, Int.natCast_pow, Int.mul_comm]
        rw [hconst, listSum_mul_const, Int.mul_comm]
        congr 1
        -- Biject fiber `{g ∈ MonicPolyLt : deg g = d}` with `finEnumMonicDeg fc d`!
        let emb : { p : Poly K // IsMonicDeg p d.val } → MonicPolyLt K n :=
          fun p => ⟨p.val, ⟨d.val, d.isLt, p.property⟩⟩
        have hmap_s : polyMobiusDegSum fc n d.val d.isLt =
            listSum ((finEnumMonicDeg fc d.val).elems.map emb) (fun g => mobiusPolyLt fc n (botP hn1) g) := by
          dsimp only [polyMobiusDegSum]
          have hm : ∀ (L : List { p : Poly K // IsMonicDeg p d.val }),
              listSum L (fun p => mobiusPolyLt fc n (botP hn1) (emb p)) =
              listSum (L.map emb) (fun g => mobiusPolyLt fc n (botP hn1) g) := by
            intro L; induction L with
            | nil => rfl
            | cons a t ih => simp [listSum, ih]
          exact hm _
        rw [hmap_s]
        apply listSum_eq_of_nodup_equiv ((finEnumMonicLt fc n).nodup.filter _)
          (nodup_map_inj (finEnumMonicDeg fc d.val).nodup (fun a b h => Subtype.ext (congrArg (fun x : MonicPolyLt K n => x.val) h)))
        intro g
        rw [List.mem_filter, cdec_eq_true, List.mem_map]
        constructor
        · rintro ⟨_, hdeg⟩
          have hdg : monicDeg g = d.val := congrArg Fin.val hdeg
          have hmon : IsMonicDeg g.val d.val := hdg ▸ (monicDeg_spec g).2
          exact ⟨⟨g.val, hmon⟩, (finEnumMonicDeg fc d.val).complete _, rfl⟩
        · rintro ⟨p, _, rfl⟩
          refine ⟨(finEnumMonicLt fc n).complete _, Fin.ext ?_⟩
          change monicDeg (emb p) = d.val
          unfold monicDeg; dsimp only [emb]; rw [p.property.1]; omega
      · simp only [hle, ite_false]
        have hz : ∀ g ∈ (finEnumMonicLt fc n).elems.filter (fun g => cdec ((⟨monicDeg g, (monicDeg_spec g).1⟩ : Fin n) = d)),
            mobiusPolyLt fc n (botP hn1) g *
              (((finEnumMonicDeg fc N).elems.filter (fun f => cdec (polyDiv g.val f.val))).length : Int) = 0 := by
          intro g hg
          rw [List.mem_filter, cdec_eq_true] at hg
          have hdg : monicDeg g = d.val := congrArg Fin.val hg.2
          rw [hcount g, hdg]; simp [hle]
        rw [listSum_congr _ _ _ hz, listSum_zero]
    rw [listSum_congr _ _ _ (fun d _ => hfiber d)] at hzero_all
    have hres : listSum (List.finRange n) (fun d : Fin n =>
        if d.val ≤ N then polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val)) else 0) =
        listSum (List.finRange (N + 1)) (fun d : Fin (N + 1) =>
          polyMobiusDegSum fc n d.val (by have := d.isLt; omega) * ((q : Int) ^ (N - d.val))) := by
      let embN : Fin (N + 1) → Fin n := fun d => ⟨d.val, by have := d.isLt; omega⟩
      have hite : listSum (List.finRange n) (fun d : Fin n =>
          if d.val ≤ N then polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val)) else 0) =
          listSum ((List.finRange n).filter (fun d : Fin n => decide (d.val ≤ N))) (fun d : Fin n =>
            polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val))) := by
        rw [listSum_filter_eq_sum_ite]
        apply listSum_congr; intro d _; by_cases h : d.val ≤ N <;> simp [h]
      rw [hite]
      have hmap_s : listSum (List.finRange (N + 1)) (fun d : Fin (N + 1) =>
          polyMobiusDegSum fc n d.val (by have := d.isLt; omega) * ((q : Int) ^ (N - d.val))) =
          listSum ((List.finRange (N + 1)).map embN) (fun d : Fin n =>
            polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val))) := by
        have hm : ∀ (L : List (Fin (N + 1))),
            listSum L (fun d => polyMobiusDegSum fc n d.val (by have := d.isLt; omega) * ((q : Int) ^ (N - d.val))) =
            listSum (L.map embN) (fun d : Fin n => polyMobiusDegSum fc n d.val d.isLt * ((q : Int) ^ (N - d.val))) := by
          intro L; induction L with
          | nil => rfl
          | cons a t ih => simp [listSum, ih, embN]
        exact hm _
      rw [hmap_s]
      apply listSum_eq_of_nodup_equiv ((List.nodup_finRange n).filter _)
        (nodup_map_inj (List.nodup_finRange (N + 1)) (fun a b h => Fin.ext (congrArg (fun x : Fin n => x.val) h)))
      intro d
      rw [List.mem_filter, List.mem_map]
      simp only [List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · intro hle; exact ⟨⟨d.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨e, rfl⟩; dsimp only [embN]; have := e.isLt; omega
    rw [← hres]; exact hzero_all
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    cases d with
    | zero =>
      dsimp only [polyMobiusDegSum]
      have h1 : (finEnumMonicDeg fc 0).elems = [⟨[fone], ⟨rfl, rfl⟩⟩] := by
        apply nodup_eq_singleton (finEnumMonicDeg fc 0).nodup ⟨[fone], ⟨rfl, rfl⟩⟩
        intro p; constructor
        · intro _; apply Subtype.ext
          cases hp : p.val with
          | nil => have := p.property.1; rw [hp] at this; simp at this
          | cons a t => cases t with
            | nil => have := p.property.2; rw [hp] at this; simp at this; subst this; rfl
            | cons _ _ => have := p.property.1; rw [hp] at this; simp at this
        · rintro rfl; exact (finEnumMonicDeg fc 0).complete _
      rw [h1]
      simp only [listSum, Int.add_zero, ite_true]
      unfold mobiusPolyLt mobiusOfRank
      cases monicDeg (⟨[fone], ⟨0, hd, ⟨rfl, rfl⟩⟩⟩ : MonicPolyLt K n) with
      | zero => dsimp only [mobiusByRankAux]; rw [cdec_true rfl]; rfl
      | succ _ => dsimp only [mobiusByRankAux]; rw [cdec_true rfl]; rfl
    | succ d' =>
      have hc := hconv (d' + 1) hd (by omega)
      have hmem : (⟨d' + 1, Nat.lt_succ_self _⟩ : Fin (d' + 2)) ∈ List.finRange (d' + 2) := List.mem_finRange _
      rw [listSum_erase_mem (List.nodup_finRange _) hmem] at hc
      simp only [Nat.sub_self, Int.pow_zero, Int.mul_one] at hc
      cases d' with
      | zero =>
        have hflt : (List.finRange 2).filter (fun x => cdec (x ≠ ⟨1, by omega⟩)) = [⟨0, by omega⟩] := by
          apply nodup_eq_singleton ((List.nodup_finRange 2).filter _) ⟨0, by omega⟩
          intro x; rw [List.mem_filter, cdec_eq_true]
          constructor
          · rintro ⟨_, hne⟩; exact Fin.ext (show x.val = 0 by have := x.isLt; have : x.val ≠ 1 := fun h => hne (Fin.ext h); omega)
          · rintro rfl; exact ⟨List.mem_finRange _, fun h => by have := congrArg Fin.val h; simp at this⟩
        rw [hflt] at hc
        simp only [listSum, Int.add_zero, Nat.sub_zero] at hc
        rw [ih 0 (by omega) (by omega)] at hc
        simp only [ite_true, Int.one_mul, Nat.zero_add, Int.pow_one] at hc
        have hne0 : (0 + 1 : Nat) ≠ 0 := by omega
        simp only [hne0, ite_false, ite_true, Nat.zero_add] at hc ⊢
        omega
      | succ d'' =>
        have h0mem : (⟨0, by omega⟩ : Fin (d'' + 3)) ∈ (List.finRange (d'' + 3)).filter (fun x => cdec (x ≠ ⟨d'' + 2, by omega⟩)) := by
          rw [List.mem_filter, cdec_eq_true]
          exact ⟨List.mem_finRange _, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        rw [listSum_erase_mem ((List.nodup_finRange _).filter _) h0mem] at hc
        have h1mem : (⟨1, by omega⟩ : Fin (d'' + 3)) ∈ ((List.finRange (d'' + 3)).filter (fun x => cdec (x ≠ ⟨d'' + 2, by omega⟩))).filter (fun x => cdec (x ≠ ⟨0, by omega⟩)) := by
          rw [List.mem_filter, List.mem_filter, cdec_eq_true, cdec_eq_true]
          exact ⟨⟨List.mem_finRange _, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        rw [listSum_erase_mem (((List.nodup_finRange _).filter _).filter _) h1mem] at hc
        have hrest0 : listSum ((((List.finRange (d'' + 3)).filter (fun x => cdec (x ≠ ⟨d'' + 2, by omega⟩))).filter (fun x => cdec (x ≠ ⟨0, by omega⟩))).filter (fun x => cdec (x ≠ ⟨1, by omega⟩)))
            (fun d => polyMobiusDegSum fc n d.val (by have := d.isLt; omega) * ((q : Int) ^ (d'' + 2 - d.val))) = 0 := by
          have hz : ∀ x ∈ (((List.finRange (d'' + 3)).filter (fun x => cdec (x ≠ ⟨d'' + 2, by omega⟩))).filter (fun x => cdec (x ≠ ⟨0, by omega⟩))).filter (fun x => cdec (x ≠ ⟨1, by omega⟩)),
              polyMobiusDegSum fc n x.val (by have := x.isLt; omega) * ((q : Int) ^ (d'' + 2 - x.val)) = 0 := by
            intro x hx
            rw [List.mem_filter, List.mem_filter, List.mem_filter, cdec_eq_true, cdec_eq_true, cdec_eq_true] at hx
            have hneN : x.val ≠ d'' + 2 := fun h => hx.1.1.2 (Fin.ext h)
            have hne0 : x.val ≠ 0 := fun h => hx.1.2 (Fin.ext h)
            have hne1 : x.val ≠ 1 := fun h => hx.2 (Fin.ext h)
            have hlt : x.val < d'' + 2 := by have := x.isLt; omega
            rw [ih x.val hlt (by omega)]
            simp [hne0, hne1]
          rw [listSum_congr _ _ _ hz, listSum_zero]
        rw [hrest0, Int.add_zero] at hc
        rw [ih 0 (by omega) (by omega), ih 1 (by omega) (by omega)] at hc
        simp only [ite_true, Nat.one_ne_zero, ite_false, Nat.sub_zero, Int.one_mul] at hc
        have hpow : -((q : Int)) * (q : Int) ^ (d'' + 2 - 1) = -((q : Int) ^ (d'' + 2)) := by
          have heq : d'' + 2 - 1 = d'' + 1 := by omega
          rw [heq, Int.neg_mul, Int.mul_comm, ← Int.pow_succ]
        rw [hpow, Int.add_right_neg, Int.add_zero] at hc
        have hne0 : d'' + 2 ≠ 0 := by omega
        have hne1 : d'' + 2 ≠ 1 := by omega
        simp only [hne0, hne1, ite_false]
        exact hc

/-- **THEOREM 6 (`single_input_poly_divisibility_iso_and_mobius_q_minus_1`)**:
    For EVERY single-input controllable pair `(A, B)` (`m = 1`, `n ≥ 2`) over ANY `Field K`:
      1. **Proper-avoidance**: every proper `W ∈ I(A, B)` avoids the input vector `b = B e_0`;
      2. **Explicit Order Isomorphism**: `I(A, B) \ {K^n} ≅ (MonicPolyLt K n, |)` (monic polynomials
         of degree `< n` under divisibility, preserving dimension = degree);
      3. **Proper-Interval Distributivity**: EVERY proper interval `[0, W]` (`W < K^n`) in `I(A, B)`
         is a distributive lattice;
      4. **Universal Finite-Field Möbius Law**: over ANY finite field `K` (`|K| = q`), for EVERY `n ≥ 2`,
         `μ_{I(A,B)}(0, F_q^n) = q - 1` (independent of `n`!). -/
theorem single_input_poly_divisibility_iso_and_mobius_q_minus_1
    {n : Nat} (hn2 : 2 ≤ n) (A : Mat K n n) (B : Mat K n 1)
    (hctrl : IsControllable A B) :
    -- (1) Proper `W ∈ I(A, B)` avoids `b = B e_0`
    (∀ W : ABInvSub A B, W ≠ abTop A B → ¬ W.val.mem (fun i => B i ⟨0, Nat.zero_lt_one⟩)) ∧
    -- (2) Explicit order isomorphism `I(A, B) \ {K^n} ≅ (MonicPolyLt K n, |)`
    (∃ (Φ : MonicPolyLt K n → ABInvSub A B),
      (∀ p, Φ p ≠ abTop A B) ∧
      (∀ p, dimOf (Φ p).val = monicDeg p) ∧
      (∀ p₁ p₂, polyDiv p₁.val p₂.val ↔ subLE (Φ p₁).val (Φ p₂).val) ∧
      (∀ W : ABInvSub A B, W ≠ abTop A B → ∃ p, Φ p = W)) ∧
    -- (3) Every proper interval `[0, W]` (`W < K^n`) in `I(A, B)` is distributive!
    (∀ W : ABInvSub A B, W ≠ abTop A B →
      ∀ U₁ U₂ U₃ : ABInvSub A B,
        subLE U₁.val W.val → subLE U₂.val W.val → subLE U₃.val W.val →
        abMeet U₁ (abJoin U₂ U₃) = abJoin (abMeet U₁ U₂) (abMeet U₁ U₃)) ∧
    -- (4) Over ANY finite field `|K| = q`, `μ_{I(A, B)}(0, F_q^n) = q - 1` for ALL `n ≥ 2`!
    (∀ (q : Nat) (fc : FinCard K q),
      mobiusABInv fc A B (abBot A B) (abTop A B) = (q : Int) - 1) := by
  have hn1 : 1 ≤ n := by omega
  let b : Vec K n := fun i => B i ⟨0, Nat.zero_lt_one⟩
  have himB_eq : imSub B = lineSub b := by
    apply Subspace.ext; intro x; constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u ⟨0, Nat.zero_lt_one⟩, ?_⟩
      funext i; dsimp only [matVec, vsmul, b]
      rw [finSum_succ]; simp [finSum, fzero_add, fmul_comm]
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ => a, ?_⟩
      funext i; dsimp only [matVec, vsmul, b]
      rw [finSum_succ]; simp [finSum, fzero_add, fmul_comm]
  -- (1) Proper `W ∈ I(A, B)` avoids `b`!
  have hpart1 : ∀ W : ABInvSub A B, W ≠ abTop A B → ¬ W.val.mem b := by
    intro W hne hbW
    have hB_le : subLE (imSub B) W.val := by
      rw [himB_eq]; rintro x ⟨a, rfl⟩; exact W.val.smul_mem a hbW
    have hAinv : ∀ x, W.val.mem x → W.val.mem (matVec A x) := by
      intro x hx
      rcases W.property x hx with ⟨u, v, hu, hv, heq⟩
      rw [heq]; exact W.val.add_mem hu (hB_le v hv)
    exact hne (Subtype.ext (hctrl W.val hAinv hB_le))
  -- Change of basis from `(A, B)` to Brunovsky shift `(shiftMat n, shiftB n hn1)`!
  have hb_ne : b ≠ vzero n := fun hb0 => by
    have htop := hctrl (botSub n)
      (fun x hx => by rw [show x = vzero n from hx, matVec_zero]; rfl)
      (by rw [himB_eq]; rintro x ⟨a, rfl⟩; rw [hb0]; exact (botSub n).smul_mem a rfl)
    have hd := congrArg dimOf htop
    rw [dimOf_bot, dimOf_top] at hd; omega
  have hBu : matVec B (fun _ : Fin 1 => fone) = b := by
    funext i; dsimp only [matVec, b]; rw [finSum_succ]; simp [finSum, fzero_add, fmul_one]
  rcases heymann_lemma hn1 A B hctrl (u := fun _ => fone) (hBu.symm ▸ hb_ne) with ⟨F_hey, hsic_hey⟩
  let f0 : Poly K := polyShiftPow n [fone]
  have hf0 : IsMonicDeg f0 n := by
    dsimp only [f0]
    refine ⟨by rw [polyShiftPow_length]; simp, ?_⟩
    rw [polyShiftPow_getLast? n (by simp)]; rfl
  rcases control_canonical_pole_placement hn1 (matAdd A (matMul B F_hey)) B (fun _ : Fin 1 => fone) hsic_hey f0 hf0
    with ⟨F_cc, hsic0, hf0_eq, _⟩
  let F0 : Mat K 1 n := matAdd F_hey F_cc
  have hT0_eq : matAdd (matAdd A (matMul B F_hey)) (matMul B F_cc) = matAdd A (matMul B F0) := by
    funext i j; dsimp only [matAdd, matMul, F0]
    rw [fadd_assoc]; congr 1
    rw [← finSum_add]; apply finSum_congr; intro k; exact (fmul_add _ _ _).symm
  let T0 : Mat K n n := matAdd A (matMul B F0)
  rw [hT0_eq, hBu] at hsic0 hf0_eq
  have hT0n : matVec (matPow T0 n) b = vzero n := by
    dsimp only [f0] at hf0_eq
    rw [polyEvalMat_polyShiftPow, polyEvalMat_one] at hf0_eq; exact hf0_eq
  let e : Fin n → Vec K n := fun j => matVec (matPow T0 (n - 1 - j.val)) b
  have he_li : LinIndep e := by
    intro c hc
    have hrev : ∀ (m : Nat) (f : Fin m → K),
        finSum (fun j : Fin m => f ⟨m - 1 - j.val, by have := j.isLt; omega⟩) = finSum f := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro f
        rw [finSum_succ_head, finSum_succ, fadd_comm]
        congr 1
        rw [← ih (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
        apply finSum_congr; intro j; congr 1; exact Fin.ext (show m + 1 - 1 - (j.val + 1) = m - 1 - j.val by have := j.isLt; omega)
    have hc' : vsum (fun j : Fin n => vsmul (c ⟨n - 1 - j.val, by have := j.isLt; omega⟩) (matVec (matPow T0 j.val) b)) = vzero n := by
      rw [← hc]; funext r; dsimp only [vsum, vsmul, e]
      rw [← hrev n (fun j : Fin n => fmul (c j) (matVec (matPow T0 (n - 1 - j.val)) b r))]
      apply finSum_congr; intro j
      dsimp only
      have hexp : n - 1 - (n - 1 - j.val) = j.val := by have := j.isLt; omega
      rw [hexp]
    have hzero := hsic0 _ hc'
    intro j
    have hj := hzero ⟨n - 1 - j.val, by have := j.isLt; omega⟩
    have heq : (⟨n - 1 - (n - 1 - j.val), by have := j.isLt; omega⟩ : Fin n) = j :=
      Fin.ext (show n - 1 - (n - 1 - j.val) = j.val by have := j.isLt; omega)
    rw [heq] at hj; exact hj
  have he_sp : spanSub e = topSub n :=
    Subspace.ext (fun x => ((basis_top_of_linIndep he_li).2 x).symm)
  let P : Mat K n n := fun i j => e j i
  have hP_vec : ∀ c : Vec K n, matVec P c = vsum (fun j => vsmul (c j) (e j)) := by
    intro c; funext i; dsimp only [matVec, P, vsum, vsmul]
    apply finSum_congr; intro j; rw [fmul_comm]
  have hP_inj : ∀ c₁ c₂ : Vec K n, matVec P c₁ = matVec P c₂ → c₁ = c₂ := by
    intro c₁ c₂ h
    have h0 : vsum (fun j => vsmul (fadd (c₁ j) (fneg (c₂ j))) (e j)) = vzero n := by
      funext i
      have hi := congrFun h i
      rw [hP_vec, hP_vec] at hi
      dsimp only [vsum, vsmul, vzero] at hi ⊢
      have hs : ∀ j : Fin n, fmul (fadd (c₁ j) (fneg (c₂ j))) (e j i) =
          fadd (fmul (c₁ j) (e j i)) (fneg (fmul (c₂ j) (e j i))) :=
        fun j => by rw [fadd_mul, fneg_mul]
      rw [finSum_congr hs, finSum_add, finSum_neg, hi, fadd_neg]
    have hli := he_li _ h0
    funext j
    have := congrArg (fun z => fadd z (c₂ j)) (hli j)
    rw [fadd_assoc, fneg_add, fadd_zero, fzero_add] at this; exact this
  have hP_surj : ∀ x : Vec K n, ∃ c : Vec K n, matVec P c = x := by
    intro x
    have hx : (spanSub e).mem x := by rw [he_sp]; trivial
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, hP_vec c⟩
  have hP_shift : ∀ c : Vec K n, matVec T0 (matVec P c) = matVec P (matVec (shiftMat n) c) := by
    intro c
    rw [hP_vec, hP_vec, matVec_vsum]
    funext r; dsimp only [vsum, vsmul]
    have hl : ∀ j : Fin n, matVec T0 (vsmul (c j) (e j)) r =
        if hj : j.val = 0 then fzero else fmul (c j) (e ⟨j.val - 1, by have := j.isLt; omega⟩ r) := by
      intro j; rw [matVec_smul]; dsimp only [vsmul, e]
      by_cases hj : j.val = 0
      · simp only [hj, dite_true]
        have h0 : matVec T0 (matVec (matPow T0 (n - 1 - 0)) b) = vzero n := by
          rw [← matPow_succ_vec, show n - 1 - 0 + 1 = n by omega]; exact hT0n
        rw [h0]; exact fmul_zero _
      · simp only [hj, dite_false]
        rw [← matPow_succ_vec]
        congr 3; omega
    have hr : ∀ i : Fin n, fmul (matVec (shiftMat n) c i) (e i r) =
        if hi : i.val + 1 < n then fmul (c ⟨i.val + 1, hi⟩) (e i r) else fzero := by
      intro i; rw [matVec_shiftMat]
      by_cases hi : i.val + 1 < n
      · simp [hi]
      · simp [hi, fzero_mul]
    rw [finSum_congr hl, finSum_congr hr]
    have hre : ∀ (m : Nat) (f : Fin (m + 1) → K),
        finSum (fun j : Fin (m + 1) => if hj : j.val = 0 then fzero else f j) =
        finSum (fun i : Fin (m + 1) => if hi : i.val + 1 < m + 1 then f ⟨i.val + 1, hi⟩ else fzero) := by
      intro m f
      rw [finSum_succ_head, finSum_succ]
      simp only [dite_true, Nat.lt_irrefl, dite_false, fzero_add, fadd_zero]
      apply finSum_congr; intro i
      have h2 : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
      simp only [h2, dite_true]; rfl
    have hnm : n = (n - 1) + 1 := by omega
    have hcast : ∀ (a b : Nat) (hab : a = b) (g : Fin a → K) (g' : Fin b → K),
        (∀ t : Fin a, g t = g' ⟨t.val, hab ▸ t.isLt⟩) → finSum g = finSum g' := by
      intro a b hab; subst hab; intro g g' hg; exact finSum_congr hg
    rw [hcast n ((n - 1) + 1) hnm _ (fun j => if hj : j.val = 0 then fzero else fmul (c ⟨j.val, by omega⟩) (e ⟨j.val - 1, by omega⟩ r)) (fun j => by by_cases hj : j.val = 0 <;> simp [hj])]
    rw [hre (n - 1) (fun j => fmul (c ⟨j.val, by omega⟩) (e ⟨j.val - 1, by omega⟩ r))]
    rw [hcast ((n - 1) + 1) n hnm.symm _ (fun i => if hi : i.val + 1 < n then fmul (c ⟨i.val + 1, hi⟩) (e i r) else fzero)
      (fun i => by
        by_cases hi : i.val + 1 < (n - 1) + 1
        · have hi' : i.val + 1 < n := by omega
          simp only [hi, hi', dite_true, Nat.add_sub_cancel]
        · have hi' : ¬ (i.val + 1 < n) := by omega
          simp [hi, hi'])]
  have hP_imB : ∀ y, (imSub B).mem y ↔ ∃ z, (imSub (shiftB n hn1)).mem z ∧ matVec P z = y := by
    intro y; rw [himB_eq]; constructor
    · rintro ⟨a, rfl⟩
      refine ⟨matVec (shiftB n hn1) (fun _ => a), ⟨fun _ => a, rfl⟩, ?_⟩
      rw [hP_vec]
      funext r; dsimp only [vsum, vsmul]
      have hs : ∀ j : Fin n, fmul (matVec (shiftB n hn1) (fun _ => a) j) (e j r) =
          if j = ⟨n - 1, by omega⟩ then fmul a (b r) else fzero := by
        intro j
        have hB : matVec (shiftB n hn1) (fun _ => a) j = if j.val = n - 1 then a else fzero := by
          dsimp only [matVec, shiftB]; rw [finSum_succ]; simp only [finSum, fzero_add]
          by_cases hj : j.val = n - 1 <;> simp [hj, fone_mul, fzero_mul]
        rw [hB]
        by_cases hj : j = ⟨n - 1, by omega⟩
        · subst hj; simp only [ite_true]; dsimp only [e]
          have : n - 1 - (n - 1) = 0 := by omega
          rw [this, matPow, matVec_id]
        · have hne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
          simp [hj, hne, fzero_mul]
      rw [finSum_congr hs, finSum_single]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u ⟨0, Nat.zero_lt_one⟩, ?_⟩
      rw [hP_vec]; funext r; dsimp only [vsum, vsmul]
      have hs : ∀ j : Fin n, fmul (matVec (shiftB n hn1) u j) (e j r) =
          if j = ⟨n - 1, by omega⟩ then fmul (u ⟨0, Nat.zero_lt_one⟩) (b r) else fzero := by
        intro j
        have hB : matVec (shiftB n hn1) u j = if j.val = n - 1 then u ⟨0, Nat.zero_lt_one⟩ else fzero := by
          dsimp only [matVec, shiftB]; rw [finSum_succ]; simp only [finSum, fzero_add]
          by_cases hj : j.val = n - 1 <;> simp [hj, fone_mul, fzero_mul]
        rw [hB]
        by_cases hj : j = ⟨n - 1, by omega⟩
        · subst hj; simp only [ite_true]; dsimp only [e]
          have : n - 1 - (n - 1) = 0 := by omega
          rw [this, matPow, matVec_id]
        · have hne : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
          simp [hj, hne, fzero_mul]
      rw [finSum_congr hs, finSum_single]
  let pushP : Subspace K n → Subspace K n := fun U =>
    { mem := fun y => ∃ c, U.mem c ∧ matVec P c = y
      zero_mem := ⟨vzero n, U.zero_mem, matVec_zero P⟩
      add_mem := by
        rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
        exact ⟨vadd c₁ c₂, U.add_mem hc₁ hc₂, matVec_add P c₁ c₂⟩
      smul_mem := by
        rintro a _ ⟨c, hc, rfl⟩
        exact ⟨vsmul a c, U.smul_mem a hc, matVec_smul P a c⟩ }
  have hpushP_dim : ∀ U : Subspace K n, dimOf (pushP U) = dimOf U := by
    intro U
    rcases dimOf_spec U with ⟨v, hv_li, hv_sp⟩
    apply dimOf_eq
    refine ⟨fun j => matVec P (v j), ?_, fun y => ?_⟩
    · intro c hc
      have h0 : vsum (fun j => vsmul (c j) (v j)) = vzero n :=
        hP_inj _ _ (by
          rw [matVec_vsum, matVec_zero]
          have h1 : (fun j => matVec P (vsmul (c j) (v j))) = (fun j => vsmul (c j) (matVec P (v j))) := by
            funext j; exact matVec_smul P (c j) (v j)
          rw [h1]; exact hc)
      exact hv_li c h0
    · constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (hv_sp x).mp hx with ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        rw [matVec_vsum]; congr 1; funext j; exact (matVec_smul P (c j) (v j)).symm
      · rintro ⟨c, rfl⟩
        refine ⟨vsum (fun j => vsmul (c j) (v j)), (hv_sp _).mpr ⟨c, rfl⟩, ?_⟩
        rw [matVec_vsum]; congr 1; funext j; exact matVec_smul P (c j) (v j)
  have hpushP_le_iff : ∀ U V : Subspace K n, subLE (pushP U) (pushP V) ↔ subLE U V := by
    intro U V; constructor
    · intro h x hx
      rcases h (matVec P x) ⟨x, hx, rfl⟩ with ⟨x', hx', heq⟩
      rw [hP_inj x' x heq] at hx'; exact hx'
    · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩
  have hpushP_abInv : ∀ U : Subspace K n, IsABInv (shiftMat n) (shiftB n hn1) U ↔ IsABInv A B (pushP U) := by
    intro U
    have hfb : IsABInv A B (pushP U) ↔ IsABInv T0 B (pushP U) := by
      have hT0_vec : ∀ x : Vec K n, matVec T0 x = vadd (matVec A x) (matVec B (matVec F0 x)) :=
        fun x => by dsimp only [T0]; rw [matVec_matAdd, matVec_mul]
      constructor
      · intro h x hx
        rcases h x hx with ⟨u, b', hu, hb', heq⟩
        refine ⟨u, vadd b' (matVec B (matVec F0 x)), hu, (imSub B).add_mem hb' ⟨matVec F0 x, rfl⟩, ?_⟩
        rw [hT0_vec, heq]; funext r; dsimp only [vadd]; exact fadd_assoc _ _ _
      · intro h x hx
        rcases h x hx with ⟨u, b', hu, hb', heq⟩
        refine ⟨u, vadd b' (vneg (matVec B (matVec F0 x))), hu, (imSub B).add_mem hb' ((imSub B).neg_mem ⟨matVec F0 x, rfl⟩), ?_⟩
        funext r
        have hr := congrFun (heq.symm.trans (hT0_vec x)) r
        dsimp only [vadd, vneg] at hr ⊢
        have := congrArg (fun z => fadd z (fneg (matVec B (matVec F0 x) r))) hr
        rw [fadd_assoc (matVec A x r), fadd_neg, fadd_zero, fadd_assoc (u r)] at this
        exact this.symm
    rw [hfb]
    constructor
    · rintro h _ ⟨c, hc, rfl⟩
      rw [hP_shift c]
      rcases h c hc with ⟨u, b', hu, hb', heq⟩
      rw [heq, matVec_add]
      exact ⟨matVec P u, matVec P b', ⟨u, hu, rfl⟩, (hP_imB _).mpr ⟨b', hb', rfl⟩, rfl⟩
    · intro h c hc
      rcases h (matVec P c) ⟨c, hc, rfl⟩ with ⟨u, b', ⟨cu, hcu, rfl⟩, hb', heq⟩
      rcases (hP_imB b').mp hb' with ⟨cb, hcb, rfl⟩
      rw [hP_shift c, ← matVec_add] at heq
      exact ⟨cu, cb, hcu, hcb, hP_inj _ _ heq⟩
  -- Pullback `pullP : Subspace K n → Subspace K n`
  let pullP : Subspace K n → Subspace K n := fun W =>
    { mem := fun c => W.mem (matVec P c)
      zero_mem := by rw [matVec_zero]; exact W.zero_mem
      add_mem := fun h1 h2 => by rw [matVec_add]; exact W.add_mem h1 h2
      smul_mem := fun a _ h => by rw [matVec_smul]; exact W.smul_mem a h }
  have hpush_pull : ∀ W : Subspace K n, pushP (pullP W) = W := by
    intro W; apply Subspace.ext; intro y; constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hy; rcases hP_surj y with ⟨c, rfl⟩; exact ⟨c, hy, rfl⟩
  -- Define `Φ : MonicPolyLt K n → ABInvSub A B`!
  let Φ : MonicPolyLt K n → ABInvSub A B := fun p =>
    ⟨pushP (polyRecSub n p.val (monicDeg p) (monicDeg_spec p).1),
      (hpushP_abInv _).mp (polyRecSub_isABInv hn1 p.val (monicDeg_spec p).1 (monicDeg_spec p).2)⟩
  have hΦ_dim : ∀ p : MonicPolyLt K n, dimOf (Φ p).val = monicDeg p := fun p => by
    dsimp only [Φ]; rw [hpushP_dim, polyRecSub_dim p.val (monicDeg_spec p).1 (monicDeg_spec p).2]
  have hΦ_ne_top : ∀ p : MonicPolyLt K n, Φ p ≠ abTop A B := fun p heq => by
    have hd := congrArg (fun X : ABInvSub A B => dimOf X.val) heq
    rw [hΦ_dim] at hd; dsimp only [abTop] at hd; rw [dimOf_top] at hd
    have := (monicDeg_spec p).1; omega
  have hΦ_ord : ∀ p₁ p₂ : MonicPolyLt K n, polyDiv p₁.val p₂.val ↔ subLE (Φ p₁).val (Φ p₂).val := fun p₁ p₂ => by
    dsimp only [Φ]
    rw [hpushP_le_iff]
    exact polyRecSub_le_iff (monicDeg_spec p₁).1 (monicDeg_spec p₂).1 (monicDeg_spec p₁).2 (monicDeg_spec p₂).2
  have hΦ_surj : ∀ W : ABInvSub A B, W ≠ abTop A B → ∃ p : MonicPolyLt K n, Φ p = W := by
    intro W hWne
    let U : ABInvSub (shiftMat n) (shiftB n hn1) :=
      ⟨pullP W.val, (hpushP_abInv _).mpr (by rw [hpush_pull]; exact W.property)⟩
    have hUne : U ≠ abTop (shiftMat n) (shiftB n hn1) := fun heq => by
      apply hWne; apply Subtype.ext
      rw [← hpush_pull W.val]
      have hUval : pullP W.val = topSub n := congrArg Subtype.val heq
      rw [hUval]; apply Subspace.ext; intro y; constructor
      · intro _; trivial
      · intro _; rcases hP_surj y with ⟨c, rfl⟩; exact ⟨c, trivial, rfl⟩
    rcases proper_abInv_shift_eq_polyRecSub hn1 U hUne with ⟨g, hg, hUg⟩
    have hd_lt : dimOf U.val < n := by
      have hle := dimOf_le_n U.val
      have hne : dimOf U.val ≠ n := fun h => hUne (Subtype.ext ((dimOf_eq_n_iff U.val).mp h))
      omega
    let p : MonicPolyLt K n := ⟨g, ⟨dimOf U.val, hd_lt, hg⟩⟩
    have hdeg_p : monicDeg p = dimOf U.val := by
      unfold monicDeg; dsimp only [p]; rw [hg.1]; omega
    refine ⟨p, Subtype.ext ?_⟩
    dsimp only [Φ]
    have hrec_eq : polyRecSub n p.val (monicDeg p) (monicDeg_spec p).1 = U.val := by
      rw [hUg]; congr 1
    rw [hrec_eq]; exact hpush_pull W.val
  have hΦ_inj : ∀ p₁ p₂ : MonicPolyLt K n, Φ p₁ = Φ p₂ → p₁ = p₂ := by
    intro p₁ p₂ heq
    have h1 : polyDiv p₁.val p₂.val := (hΦ_ord p₁ p₂).mpr (heq ▸ fun _ h => h)
    have h2 : polyDiv p₂.val p₁.val := (hΦ_ord p₂ p₁).mpr (heq.symm ▸ fun _ h => h)
    exact Subtype.ext (polyDiv_monic_antisymm (monicDeg_spec p₁).2 (monicDeg_spec p₂).2 h1 h2)
  have hpart3 : ∀ W : ABInvSub A B, W ≠ abTop A B →
      ∀ U₁ U₂ U₃ : ABInvSub A B,
        subLE U₁.val W.val → subLE U₂.val W.val → subLE U₃.val W.val →
        abMeet U₁ (abJoin U₂ U₃) = abJoin (abMeet U₁ U₂) (abMeet U₁ U₃) := by
    intro W hWne U₁ U₂ U₃ h1W h2W h3W
    have hlt_top : ∀ X : ABInvSub A B, subLE X.val W.val → X ≠ abTop A B := fun X hXW htop => by
      apply hWne; apply Subtype.ext; apply eq_of_le_of_dim_eq (fun _ _ => trivial)
      have hle := dimOf_mono hXW; rw [htop] at hle; dsimp only [abTop] at hle ⊢; rw [dimOf_top] at hle ⊢
      have := dimOf_le_n W.val; omega
    rcases hΦ_surj W hWne with ⟨pw, rfl⟩
    rcases hΦ_surj U₁ (hlt_top U₁ h1W) with ⟨p1, rfl⟩
    rcases hΦ_surj U₂ (hlt_top U₂ h2W) with ⟨p2, rfl⟩
    rcases hΦ_surj U₃ (hlt_top U₃ h3W) with ⟨p3, rfl⟩
    have hJ23_le : subLE (abJoin (Φ p2) (Φ p3)).val (Φ pw).val := (abJoin_spec (Φ p2) (Φ p3)).2.2 (Φ pw) h2W h3W
    have hM12_le : subLE (abMeet (Φ p1) (Φ p2)).val (Φ pw).val :=
      fun x hx => h1W x ((abMeet_spec (Φ p1) (Φ p2)).1 x hx)
    have hM13_le : subLE (abMeet (Φ p1) (Φ p3)).val (Φ pw).val :=
      fun x hx => h1W x ((abMeet_spec (Φ p1) (Φ p3)).1 x hx)
    have hJ_M_le : subLE (abJoin (abMeet (Φ p1) (Φ p2)) (abMeet (Φ p1) (Φ p3))).val (Φ pw).val :=
      (abJoin_spec _ _).2.2 (Φ pw) hM12_le hM13_le
    have hM_J_le : subLE (abMeet (Φ p1) (abJoin (Φ p2) (Φ p3))).val (Φ pw).val :=
      fun x hx => h1W x ((abMeet_spec _ _).1 x hx)
    rcases hΦ_surj _ (hlt_top _ hJ23_le) with ⟨p_bc, hp_bc⟩
    rcases hΦ_surj _ (hlt_top _ hM12_le) with ⟨p_ab, hp_ab⟩
    rcases hΦ_surj _ (hlt_top _ hM13_le) with ⟨p_ac, hp_ac⟩
    rcases hΦ_surj _ (hlt_top _ hJ_M_le) with ⟨p_rhs, hp_rhs⟩
    rcases hΦ_surj _ (hlt_top _ hM_J_le) with ⟨p_lhs, hp_lhs⟩
    -- Unified LCM universal property for any `pa, pb ≤ pw` with `Φ pj = abJoin (Φ pa) (Φ pb)`!
    have hdiv_join : ∀ {pa pb pj : MonicPolyLt K n},
        subLE (Φ pa).val (Φ pw).val → subLE (Φ pb).val (Φ pw).val →
        Φ pj = abJoin (Φ pa) (Φ pb) →
        ∀ x : Poly K, polyDiv pa.val x → polyDiv pb.val x → polyDiv pj.val x := by
      intro pa pb pj hpa_w hpb_w hpj x hxa hxb
      rcases poly_bezout_gcd (monicDeg pa + monicDeg pb) pa.val pb.val (monicDeg pa) (monicDeg pb)
        (Nat.le_refl _) (monicDeg_spec pa).2 (monicDeg_spec pb).2 with ⟨g, dg, u, v, hg, hga, hgb, hbez⟩
      rcases polyDiv_monic_quotient hg (monicDeg_spec pa).2 hga with ⟨_, qa, hqa, hqa_eq⟩
      rcases polyDiv_monic_quotient hg (monicDeg_spec pb).2 hgb with ⟨_, qb, hqb, hqb_eq⟩
      let L := polyTrim (polyMul pa.val qb)
      have hL_mon : IsMonicDeg L (monicDeg pa + (monicDeg pb - dg)) := polyMul_monic (monicDeg_spec pa).2 hqb
      have hL_div_any : ∀ y : Poly K, polyDiv pa.val y → polyDiv pb.val y → polyDiv L y := by
        intro y hya hyb
        rcases hya with ⟨wa, hwa⟩; rcases hyb with ⟨wb, hwb⟩
        have hmul : polyDiv (polyMul pa.val pb.val) (polyMul y g) := by
          have h1 : polyDiv (polyMul pa.val pb.val) (polyMul y (polyMul pa.val u)) :=
            ⟨polyMul wb u, by
              have hre : polyTrim (polyMul (polyMul pa.val pb.val) (polyMul wb u)) =
                  polyTrim (polyMul (polyMul pb.val wb) (polyMul pa.val u)) := by
                rw [← polyMul_trim_left (polyMul pa.val pb.val), polyMul_comm_trim pa.val pb.val,
                    polyMul_trim_left, polyMul_assoc_trim pb.val pa.val (polyMul wb u),
                    ← polyMul_trim_right pb.val (polyMul pa.val (polyMul wb u)),
                    ← polyMul_assoc_trim pa.val wb u, ← polyMul_trim_left (polyMul pa.val wb),
                    polyMul_comm_trim pa.val wb, polyMul_trim_left, polyMul_assoc_trim wb pa.val u,
                    polyMul_trim_right, ← polyMul_assoc_trim pb.val wb (polyMul pa.val u)]
              rw [hre, ← polyMul_trim_left (polyMul pb.val wb), hwb, polyMul_trim_left]⟩
          have h2 : polyDiv (polyMul pa.val pb.val) (polyMul y (polyMul pb.val v)) :=
            ⟨polyMul wa v, by
              have hre : polyTrim (polyMul (polyMul pa.val pb.val) (polyMul wa v)) =
                  polyTrim (polyMul (polyMul pa.val wa) (polyMul pb.val v)) := by
                rw [polyMul_assoc_trim pa.val pb.val (polyMul wa v),
                    ← polyMul_trim_right pa.val (polyMul pb.val (polyMul wa v)),
                    ← polyMul_assoc_trim pb.val wa v, ← polyMul_trim_left (polyMul pb.val wa),
                    polyMul_comm_trim pb.val wa, polyMul_trim_left, polyMul_assoc_trim wa pb.val v,
                    polyMul_trim_right, ← polyMul_assoc_trim pa.val wa (polyMul pb.val v)]
              rw [hre, ← polyMul_trim_left (polyMul pa.val wa), hwa, polyMul_trim_left]⟩
          rcases polyDiv_add h1 h2 with ⟨w, hw⟩
          exact ⟨w, hw.trans (by rw [← polyMul_add_trim, ← polyMul_trim_right y, hbez])⟩
        rcases hmul with ⟨w, hw⟩
        have hLg : polyTrim (polyMul g L) = polyTrim (polyMul pa.val pb.val) := by
          dsimp only [L]; rw [polyMul_trim_right, ← polyMul_assoc_trim,
              ← polyMul_trim_left (polyMul g pa.val), polyMul_comm_trim g pa.val, polyMul_trim_left,
              polyMul_assoc_trim, ← polyMul_trim_right pa.val (polyMul g qb), hqb_eq]
        exact ⟨w, polyMul_monic_cancel_trim hg (by
          rw [← polyMul_assoc_trim, ← polyMul_trim_left (polyMul g L), hLg, polyMul_trim_left, hw, polyMul_comm_trim])⟩
      have hL_pw : polyDiv L pw.val := hL_div_any pw.val ((hΦ_ord pa pw).mpr hpa_w) ((hΦ_ord pb pw).mpr hpb_w)
      have hL_deg_lt : monicDeg pa + (monicDeg pb - dg) < n := by
        have hle := (polyDiv_monic_quotient hL_mon (monicDeg_spec pw).2 hL_pw).1
        have := (monicDeg_spec pw).1; omega
      let pL : MonicPolyLt K n := ⟨L, ⟨_, hL_deg_lt, hL_mon⟩⟩
      have hpa_L : polyDiv pa.val L := ⟨qb, by dsimp only [L]; rw [polyTrim_of_monic hL_mon]⟩
      have hpb_L : polyDiv pb.val L := ⟨qa, by
        dsimp only [L]; rw [polyTrim_of_monic hL_mon, ← hqb_eq, polyMul_trim_left,
            polyMul_assoc_trim g qb qa, ← polyMul_trim_right g (polyMul qb qa), polyMul_comm_trim qb qa,
            polyMul_trim_right, ← polyMul_assoc_trim g qa qb, ← polyMul_trim_left (polyMul g qa), hqa_eq]⟩
      have hpj_L : polyDiv pj.val L := (hΦ_ord pj pL).mpr (by
        rw [hpj]; exact (abJoin_spec (Φ pa) (Φ pb)).2.2 (Φ pL) ((hΦ_ord pa pL).mp hpa_L) ((hΦ_ord pb pL).mp hpb_L))
      exact polyDiv_trans hpj_L (hL_div_any x hxa hxb)
    have hdiv_meet : ∀ {pa pb pm : MonicPolyLt K n},
        Φ pm = abMeet (Φ pa) (Φ pb) →
        ∀ x : Poly K, polyDiv x pa.val → polyDiv x pb.val → polyDiv x pm.val := by
      intro pa pb pm hpm x hxa hxb
      rcases polyTrim_last_ne_zero x with hnil | ⟨cx, hcx, hlast⟩
      · exfalso
        rcases hxa with ⟨w, hw⟩
        have h0 : polyTrim (polyMul x w) = [] := by
          rw [← polyMul_trim_left, hnil]; apply polyTrim_eq_nil_of_coeff; intro i; rw [polyCoeff_polyMul]
          rw [finSum_congr (fun j => by rw [polyCoeff_nil, fzero_mul]), finSum_zero]
        rw [h0, polyTrim_of_monic (monicDeg_spec pa).2] at hw
        have := (monicDeg_spec pa).2.1; rw [← hw] at this; simp at this
      · have hpos : 1 ≤ (polyTrim x).length := by
          cases ht : polyTrim x with
          | nil => rw [ht] at hlast; cases hlast
          | cons _ _ => simp
        let dx := (polyTrim x).length - 1
        let x' := polyScale (finv cx) (polyTrim x)
        have hx'_mon : IsMonicDeg x' dx :=
          ⟨by rw [polyScale_length]; omega, by rw [polyScale_getLast?, hlast]; simp [finv_mul hcx]⟩
        have hx'_a : polyDiv x' pa.val := by
          rcases hxa with ⟨w, hw⟩
          refine ⟨polyScale cx w, ?_⟩
          rw [← hw]; apply polyTrim_eq_of_coeff; intro i
          rw [polyCoeff_polyMul, polyCoeff_polyMul]
          apply finSum_congr; intro j; dsimp only [x']
          rw [polyCoeff_polyScale, polyCoeff_polyScale, polyCoeff_polyTrim,
              fmul_comm (finv cx), fmul_assoc (polyCoeff x j.val), ← fmul_assoc (finv cx), finv_mul hcx, fone_mul]
        have hx'_b : polyDiv x' pb.val := by
          rcases hxb with ⟨w, hw⟩
          refine ⟨polyScale cx w, ?_⟩
          rw [← hw]; apply polyTrim_eq_of_coeff; intro i
          rw [polyCoeff_polyMul, polyCoeff_polyMul]
          apply finSum_congr; intro j; dsimp only [x']
          rw [polyCoeff_polyScale, polyCoeff_polyScale, polyCoeff_polyTrim,
              fmul_comm (finv cx), fmul_assoc (polyCoeff x j.val), ← fmul_assoc (finv cx), finv_mul hcx, fone_mul]
        have hdx_lt : dx < n := by
          have hle := (polyDiv_monic_quotient hx'_mon (monicDeg_spec pa).2 hx'_a).1
          have := (monicDeg_spec pa).1; omega
        let px : MonicPolyLt K n := ⟨x', ⟨dx, hdx_lt, hx'_mon⟩⟩
        have hx'_m : polyDiv x' pm.val := (hΦ_ord px pm).mpr (by
          rw [hpm]; exact (abMeet_spec (Φ pa) (Φ pb)).2.2 (Φ px) ((hΦ_ord px pa).mp hx'_a) ((hΦ_ord px pb).mp hx'_b))
        rcases hx'_m with ⟨w, hw⟩
        refine ⟨polyScale (finv cx) w, ?_⟩
        rw [← hw]; apply polyTrim_eq_of_coeff; intro i
        rw [polyCoeff_polyMul, polyCoeff_polyMul]
        apply finSum_congr; intro j; dsimp only [x']
        rw [polyCoeff_polyScale, polyCoeff_polyScale, polyCoeff_polyTrim,
            ← fmul_assoc, fmul_comm (polyCoeff x j.val) (finv cx)]
    have heq_poly := poly_div_distributive (monicDeg_spec p1).2
      (monicDeg_spec p2).2 (monicDeg_spec p3).2
      (monicDeg_spec p_bc).2
      ⟨(hΦ_ord p2 p_bc).mpr (hp_bc.symm ▸ (abJoin_spec (Φ p2) (Φ p3)).1),
       (hΦ_ord p3 p_bc).mpr (hp_bc.symm ▸ (abJoin_spec (Φ p2) (Φ p3)).2.1), hdiv_join h2W h3W hp_bc⟩
      (monicDeg_spec p_ab).2
      ⟨(hΦ_ord p_ab p1).mpr (hp_ab.symm ▸ (abMeet_spec (Φ p1) (Φ p2)).1),
       (hΦ_ord p_ab p2).mpr (hp_ab.symm ▸ (abMeet_spec (Φ p1) (Φ p2)).2.1), hdiv_meet hp_ab⟩
      (monicDeg_spec p_ac).2
      ⟨(hΦ_ord p_ac p1).mpr (hp_ac.symm ▸ (abMeet_spec (Φ p1) (Φ p3)).1),
       (hΦ_ord p_ac p3).mpr (hp_ac.symm ▸ (abMeet_spec (Φ p1) (Φ p3)).2.1), hdiv_meet hp_ac⟩
      (monicDeg_spec p_rhs).2
      ⟨(hΦ_ord p_ab p_rhs).mpr (hp_rhs.symm ▸ hp_ab ▸ (abJoin_spec _ _).1),
       (hΦ_ord p_ac p_rhs).mpr (hp_rhs.symm ▸ hp_ac ▸ (abJoin_spec _ _).2.1),
       hdiv_join (hp_ab.symm ▸ hM12_le) (hp_ac.symm ▸ hM13_le) (hp_ab ▸ hp_ac ▸ hp_rhs)⟩
      (monicDeg_spec p_lhs).2
      ⟨(hΦ_ord p_lhs p1).mpr (hp_lhs.symm ▸ (abMeet_spec _ _).1),
       (hΦ_ord p_lhs p_bc).mpr (hp_lhs.symm ▸ hp_bc ▸ (abMeet_spec _ _).2.1), hdiv_meet (hp_bc ▸ hp_lhs)⟩
    rw [← hp_lhs, ← hp_rhs]
    exact congrArg Φ (Subtype.ext heq_poly)
  -- (4) Universal finite-field Möbius formula: `μ_{I(A, B)}(0, F_q^n) = q - 1`!
  have hpart4 : ∀ (q : Nat) (fc : FinCard K q),
      mobiusABInv fc A B (abBot A B) (abTop A B) = (q : Int) - 1 := by
    intro q fc
    let botP : MonicPolyLt K n := ⟨[fone], ⟨0, hn1, ⟨rfl, rfl⟩⟩⟩
    have hΦ_bot : Φ botP = abBot A B := by
      apply Subtype.ext; apply (dimOf_eq_zero_iff _).mp
      rw [hΦ_dim]; unfold monicDeg; rfl
    -- Step A: For every `p ∈ MonicPolyLt K n`, `mobiusABInv fc A B (abBot A B) (Φ p) = mobiusPolyLt fc n botP p`!
    have hmob_eq : ∀ p : MonicPolyLt K n,
        mobiusABInv fc A B (abBot A B) (Φ p) = mobiusPolyLt fc n botP p := by
      have hleft_P := mobiusOfRank_isLeftMobius
        (fun g f : MonicPolyLt K n => polyDiv g.val f.val) monicDeg
        (finEnumMonicLt fc n).elems (finEnumMonicLt fc n).nodup botP
        ((finEnumMonicLt fc n).complete _)
        (fun f => polyDiv_one f.val)
        (fun g => polyDiv_refl g.val)
        (fun g f hdiv hne =>
          polyDiv_monic_strict_deg (monicDeg_spec g).2 (monicDeg_spec f).2 hdiv (fun h => hne (Subtype.ext h)))
      have hleft_I := mobiusOfRank_isLeftMobius
        (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
        (finEnumABInv fc A B).elems (finEnumABInv fc A B).nodup (abBot A B)
        ((finEnumABInv fc A B).complete _)
        (fun X x hx => by rw [show x = vzero n from hx]; exact X.val.zero_mem)
        (fun _ _ h => h)
        (fun X Y hle hne => by
          have hd := dimOf_mono hle
          have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
          omega)
      have hpull : IsLeftMobiusFrom (fun g f : MonicPolyLt K n => polyDiv g.val f.val)
          (finEnumMonicLt fc n).elems botP (fun p => mobiusABInv fc A B (abBot A B) (Φ p)) := by
        intro p _
        have hI := hleft_I (Φ p) ((finEnumABInv fc A B).complete (Φ p))
        -- Bridge the filtered sum over `MonicPolyLt` to the filtered sum over `ABInvSub` via `Φ`!
        have hbridge : listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec (polyDiv g.val p.val)))
            (fun g => mobiusABInv fc A B (abBot A B) (Φ g)) =
            listSum ((finEnumABInv fc A B).elems.filter (fun Z => cdec (subLE Z.val (Φ p).val)))
              (fun Z => mobiusABInv fc A B (abBot A B) Z) := by
          have hmap_s : ∀ (L : List (MonicPolyLt K n)),
              listSum L (fun g => mobiusABInv fc A B (abBot A B) (Φ g)) =
              listSum (L.map Φ) (fun Z => mobiusABInv fc A B (abBot A B) Z) := by
            intro L; induction L with
            | nil => rfl
            | cons a t ih => simp [listSum, ih]
          rw [hmap_s]
          apply listSum_eq_of_nodup_equiv
            (nodup_map_inj ((finEnumMonicLt fc n).nodup.filter _) hΦ_inj)
            ((finEnumABInv fc A B).nodup.filter _)
          intro Z
          rw [List.mem_map, List.mem_filter, cdec_eq_true]
          constructor
          · rintro ⟨g, hg, rfl⟩
            rw [List.mem_filter, cdec_eq_true] at hg
            exact ⟨(finEnumABInv fc A B).complete _, (hΦ_ord g p).mp hg.2⟩
          · rintro ⟨_, hZle⟩
            have hZne : Z ≠ abTop A B := fun htop => by
              apply hΦ_ne_top p; apply Subtype.ext
              apply eq_of_le_of_dim_eq (fun _ _ => trivial)
              have hle := dimOf_mono hZle; rw [htop] at hle; dsimp only [abTop] at hle ⊢; rw [dimOf_top] at hle ⊢
              have := dimOf_le_n (Φ p).val; omega
            rcases hΦ_surj Z hZne with ⟨g, rfl⟩
            refine ⟨g, ?_, rfl⟩
            rw [List.mem_filter, cdec_eq_true]
            exact ⟨(finEnumMonicLt fc n).complete g, (hΦ_ord g p).mpr hZle⟩
        dsimp only [mobiusABInv] at hbridge ⊢
        rw [hbridge, hI]
        by_cases hp : p = botP
        · subst hp; rw [cdec_true rfl, cdec_true hΦ_bot]
        · have hne : Φ p ≠ abBot A B := fun h => hp (hΦ_inj p botP (h.trans hΦ_bot.symm))
          rw [cdec_false hp, cdec_false hne]
      intro p
      exact leftMobius_unique (fun g f : MonicPolyLt K n => polyDiv g.val f.val) monicDeg
        (finEnumMonicLt fc n).elems (finEnumMonicLt fc n).nodup botP
        (fun g => polyDiv_refl g.val)
        (fun g f hdiv hne =>
          polyDiv_monic_strict_deg (monicDeg_spec g).2 (monicDeg_spec f).2 hdiv (fun h => hne (Subtype.ext h)))
        _ _ hpull hleft_P p ((finEnumMonicLt fc n).complete p)
    -- Step B: Evaluate `μ_I(0, K^n) = - ∑_{W < K^n} μ_I(0, W) = - ∑_{d=0}^{n-1} S(d) = -(1 - q) = q - 1`!
    have hleft_I := mobiusOfRank_isLeftMobius
      (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
      (finEnumABInv fc A B).elems (finEnumABInv fc A B).nodup (abBot A B)
      ((finEnumABInv fc A B).complete _)
      (fun X x hx => by rw [show x = vzero n from hx]; exact X.val.zero_mem)
      (fun _ _ h => h)
      (fun X Y hle hne => by
        have hd := dimOf_mono hle
        have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
        omega)
    have htop_eq := hleft_I (abTop A B) ((finEnumABInv fc A B).complete (abTop A B))
    have htop_ne_bot : abTop A B ≠ abBot A B := fun h => by
      have hd := congrArg (fun X : ABInvSub A B => dimOf X.val) h
      dsimp only [abTop, abBot] at hd; rw [dimOf_top, dimOf_bot] at hd; omega
    rw [cdec_false htop_ne_bot] at htop_eq
    have hall_le_top : (finEnumABInv fc A B).elems.filter (fun Z => cdec (subLE Z.val (abTop A B).val)) =
        (finEnumABInv fc A B).elems := by
      apply List.filter_eq_self.mpr; intro Z _; exact cdec_true (fun _ _ => trivial)
    rw [hall_le_top, listSum_erase_mem (finEnumABInv fc A B).nodup ((finEnumABInv fc A B).complete (abTop A B))] at htop_eq
    -- Sum over proper `Z ≠ abTop A B` equals sum over `finEnumMonicLt fc n`!
    have hprop_sum : listSum ((finEnumABInv fc A B).elems.filter (fun Z => cdec (Z ≠ abTop A B)))
        (fun Z => mobiusABInv fc A B (abBot A B) Z) =
        listSum (finEnumMonicLt fc n).elems (fun p => mobiusPolyLt fc n botP p) := by
      have hmap_s : listSum (finEnumMonicLt fc n).elems (fun p => mobiusPolyLt fc n botP p) =
          listSum ((finEnumMonicLt fc n).elems.map Φ) (fun Z => mobiusABInv fc A B (abBot A B) Z) := by
        have h1 : listSum (finEnumMonicLt fc n).elems (fun p => mobiusPolyLt fc n botP p) =
            listSum (finEnumMonicLt fc n).elems (fun p => mobiusABInv fc A B (abBot A B) (Φ p)) :=
          listSum_congr _ _ _ (fun p _ => (hmob_eq p).symm)
        rw [h1]
        have hm : ∀ (L : List (MonicPolyLt K n)),
            listSum L (fun p => mobiusABInv fc A B (abBot A B) (Φ p)) =
            listSum (L.map Φ) (fun Z => mobiusABInv fc A B (abBot A B) Z) := by
          intro L; induction L with
          | nil => rfl
          | cons a t ih => simp [listSum, ih]
        exact hm _
      rw [hmap_s]
      apply listSum_eq_of_nodup_equiv ((finEnumABInv fc A B).nodup.filter _)
        (nodup_map_inj (finEnumMonicLt fc n).nodup hΦ_inj)
      intro Z
      rw [List.mem_filter, cdec_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, hZne⟩
        rcases hΦ_surj Z hZne with ⟨p, rfl⟩
        exact ⟨p, (finEnumMonicLt fc n).complete p, rfl⟩
      · rintro ⟨p, _, rfl⟩
        exact ⟨(finEnumABInv fc A B).complete _, hΦ_ne_top p⟩
    dsimp only [mobiusABInv] at hprop_sum ⊢
    rw [hprop_sum] at htop_eq
    -- Group `finEnumMonicLt fc n` by degree `d : Fin n` to sum `S(d)`!
    have hgroup_all := listSum_fiber_group (finEnumMonicLt fc n).elems (List.finRange n)
      (List.nodup_finRange n) (fun g => ⟨monicDeg g, (monicDeg_spec g).1⟩)
      (fun _ _ => List.mem_finRange _) (fun p => mobiusPolyLt fc n botP p)
    have hfib_S : ∀ d : Fin n,
        listSum ((finEnumMonicLt fc n).elems.filter (fun g => cdec ((⟨monicDeg g, (monicDeg_spec g).1⟩ : Fin n) = d)))
          (fun p => mobiusPolyLt fc n botP p) =
        polyMobiusDegSum fc n d.val d.isLt := by
      intro d
      let emb : { p : Poly K // IsMonicDeg p d.val } → MonicPolyLt K n :=
        fun p => ⟨p.val, ⟨d.val, d.isLt, p.property⟩⟩
      have hmap_s : polyMobiusDegSum fc n d.val d.isLt =
          listSum ((finEnumMonicDeg fc d.val).elems.map emb) (fun p => mobiusPolyLt fc n botP p) := by
        dsimp only [polyMobiusDegSum]
        have hm : ∀ (L : List { p : Poly K // IsMonicDeg p d.val }),
            listSum L (fun p => mobiusPolyLt fc n botP (emb p)) =
            listSum (L.map emb) (fun p => mobiusPolyLt fc n botP p) := by
          intro L; induction L with
          | nil => rfl
          | cons a t ih => simp [listSum, ih]
        exact hm _
      rw [hmap_s]
      apply listSum_eq_of_nodup_equiv ((finEnumMonicLt fc n).nodup.filter _)
        (nodup_map_inj (finEnumMonicDeg fc d.val).nodup (fun a b h => Subtype.ext (congrArg (fun x : MonicPolyLt K n => x.val) h)))
      intro g
      rw [List.mem_filter, cdec_eq_true, List.mem_map]
      constructor
      · rintro ⟨_, hdeg⟩
        have hdg : monicDeg g = d.val := congrArg Fin.val hdeg
        have hmon : IsMonicDeg g.val d.val := hdg ▸ (monicDeg_spec g).2
        exact ⟨⟨g.val, hmon⟩, (finEnumMonicDeg fc d.val).complete _, rfl⟩
      · rintro ⟨p, _, rfl⟩
        refine ⟨(finEnumMonicLt fc n).complete _, Fin.ext ?_⟩
        change monicDeg (emb p) = d.val
        unfold monicDeg; dsimp only [emb]; rw [p.property.1]; omega
    rw [hgroup_all, listSum_congr _ _ _ (fun d _ => hfib_S d)] at htop_eq
    -- Extract `d = 0` (`1`) and `d = 1` (`-q`) and zero out `d ≥ 2`!
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
    rw [listSum_erase_mem (List.nodup_finRange n) h0mem] at htop_eq
    have h1mem : (⟨1, by omega⟩ : Fin n) ∈ (List.finRange n).filter (fun d => cdec (d ≠ ⟨0, by omega⟩)) := by
      rw [List.mem_filter, cdec_eq_true]
      exact ⟨List.mem_finRange _, fun h => by have := congrArg Fin.val h; simp at this⟩
    rw [listSum_erase_mem ((List.nodup_finRange n).filter _) h1mem] at htop_eq
    have hrest0 : listSum (((List.finRange n).filter (fun d => cdec (d ≠ ⟨0, by omega⟩))).filter (fun d => cdec (d ≠ ⟨1, by omega⟩)))
        (fun d => polyMobiusDegSum fc n d.val d.isLt) = 0 := by
      have hz : ∀ d ∈ ((List.finRange n).filter (fun d => cdec (d ≠ ⟨0, by omega⟩))).filter (fun d => cdec (d ≠ ⟨1, by omega⟩)),
          polyMobiusDegSum fc n d.val d.isLt = 0 := by
        intro d hd
        rw [List.mem_filter, List.mem_filter, cdec_eq_true, cdec_eq_true] at hd
        have hne0 : d.val ≠ 0 := fun h => hd.1.2 (Fin.ext h)
        have hne1 : d.val ≠ 1 := fun h => hd.2 (Fin.ext h)
        rw [polyMobiusDegSum_values fc n d.val d.isLt]; simp [hne0, hne1]
      rw [listSum_congr _ _ _ hz, listSum_zero]
    rw [hrest0, Int.add_zero] at htop_eq
    rw [polyMobiusDegSum_values fc n 0 (by omega), polyMobiusDegSum_values fc n 1 (by omega)] at htop_eq
    simp at htop_eq; omega
  exact ⟨hpart1, ⟨Φ, hΦ_ne_top, hΦ_dim, hΦ_ord, hΦ_surj⟩, hpart3, hpart4⟩

-- ============================================================================
-- SECTION 8: FIELD INSTANTIATIONS (`IsAlgClosed`, `ZMod 2`, `ZMod 3`, `ℚ`) & THEOREM 7
-- ============================================================================

theorem polyEvalScalar_polyTrim (p : Poly K) (a : K) :
    polyEvalScalar (polyTrim p) a = polyEvalScalar p a := by
  induction p with
  | nil => rfl
  | cons c ps ih =>
    dsimp only [polyTrim]
    cases h : polyTrim ps with
    | nil =>
      have hps : polyEvalScalar ps a = fzero := by rw [← ih, h]; rfl
      dsimp only [polyEvalScalar]; rw [hps, fmul_zero, fadd_zero]
      by_cases hc : c = fzero
      · simp [hc, polyEvalScalar]
      · simp [hc, polyEvalScalar, fmul_zero, fadd_zero]
    | cons b bs =>
      change fadd c (fmul a (polyEvalScalar (b :: bs) a)) = fadd c (fmul a (polyEvalScalar ps a))
      rw [← h, ih]

theorem polyEvalScalar_polyAdd (p q : Poly K) (a : K) :
    polyEvalScalar (polyAdd p q) a = fadd (polyEvalScalar p a) (polyEvalScalar q a) := by
  induction p generalizing q with
  | nil => dsimp only [polyAdd, polyEvalScalar]; rw [fzero_add]
  | cons c ps ih =>
    cases q with
    | nil => dsimp only [polyAdd, polyEvalScalar]; rw [fadd_zero]
    | cons d qs =>
      dsimp only [polyAdd, polyEvalScalar]
      rw [ih, fmul_add, fadd_assoc c d, ← fadd_assoc d, fadd_comm d (fmul a (polyEvalScalar ps a)), fadd_assoc, ← fadd_assoc]

theorem polyEvalScalar_polyScale (s : K) (p : Poly K) (a : K) :
    polyEvalScalar (polyScale s p) a = fmul s (polyEvalScalar p a) := by
  induction p with
  | nil => dsimp only [polyScale, polyEvalScalar]; exact (fmul_zero s).symm
  | cons c ps ih =>
    dsimp only [polyScale, polyEvalScalar]
    rw [ih, fmul_add, ← fmul_assoc, fmul_comm a s, fmul_assoc]

theorem polyEvalScalar_polyMul (p q : Poly K) (a : K) :
    polyEvalScalar (polyMul p q) a = fmul (polyEvalScalar p a) (polyEvalScalar q a) := by
  induction p with
  | nil => dsimp only [polyMul, polyEvalScalar]; exact (fzero_mul _).symm
  | cons c ps ih =>
    dsimp only [polyMul, polyEvalScalar]
    rw [polyEvalScalar_polyAdd, polyEvalScalar_polyScale]
    dsimp only [polyEvalScalar]
    rw [fzero_add, ih, fadd_mul, fmul_assoc]

/-- Evaluating a monic linear factor `[fneg a, fone]` at `a` gives `0`. -/
theorem polyEvalScalar_linear_root (a : K) :
    polyEvalScalar [fneg a, fone] a = fzero := by
  dsimp only [polyEvalScalar]
  rw [fmul_zero, fadd_zero, fmul_one, fneg_add]

theorem polyMul_monic_raw {p q : Poly K} {dp dq : Nat} (hp : IsMonicDeg p dp) (hq : IsMonicDeg q dq) :
    IsMonicDeg (polyMul p q) (dp + dq) := by
  have hm := polyMul_monic hp hq
  have hp_ne : p ≠ [] := fun h => by rw [h] at hp; exact absurd hp.1 (by simp)
  have hq_ne : q ≠ [] := fun h => by rw [h] at hq; exact absurd hq.1 (by simp)
  have hle := polyMul_length_le p q hp_ne hq_ne
  rw [hp.1, hq.1] at hle
  have hge : (polyTrim (polyMul p q)).length ≤ (polyMul p q).length := polyTrim_length_le _
  rw [hm.1] at hge
  have hlen : (polyMul p q).length = dp + dq + 1 := by omega
  have hlead : polyCoeff (polyMul p q) (dp + dq) = fone := by
    have h1 := polyCoeff_last hm.2
    rw [hm.1, Nat.add_sub_cancel] at h1
    rw [← polyCoeff_polyTrim, h1]
  have hlast : (polyMul p q).getLast? = some fone := by
    have hne : polyMul p q ≠ [] := fun h => by rw [h] at hlen; simp at hlen
    cases hc : (polyMul p q).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hc) hne
    | some c =>
      have hcl := polyCoeff_last hc
      rw [hlen, Nat.add_sub_cancel] at hcl
      rw [hcl] at hlead; rw [hlead]
  exact ⟨hlen, hlast⟩

/-- A monic polynomial `p` of degree `d ≥ 2` with a root `a ∈ K` is NOT irreducible. -/
theorem not_irred_of_root {p : Poly K} {d : Nat} (hd2 : 2 ≤ d) (hp : IsMonicDeg p d)
    {a : K} (hroot : polyEvalScalar p a = fzero) : ¬ IsMonicIrred p d := by
  intro hirr
  have hlin : IsMonicDeg [fneg a, fone] 1 := ⟨rfl, rfl⟩
  rcases poly_euclidean_div (b := [fneg a, fone]) (db := 1) ⟨rfl, fone, fzero_ne_one.symm, rfl⟩
    p.length p (Nat.le_refl _) with ⟨q, r, hr_trim, hr_len, hr_eq⟩
  have hr0 : r = [] := by
    cases hr : r with
    | nil => rfl
    | cons c cs =>
      have hcs : cs = [] := by rw [hr] at hr_len; cases cs; rfl; simp at hr_len
      subst hcs
      have hev := congrArg (fun f => polyEvalScalar f a) hr_eq
      rw [polyEvalScalar_polyTrim, polyEvalScalar_polyTrim, hroot, polyEvalScalar_polyAdd,
          polyEvalScalar_polyMul, polyEvalScalar_linear_root, fmul_zero, fzero_add, hr] at hev
      dsimp only [polyEvalScalar] at hev
      rw [fmul_zero, fadd_zero] at hev
      have htrim_eq : polyTrim [c] = [] := by
        dsimp only [polyTrim]; rw [← hev]; simp
      rw [hr] at hr_trim; rw [htrim_eq] at hr_trim; cases hr_trim
  rw [hr0] at hr_eq
  have hdiv : polyDiv [fneg a, fone] p := ⟨q, by
    rw [polyMul_comm_trim, hr_eq]
    apply polyTrim_eq_of_coeff; intro i
    rw [polyCoeff_polyAdd, polyCoeff_nil, fadd_zero]⟩
  rcases polyDiv_monic_quotient hlin hp hdiv with ⟨_, q', hq'_mon, hq'_eq⟩
  have hmon_raw := polyMul_monic_raw hlin hq'_mon
  have hmul_eq : polyMul [fneg a, fone] q' = p := by
    rw [← polyTrim_of_monic hmon_raw]; exact hq'_eq
  exact hirr.2.2 [fneg a, fone] q' 1 (d - 1) hlin hq'_mon (by omega) (by omega) hmul_eq

/-- A monic quadratic `p` with no root in `K` is irreducible over `K`. -/
theorem monic_quad_irred_of_no_root {p : Poly K} (hp : IsMonicDeg p 2)
    (hno : ∀ a : K, polyEvalScalar p a ≠ fzero) : IsMonicIrred p 2 := by
  refine ⟨hp, by omega, fun q h d1 d2 hq hh hd1 hd2 hmul => ?_⟩
  have hdeg : d1 + d2 = 2 := by
    have hmon := polyMul_monic_raw hq hh
    have hlen := congrArg List.length hmul
    rw [hmon.1, hp.1] at hlen; omega
  have hd1_eq : d1 = 1 := by omega
  subst hd1_eq
  cases q with
  | nil => have := hq.1; simp at this
  | cons c0 t =>
    cases t with
    | nil => have := hq.1; simp at this
    | cons c1 t2 =>
      cases t2 with
      | cons _ _ => have := hq.1; simp at this
      | nil =>
        have hc1 : c1 = fone := by have := hq.2; simp at this; exact this
        subst hc1
        have hev := congrArg (fun f => polyEvalScalar f (fneg c0)) hmul
        rw [polyEvalScalar_polyMul] at hev
        have hq0 : polyEvalScalar [c0, fone] (fneg c0) = fzero := by
          dsimp only [polyEvalScalar]; rw [fmul_zero, fadd_zero, fmul_one, fadd_neg]
        rw [hq0, fzero_mul] at hev
        exact hno (fneg c0) hev.symm


/-- Convert a list-encoded polynomial `Poly K` to Mathlib's native `Polynomial K`. -/
noncomputable def toPolynomial : Poly K → Polynomial K
  | [] => 0
  | c :: ps => Polynomial.C c + Polynomial.X * toPolynomial ps

theorem toPolynomial_eval (p : Poly K) (a : K) :
    (toPolynomial p).eval a = polyEvalScalar p a := by
  induction p with
  | nil => simp [toPolynomial, polyEvalScalar, fzero]
  | cons c ps ih =>
    simp [toPolynomial, polyEvalScalar, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ih, fadd, fmul]

theorem toPolynomial_coeff (p : Poly K) (i : Nat) :
    (toPolynomial p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [toPolynomial, polyCoeff, fzero]
  | cons c ps ih =>
    cases i with
    | zero => simp [toPolynomial, polyCoeff]
    | succ k => simp [toPolynomial, polyCoeff, ih]

theorem toPolynomial_polyTrim (p : Poly K) :
    toPolynomial (polyTrim p) = toPolynomial p := by
  ext i
  rw [toPolynomial_coeff, toPolynomial_coeff, polyCoeff_polyTrim]

theorem toPolynomial_add (p q : Poly K) :
    toPolynomial (polyAdd p q) = toPolynomial p + toPolynomial q := by
  ext i
  rw [toPolynomial_coeff, Polynomial.coeff_add, toPolynomial_coeff, toPolynomial_coeff,
      polyCoeff_polyAdd]
  rfl

theorem toPolynomial_scale (s : K) (p : Poly K) :
    toPolynomial (polyScale s p) = Polynomial.C s * toPolynomial p := by
  induction p with
  | nil => simp [polyScale, toPolynomial]
  | cons c ps ih =>
    simp only [polyScale, toPolynomial, ih, fmul, map_mul]
    ring

theorem toPolynomial_mul (p q : Poly K) :
    toPolynomial (polyMul p q) = toPolynomial p * toPolynomial q := by
  induction p with
  | nil => simp [polyMul, toPolynomial]
  | cons c ps ih =>
    simp only [polyMul, toPolynomial, toPolynomial_add, toPolynomial_scale, ih, fzero, map_zero, zero_add]
    ring

theorem polyCoeff_of_ge_len : ∀ (p : Poly K) (i : Nat), p.length ≤ i → polyCoeff p i = fzero
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: ps, i + 1, h => polyCoeff_of_ge_len ps i (by simp at h; omega)

theorem polyCoeff_map_range (n : Nat) (f : Nat → K) (i : Nat) :
    polyCoeff ((List.range n).map f) i = if i < n then f i else fzero := by
  induction n generalizing f i with
  | zero => simp [polyCoeff]
  | succ m ih =>
    have hcons : (List.range (m + 1)).map f = f 0 :: (List.range m).map (fun j => f (j + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hcons]
    cases i with
    | zero => simp [polyCoeff]
    | succ k =>
      simp only [polyCoeff, ih (fun j => f (j + 1)) k]
      by_cases hk : k < m
      · have h1 : k + 1 < m + 1 := by omega
        simp [hk, h1]
      · have h1 : ¬ (k + 1 < m + 1) := by omega
        simp [hk, h1]

theorem toPolynomial_natDegree_and_monic {p : Poly K} {d : Nat} (hp : IsMonicDeg p d) :
    (toPolynomial p).natDegree = d ∧ (toPolynomial p).Monic := by
  have hlead : (toPolynomial p).coeff d = 1 := by
    rw [toPolynomial_coeff]
    have h1 := polyCoeff_last hp.2
    rw [hp.1, Nat.add_sub_cancel] at h1
    exact h1
  have hgt : ∀ i, d < i → (toPolynomial p).coeff i = 0 := by
    intro i hi
    rw [toPolynomial_coeff]
    have hlen : p.length ≤ i := by rw [hp.1]; omega
    exact polyCoeff_of_ge_len p i hlen
  have hne : toPolynomial p ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hlead
    exact zero_ne_one hlead
  have hnd : (toPolynomial p).natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi; exact hgt i hi
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
  refine ⟨hnd, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]
  exact hlead

/-- Convert a Mathlib `Polynomial K` into a trimmed `Poly K`. -/
noncomputable def ofPolynomial (p : Polynomial K) : Poly K :=
  if cdec (p = 0) then []
  else (List.range (p.natDegree + 1)).map (fun i => p.coeff i)

theorem ofPolynomial_length_of_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    (ofPolynomial p).length = p.natDegree + 1 := by
  unfold ofPolynomial
  rw [cdec_false hp]
  simp

theorem polyCoeff_ofPolynomial (p : Polynomial K) (i : Nat) :
    polyCoeff (ofPolynomial p) i = p.coeff i := by
  by_cases hp : p = 0
  · subst hp; unfold ofPolynomial; rw [cdec_true rfl]; simp [polyCoeff, fzero]
  · unfold ofPolynomial
    rw [cdec_false hp]
    simp only [Bool.false_eq_true, ↓reduceIte, polyCoeff_map_range]
    by_cases hi : i < p.natDegree + 1
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl

theorem toPolynomial_ofPolynomial (p : Polynomial K) :
    toPolynomial (ofPolynomial p) = p := by
  ext i
  rw [toPolynomial_coeff, polyCoeff_ofPolynomial]

theorem ofPolynomial_isMonicDeg {p : Polynomial K} (hm : p.Monic) :
    IsMonicDeg (ofPolynomial p) p.natDegree := by
  have hp : p ≠ 0 := hm.ne_zero
  have hlen : (ofPolynomial p).length = p.natDegree + 1 := ofPolynomial_length_of_ne_zero hp
  refine ⟨hlen, ?_⟩
  have hne : ofPolynomial p ≠ [] := fun h => by rw [h] at hlen; simp at hlen
  cases hlast : (ofPolynomial p).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  | some c =>
    have hc := polyCoeff_last hlast
    rw [hlen, Nat.add_sub_cancel, polyCoeff_ofPolynomial] at hc
    have hlc : p.coeff p.natDegree = 1 := hm.leadingCoeff
    rw [hc.symm, hlc]; rfl

theorem ofPolynomial_toPolynomial_of_monic {p : Poly K} {d : Nat} (hp : IsMonicDeg p d) :
    ofPolynomial (toPolynomial p) = p := by
  have htm := toPolynomial_natDegree_and_monic hp
  have hm2 := ofPolynomial_isMonicDeg htm.2
  rw [htm.1] at hm2
  have htrim : polyTrim (ofPolynomial (toPolynomial p)) = polyTrim p := by
    apply polyTrim_eq_of_coeff; intro i
    rw [polyCoeff_ofPolynomial, toPolynomial_coeff]
  rw [polyTrim_of_monic hm2, polyTrim_of_monic hp] at htrim
  exact htrim

/-- Exact equivalence between `IsMonicIrred` on `Poly K` and Mathlib's `Polynomial.Monic ∧ Irreducible`! -/
theorem isMonicIrred_iff_polynomial {p : Poly K} {d : Nat} (hp : IsMonicDeg p d) :
    IsMonicIrred p d ↔ (toPolynomial p).Monic ∧ Irreducible (toPolynomial p) ∧ (toPolynomial p).natDegree = d := by
  have ⟨hnd, hmon⟩ := toPolynomial_natDegree_and_monic hp
  constructor
  · intro hirr
    refine ⟨hmon, ?_, hnd⟩
    refine ⟨?_, ?_⟩
    · intro hu
      have hdeg0 : (toPolynomial p).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have := hirr.2.1; omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
      have hdeg_add : a.natDegree + b.natDegree = d := by
        rw [← hnd, hab, Polynomial.natDegree_mul ha0 hb0]
      by_cases ha_deg : a.natDegree = 0
      · left
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, ha_deg]; rfl
      · by_cases hb_deg : b.natDegree = 0
        · right
          rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hb_deg]; rfl
        · exfalso
          let ca := a.leadingCoeff
          let cb := b.leadingCoeff
          have hca : ca ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          have hcb : cb ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
          let a' := Polynomial.C ca⁻¹ * a
          let b' := Polynomial.C cb⁻¹ * b
          have ha'_mon : a'.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
            exact inv_mul_cancel₀ hca
          have hb'_mon : b'.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
            exact inv_mul_cancel₀ hcb
          have hcab : ca * cb = 1 := by
            have := congrArg Polynomial.leadingCoeff hab
            rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
            exact this.symm
          have hprod : a' * b' = toPolynomial p := by
            calc a' * b' = Polynomial.C (ca⁻¹ * cb⁻¹) * (a * b) := by
                  simp only [a', b', map_mul]; ring
              _ = Polynomial.C 1 * (a * b) := by
                  congr 1; congr 1
                  rw [← mul_inv, hcab, inv_one]
              _ = toPolynomial p := by rw [map_one, one_mul, ← hab]
          have hda' : a'.natDegree = a.natDegree := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hca)]
          have hdb' : b'.natDegree = b.natDegree := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hcb)]
          have hqa : IsMonicDeg (ofPolynomial a') a.natDegree := hda' ▸ ofPolynomial_isMonicDeg ha'_mon
          have hqb : IsMonicDeg (ofPolynomial b') b.natDegree := hdb' ▸ ofPolynomial_isMonicDeg hb'_mon
          have hmul_raw : polyMul (ofPolynomial a') (ofPolynomial b') = p := by
            have hm_raw := polyMul_monic_raw hqa hqb
            have htp : toPolynomial (polyMul (ofPolynomial a') (ofPolynomial b')) = toPolynomial p := by
              rw [toPolynomial_mul, toPolynomial_ofPolynomial, toPolynomial_ofPolynomial, hprod]
            have h1 := ofPolynomial_toPolynomial_of_monic hm_raw
            have h2 := ofPolynomial_toPolynomial_of_monic hp
            rw [← h1, htp, h2]
          exact hirr.2.2 _ _ a.natDegree b.natDegree hqa hqb (by omega) (by omega) hmul_raw
  · rintro ⟨_, hirr, _⟩
    have hd1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hu : IsUnit (toPolynomial p) := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hmon.ne_zero, hnd, hd0]; rfl
      exact hirr.not_isUnit hu
    refine ⟨hp, hd1, fun q h d1 d2 hq hh hd1' hd2' hmul => ?_⟩
    have htp : toPolynomial p = toPolynomial q * toPolynomial h := by
      rw [← hmul, toPolynomial_mul]
    have hqm := toPolynomial_natDegree_and_monic hq
    have hhm := toPolynomial_natDegree_and_monic hh
    rcases hirr.isUnit_or_isUnit htp with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega

theorem exists_isMonicIrred_iff_polynomial (d : Nat) :
    (∃ p : Poly K, IsMonicIrred p d) ↔
    (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p.natDegree = d) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨toPolynomial p, (isMonicIrred_iff_polynomial hp.1).mp hp⟩
  · rintro ⟨p, hmon, hirr, hnd⟩
    have hm := ofPolynomial_isMonicDeg hmon
    rw [hnd] at hm
    refine ⟨ofPolynomial p, (isMonicIrred_iff_polynomial hm).mpr ?_⟩
    rw [toPolynomial_ofPolynomial]
    exact ⟨hmon, hirr, hnd⟩

/-- Over any Mathlib algebraically closed field `[IsAlgClosed K]`, no monic irreducible polynomial of degree `≥ 2` exists. -/
theorem algClosed_no_irred_ge2 [IsAlgClosed K] :
    ∀ (d : Nat) (p : Poly K), 2 ≤ d → ¬ IsMonicIrred p d := by
  intro d p hd2 hirr
  have ⟨hnd, hmon⟩ := toPolynomial_natDegree_and_monic hirr.1
  have hdeg : (toPolynomial p).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnd]
    exact_mod_cast (show d ≠ 0 by omega)
  rcases IsAlgClosed.exists_root (toPolynomial p) hdeg with ⟨a, ha⟩
  rw [Polynomial.IsRoot, toPolynomial_eval] at ha
  exact not_irred_of_root hd2 hirr.1 ha hirr

end FieldLinearAlgebra

-- ----------------------------------------------------------------------------
-- Concrete Mathlib Field Instantiations: `ZMod 2`, `ZMod 3`, and `ℚ`
-- ----------------------------------------------------------------------------

/-- Build `FinCard K q` from any Mathlib `[Fintype K]` with `Fintype.card K = q`. -/
noncomputable def finCardOfFintype {K : Type} [Fintype K] {q : Nat} (hq : Fintype.card K = q) :
    FinCard K q :=
  let e := (Fintype.equivFinOfCardEq hq).symm
  { toFun := e
    invFun := e.symm
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply }

/-- Computable `FinCard (ZMod 2) 2` bijection (`0 ↦ 0, 1 ↦ 1`). -/
def finCardZMod2 : FinCard (ZMod 2) 2 where
  toFun i := if i.val = 1 then 1 else 0
  invFun a := if a = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by fin_cases a <;> rfl

/-- `t^2 + t + 1` is monic irreducible of degree 2 over `ZMod 2`. -/
theorem zmod2_exists_irred_quad : ∃ p : Poly (ZMod 2), IsMonicIrred p 2 := by
  refine ⟨[(1 : ZMod 2), 1, 1], monic_quad_irred_of_no_root ⟨rfl, rfl⟩ ?_⟩
  intro a; fin_cases a <;> decide

/-- `t^2 + 1` is monic irreducible of degree 2 over `ZMod 3`. -/
theorem zmod3_exists_irred_quad : ∃ p : Poly (ZMod 3), IsMonicIrred p 2 := by
  refine ⟨[(1 : ZMod 3), 0, 1], monic_quad_irred_of_no_root ⟨rfl, rfl⟩ ?_⟩
  intro a; fin_cases a <;> decide

/-- `t^2 + 1` is monic irreducible of degree 2 over `ℚ` (`a^2 + 1 ≥ 1 > 0`). -/
theorem rat_exists_irred_quad : ∃ p : Poly ℚ, IsMonicIrred p 2 := by
  refine ⟨[(1 : ℚ), 0, 1], monic_quad_irred_of_no_root ⟨rfl, rfl⟩ ?_⟩
  intro a
  have hsimp : polyEvalScalar ([(1 : ℚ), 0, 1]) a = 1 + a * a := by
    simp [polyEvalScalar, fadd, fmul, fzero]
  rw [hsimp]
  intro h0
  have hsq : (0 : ℚ) ≤ a * a := mul_self_nonneg a
  change 1 + a * a = 0 at h0
  linarith

/-- **THEOREM 7 (`algebraically_closed_and_finite_field_consequences`)**:
    Instantiating the Field-Dependent 3-Tier Trichotomy (Theorem 4) on Mathlib's
    `[IsAlgClosed K]`, `ZMod 2`, `ZMod 3`, and `ℚ`:
      1. Over ANY Mathlib algebraically closed field `[IsAlgClosed K]` and ANY controllable `(A, B)`:
         `I(A, B)` is ALWAYS graded and upper semimodular (for ALL `r = n - m_B`), geometric/atomistic
         iff `r ≤ 1`, and modular/lower-semimodular iff `r = 0 ∨ (n = 2 ∧ m_B = 1)`.
      2. Over `ZMod 2`, `ZMod 3`, and `ℚ`, Tier 3 collapses onto Tier 2:
         `IsGraded A B ↔ IsUpperSemimodular A B ↔ IsGeometric A B ↔ IsAtomistic A B ↔ r ≤ 1`. -/
theorem algebraically_closed_and_finite_field_consequences :
    (∀ (K : Type) [Field K] [IsAlgClosed K],
      ∀ {n m : Nat} (A : Mat K n n) (B : Mat K n m), IsControllable A B →
        let mB := dimOf (imSub B)
        let r := n - mB
        IsGraded A B ∧ IsUpperSemimodular A B ∧ AllCoversDimOne A B ∧
        (IsGeometric A B ↔ r ≤ 1) ∧ (IsAtomistic A B ↔ r ≤ 1) ∧
        (IsModular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1)) ∧
        (IsLowerSemimodular A B ↔ r = 0 ∨ (n = 2 ∧ mB = 1))) ∧
    (∀ {n m : Nat} (A : Mat (ZMod 2) n n) (B : Mat (ZMod 2) n m), IsControllable A B →
      let r := n - dimOf (imSub B)
      (IsGraded A B ↔ r ≤ 1) ∧ (IsUpperSemimodular A B ↔ r ≤ 1) ∧
      (IsGeometric A B ↔ r ≤ 1) ∧ (IsAtomistic A B ↔ r ≤ 1)) ∧
    (∀ {n m : Nat} (A : Mat (ZMod 3) n n) (B : Mat (ZMod 3) n m), IsControllable A B →
      let r := n - dimOf (imSub B)
      (IsGraded A B ↔ r ≤ 1) ∧ (IsUpperSemimodular A B ↔ r ≤ 1) ∧
      (IsGeometric A B ↔ r ≤ 1) ∧ (IsAtomistic A B ↔ r ≤ 1)) ∧
    (∀ {n m : Nat} (A : Mat ℚ n n) (B : Mat ℚ n m), IsControllable A B →
      let r := n - dimOf (imSub B)
      (IsGraded A B ↔ r ≤ 1) ∧ (IsUpperSemimodular A B ↔ r ≤ 1) ∧
      (IsGeometric A B ↔ r ≤ 1) ∧ (IsAtomistic A B ↔ r ≤ 1)) := by
  have hcollapse : ∀ {K : Type} [Field K], (∃ p : Poly K, IsMonicIrred p 2) →
      ∀ {n m : Nat} (A : Mat K n n) (B : Mat K n m), IsControllable A B →
        let r := n - dimOf (imSub B)
        (IsGraded A B ↔ r ≤ 1) ∧ (IsUpperSemimodular A B ↔ r ≤ 1) ∧
        (IsGeometric A B ↔ r ≤ 1) ∧ (IsAtomistic A B ↔ r ≤ 1) := by
    intro K _ ⟨p, hp⟩ n m A B hctrl r
    rcases controlled_invariant_lattice_field_dichotomy_and_trichotomy A B hctrl
      with ⟨_, _, hgeom, hatom, hgr_usm, husm_cov, hcov_irred⟩
    have hall : AllCoversDimOne A B ↔ r ≤ 1 := by
      rw [hcov_irred]; constructor
      · intro hno; exact Classical.byContradiction fun hgt => hno 2 p (Nat.le_refl 2) (by omega) hp
      · intro hr1 d _ hd2 hdr; omega
    exact ⟨hgr_usm.trans (husm_cov.trans hall), husm_cov.trans hall, hgeom, hatom⟩
  refine ⟨?_, hcollapse zmod2_exists_irred_quad, hcollapse zmod3_exists_irred_quad, hcollapse rat_exists_irred_quad⟩
  intro K _ _ n m A B hctrl mB r
  rcases controlled_invariant_lattice_field_dichotomy_and_trichotomy A B hctrl
    with ⟨hmod, hlsm, hgeom, hatom, hgr_usm, husm_cov, hcov_irred⟩
  have hcov : AllCoversDimOne A B := hcov_irred.mpr (fun d p hd2 _ => algClosed_no_irred_ge2 d p hd2)
  have husm : IsUpperSemimodular A B := husm_cov.mpr hcov
  have hgr : IsGraded A B := hgr_usm.mpr husm
  exact ⟨hgr, husm, hcov, hgeom, hatom, hmod, hlsm⟩

-- ============================================================================
-- SECTION 9: KERNEL-VERIFIED `ZMod 2` BITMASK CENSUS ENGINE & THEOREMS 8, 9
-- ============================================================================

/-- Convert `Bool` to `ZMod 2`. -/
def zmod2OfBool (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmod2OfBool_xor (a b : Bool) :
    zmod2OfBool (xor a b) = zmod2OfBool a + zmod2OfBool b := by
  cases a <;> cases b <;> decide

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `k`-th bit of `x : Nat` using fast kernel primitives (`div`, `pow`, `mod`). -/
def bitAt (x k : Nat) : Bool := (x / 2 ^ k) % 2 == 1

/-- Decode an `n`-bit integer `v < 2^n` into a vector in `(ZMod 2)^n`. -/
def maskToVec (n v : Nat) : Vec (ZMod 2) n := fun i => zmod2OfBool (bitAt v i.val)

/-- Encode a vector `x : Vec (ZMod 2) n` into an `n`-bit integer `< 2^n`. -/
def vecToMask : (n : Nat) → Vec (ZMod 2) n → Nat
  | 0, _ => 0
  | n + 1, x => (if x ⟨0, Nat.zero_lt_succ n⟩ = 1 then 1 else 0) +
      2 * vecToMask n (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem vecToMask_lt (n : Nat) (x : Vec (ZMod 2) n) : vecToMask n x < 2 ^ n := by
  induction n with
  | zero => simp [vecToMask]
  | succ n ih =>
    dsimp only [vecToMask]
    have hih := ih (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hx : x ⟨0, Nat.zero_lt_succ n⟩ = 1
    · simp only [hx, ↓reduceIte]; omega
    · simp only [hx, ↓reduceIte]; omega

theorem bitAt_vecToMask (n : Nat) (x : Vec (ZMod 2) n) (i : Fin n) :
    zmod2OfBool (bitAt (vecToMask n x) i.val) = x i := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    dsimp only [vecToMask]
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0; unfold bitAt
      rcases zmod2_cases (x ⟨0, Nat.zero_lt_succ n⟩) with hx | hx
      · rw [hx]
        simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, Nat.zero_add, Nat.pow_zero,
          Nat.div_one, Nat.mul_mod_right]
        rfl
      · rw [hx]
        simp only [↓reduceIte, Nat.pow_zero, Nat.div_one]
        have hodd : (1 + 2 * vecToMask n (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) % 2 = 1 := by omega
        rw [hodd]; rfl
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      have heq : bitAt ((if x ⟨0, Nat.zero_lt_succ n⟩ = 1 then 1 else 0) +
          2 * vecToMask n (fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) (k + 1) =
          bitAt (vecToMask n (fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) k := by
        unfold bitAt
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        by_cases hx : x ⟨0, Nat.zero_lt_succ n⟩ = 1
        · simp only [hx, ↓reduceIte]
          have hdiv : (1 + 2 * vecToMask n (fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
              vecToMask n (fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by omega
          rw [hdiv]
        · simp only [hx, ↓reduceIte, Nat.zero_add]
          rw [Nat.mul_div_right _ (by omega)]
      rw [heq, ih (fun j => x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨k, hk⟩]
      congr 1; exact Fin.ext (show k + 1 = i.val by omega)

theorem maskToVec_vecToMask (n : Nat) (x : Vec (ZMod 2) n) :
    maskToVec n (vecToMask n x) = x := by
  funext i; exact bitAt_vecToMask n x i

theorem vecToMask_maskToVec (n v : Nat) (hv : v < 2 ^ n) :
    vecToMask n (maskToVec n v) = v := by
  induction n generalizing v with
  | zero => simp at hv; simp [vecToMask, hv]
  | succ n ih =>
    dsimp only [vecToMask, maskToVec]
    have hv2 : v / 2 < 2 ^ n := by
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have htail : (fun i : Fin n => zmod2OfBool (bitAt v (i.val + 1))) = maskToVec n (v / 2) := by
      funext i; unfold maskToVec bitAt
      have hpow : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [htail, ih (v / 2) hv2]
    unfold bitAt; simp only [Nat.pow_zero, Nat.div_one]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hne : (0 : ZMod 2) ≠ 1 := by decide
      simp [h0, zmod2OfBool, hne]; omega
    · simp [h1, zmod2OfBool]; omega

/-- Fast `n`-bit XOR using only `div`/`mod`. -/
def vecXor : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, u, v =>
      (if (u % 2 == 1) != (v % 2 == 1) then 1 else 0) + 2 * vecXor n (u / 2) (v / 2)

theorem vecXor_lt (n u v : Nat) : vecXor n u v < 2 ^ n := by
  induction n generalizing u v with
  | zero => simp [vecXor]
  | succ n ih =>
    dsimp only [vecXor]
    have hih := ih (u / 2) (v / 2)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    cases ((u % 2 == 1) != (v % 2 == 1))
    · simp; omega
    · simp; omega

theorem bitAt_vecXor (n u v : Nat) (i : Fin n) :
    bitAt (vecXor n u v) i.val = xor (bitAt u i.val) (bitAt v i.val) := by
  induction n generalizing u v with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    dsimp only [vecXor]
    cases hi : i.val with
    | zero =>
      unfold bitAt; simp only [Nat.pow_zero, Nat.div_one]
      have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      have hdiv_lhs : bitAt ((if (u % 2 == 1) != (v % 2 == 1) then 1 else 0) + 2 * vecXor n (u / 2) (v / 2)) (k + 1) =
          bitAt (vecXor n (u / 2) (v / 2)) k := by
        unfold bitAt
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        cases ((u % 2 == 1) != (v % 2 == 1))
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [Nat.mul_div_right _ (by omega)]
        · simp only [↓reduceIte]
          have h1 : (1 + 2 * vecXor n (u / 2) (v / 2)) / 2 = vecXor n (u / 2) (v / 2) := by omega
          rw [h1]
      have hdiv_u : bitAt u (k + 1) = bitAt (u / 2) k := by
        unfold bitAt
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv_v : bitAt v (k + 1) = bitAt (v / 2) k := by
        unfold bitAt
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hdiv_lhs, hdiv_u, hdiv_v]
      exact ih (u / 2) (v / 2) ⟨k, hk⟩

theorem maskToVec_vecXor (n u v : Nat) :
    maskToVec n (vecXor n u v) = vadd (maskToVec n u) (maskToVec n v) := by
  funext i; unfold maskToVec vadd fadd
  rw [bitAt_vecXor n u v i, zmod2OfBool_xor]

/-- Pack a boolean predicate on `{0, ..., m - 1}` into an `m`-bit integer. -/
def boolMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => boolMask m f + if f m then 2 ^ m else 0

theorem boolMask_lt (m : Nat) (f : Nat → Bool) : boolMask m f < 2 ^ m := by
  induction m with
  | zero => simp [boolMask]
  | succ m ih =>
    dsimp only [boolMask]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    cases f m <;> simp <;> omega

theorem bitAt_boolMask (m : Nat) (f : Nat → Bool) (u : Nat) :
    bitAt (boolMask m f) u = if u < m then f u else false := by
  induction m with
  | zero =>
    dsimp only [boolMask]
    have hlt : ¬ (u < 0) := Nat.not_lt_zero u
    simp only [hlt, ite_false]; unfold bitAt; simp
  | succ m ih =>
    dsimp only [boolMask]
    by_cases hlt : u < m
    · have hlt' : u < m + 1 := by omega
      simp only [hlt', ite_true]
      rw [← show (if u < m then f u else false) = f u by simp [hlt], ← ih]
      unfold bitAt
      cases f m
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      · simp only [ite_true]
        have hpow : 2 ^ m = 2 ^ u * (2 * 2 ^ (m - u - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
        have hmod : (boolMask m f / 2 ^ u + 2 * 2 ^ (m - u - 1)) % 2 = (boolMask m f / 2 ^ u) % 2 := by omega
        rw [hmod]
    · by_cases heq : u = m
      · subst heq
        simp only [Nat.lt_succ_self, ite_true]
        have hbm := boolMask_lt u f
        unfold bitAt
        cases f u
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          have h0 : boolMask u f / 2 ^ u = 0 := Nat.div_eq_of_lt hbm
          rw [h0]; rfl
        · simp only [ite_true]
          have h1 : (boolMask u f + 2 ^ u) / 2 ^ u = 1 := by
            rw [Nat.add_div_right _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hbm]
          rw [h1]; rfl
      · have hgt : m < u := by omega
        have hnlt : ¬ (u < m + 1) := by omega
        simp only [hnlt, ite_false]
        have hlt_all : boolMask m f + (if f m then 2 ^ m else 0) < 2 ^ u := by
          have hbm := boolMask_lt m f
          have hpow1 : 2 ^ (m + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
          cases f m <;> simp <;> omega
        unfold bitAt; rw [Nat.div_eq_of_lt hlt_all]; rfl

theorem boolMask_eq_of_bits (m : Nat) (f g : Nat → Bool) (h : ∀ u < m, f u = g u) :
    boolMask m f = boolMask m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [boolMask]
    rw [ih (fun u hu => h u (by omega)), h m (Nat.lt_succ_self m)]

theorem eq_of_bitAt_eq (m x y : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ u < m, bitAt x u = bitAt y u) : x = y := by
  induction m generalizing x y with
  | zero => simp at hx hy; omega
  | succ m ih =>
    have hx2 : x / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hy2 : y / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2) hx2 hy2 (fun u hu => by
      have hu' := h (u + 1) (by omega)
      unfold bitAt at hu' ⊢
      have hpow : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hu'
      exact hu')
    have h0 := h 0 (Nat.zero_lt_succ m)
    unfold bitAt at h0; simp only [Nat.pow_zero, Nat.div_one] at h0
    have hx0 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy0 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0 <;> simp [hx0, hy0] at h0 <;> omega

theorem boolMask_bitAt (m S : Nat) (hS : S < 2 ^ m) : boolMask m (bitAt S) = S := by
  apply eq_of_bitAt_eq m _ _ (boolMask_lt m _) hS
  intro u hu; rw [bitAt_boolMask]; simp only [hu, ite_true]

/-- Bitmask representation of a subspace `U : Subspace (ZMod 2) n`. -/
noncomputable def subToMask (n : Nat) (U : Subspace (ZMod 2) n) : Nat :=
  boolMask (2 ^ n) (fun u => cdec (U.mem (maskToVec n u)))

theorem subToMask_lt (n : Nat) (U : Subspace (ZMod 2) n) : subToMask n U < 2 ^ (2 ^ n) :=
  boolMask_lt (2 ^ n) _

theorem bitAt_subToMask (n : Nat) (U : Subspace (ZMod 2) n) {u : Nat} (hu : u < 2 ^ n) :
    bitAt (subToMask n U) u = cdec (U.mem (maskToVec n u)) := by
  unfold subToMask; rw [bitAt_boolMask]; simp only [hu, ite_true]

theorem subToMask_inj {n : Nat} {U V : Subspace (ZMod 2) n} (h : subToMask n U = subToMask n V) :
    U = V := by
  apply Subspace.ext; intro x
  have hv := vecToMask_lt n x
  have hb := congrArg (fun S => bitAt S (vecToMask n x)) h
  rw [bitAt_subToMask n U hv, bitAt_subToMask n V hv, maskToVec_vecToMask] at hb
  constructor
  · intro hx; exact cdec_eq_true.mp (hb.symm.trans (cdec_true hx))
  · intro hx; exact cdec_eq_true.mp (hb.trans (cdec_true hx))

/-- Bitwise inclusion test `S ⊆ T` on `2^n`-bit subspace masks. -/
def maskLE (n S T : Nat) : Bool :=
  (List.range (2 ^ n)).all (fun u => !bitAt S u || bitAt T u)

theorem maskLE_iff_subLE {n : Nat} (U V : Subspace (ZMod 2) n) :
    maskLE n (subToMask n U) (subToMask n V) = true ↔ subLE U V := by
  unfold maskLE; rw [List.all_eq_true]
  constructor
  · intro h x hx
    have hv := vecToMask_lt n x
    have hu := h (vecToMask n x) (List.mem_range.mpr hv)
    rw [bitAt_subToMask n U hv, bitAt_subToMask n V hv, maskToVec_vecToMask, cdec_true hx] at hu
    exact cdec_eq_true.mp (by simpa using hu)
  · intro h u hu
    have hlt := List.mem_range.mp hu
    rw [bitAt_subToMask n U hlt, bitAt_subToMask n V hlt]
    by_cases hm : U.mem (maskToVec n u)
    · rw [cdec_true hm, cdec_true (h _ hm)]; rfl
    · rw [cdec_false hm]; rfl

/-- If `maskLE n S T = true` and `S, T < 2^(2^n)`, then `S ≤ T` as natural numbers! -/
theorem nat_le_of_maskLE {n S T : Nat} (hS : S < 2 ^ (2 ^ n)) (hT : T < 2 ^ (2 ^ n))
    (hle : maskLE n S T = true) : S ≤ T := by
  have hbits : ∀ m : Nat, (∀ u < m, bitAt S u = true → bitAt T u = true) →
      boolMask m (bitAt S) ≤ boolMask m (bitAt T) := by
    intro m; induction m with
    | zero => intro _; exact Nat.le_refl 0
    | succ m ih =>
      intro hb; dsimp only [boolMask]
      have h1 := ih (fun u hu => hb u (by omega))
      cases hSm : bitAt S m with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        cases bitAt T m
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact h1
        · simp only [ite_true]; exact Nat.le_trans h1 (Nat.le_add_right _ _)
      | true => rw [hb m (Nat.lt_succ_self m) hSm]; simp only [ite_true]; omega
  rw [← boolMask_bitAt (2 ^ n) S hS, ← boolMask_bitAt (2 ^ n) T hT]
  apply hbits (2 ^ n)
  intro u hu hSu
  unfold maskLE at hle
  have h := List.all_eq_true.mp hle u (List.mem_range.mpr hu)
  rw [hSu] at h; simpa using h

/-- Adding vector `v` to a subspace mask `S` over `ZMod 2`: `S ∪ (S ⊕ v)`. -/
def addVecMask (n S v : Nat) : Nat :=
  if bitAt S v then S else boolMask (2 ^ n) (fun u => bitAt S u || bitAt S (vecXor n u v))

theorem addVecMask_subToMask (n : Nat) (U : Subspace (ZMod 2) n) (w : Vec (ZMod 2) n) :
    subToMask n (addSub U (lineSub w)) = addVecMask n (subToMask n U) (vecToMask n w) := by
  have hw_lt := vecToMask_lt n w
  have hmem : ∀ u < 2 ^ n, (addSub U (lineSub w)).mem (maskToVec n u) ↔
      U.mem (maskToVec n u) ∨ U.mem (maskToVec n (vecXor n u (vecToMask n w))) := by
    intro u _; constructor
    · rintro ⟨x, y, hx, ⟨a, rfl⟩, heq⟩
      rcases zmod2_cases a with rfl | rfl
      · left; have : maskToVec n u = x := by rw [heq]; funext i; simp [vadd, vsmul, fadd, fmul]
        rw [this]; exact hx
      · right
        have : maskToVec n (vecXor n u (vecToMask n w)) = x := by
          rw [maskToVec_vecXor, maskToVec_vecToMask, heq]
          funext i; simp only [vadd, vsmul, fadd, fmul, one_mul]
          rcases zmod2_cases (x i) with hxi | hxi <;> rcases zmod2_cases (w i) with hwi | hwi <;>
            simp [hxi, hwi] <;> decide
        rw [this]; exact hx
    · rintro (h1 | h2)
      · exact ⟨maskToVec n u, vzero n, h1, (lineSub w).zero_mem, (vadd_zero _).symm⟩
      · refine ⟨maskToVec n (vecXor n u (vecToMask n w)), w, h2, ⟨1, by funext i; simp [vsmul, fmul]⟩, ?_⟩
        rw [maskToVec_vecXor, maskToVec_vecToMask]
        funext i; simp only [vadd, fadd]
        rcases zmod2_cases (maskToVec n u i) with hxi | hxi <;> rcases zmod2_cases (w i) with hwi | hwi <;>
          simp [hxi, hwi] <;> decide
  unfold addVecMask
  by_cases hwU : U.mem w
  · have hbit : bitAt (subToMask n U) (vecToMask n w) = true := by
      rw [bitAt_subToMask n U hw_lt, maskToVec_vecToMask, cdec_true hwU]
    rw [hbit]; simp only [ite_true]
    congr 1; apply Subspace.ext; intro x; constructor
    · rintro ⟨u, y, hu, ⟨a, rfl⟩, rfl⟩
      exact U.add_mem hu (U.smul_mem a hwU)
    · intro hx; exact ⟨x, vzero n, hx, (lineSub w).zero_mem, (vadd_zero x).symm⟩
  · have hbit : bitAt (subToMask n U) (vecToMask n w) = false := by
      rw [bitAt_subToMask n U hw_lt, maskToVec_vecToMask, cdec_false hwU]
    rw [hbit]; simp only [Bool.false_eq_true, ite_false]
    conv => lhs; unfold subToMask
    apply boolMask_eq_of_bits; intro u hu
    rw [bitAt_subToMask n U hu, bitAt_subToMask n U (vecXor_lt n u (vecToMask n w))]
    by_cases h1 : U.mem (maskToVec n u)
    · rw [cdec_true ((hmem u hu).mpr (Or.inl h1)), cdec_true h1]; rfl
    · by_cases h2 : U.mem (maskToVec n (vecXor n u (vecToMask n w)))
      · rw [cdec_true ((hmem u hu).mpr (Or.inr h2)), cdec_false h1, cdec_true h2]; rfl
      · rw [cdec_false (fun h => ((hmem u hu).mp h).elim h1 h2), cdec_false h1, cdec_false h2]; rfl

/-- Check that `S` is a valid subspace bitmask of `(ZMod 2)^n`. -/
def isSubMask (n S : Nat) : Bool :=
  (S < 2 ^ (2 ^ n)) && bitAt S 0 &&
  (List.range (2 ^ n)).all (fun u =>
    !bitAt S u || (List.range (2 ^ n)).all (fun v => !bitAt S v || bitAt S (vecXor n u v)))

/-- Reconstruct a `Subspace (ZMod 2) n` from a validated subspace bitmask `S`. -/
def maskToSub (n S : Nat) (hS : isSubMask n S = true) : Subspace (ZMod 2) n where
  mem x := bitAt S (vecToMask n x) = true
  zero_mem := by
    have h0 : vecToMask n (vzero n) = 0 := by
      have : vzero n = maskToVec n 0 := by funext i; unfold vzero fzero maskToVec bitAt zmod2OfBool; simp
      rw [this, vecToMask_maskToVec n 0 (Nat.pow_pos (by omega))]
    rw [h0]
    unfold isSubMask at hS
    simp only [Bool.and_eq_true] at hS; exact hS.1.2
  add_mem := by
    intro x y hx hy
    unfold isSubMask at hS
    simp only [Bool.and_eq_true] at hS
    have hall := List.all_eq_true.mp hS.2 (vecToMask n x) (List.mem_range.mpr (vecToMask_lt n x))
    rw [hx] at hall; simp only [Bool.not_true, Bool.false_or] at hall
    have hv := List.all_eq_true.mp hall (vecToMask n y) (List.mem_range.mpr (vecToMask_lt n y))
    rw [hy] at hv; simp only [Bool.not_true, Bool.false_or] at hv
    have heq : vecToMask n (vadd x y) = vecXor n (vecToMask n x) (vecToMask n y) := by
      have h1 : vadd x y = maskToVec n (vecXor n (vecToMask n x) (vecToMask n y)) := by
        rw [maskToVec_vecXor, maskToVec_vecToMask, maskToVec_vecToMask]
      rw [h1, vecToMask_maskToVec n _ (vecXor_lt n _ _)]
    rw [heq]; exact hv
  smul_mem := by
    intro a x hx
    rcases zmod2_cases a with rfl | rfl
    · have h0 : vsmul (0 : ZMod 2) x = vzero n := by funext i; simp [vsmul, vzero, fmul, fzero]
      rw [h0]
      have hz : vecToMask n (vzero n) = 0 := by
        have : vzero n = maskToVec n 0 := by funext i; unfold vzero fzero maskToVec bitAt zmod2OfBool; simp
        rw [this, vecToMask_maskToVec n 0 (Nat.pow_pos (by omega))]
      rw [hz]; unfold isSubMask at hS; simp only [Bool.and_eq_true] at hS; exact hS.1.2
    · have h1 : vsmul (1 : ZMod 2) x = x := by funext i; simp [vsmul, fmul]
      rw [h1]; exact hx

theorem subToMask_maskToSub (n S : Nat) (hS : isSubMask n S = true) :
    subToMask n (maskToSub n S hS) = S := by
  have hSlt : S < 2 ^ (2 ^ n) := by
    unfold isSubMask at hS; simp only [Bool.and_eq_true, decide_eq_true_eq] at hS; exact hS.1.1
  conv => rhs; rw [← boolMask_bitAt (2 ^ n) S hSlt]
  unfold subToMask
  apply boolMask_eq_of_bits; intro u hu
  dsimp only [maskToSub]
  rw [vecToMask_maskToVec n u hu]
  cases hb : bitAt S u
  · exact cdec_false (by simp)
  · exact cdec_true rfl

theorem mem_of_list_elem {a : Nat} {L : List Nat} (h : L.elem a = true) : a ∈ L := by
  induction L with
  | nil => simp at h
  | cons x t ih =>
    dsimp only [List.elem] at h
    cases hax : (a == x) with
    | true => rw [beq_iff_eq.mp hax]; exact List.Mem.head _
    | false => rw [hax] at h; exact List.Mem.tail _ (ih h)

/-- Closure certificate: `1 ∈ L` and `L` is closed under `addVecMask n · v` for all `v < 2^n`. -/
def isCompleteSubMaskList (n : Nat) (L : List Nat) : Bool :=
  L.elem 1 &&
  L.all (fun S => isSubMask n S) &&
  L.all (fun S => (List.range (2 ^ n)).all (fun v => L.elem (addVecMask n S v)))

/-- **Completeness of Certified Subspace Mask Lists** (zero brute-force over `2^(2^n)`!):
    Any certified list `L` contains `subToMask n U` for EVERY `U : Subspace (ZMod 2) n`! -/
theorem subToMask_mem_of_complete {n : Nat} {L : List Nat}
    (hcomp : isCompleteSubMaskList n L = true) (U : Subspace (ZMod 2) n) :
    subToMask n U ∈ L := by
  unfold isCompleteSubMaskList at hcomp
  simp only [Bool.and_eq_true] at hcomp
  have h1 : 1 ∈ L := mem_of_list_elem hcomp.1.1
  have hcl : ∀ S ∈ L, ∀ v < 2 ^ n, addVecMask n S v ∈ L := fun S hS v hv => by
    have ha := List.all_eq_true.mp hcomp.2 S hS
    exact mem_of_list_elem (List.all_eq_true.mp ha v (List.mem_range.mpr hv))
  have hind : ∀ (d : Nat) (V : Subspace (ZMod 2) n), dimOf V = d → subToMask n V ∈ L := by
    intro d; induction d with
    | zero =>
      intro V hV
      have hbot : V = botSub n := (dimOf_eq_zero_iff V).mp hV
      subst hbot
      have hbm : subToMask n (botSub n) = 1 := by
        apply eq_of_bitAt_eq (2 ^ n) _ _ (subToMask_lt n _) (by
          have : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
          have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) this
          omega)
        intro u hu
        rw [bitAt_subToMask n (botSub n) hu]
        dsimp only [botSub]
        by_cases hu0 : u = 0
        · subst hu0
          have hz : maskToVec n 0 = vzero n := by funext i; unfold maskToVec bitAt vzero; simp; rfl
          rw [cdec_true hz]; rfl
        · have hne : maskToVec n u ≠ vzero n := fun h => by
            have := vecToMask_maskToVec n u hu
            rw [h] at this
            have hz : vecToMask n (vzero n) = 0 := by
              have h0 : vzero n = maskToVec n 0 := by funext i; unfold vzero maskToVec bitAt; simp; rfl
              rw [h0, vecToMask_maskToVec n 0 (Nat.pow_pos (by omega))]
            rw [hz] at this; exact hu0 this.symm
          rw [cdec_false hne]
          unfold bitAt; rw [Nat.div_eq_of_lt (Nat.one_lt_pow hu0 (by omega))]; rfl
      rw [hbm]; exact h1
    | succ d ih =>
      intro V hV
      rcases dimOf_spec V with ⟨v0, hv0_li, hv0_sp⟩
      let v : Fin (d + 1) → Vec (ZMod 2) n := fun j => v0 ⟨j.val, by have := j.isLt; omega⟩
      have hv_li : LinIndep v := fun c hc => by
        let c0 : Vec (ZMod 2) (dimOf V) := fun j => c ⟨j.val, by have := j.isLt; omega⟩
        have hc0 : vsum (fun j => vsmul (c0 j) (v0 j)) = vzero n := by
          rw [← hc]; funext r; dsimp only [vsum, vsmul, c0, v]
          have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → (ZMod 2)) (g : Fin b → (ZMod 2)),
              (∀ j : Fin a, f j = g ⟨j.val, by have := j.isLt; omega⟩) → finSum f = finSum g := by
            intro a b hab; subst hab; intro f g hfg; exact finSum_congr hfg
          exact hcast _ _ hV _ _ (fun _ => rfl)
        have hz := hv0_li c0 hc0
        intro j; exact hz ⟨j.val, by have := j.isLt; omega⟩
      have hv_sp : ∀ x, V.mem x ↔ InSpan v x := fun x => by
        rw [hv0_sp]; constructor
        · rintro ⟨c0, rfl⟩
          refine ⟨fun j => c0 ⟨j.val, by have := j.isLt; omega⟩, ?_⟩
          funext r; dsimp only [vsum, vsmul, v]
          have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → (ZMod 2)) (g : Fin b → (ZMod 2)),
              (∀ j : Fin a, f j = g ⟨j.val, by have := j.isLt; omega⟩) → finSum f = finSum g := by
            intro a b hab; subst hab; intro f g hfg; exact finSum_congr hfg
          exact hcast _ _ hV.symm _ _ (fun _ => rfl)
        · rintro ⟨c, rfl⟩
          refine ⟨fun j => c ⟨j.val, by have := j.isLt; omega⟩, ?_⟩
          funext r; dsimp only [vsum, vsmul, v]
          have hcast : ∀ (a b : Nat) (hab : a = b) (f : Fin a → (ZMod 2)) (g : Fin b → (ZMod 2)),
              (∀ j : Fin a, f j = g ⟨j.val, by have := j.isLt; omega⟩) → finSum f = finSum g := by
            intro a b hab; subst hab; intro f g hfg; exact finSum_congr hfg
          exact hcast _ _ hV _ _ (fun _ => rfl)
      let v' : Fin d → Vec (ZMod 2) n := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let V' : Subspace (ZMod 2) n := spanSub v'
      have hv'_li : LinIndep v' := fun c hc => by
        let c' : Vec (ZMod 2) (d + 1) := fun j =>
          if hj : j.val < d then c ⟨j.val, hj⟩ else fzero
        have hc' : vsum (fun j : Fin (d + 1) => vsmul (c' j) (v j)) = vzero n := by
          funext r; dsimp only [vsum, vsmul, c', vzero]
          rw [finSum_succ]
          have hlast : ¬ (d < d) := Nat.lt_irrefl d
          simp only [hlast, dite_false, fzero_mul, fadd_zero]
          have hpre : finSum (fun i : Fin d => fmul (if h : i.val < d then c ⟨i.val, h⟩ else fzero) (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ r)) =
              finSum (fun i : Fin d => fmul (c i) (v' i r)) := by
            apply finSum_congr; intro i; simp only [i.isLt, dite_true]; rfl
          rw [hpre]; exact congrFun hc r
        have hz := hv_li c' hc'
        intro i
        have hi := hz ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        dsimp only [c'] at hi; simp only [i.isLt, dite_true] at hi; exact hi
      have hdimV' : dimOf V' = d := dimOf_eq ⟨v', hv'_li, fun _ => Iff.rfl⟩
      have hV_eq : V = addSub V' (lineSub (v ⟨d, Nat.lt_succ_self d⟩)) := by
        apply Subspace.ext; intro x; rw [hv_sp]; constructor
        · rintro ⟨c, rfl⟩
          refine ⟨vsum (fun i : Fin d => vsmul (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (v' i)),
                  vsmul (c ⟨d, Nat.lt_succ_self d⟩) (v ⟨d, Nat.lt_succ_self d⟩),
                  ⟨fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, rfl⟩, ⟨_, rfl⟩, ?_⟩
          funext r; dsimp only [vsum, vsmul, vadd, v']
          exact finSum_succ _
        · rintro ⟨_, _, ⟨c, rfl⟩, ⟨a, rfl⟩, rfl⟩
          refine ⟨fun j => if hj : j.val < d then c ⟨j.val, hj⟩ else a, ?_⟩
          funext r; dsimp only [vsum, vsmul, vadd, v']
          rw [finSum_succ]
          have hlast : ¬ (d < d) := Nat.lt_irrefl d
          simp only [hlast, dite_false]
          congr 1; apply finSum_congr; intro i; simp only [i.isLt, dite_true]
      rw [hV_eq, addVecMask_subToMask]
      exact hcl (subToMask n V') (ih V' hdimV') (vecToMask n _) (vecToMask_lt n _)
  exact hind (dimOf U) U rfl

/-- Check strict increasing order on a list of natural numbers (implies `Nodup` and topo-sorted!). -/
def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

theorem strictlySorted_lt_mem {a : Nat} {L : List Nat}
    (hs : isStrictlySorted (a :: L) = true) : ∀ x ∈ L, a < x := by
  induction L generalizing a with
  | nil => intro _ hx; cases hx
  | cons b t ih =>
    intro x hx
    unfold isStrictlySorted at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    cases hx with
    | head => exact hs.1
    | tail _ hxt => exact Nat.lt_trans hs.1 (ih hs.2 x hxt)

theorem strictlySorted_nodup {L : List Nat} (hs : isStrictlySorted L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha => Nat.lt_irrefl a (strictlySorted_lt_mem hs a ha), ?_⟩
    cases t with
    | nil => exact List.nodup_nil
    | cons b t' =>
      unfold isStrictlySorted at hs; simp only [Bool.and_eq_true] at hs
      exact ih hs.2

theorem strictlySorted_filter {L : List Nat} (p : Nat → Bool)
    (hs : isStrictlySorted L = true) : isStrictlySorted (L.filter p) = true := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ht : isStrictlySorted t = true := by
      cases t with
      | nil => rfl
      | cons b t' => unfold isStrictlySorted at hs; simp only [Bool.and_eq_true] at hs; exact hs.2
    cases hpa : p a with
    | false => simp only [List.filter, hpa]; exact ih ht
    | true =>
      simp only [List.filter_cons_of_pos hpa]
      have hflt := ih ht
      cases hft : t.filter p with
      | nil => rfl
      | cons b t' =>
        unfold isStrictlySorted; simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hb_mem : b ∈ t := (List.mem_filter.mp (hft ▸ List.Mem.head _)).1
        exact ⟨strictlySorted_lt_mem hs b hb_mem, hft ▸ hflt⟩

/-- Fast `(A, B)`-invariance test on a subspace mask `S` over `ZMod 2`. -/
def matVecMask (n m : Nat) (M : Mat (ZMod 2) n m) (v : Nat) : Nat :=
  vecToMask n (matVec M (maskToVec m v))

def isABInvMask (n m : Nat) (A : Mat (ZMod 2) n n) (B : Mat (ZMod 2) n m) (S : Nat) : Bool :=
  (List.range (2 ^ n)).all (fun x =>
    !bitAt S x ||
    (List.range (2 ^ m)).any (fun u =>
      bitAt S (vecXor n (matVecMask n n A x) (matVecMask n m B u))))

theorem isABInvMask_iff {n m : Nat} (A : Mat (ZMod 2) n n) (B : Mat (ZMod 2) n m) (U : Subspace (ZMod 2) n) :
    isABInvMask n m A B (subToMask n U) = true ↔ IsABInv A B U := by
  unfold isABInvMask; rw [List.all_eq_true]
  constructor
  · intro h x hx
    have hxv := vecToMask_lt n x
    have hx_ok := h (vecToMask n x) (List.mem_range.mpr hxv)
    rw [bitAt_subToMask n U hxv, maskToVec_vecToMask, cdec_true hx] at hx_ok
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hx_ok
    rcases hx_ok with ⟨u, hu, hbu⟩
    rw [bitAt_subToMask n U (vecXor_lt n _ _), maskToVec_vecXor, cdec_eq_true] at hbu
    unfold matVecMask at hbu
    rw [maskToVec_vecToMask, maskToVec_vecToMask, maskToVec_vecToMask] at hbu
    refine ⟨vadd (matVec A x) (matVec B (maskToVec m u)), matVec B (maskToVec m u), hbu, ⟨maskToVec m u, rfl⟩, ?_⟩
    funext i; simp only [vadd, fadd]
    rcases zmod2_cases (matVec A x i) with h1 | h1 <;> rcases zmod2_cases (matVec B (maskToVec m u) i) with h2 | h2 <;>
      simp [h1, h2] <;> decide
  · intro h x hx
    have hxlt := List.mem_range.mp hx
    rw [bitAt_subToMask n U hxlt]
    by_cases hxm : U.mem (maskToVec n x)
    · rw [cdec_true hxm]; simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
      rcases h (maskToVec n x) hxm with ⟨w, _, hw, ⟨u, rfl⟩, heq⟩
      refine ⟨vecToMask m u, List.mem_range.mpr (vecToMask_lt m u), ?_⟩
      rw [bitAt_subToMask n U (vecXor_lt n _ _), maskToVec_vecXor, cdec_eq_true]
      unfold matVecMask
      rw [maskToVec_vecToMask, maskToVec_vecToMask, maskToVec_vecToMask, heq]
      have hcancel : vadd (vadd w (matVec B u)) (matVec B u) = w := by
        funext i; simp only [vadd, fadd]
        rcases zmod2_cases (w i) with h1 | h1 <;> rcases zmod2_cases (matVec B u i) with h2 | h2 <;>
          simp [h1, h2] <;> decide
      rw [hcancel]; exact hw
    · rw [cdec_false hxm]; rfl

/-- Popcount of a `2^n`-bit subspace mask `S`: equals `2^(dimOf U)`! -/
def maskPopcount (n S : Nat) : Nat :=
  ((List.range (2 ^ n)).filter (fun u => bitAt S u)).length

theorem maskPopcount_subToMask (n : Nat) (U : Subspace (ZMod 2) n) :
    maskPopcount n (subToMask n U) = 2 ^ dimOf U := by
  unfold maskPopcount
  rcases dimOf_spec U with ⟨v, hv_li, hv_sp⟩
  let d := dimOf U
  let φ : Nat → Nat := fun c => vecToMask n (vsum (fun i : Fin d => vsmul (maskToVec d c i) (v i)))
  have hlen := list_length_eq_of_bij (M := (List.range (2 ^ n)).filter (fun u => bitAt (subToMask n U) u))
    List.nodup_range (List.nodup_range.filter _) φ
    (fun c _ => by
      rw [List.mem_filter, List.mem_range]
      have hlt := vecToMask_lt n (vsum (fun i : Fin d => vsmul (maskToVec d c i) (v i)))
      refine ⟨hlt, ?_⟩
      rw [bitAt_subToMask n U hlt, maskToVec_vecToMask, cdec_eq_true]
      exact (hv_sp _).mpr ⟨maskToVec d c, rfl⟩)
    (fun c₁ hc₁ c₂ hc₂ heq => by
      have hvec : vsum (fun i : Fin d => vsmul (maskToVec d c₁ i) (v i)) =
          vsum (fun i : Fin d => vsmul (maskToVec d c₂ i) (v i)) := by
        have h1 := congrArg (maskToVec n) heq
        dsimp only [φ] at h1
        rw [maskToVec_vecToMask, maskToVec_vecToMask] at h1; exact h1
      have hdiff : vsum (fun i : Fin d => vsmul (fadd (maskToVec d c₁ i) (fneg (maskToVec d c₂ i))) (v i)) = vzero n := by
        funext r; have hr := congrFun hvec r; dsimp only [vsum, vsmul, vzero] at hr ⊢
        have hs : ∀ i : Fin d, fmul (fadd (maskToVec d c₁ i) (fneg (maskToVec d c₂ i))) (v i r) =
            fadd (fmul (maskToVec d c₁ i) (v i r)) (fneg (fmul (maskToVec d c₂ i) (v i r))) :=
          fun i => by rw [fadd_mul, fneg_mul]
        rw [finSum_congr hs, finSum_add, finSum_neg, hr, fadd_neg]
      have h0 := hv_li _ hdiff
      have hmv : maskToVec d c₁ = maskToVec d c₂ := by
        funext i
        have hi := congrArg (fun z => fadd z (maskToVec d c₂ i)) (h0 i)
        rw [fadd_assoc, fneg_add, fadd_zero, fzero_add] at hi; exact hi
      rw [← vecToMask_maskToVec d c₁ (List.mem_range.mp hc₁),
          ← vecToMask_maskToVec d c₂ (List.mem_range.mp hc₂), hmv])
    (fun u hu => by
      rw [List.mem_filter, List.mem_range] at hu
      rw [bitAt_subToMask n U hu.1, cdec_eq_true] at hu
      rcases (hv_sp _).mp hu.2 with ⟨c, hc⟩
      refine ⟨vecToMask d c, List.mem_range.mpr (vecToMask_lt d c), ?_⟩
      dsimp only [φ]
      rw [maskToVec_vecToMask, hc, vecToMask_maskToVec n u hu.1])
  rw [List.length_range] at hlen; exact hlen.symm

/-- Single-pass `O(|L|^2)` Möbius table on a strictly sorted mask list `L`! -/
def mobiusLookup (tab : List (Nat × Int)) (S : Nat) : Int :=
  match tab with
  | [] => 0
  | (k, v) :: rest => if k == S then v else mobiusLookup rest S

def mobiusTableAux (n : Nat) (acc : List (Nat × Int)) : List Nat → List (Nat × Int)
  | [] => acc
  | S :: rest =>
      let muS : Int :=
        if S == 1 then 1
        else -(listSum (acc.filter (fun p => maskLE n p.1 S)) (fun p => p.2))
      mobiusTableAux n ((S, muS) :: acc) rest

def mobiusTable (n : Nat) (L : List Nat) : List (Nat × Int) :=
  mobiusTableAux n [] L

theorem mobiusLookup_prefix_eq (n : Nat) (acc : List (Nat × Int)) (rest : List Nat)
    (k : Nat) (hnot : ∀ x ∈ rest, x ≠ k) :
    mobiusLookup (mobiusTableAux n acc rest) k = mobiusLookup acc k := by
  induction rest generalizing acc with
  | nil => rfl
  | cons S t ih =>
    dsimp only [mobiusTableAux]
    rw [ih _ (fun x hx => hnot x (List.Mem.tail _ hx))]
    dsimp only [mobiusLookup]
    have hne : (S == k) = false := beq_false_of_ne (hnot S (List.Mem.head _))
    rw [hne]; rfl

theorem listSum_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    listSum (L₁ ++ L₂) f = listSum L₁ f + listSum L₂ f := by
  induction L₁ with
  | nil => simp [listSum]
  | cons a t ih => dsimp only [List.cons_append, listSum]; rw [ih, Int.add_assoc]

/-- **Correctness of `mobiusTable`**: for ANY strictly sorted list `L` of masks `< 2^(2^n)`
    starting at `1`, `mobiusLookup (mobiusTable n L)` satisfies `IsLeftMobiusFrom` on `L`! -/
theorem mobiusTable_isLeftMobius (n : Nat) (L : List Nat)
    (hsort : isStrictlySorted L = true)
    (hge1 : ∀ S ∈ L, 1 ≤ S)
    (hlt : ∀ S ∈ L, S < 2 ^ (2 ^ n)) :
    IsLeftMobiusFrom (fun S T => maskLE n S T = true) L 1 (mobiusLookup (mobiusTable n L)) := by
  have hgen : ∀ (pre suf : List Nat) (acc : List (Nat × Int)),
      isStrictlySorted (pre ++ suf) = true →
      (∀ S ∈ pre ++ suf, 1 ≤ S) →
      (∀ S ∈ pre ++ suf, S < 2 ^ (2 ^ n)) →
      acc.map Prod.fst = pre.reverse →
      (∀ p ∈ acc, p.2 = mobiusLookup acc p.1) →
      ∀ S ∈ suf,
        listSum ((pre ++ suf).filter (fun Z => cdec (maskLE n Z S = true)))
          (mobiusLookup (mobiusTableAux n acc suf)) =
        if cdec (S = 1) then 1 else 0 := by
    intro pre suf
    induction suf generalizing pre with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons y t ih =>
      intro acc hsort_all hge1_all hlt_all hkeys hself S hS
      let muY : Int := if y == 1 then 1 else -(listSum (acc.filter (fun p => maskLE n p.1 y)) (fun p => p.2))
      let acc' : List (Nat × Int) := (y, muY) :: acc
      have hy_lt_t : ∀ z ∈ t, y < z := by
        have hsuf : ∀ (A B : List Nat), isStrictlySorted (A ++ B) = true → isStrictlySorted B = true := by
          intro A B; induction A with
          | nil => exact id
          | cons a at' iha =>
            intro h
            cases hcat : at' ++ B with
            | nil => cases B; rfl; simp at hcat
            | cons b bt =>
              apply iha
              rw [List.cons_append, hcat] at h
              unfold isStrictlySorted at h; simp only [Bool.and_eq_true] at h
              rw [hcat]; exact h.2
        exact strictlySorted_lt_mem (hsuf pre (y :: t) hsort_all)
      have hpre_lt_y : ∀ z ∈ pre, z < y := by
        have hlt_app : ∀ (A B : List Nat), isStrictlySorted (A ++ B) = true → ∀ a ∈ A, ∀ b ∈ B, a < b := by
          intro A B; induction A with
          | nil => intro _ _ h; cases h
          | cons a at' iha =>
            intro h x hx b hb
            cases hx with
            | head => exact strictlySorted_lt_mem h b (List.mem_append_right at' hb)
            | tail _ hxt =>
              have htail : isStrictlySorted (at' ++ B) = true := by
                cases hcat : at' ++ B with
                | nil => rfl
                | cons c ct => rw [List.cons_append, hcat] at h; unfold isStrictlySorted at h; simp only [Bool.and_eq_true] at h; exact h.2
              exact iha htail x hxt b hb
        exact fun z hz => hlt_app pre (y :: t) hsort_all z hz y (List.Mem.head _)
      cases hS with
      | head =>
        have hflt_t : t.filter (fun Z => cdec (maskLE n Z y = true)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro z hz
          simp only [Bool.not_eq_true]
          exact cdec_false fun hle => by
            have hzle := nat_le_of_maskLE (hlt_all z (List.mem_append_right _ (List.Mem.tail _ hz)))
              (hlt_all y (List.mem_append_right _ (List.Mem.head _))) hle
            have := hy_lt_t z hz; omega
        have hy_refl : maskLE n y y = true := by
          unfold maskLE; rw [List.all_eq_true]; intro u _; cases bitAt y u <;> rfl
        have hflt_all : (pre ++ y :: t).filter (fun Z => cdec (maskLE n Z y = true)) =
            pre.filter (fun Z => cdec (maskLE n Z y = true)) ++ [y] := by
          rw [List.filter_append, List.filter_cons_of_pos (p := fun Z => cdec (maskLE n Z y = true)) (cdec_true hy_refl), hflt_t]
        rw [hflt_all, listSum_append]
        dsimp only [listSum]; rw [Int.add_zero]
        have hmu_y : mobiusLookup (mobiusTableAux n acc' t) y = muY := by
          rw [mobiusLookup_prefix_eq n acc' t y (fun z hz => by have := hy_lt_t z hz; omega)]
          dsimp only [acc', mobiusLookup]; simp
        have hpre_eq : listSum (pre.filter (fun Z => cdec (maskLE n Z y = true))) (mobiusLookup (mobiusTableAux n acc' t)) =
            listSum (acc.filter (fun p => maskLE n p.1 y)) (fun p => p.2) := by
          have h1 : listSum (pre.filter (fun Z => cdec (maskLE n Z y = true))) (mobiusLookup (mobiusTableAux n acc' t)) =
              listSum (pre.filter (fun Z => cdec (maskLE n Z y = true))) (mobiusLookup acc) := by
            apply listSum_congr; intro z hz
            have hzpre : z ∈ pre := (List.mem_filter.mp hz).1
            rw [mobiusLookup_prefix_eq n acc' t z (fun x hx => by have := hpre_lt_y z hzpre; have := hy_lt_t x hx; omega)]
            dsimp only [acc', mobiusLookup]
            have hne : (y == z) = false := beq_false_of_ne (by have := hpre_lt_y z hzpre; omega)
            rw [hne]; rfl
          rw [h1]
          have hacc_sum : listSum (acc.filter (fun p => maskLE n p.1 y)) (fun p => p.2) =
              listSum ((acc.map Prod.fst).filter (fun Z => cdec (maskLE n Z y = true))) (mobiusLookup acc) := by
            have haux : ∀ (A : List (Nat × Int)), (∀ p ∈ A, p.2 = mobiusLookup acc p.1) →
                listSum (A.filter (fun p => maskLE n p.1 y)) (fun p => p.2) =
                listSum ((A.map Prod.fst).filter (fun Z => cdec (maskLE n Z y = true))) (mobiusLookup acc) := by
              intro A; induction A with
              | nil => intro _; rfl
              | cons p ps ihp =>
                intro hp
                cases hm : maskLE n p.1 y with
                | true =>
                  have htr : cdec (maskLE n p.1 y = true) = true := cdec_true hm
                  rw [List.map_cons, List.filter, List.filter, htr, hm]
                  dsimp only [listSum]
                  rw [hp p (List.Mem.head _), ihp (fun q hq => hp q (List.Mem.tail _ hq))]
                | false =>
                  have hnf : cdec (maskLE n p.1 y = true) = false := cdec_false (by rw [hm]; decide)
                  rw [List.map_cons, List.filter, List.filter, hnf, hm]
                  exact ihp (fun q hq => hp q (List.Mem.tail _ hq))
            exact haux acc hself
          rw [hacc_sum, hkeys]
          have hnd_pre : pre.Nodup := (List.nodup_append.mp (strictlySorted_nodup hsort_all)).1
          have hnd_rev : pre.reverse.Nodup := by
            have hr : ∀ M : List Nat, M.Nodup → M.reverse.Nodup := by
              intro M; induction M with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ihx =>
                intro hnd; rw [List.nodup_cons] at hnd
                rw [List.reverse_cons, List.nodup_append]
                refine ⟨ihx hnd.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
                intro a ha b hb heq
                have hb' : b = x := List.mem_singleton.mp hb
                rw [heq, hb', List.mem_reverse] at ha; exact hnd.1 ha
            exact hr pre hnd_pre
          apply listSum_eq_of_nodup_equiv (hnd_pre.filter _) (hnd_rev.filter _)
          intro z; simp only [List.mem_filter, List.mem_reverse]
        dsimp only [mobiusTableAux]; rw [hmu_y, hpre_eq]
        by_cases hy1 : y = 1
        · have hacc_nil : acc = [] := by
            cases hacc : acc with
            | nil => rfl
            | cons p ps =>
              have hp_in_pre : p.1 ∈ pre := by
                have : p.1 ∈ acc.map Prod.fst := hacc ▸ List.Mem.head _
                rw [hkeys, List.mem_reverse] at this; exact this
              have h1 := hge1_all p.1 (List.mem_append_left _ hp_in_pre)
              have h2 := hpre_lt_y p.1 hp_in_pre
              omega
          rw [hacc_nil]; dsimp only [muY, listSum]
          rw [hy1, cdec_true rfl]; rfl
        · dsimp only [muY]
          have hbeq : (y == 1) = false := beq_false_of_ne hy1
          rw [hbeq, cdec_false hy1]; simp only [Bool.false_eq_true, ite_false, Int.add_right_neg]
      | tail _ hSt =>
        have hcat : pre ++ y :: t = (pre ++ [y]) ++ t := by simp
        rw [hcat] at hsort_all hge1_all hlt_all ⊢
        apply ih (pre ++ [y]) acc' hsort_all hge1_all hlt_all
        · simp [acc', hkeys]
        · intro p hp
          dsimp only [acc'] at hp
          cases hp with
          | head => dsimp only [acc', mobiusLookup]; simp
          | tail _ hpa =>
            dsimp only [acc', mobiusLookup]
            have hp_in_pre : p.1 ∈ pre := by
              have : p.1 ∈ acc.map Prod.fst := List.mem_map_of_mem hpa
              rw [hkeys, List.mem_reverse] at this; exact this
            have hne : (y == p.1) = false := beq_false_of_ne (by have := hpre_lt_y p.1 hp_in_pre; omega)
            rw [hne]; exact hself p hpa
        · exact hSt
  intro S hS
  exact hgen [] L [] hsort hge1 hlt rfl (fun _ h => by cases h) S hS

theorem subToMask_bot (n : Nat) : subToMask n (botSub n) = 1 := by
  apply eq_of_bitAt_eq (2 ^ n) _ _ (subToMask_lt n _) (by
    have h1 : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
    have h2 : 2 ^ 1 ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by omega) h1
    omega)
  intro u hu
  rw [bitAt_subToMask n (botSub n) hu]
  dsimp only [botSub]
  by_cases hu0 : u = 0
  · subst hu0
    have hz : maskToVec n 0 = vzero n := by funext i; unfold maskToVec bitAt vzero; simp; rfl
    rw [cdec_true hz]; rfl
  · have hne : maskToVec n u ≠ vzero n := fun h => by
      have := vecToMask_maskToVec n u hu
      rw [h] at this
      have hz : vecToMask n (vzero n) = 0 := by
        have h0 : vzero n = maskToVec n 0 := by funext i; unfold vzero maskToVec bitAt; simp; rfl
        rw [h0, vecToMask_maskToVec n 0 (Nat.pow_pos (by omega))]
      rw [hz] at this; exact hu0 this.symm
    rw [cdec_false hne]
    unfold bitAt; rw [Nat.div_eq_of_lt (Nat.one_lt_pow hu0 (by omega))]; rfl

theorem subToMask_top (n : Nat) : subToMask n (topSub n) = 2 ^ (2 ^ n) - 1 := by
  have hall : ∀ m : Nat, boolMask m (fun _ => true) = 2 ^ m - 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [boolMask]; simp only [ite_true]; rw [ih]
      have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
  rw [← hall (2 ^ n)]; unfold subToMask
  apply boolMask_eq_of_bits; intro u _
  exact cdec_true trivial

/-- **Unified `(ZMod 2)` Bitmask-to-`ABInvSub` Census & Möbius Bridge**:
    For ANY `(A, B)` over `(ZMod 2)` and ANY certified complete strictly-sorted subspace mask list `L`:
    the filtered list `L_inv = L.filter (isABInvMask n m A B)` gives the EXACT cardinality,
    exact dimension profile, exact 2-dimensional atom count, AND exact `mobiusABInv finCardZMod2`
    value at `(0, F_2^n)` — 100% bridged to the abstract `ABInvSub A B`! -/
theorem zmod2_census_bridge {n m : Nat} (A : Mat (ZMod 2) n n) (B : Mat (ZMod 2) n m) (L : List Nat)
    (hcomp : isCompleteSubMaskList n L = true) (hsort : isStrictlySorted L = true) :
    let L_inv := L.filter (isABInvMask n m A B)
    (finEnumABInv finCardZMod2 A B).elems.length = L_inv.length ∧
    (∀ d : Nat,
      ((finEnumABInv finCardZMod2 A B).elems.filter (fun W => decide (dimOf W.val = d))).length =
      (L_inv.filter (fun S => maskPopcount n S == 2 ^ d)).length) ∧
    ((finEnumABInv finCardZMod2 A B).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length =
      (L_inv.filter (fun S => maskPopcount n S == 4 && L_inv.all (fun Z => Z == 1 || Z == S || !maskLE n Z S))).length ∧
    mobiusABInv finCardZMod2 A B (abBot A B) (abTop A B) =
      mobiusLookup (mobiusTable n L_inv) (2 ^ (2 ^ n) - 1) := by
  intro L_inv
  have hsort_inv : isStrictlySorted L_inv = true := strictlySorted_filter _ hsort
  have hnd_inv : L_inv.Nodup := strictlySorted_nodup hsort_inv
  have hsub_L : ∀ S ∈ L, isSubMask n S = true := fun S hS => by
    unfold isCompleteSubMaskList at hcomp; simp only [Bool.and_eq_true] at hcomp
    exact List.all_eq_true.mp hcomp.1.2 S hS
  have hlt_inv : ∀ S ∈ L_inv, S < 2 ^ (2 ^ n) := fun S hS => by
    have hsm := hsub_L S (List.mem_filter.mp hS).1
    unfold isSubMask at hsm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm; exact hsm.1.1
  have hge1_inv : ∀ S ∈ L_inv, 1 ≤ S := fun S hS => by
    have hsm := hsub_L S (List.mem_filter.mp hS).1
    unfold isSubMask at hsm; simp only [Bool.and_eq_true] at hsm
    have hb0 : bitAt S 0 = true := hsm.1.2
    unfold bitAt at hb0; simp only [Nat.pow_zero, Nat.div_one, beq_iff_eq] at hb0; omega
  let ψ : ABInvSub A B → Nat := fun W => subToMask n W.val
  have hψ_mem : ∀ W : ABInvSub A B, ψ W ∈ L_inv := fun W => by
    rw [List.mem_filter]
    exact ⟨subToMask_mem_of_complete hcomp W.val, (isABInvMask_iff A B W.val).mpr W.property⟩
  have hψ_inj : ∀ W₁ W₂ : ABInvSub A B, ψ W₁ = ψ W₂ → W₁ = W₂ := fun _ _ h => Subtype.ext (subToMask_inj h)
  have hψ_surj : ∀ S ∈ L_inv, ∃ W : ABInvSub A B, ψ W = S := fun S hS => by
    rcases List.mem_filter.mp hS with ⟨hSL, hSab⟩
    have hsm := hsub_L S hSL
    let U := maskToSub n S hsm
    have hUmask : subToMask n U = S := subToMask_maskToSub n S hsm
    have hUinv : IsABInv A B U := (isABInvMask_iff A B U).mp (hUmask.symm ▸ hSab)
    exact ⟨⟨U, hUinv⟩, hUmask⟩
  -- (1) Total cardinality
  have hcard : (finEnumABInv finCardZMod2 A B).elems.length = L_inv.length :=
    list_length_eq_of_bij (M := L_inv) (finEnumABInv finCardZMod2 A B).nodup hnd_inv ψ
      (fun W _ => hψ_mem W) (fun W₁ _ W₂ _ h => hψ_inj W₁ W₂ h)
      (fun S hS => by rcases hψ_surj S hS with ⟨W, rfl⟩; exact ⟨W, (finEnumABInv finCardZMod2 A B).complete W, rfl⟩)
  -- (2) Dimension counts
  have hdims : ∀ d : Nat,
      ((finEnumABInv finCardZMod2 A B).elems.filter (fun W => decide (dimOf W.val = d))).length =
      (L_inv.filter (fun S => maskPopcount n S == 2 ^ d)).length := by
    intro d
    apply list_length_eq_of_bij (M := L_inv.filter (fun S => maskPopcount n S == 2 ^ d))
      ((finEnumABInv finCardZMod2 A B).nodup.filter _) (hnd_inv.filter _) ψ
    · intro W hW
      rw [List.mem_filter, decide_eq_true_eq] at hW
      rw [List.mem_filter, beq_iff_eq]
      exact ⟨hψ_mem W, by dsimp only [ψ]; rw [maskPopcount_subToMask, hW.2]⟩
    · intro W₁ _ W₂ _ h; exact hψ_inj W₁ W₂ h
    · intro S hS
      rw [List.mem_filter, beq_iff_eq] at hS
      rcases hψ_surj S hS.1 with ⟨W, hW⟩
      refine ⟨W, ?_, hW⟩
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨(finEnumABInv finCardZMod2 A B).complete W, ?_⟩
      have hp := maskPopcount_subToMask n W.val
      change subToMask n W.val = S at hW
      rw [hW, hS.2] at hp
      have hinj : ∀ a b : Nat, 2 ^ a = 2 ^ b → a = b := by
        intro a b hab
        exact Classical.byContradiction fun hne => by
          by_cases hlt : a < b
          · have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hlt; omega
          · have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) (by omega); omega
      exact (hinj d (dimOf W.val) hp).symm
  -- (3) 2-dimensional atom count
  have hatoms2 :
      ((finEnumABInv finCardZMod2 A B).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length =
      (L_inv.filter (fun S => maskPopcount n S == 4 && L_inv.all (fun Z => Z == 1 || Z == S || !maskLE n Z S))).length := by
    apply list_length_eq_of_bij
      (M := L_inv.filter (fun S => maskPopcount n S == 4 && L_inv.all (fun Z => Z == 1 || Z == S || !maskLE n Z S)))
      ((finEnumABInv finCardZMod2 A B).nodup.filter _) (hnd_inv.filter _) ψ
    · intro W hW
      rw [List.mem_filter, cdec_eq_true] at hW
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨hψ_mem W, ?_, ?_⟩
      · dsimp only [ψ]; rw [maskPopcount_subToMask, hW.2.1]; rfl
      · intro Z hZ
        rcases hψ_surj Z hZ with ⟨U, rfl⟩
        by_cases hUbot : U = abBot A B
        · subst hUbot; dsimp only [ψ, abBot]; rw [subToMask_bot]; simp
        · by_cases hUW : U = W
          · subst hUW; simp
          · have hnotle : ¬ subLE U.val W.val := fun hle => by
              have hbot_le : subLE (abBot A B).val U.val := fun x hx => by rw [show x = vzero n from hx]; exact U.val.zero_mem
              rcases hW.2.2.2 U hbot_le hle with h1 | h2
              · exact hUbot h1
              · exact hUW h2
            have hm : maskLE n (subToMask n U.val) (subToMask n W.val) = false := by
              cases h : maskLE n (subToMask n U.val) (subToMask n W.val)
              · rfl
              · exact absurd ((maskLE_iff_subLE U.val W.val).mp h) hnotle
            dsimp only [ψ]; rw [hm]; simp
    · intro W₁ _ W₂ _ h; exact hψ_inj W₁ W₂ h
    · intro S hS
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hS
      rcases hψ_surj S hS.1 with ⟨W, hW⟩
      refine ⟨W, ?_, hW⟩
      rw [List.mem_filter, cdec_eq_true]
      have hdim2 : dimOf W.val = 2 := by
        have hp := maskPopcount_subToMask n W.val
        change subToMask n W.val = S at hW; rw [hW, hS.2.1] at hp
        have hlt3 : dimOf W.val < 3 := Classical.byContradiction fun hge => by
          have : 2 ^ 3 ≤ 2 ^ dimOf W.val := Nat.pow_le_pow_right (by omega) (by omega); omega
        have hgt1 : 1 < dimOf W.val := Classical.byContradiction fun hle => by
          have : 2 ^ dimOf W.val ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega); omega
        omega
      refine ⟨(finEnumABInv finCardZMod2 A B).complete W, hdim2, ?_⟩
      refine ⟨⟨fun x hx => by rw [show x = vzero n from hx]; exact W.val.zero_mem, fun heq => by
        have hd := congrArg dimOf heq
        dsimp only [abBot] at hd; rw [dimOf_bot, hdim2] at hd; omega⟩, ?_⟩
      intro Z _ hZW
      have hZok := hS.2.2 (ψ Z) (hψ_mem Z)
      have hleM : maskLE n (ψ Z) S = true := by
        dsimp only [ψ]; rw [← hW]; exact (maskLE_iff_subLE Z.val W.val).mpr hZW
      rw [hleM] at hZok
      simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hZok
      rcases hZok with h1 | h2
      · left; apply Subtype.ext; apply subToMask_inj
        change subToMask n Z.val = 1 at h1; rw [h1]; dsimp only [abBot]; exact (subToMask_bot n).symm
      · right; exact hψ_inj Z W (h2.trans hW.symm)
  -- (4) Möbius invariant at `(abBot A B, abTop A B)` via `leftMobius_unique`!
  have hmob : mobiusABInv finCardZMod2 A B (abBot A B) (abTop A B) =
      mobiusLookup (mobiusTable n L_inv) (2 ^ (2 ^ n) - 1) := by
    have hleft_M := mobiusTable_isLeftMobius n L_inv hsort_inv hge1_inv hlt_inv
    have hleft_I := mobiusOfRank_isLeftMobius
      (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
      (finEnumABInv finCardZMod2 A B).elems (finEnumABInv finCardZMod2 A B).nodup (abBot A B)
      ((finEnumABInv finCardZMod2 A B).complete _)
      (fun X x hx => by rw [show x = vzero n from hx]; exact X.val.zero_mem)
      (fun _ _ h => h)
      (fun X Y hle hne => by
        have hd := dimOf_mono hle
        have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
        omega)
    have hpull : IsLeftMobiusFrom (fun U V : ABInvSub A B => subLE U.val V.val)
        (finEnumABInv finCardZMod2 A B).elems (abBot A B) (fun W => mobiusLookup (mobiusTable n L_inv) (ψ W)) := by
      intro W _
      have hM := hleft_M (ψ W) (hψ_mem W)
      have hmap_eq : listSum ((finEnumABInv finCardZMod2 A B).elems.filter (fun Z => cdec (subLE Z.val W.val)))
          (fun Z => mobiusLookup (mobiusTable n L_inv) (ψ Z)) =
          listSum (L_inv.filter (fun S => cdec (maskLE n S (ψ W) = true)))
            (mobiusLookup (mobiusTable n L_inv)) := by
        have hm : ∀ (M : List (ABInvSub A B)),
            listSum M (fun Z => mobiusLookup (mobiusTable n L_inv) (ψ Z)) =
            listSum (M.map ψ) (mobiusLookup (mobiusTable n L_inv)) := by
          intro M; induction M with
          | nil => rfl
          | cons a t ih => simp [listSum, ih]
        rw [hm]
        apply listSum_eq_of_nodup_equiv
          (nodup_map_inj ((finEnumABInv finCardZMod2 A B).nodup.filter _) hψ_inj)
          (hnd_inv.filter _)
        intro S; rw [List.mem_map, List.mem_filter, cdec_eq_true]
        constructor
        · rintro ⟨Z, hZ, rfl⟩
          rw [List.mem_filter, cdec_eq_true] at hZ
          exact ⟨hψ_mem Z, (maskLE_iff_subLE Z.val W.val).mpr hZ.2⟩
        · rintro ⟨hSL, hSle⟩
          rcases hψ_surj S hSL with ⟨Z, rfl⟩
          refine ⟨Z, ?_, rfl⟩
          rw [List.mem_filter, cdec_eq_true]
          exact ⟨(finEnumABInv finCardZMod2 A B).complete Z, (maskLE_iff_subLE Z.val W.val).mp hSle⟩
      rw [hmap_eq, hM]
      by_cases hW : W = abBot A B
      · subst hW; rw [cdec_true rfl, cdec_true (show ψ (abBot A B) = 1 from subToMask_bot n)]
      · have hne : ψ W ≠ 1 := fun h => hW (Subtype.ext (subToMask_inj (h.trans (subToMask_bot n).symm)))
        rw [cdec_false hW, cdec_false hne]
    have heq := leftMobius_unique (fun U V : ABInvSub A B => subLE U.val V.val) (fun U => dimOf U.val)
      (finEnumABInv finCardZMod2 A B).elems (finEnumABInv finCardZMod2 A B).nodup (abBot A B)
      (fun _ _ h => h)
      (fun X Y hle hne => by
        have hd := dimOf_mono hle
        have hdn : dimOf X.val ≠ dimOf Y.val := fun h => hne (Subtype.ext (eq_of_le_of_dim_eq hle h))
        omega)
      _ _ hleft_I hpull (abTop A B) ((finEnumABInv finCardZMod2 A B).complete (abTop A B))
    dsimp only [mobiusABInv]
    rw [heq]; dsimp only [ψ, abTop]; rw [subToMask_top]
  exact ⟨hcard, hdims, hatoms2, hmob⟩

-- ----------------------------------------------------------------------------
-- Certified Complete Subspace Mask Lists for `F_2^2`, `F_2^3`, `F_2^4`
-- ----------------------------------------------------------------------------

def subMasks2 : List Nat := [1, 3, 5, 9, 15]

def subMasks3 : List Nat :=
  [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255]

def subMasks4 : List Nat :=
  [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255, 257, 513,
   771, 1025, 1285, 1545, 2049, 2313, 2565, 3075, 3855, 4097, 4369, 4641, 5185,
   6273, 8193, 8481, 8721, 9345, 10305, 12291, 13107, 15555, 16385, 16705, 17025,
   17425, 18465, 20485, 21845, 23205, 24585, 26265, 26985, 32769, 33153, 33345,
   33825, 34833, 36873, 38505, 39321, 40965, 42405, 43605, 49155, 50115, 52275,
   61455, 65535]

theorem subMasks2_complete : isCompleteSubMaskList 2 subMasks2 = true := by decide
theorem subMasks2_sorted : isStrictlySorted subMasks2 = true := by decide
theorem subMasks3_complete : isCompleteSubMaskList 3 subMasks3 = true := by decide
theorem subMasks3_sorted : isStrictlySorted subMasks3 = true := by decide
theorem subMasks4_complete : isCompleteSubMaskList 4 subMasks4 = true := by decide
theorem subMasks4_sorted : isStrictlySorted subMasks4 = true := by decide

-- ----------------------------------------------------------------------------
-- Explicit Brunovsky Canonical Pairs `(A, B)` over `(ZMod 2)` (`n ≤ 4`)
-- ----------------------------------------------------------------------------

/-- `(1, 1, 1)`: `n = 3, m = 3, r = 0` (`A = 0, B = I_3`). -/
def brunA_111 : Mat (ZMod 2) 3 3 := fun _ _ => 0
def brunB_111 : Mat (ZMod 2) 3 3 := fun i j => zmod2OfBool (i.val == j.val)

/-- `(2)`: `n = 2, m = 1, r = 1` (`A x = (x_1, 0), B u = (0, u_0)`). -/
def brunA_2 : Mat (ZMod 2) 2 2 := fun i j => zmod2OfBool (i.val == 0 && j.val == 1)
def brunB_2 : Mat (ZMod 2) 2 1 := fun i _ => zmod2OfBool (i.val == 1)

/-- `(2, 1)`: `n = 3, m = 2, r = 1` (`A x = (x_1, 0, 0), B = [e_1, e_2]`). -/
def brunA_21 : Mat (ZMod 2) 3 3 := fun i j => zmod2OfBool (i.val == 0 && j.val == 1)
def brunB_21 : Mat (ZMod 2) 3 2 := fun i j => zmod2OfBool ((i.val == 1 && j.val == 0) || (i.val == 2 && j.val == 1))

/-- `(3)`: `n = 3, m = 1, r = 2` (`A x = (x_1, x_2, 0), B = [e_2]`). -/
def brunA_3 : Mat (ZMod 2) 3 3 := fun i j => zmod2OfBool ((i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 2))
def brunB_3 : Mat (ZMod 2) 3 1 := fun i _ => zmod2OfBool (i.val == 2)

/-- `(2, 1, 1)`: `n = 4, m = 3, r = 1` (`A x = (x_1, 0, 0, 0), B = [e_1, e_2, e_3]`). -/
def brunA_211 : Mat (ZMod 2) 4 4 := fun i j => zmod2OfBool (i.val == 0 && j.val == 1)
def brunB_211 : Mat (ZMod 2) 4 3 := fun i j =>
  zmod2OfBool ((i.val == 1 && j.val == 0) || (i.val == 2 && j.val == 1) || (i.val == 3 && j.val == 2))

/-- `(4)`: `n = 4, m = 1, r = 3` (`A x = (x_1, x_2, x_3, 0), B = [e_3]`). -/
def brunA_4 : Mat (ZMod 2) 4 4 := fun i j =>
  zmod2OfBool ((i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 3))
def brunB_4 : Mat (ZMod 2) 4 1 := fun i _ => zmod2OfBool (i.val == 3)

/-- `(2, 2)`: `n = 4, m = 2, r = 2` (`A x = (x_1, 0, x_3, 0), B = [e_1, e_3]`). -/
def brunA_22 : Mat (ZMod 2) 4 4 := fun i j => zmod2OfBool ((i.val == 0 && j.val == 1) || (i.val == 2 && j.val == 3))
def brunB_22 : Mat (ZMod 2) 4 2 := fun i j => zmod2OfBool ((i.val == 1 && j.val == 0) || (i.val == 3 && j.val == 1))

/-- `(3, 1)`: `n = 4, m = 2, r = 2` (`A x = (x_1, x_2, 0, 0), B = [e_2, e_3]`). -/
def brunA_31 : Mat (ZMod 2) 4 4 := fun i j => zmod2OfBool ((i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 2))
def brunB_31 : Mat (ZMod 2) 4 2 := fun i j => zmod2OfBool ((i.val == 2 && j.val == 0) || (i.val == 3 && j.val == 1))

/-- **THEOREM 8 (`f2_complete_brunovsky_census_and_mobius_invariants`)**:
    Exact kernel-verified census (pure kernel `decide`, bridged to the abstract `ABInvSub` and
    `mobiusABInv finCardZMod2`) for ALL six reference Brunovsky controllable classes over `F_2`:
      - `(1,1,1)` (`n=3, r=0`): `|I| = 16`, dims `(1, 7, 7, 1)`, `μ_I(0, F_2^3) = -8`;
      - `(2)` (`n=2, r=1`): `|I| = 4`, dims `(1, 2, 1)`, `μ_I(0, F_2^2) = 1`;
      - `(2,1)` (`n=3, r=1`): `|I| = 13`, dims `(1, 5, 6, 1)`, `μ_I(0, F_2^3) = -4`, plus explicit `N_5` pentagon witness;
      - `(3)` (`n=3, r=2`): `|I| = 8`, dims `(1, 2, 4, 1)`, `μ_I(0, F_2^3) = 1`, plus explicit 2-dim atom `span((1,0,1),(0,1,1))`;
      - `(2,1,1)` (`n=4, r=1`): `|I| = 56`, dims `(1, 11, 29, 14, 1)`, `μ_I(0, F_2^4) = 32`;
      - `(4)` (`n=4, r=3`): `|I| = 16`, dims `(1, 2, 4, 8, 1)`, `μ_I(0, F_2^4) = 1`. -/
theorem f2_complete_brunovsky_census_and_mobius_invariants :
    -- (1) `(1,1,1)`
    ((finEnumABInv finCardZMod2 brunA_111 brunB_111).elems.length = 16 ∧
     ((finEnumABInv finCardZMod2 brunA_111 brunB_111).elems.filter (fun W => decide (dimOf W.val = 1))).length = 7 ∧
     ((finEnumABInv finCardZMod2 brunA_111 brunB_111).elems.filter (fun W => decide (dimOf W.val = 2))).length = 7 ∧
     mobiusABInv finCardZMod2 brunA_111 brunB_111 (abBot brunA_111 brunB_111) (abTop brunA_111 brunB_111) = -8) ∧
    -- (2) `(2)`
    ((finEnumABInv finCardZMod2 brunA_2 brunB_2).elems.length = 4 ∧
     ((finEnumABInv finCardZMod2 brunA_2 brunB_2).elems.filter (fun W => decide (dimOf W.val = 1))).length = 2 ∧
     mobiusABInv finCardZMod2 brunA_2 brunB_2 (abBot brunA_2 brunB_2) (abTop brunA_2 brunB_2) = 1) ∧
    -- (3) `(2,1)` + explicit `N_5` pentagon non-modularity witness
    ((finEnumABInv finCardZMod2 brunA_21 brunB_21).elems.length = 13 ∧
     ((finEnumABInv finCardZMod2 brunA_21 brunB_21).elems.filter (fun W => decide (dimOf W.val = 1))).length = 5 ∧
     ((finEnumABInv finCardZMod2 brunA_21 brunB_21).elems.filter (fun W => decide (dimOf W.val = 2))).length = 6 ∧
     mobiusABInv finCardZMod2 brunA_21 brunB_21 (abBot brunA_21 brunB_21) (abTop brunA_21 brunB_21) = -4 ∧
     (∃ X Y Z : ABInvSub brunA_21 brunB_21,
       subLE X.val Z.val ∧ abJoin X (abMeet Y Z) ≠ abMeet (abJoin X Y) Z)) ∧
    -- (4) `(3)` + explicit 2-dimensional atom covering `0` (`span((1,0,1), (0,1,1))`, mask `105`)
    ((finEnumABInv finCardZMod2 brunA_3 brunB_3).elems.length = 8 ∧
     ((finEnumABInv finCardZMod2 brunA_3 brunB_3).elems.filter (fun W => decide (dimOf W.val = 1))).length = 2 ∧
     ((finEnumABInv finCardZMod2 brunA_3 brunB_3).elems.filter (fun W => decide (dimOf W.val = 2))).length = 4 ∧
     ((finEnumABInv finCardZMod2 brunA_3 brunB_3).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length = 1 ∧
     mobiusABInv finCardZMod2 brunA_3 brunB_3 (abBot brunA_3 brunB_3) (abTop brunA_3 brunB_3) = 1) ∧
    -- (5) `(2,1,1)`
    ((finEnumABInv finCardZMod2 brunA_211 brunB_211).elems.length = 56 ∧
     ((finEnumABInv finCardZMod2 brunA_211 brunB_211).elems.filter (fun W => decide (dimOf W.val = 1))).length = 11 ∧
     ((finEnumABInv finCardZMod2 brunA_211 brunB_211).elems.filter (fun W => decide (dimOf W.val = 2))).length = 29 ∧
     ((finEnumABInv finCardZMod2 brunA_211 brunB_211).elems.filter (fun W => decide (dimOf W.val = 3))).length = 14 ∧
     mobiusABInv finCardZMod2 brunA_211 brunB_211 (abBot brunA_211 brunB_211) (abTop brunA_211 brunB_211) = 32) ∧
    -- (6) `(4)`
    ((finEnumABInv finCardZMod2 brunA_4 brunB_4).elems.length = 16 ∧
     ((finEnumABInv finCardZMod2 brunA_4 brunB_4).elems.filter (fun W => decide (dimOf W.val = 1))).length = 2 ∧
     ((finEnumABInv finCardZMod2 brunA_4 brunB_4).elems.filter (fun W => decide (dimOf W.val = 2))).length = 4 ∧
     ((finEnumABInv finCardZMod2 brunA_4 brunB_4).elems.filter (fun W => decide (dimOf W.val = 3))).length = 8 ∧
     mobiusABInv finCardZMod2 brunA_4 brunB_4 (abBot brunA_4 brunB_4) (abTop brunA_4 brunB_4) = 1) := by
  have h111 := zmod2_census_bridge brunA_111 brunB_111 subMasks3 subMasks3_complete subMasks3_sorted
  have h2 := zmod2_census_bridge brunA_2 brunB_2 subMasks2 subMasks2_complete subMasks2_sorted
  have h21 := zmod2_census_bridge brunA_21 brunB_21 subMasks3 subMasks3_complete subMasks3_sorted
  have h3 := zmod2_census_bridge brunA_3 brunB_3 subMasks3 subMasks3_complete subMasks3_sorted
  have h211 := zmod2_census_bridge brunA_211 brunB_211 subMasks4 subMasks4_complete subMasks4_sorted
  have h4 := zmod2_census_bridge brunA_4 brunB_4 subMasks4 subMasks4_complete subMasks4_sorted
  -- Explicit `N_5` pentagon inside `(2, 1)`:
  -- `X = span(e_0)` (mask `3`), `Z = span(e_0, e_1)` (mask `15`), `Y = span(e_0 + e_2, e_1)` (mask `165`).
  -- `X ⊆ Z`, `Y ∩ Z = span(e_1) ∉ I` so `Y ∧ Z = 0`, `X ∨ (Y ∧ Z) = X` (dim 1), while `X ∨ Y = F_2^3`, `(X ∨ Y) ∧ Z = Z` (dim 2) ≠ X!
  have hN5 : ∃ X Y Z : ABInvSub brunA_21 brunB_21,
      subLE X.val Z.val ∧ abJoin X (abMeet Y Z) ≠ abMeet (abJoin X Y) Z := by
    have hsmX : isSubMask 3 3 = true := by decide
    have hsmZ : isSubMask 3 15 = true := by decide
    have hsmY : isSubMask 3 165 = true := by decide
    have hinvX : IsABInv brunA_21 brunB_21 (maskToSub 3 3 hsmX) :=
      (isABInvMask_iff brunA_21 brunB_21 _).mp (by rw [subToMask_maskToSub]; decide)
    have hinvZ : IsABInv brunA_21 brunB_21 (maskToSub 3 15 hsmZ) :=
      (isABInvMask_iff brunA_21 brunB_21 _).mp (by rw [subToMask_maskToSub]; decide)
    have hinvY : IsABInv brunA_21 brunB_21 (maskToSub 3 165 hsmY) :=
      (isABInvMask_iff brunA_21 brunB_21 _).mp (by rw [subToMask_maskToSub]; decide)
    let X : ABInvSub brunA_21 brunB_21 := ⟨maskToSub 3 3 hsmX, hinvX⟩
    let Z : ABInvSub brunA_21 brunB_21 := ⟨maskToSub 3 15 hsmZ, hinvZ⟩
    let Y : ABInvSub brunA_21 brunB_21 := ⟨maskToSub 3 165 hsmY, hinvY⟩
    refine ⟨X, Y, Z, ?_, ?_⟩
    · exact (maskLE_iff_subLE X.val Z.val).mp (by dsimp only [X, Z]; rw [subToMask_maskToSub, subToMask_maskToSub]; decide)
    · intro heq
      have hMYZ : abMeet Y Z = abBot brunA_21 brunB_21 := by
        apply Subtype.ext; apply subToMask_inj
        have hmem := subToMask_mem_of_complete subMasks3_complete (abMeet Y Z).val
        have hinv := (isABInvMask_iff brunA_21 brunB_21 _).mpr (abMeet Y Z).property
        have hleY : maskLE 3 (subToMask 3 (abMeet Y Z).val) 165 = true := by
          rw [← subToMask_maskToSub 3 165 hsmY]; exact (maskLE_iff_subLE _ _).mpr (abMeet_spec Y Z).1
        have hleZ : maskLE 3 (subToMask 3 (abMeet Y Z).val) 15 = true := by
          rw [← subToMask_maskToSub 3 15 hsmZ]; exact (maskLE_iff_subLE _ _).mpr (abMeet_spec Y Z).2.1
        have hall1 : ∀ S ∈ subMasks3, isABInvMask 3 2 brunA_21 brunB_21 S = true →
            maskLE 3 S 165 = true → maskLE 3 S 15 = true → S = 1 := by decide
        rw [hall1 _ hmem hinv hleY hleZ]; dsimp only [abBot]; exact (subToMask_bot 3).symm
      have hJXY : abJoin X Y = abTop brunA_21 brunB_21 := by
        apply Subtype.ext; apply subToMask_inj
        have hmem := subToMask_mem_of_complete subMasks3_complete (abJoin X Y).val
        have hinv := (isABInvMask_iff brunA_21 brunB_21 _).mpr (abJoin X Y).property
        have hleX : maskLE 3 3 (subToMask 3 (abJoin X Y).val) = true := by
          have h1 := (maskLE_iff_subLE X.val (abJoin X Y).val).mpr (abJoin_spec X Y).1
          dsimp only [X] at h1; rw [subToMask_maskToSub] at h1; exact h1
        have hleY : maskLE 3 165 (subToMask 3 (abJoin X Y).val) = true := by
          have h1 := (maskLE_iff_subLE Y.val (abJoin X Y).val).mpr (abJoin_spec X Y).2.1
          dsimp only [Y] at h1; rw [subToMask_maskToSub] at h1; exact h1
        have hall255 : ∀ S ∈ subMasks3, isABInvMask 3 2 brunA_21 brunB_21 S = true →
            maskLE 3 3 S = true → maskLE 3 165 S = true → S = 255 := by decide
        rw [hall255 _ hmem hinv hleX hleY]; dsimp only [abTop]; exact (subToMask_top 3).symm
      rw [hMYZ, hJXY] at heq
      have hX_eq : abJoin X (abBot brunA_21 brunB_21) = X := by
        apply Subtype.ext; apply Subspace.ext; intro x; constructor
        · exact (abJoin_spec X _).2.2 X (fun _ h => h) (fun y hy => by rw [show y = vzero 3 from hy]; exact X.val.zero_mem) x
        · exact (abJoin_spec X _).1 x
      have hZ_eq : abMeet (abTop brunA_21 brunB_21) Z = Z := by
        apply Subtype.ext; apply Subspace.ext; intro x; constructor
        · exact (abMeet_spec _ Z).2.1 x
        · exact (abMeet_spec _ Z).2.2 Z (fun _ _ => trivial) (fun _ h => h) x
      rw [hX_eq, hZ_eq] at heq
      have hmask := congrArg (fun W : ABInvSub brunA_21 brunB_21 => subToMask 3 W.val) heq
      dsimp only [X, Z] at hmask
      rw [subToMask_maskToSub, subToMask_maskToSub] at hmask
      omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, hN5⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [h111.1]; decide
  · rw [h111.2.1 1]; decide
  · rw [h111.2.1 2]; decide
  · rw [h111.2.2.2]; decide
  · rw [h2.1]; decide
  · rw [h2.2.1 1]; decide
  · rw [h2.2.2.2]; decide
  · rw [h21.1]; decide
  · rw [h21.2.1 1]; decide
  · rw [h21.2.1 2]; decide
  · rw [h21.2.2.2]; decide
  · rw [h3.1]; decide
  · rw [h3.2.1 1]; decide
  · rw [h3.2.1 2]; decide
  · rw [h3.2.2.1]; decide
  · rw [h3.2.2.2]; decide
  · rw [h211.1]; decide
  · rw [h211.2.1 1]; decide
  · rw [h211.2.1 2]; decide
  · rw [h211.2.1 3]; decide
  · rw [h211.2.2.2]; decide
  · rw [h4.1]; decide
  · rw [h4.2.1 1]; decide
  · rw [h4.2.1 2]; decide
  · rw [h4.2.1 3]; decide
  · rw [h4.2.2.2]; decide

/-- **THEOREM 9 (`f2_codim2_partition_separation_22_vs_31`)**:
    At IDENTICAL dimension parameters `(n, m, r) = (4, 2, 2)` over `F_2`, the two controllable
    Brunovsky partitions `(2, 2)` and `(3, 1)` are separated simultaneously by:
      - Total lattice cardinality: `|I(2, 2)| = 39 ≠ 37 = |I(3, 1)|`;
      - Dimension profile: `(1, 6, 19, 12, 1)` vs `(1, 5, 18, 12, 1)`;
      - Two-dimensional non-grading atom count: `2` vs `4`;
      - Möbius invariant: `μ_{I(2,2)}(0, F_2^4) = 0 ≠ -8 = μ_{I(3,1)}(0, F_2^4)`.
    In particular, the Kronecker/Brunovsky partition refines `I(A, B)` strictly beyond `(n, m, r)`! -/
theorem f2_codim2_partition_separation_22_vs_31 :
    -- `(2, 2)` invariants
    ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.length = 39 ∧
     ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 1))).length = 6 ∧
     ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 2))).length = 19 ∧
     ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 3))).length = 12 ∧
     ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length = 2 ∧
     mobiusABInv finCardZMod2 brunA_22 brunB_22 (abBot brunA_22 brunB_22) (abTop brunA_22 brunB_22) = 0) ∧
    -- `(3, 1)` invariants
    ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.length = 37 ∧
     ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 1))).length = 5 ∧
     ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 2))).length = 18 ∧
     ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 3))).length = 12 ∧
     ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length = 4 ∧
     mobiusABInv finCardZMod2 brunA_31 brunB_31 (abBot brunA_31 brunB_31) (abTop brunA_31 brunB_31) = -8) ∧
    -- Direct separation inequalities
    ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.length ≠ (finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.length ∧
     mobiusABInv finCardZMod2 brunA_22 brunB_22 (abBot brunA_22 brunB_22) (abTop brunA_22 brunB_22) ≠
       mobiusABInv finCardZMod2 brunA_31 brunB_31 (abBot brunA_31 brunB_31) (abTop brunA_31 brunB_31)) := by
  have h22 := zmod2_census_bridge brunA_22 brunB_22 subMasks4 subMasks4_complete subMasks4_sorted
  have h31 := zmod2_census_bridge brunA_31 brunB_31 subMasks4 subMasks4_complete subMasks4_sorted
  have hc22 : (finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.length = 39 := by rw [h22.1]; decide
  have hd22_1 : ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 1))).length = 6 := by rw [h22.2.1 1]; decide
  have hd22_2 : ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 2))).length = 19 := by rw [h22.2.1 2]; decide
  have hd22_3 : ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => decide (dimOf W.val = 3))).length = 12 := by rw [h22.2.1 3]; decide
  have ha22 : ((finEnumABInv finCardZMod2 brunA_22 brunB_22).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length = 2 := by rw [h22.2.2.1]; decide
  have hm22 : mobiusABInv finCardZMod2 brunA_22 brunB_22 (abBot brunA_22 brunB_22) (abTop brunA_22 brunB_22) = 0 := by rw [h22.2.2.2]; decide
  have hc31 : (finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.length = 37 := by rw [h31.1]; decide
  have hd31_1 : ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 1))).length = 5 := by rw [h31.2.1 1]; decide
  have hd31_2 : ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 2))).length = 18 := by rw [h31.2.1 2]; decide
  have hd31_3 : ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => decide (dimOf W.val = 3))).length = 12 := by rw [h31.2.1 3]; decide
  have ha31 : ((finEnumABInv finCardZMod2 brunA_31 brunB_31).elems.filter (fun W => cdec (dimOf W.val = 2 ∧ abAtom W))).length = 4 := by rw [h31.2.2.1]; decide
  have hm31 : mobiusABInv finCardZMod2 brunA_31 brunB_31 (abBot brunA_31 brunB_31) (abTop brunA_31 brunB_31) = -8 := by rw [h31.2.2.2]; decide
  exact ⟨⟨hc22, hd22_1, hd22_2, hd22_3, ha22, hm22⟩,
         ⟨hc31, hd31_1, hd31_2, hd31_3, ha31, hm31⟩,
         ⟨by rw [hc22, hc31]; omega, by rw [hm22, hm31]; omega⟩⟩

-- ============================================================================
-- SECTION 10: SHARP FAILURE BOUNDARIES (THEOREM 10)
-- ============================================================================

section FailureBoundaries

variable {K : Type} [Field K]

/-- Uncontrollable `(0_{3×3}, e_2)` pair over ANY `Field K`. -/
def uncontrA : Mat K 3 3 := fun _ _ => fzero
def uncontrB : Mat K 3 1 := fun i _ => if i.val = 2 then fone else fzero

/-- General-field Brunovsky `(2, 1)` pair over ANY `Field K`. -/
def brun21A : Mat K 3 3 := fun i j => if i.val = 0 ∧ j.val = 1 then fone else fzero
def brun21B : Mat K 3 2 := fun i j => if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) then fone else fzero

/-- Helper: when EVERY subspace of `K^n` is `(A, B)`-invariant, `I(A, B) ≅ Sub(K^n)` is modular,
    lower semimodular, geometric, atomistic, graded, and upper semimodular. -/
theorem all_subspaces_abInv_lattice_props {n m : Nat} (A : Mat K n n) (B : Mat K n m)
    (hall : ∀ U : Subspace K n, IsABInv A B U) :
    IsModular A B ∧ IsLowerSemimodular A B ∧ IsGeometric A B ∧
    IsAtomistic A B ∧ IsGraded A B ∧ IsUpperSemimodular A B := by
  have hjoin : ∀ U V : ABInvSub A B, (abJoin U V).val = addSub U.val V.val := fun U V => rfl
  have hmeet : ∀ U V : ABInvSub A B, (abMeet U V).val = interSub U.val V.val := fun U V => by
    apply Subspace.ext; intro x; constructor
    · exact fun hx => ⟨(abMeet_spec U V).1 x hx, (abMeet_spec U V).2.1 x hx⟩
    · intro hx
      let W : ABInvSub A B := ⟨interSub U.val V.val, hall _⟩
      exact (abMeet_spec U V).2.2 W (fun _ h => h.1) (fun _ h => h.2) x hx
  have hcov_dim : ∀ U V : ABInvSub A B, abCover U V ↔ subLE U.val V.val ∧ dimOf V.val = dimOf U.val + 1 := by
    intro U V; constructor
    · intro hcov
      refine ⟨hcov.1.1, ?_⟩
      have hlt : dimOf U.val < dimOf V.val := by
        have hle := dimOf_mono hcov.1.1
        have hne : dimOf U.val ≠ dimOf V.val := fun h => hcov.1.2 (eq_of_le_of_dim_eq hcov.1.1 h)
        omega
      have hex : ∃ x, V.val.mem x ∧ ¬ U.val.mem x := Classical.byContradiction fun h => by
        apply hcov.1.2; apply Subspace.ext; intro x; constructor
        · exact hcov.1.1 x
        · intro hx; exact Classical.byContradiction fun hnu => h ⟨x, hx, hnu⟩
      rcases hex with ⟨x, hxV, hxU⟩
      let W : ABInvSub A B := ⟨addSub U.val (lineSub x), hall _⟩
      have hUW : subLE U.val W.val := fun y hy => ⟨y, vzero n, hy, (lineSub x).zero_mem, (vadd_zero y).symm⟩
      have hWV : subLE W.val V.val := by
        rintro _ ⟨u, _, hu, ⟨a, rfl⟩, rfl⟩; exact V.val.add_mem (hcov.1.1 u hu) (V.val.smul_mem a hxV)
      have hdimW : dimOf W.val = dimOf U.val + 1 := dimOf_add_line U.val x hxU
      rcases hcov.2 W hUW hWV with h1 | h2
      · have hd := congrArg (fun X : ABInvSub A B => dimOf X.val) h1; omega
      · have hd := congrArg (fun X : ABInvSub A B => dimOf X.val) h2; omega
    · rintro ⟨hle, hdim⟩
      refine ⟨⟨hle, fun heq => by rw [heq] at hdim; omega⟩, fun W hUW hWV => ?_⟩
      have h1 := dimOf_mono hUW; have h2 := dimOf_mono hWV
      by_cases hd : dimOf W.val = dimOf U.val
      · left; exact Subtype.ext (eq_of_le_of_dim_eq hUW hd.symm).symm
      · right; exact Subtype.ext (eq_of_le_of_dim_eq hWV (by omega))
  have hmod : IsModular A B := by
    intro X Y Z hXZ
    apply Subtype.ext; apply Subspace.ext; intro x
    rw [hjoin, hmeet, hmeet, hjoin]
    constructor
    · rintro ⟨u, v, hu, ⟨hvY, hvZ⟩, rfl⟩
      exact ⟨⟨u, v, hu, hvY, rfl⟩, Z.val.add_mem (hXZ u hu) hvZ⟩
    · rintro ⟨⟨u, v, hu, hvY, rfl⟩, hZ⟩
      have hvZ : Z.val.mem v := by
        have hsub : v = vsub (vadd u v) u := by funext i; dsimp only [vsub, vadd, vneg]; rw [fadd_comm (u i), fadd_assoc, fadd_neg, fadd_zero]
        rw [hsub]; exact Z.val.sub_mem hZ (hXZ u hu)
      exact ⟨u, v, hu, ⟨hvY, hvZ⟩, rfl⟩
  have husm : IsUpperSemimodular A B := by
    intro U V hU hV
    rw [hcov_dim] at hU hV; rw [hcov_dim, hcov_dim]
    have hgr := grassmann_dim U.val V.val
    rw [← hmeet U V, ← hjoin U V] at hgr
    exact ⟨⟨(abJoin_spec U V).1, by omega⟩, ⟨(abJoin_spec U V).2.1, by omega⟩⟩
  have hlsm : IsLowerSemimodular A B := by
    intro U V hU hV
    rw [hcov_dim] at hU hV; rw [hcov_dim, hcov_dim]
    have hgr := grassmann_dim U.val V.val
    rw [← hmeet U V, ← hjoin U V] at hgr
    exact ⟨⟨(abMeet_spec U V).1, by omega⟩, ⟨(abMeet_spec U V).2.1, by omega⟩⟩
  have hatom : IsAtomistic A B := by
    intro W U hAU x hx
    by_cases hx0 : x = vzero n
    · rw [hx0]; exact U.val.zero_mem
    · let a : ABInvSub A B := ⟨lineSub x, hall _⟩
      have ha_atom : abAtom a := by
        unfold abAtom; rw [hcov_dim]
        refine ⟨fun y hy => by rw [show y = vzero n from hy]; exact (lineSub x).zero_mem, ?_⟩
        have h1 := dimOf_add_line (botSub n) x hx0
        rw [dimOf_bot] at h1
        have heq : addSub (botSub n) (lineSub x) = lineSub x := by
          apply Subspace.ext; intro y; constructor
          · rintro ⟨u, v, hu, hv, rfl⟩; rw [show u = vzero n from hu, vzero_add]; exact hv
          · intro hy; exact ⟨vzero n, y, rfl, hy, (vzero_add y).symm⟩
        rw [heq] at h1; dsimp only [abBot, a]; rw [dimOf_bot, h1]
      have haW : abLE a W := by rintro _ ⟨c, rfl⟩; exact W.val.smul_mem c hx
      exact hAU a ha_atom haW x ⟨fone, by funext i; dsimp only [vsmul]; rw [fone_mul]⟩
  have hgeom : IsGeometric A B := ⟨hatom, husm⟩
  have hgr : IsGraded A B := usm_implies_graded A B husm
  exact ⟨hmod, hlsm, hgeom, hatom, hgr, husm⟩

/-- **THEOREM 10 (`controlled_invariant_sharp_failure_boundaries`)**:
    Three sharp boundary counterexamples proving EVERY hypothesis of Theorems 1–6 is essential:
      1. **Controllability is essential (over EVERY `Field K` and over `F_2`)**:
         for the uncontrollable pair `(0_{3×3}, e_2)` (`n = 3, m = 1, r = 2`), EVERY subspace is
         `(A, B)`-invariant, so `I(A, B) = Sub(K^3)` is modular, lower semimodular, geometric,
         atomistic, graded, and upper semimodular (violating ALL 3 tiers of Theorem 4!), and over
         `F_2` has `|I| = 16` and `μ_I(0, F_2^3) = -8 ≠ 1 = q - 1` (violating Theorem 6!).
      2. **Sublattice failure & strict Grassmann meet defect (`3 < 4`) (over EVERY `Field K`)**:
         on controllable Brunovsky `(2, 1)`, `U = span(e_0, e_1)` and `V = span(e_0 + e_2, e_1)`
         are 2-dim `(A, B)`-invariant subspaces with `U ∩ V = span(e_1) ∉ I(A, B)`, `U ∧ V = 0`,
         `U ∨ V = K^3`, hence `dim(U ∧ V) + dim(U ∨ V) = 3 < 4 = dim U + dim V`.
      3. **Multi-input failure of proper-interval distributivity (`M_3` diamond) (over EVERY `Field K`)**:
         on controllable Brunovsky `(2, 1)`, inside the proper interval `[0, W]` (`W = span(e_0, e_2) < K^3`),
         the three 1-dim invariant lines `L_1 = K e_0, L_2 = K e_2, L_3 = K(e_0 + e_2)` violate
         distributivity: `L_1 ∧ (L_2 ∨ L_3) = L_1 ≠ 0 = (L_1 ∧ L_2) ∨ (L_1 ∧ L_3)`. -/
theorem controlled_invariant_sharp_failure_boundaries :
    -- (1a) Uncontrollable `(0_{3×3}, e_2)` over ANY `Field K`: `r = 2`, `¬ IsControllable`, yet ALL 6 lattice properties hold!
    (∀ (L : Type) [Field L],
      ¬ IsControllable (uncontrA (K := L)) (uncontrB (K := L)) ∧
      3 - dimOf (imSub (uncontrB (K := L))) = 2 ∧
      IsModular (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsLowerSemimodular (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsGeometric (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsAtomistic (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsGraded (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsUpperSemimodular (uncontrA (K := L)) (uncontrB (K := L))) ∧
    -- (1b) Over `F_2`: uncontrollable `(0_{3×3}, e_2)` has `|I| = 16` and `μ_I(0, F_2^3) = -8 ≠ 1`!
    ((finEnumABInv finCardZMod2 (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))).elems.length = 16 ∧
     mobiusABInv finCardZMod2 (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))
       (abBot (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2))))
       (abTop (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))) = -8) ∧
    -- (2) Sublattice failure & strict Grassmann defect (`3 < 4`) on Brunovsky `(2, 1)` over ANY `Field K`
    (∀ (L : Type) [Field L],
      IsControllable (brun21A (K := L)) (brun21B (K := L)) ∧
      ∃ U V : ABInvSub (brun21A (K := L)) (brun21B (K := L)),
        dimOf U.val = 2 ∧ dimOf V.val = 2 ∧
        ¬ IsABInv (brun21A (K := L)) (brun21B (K := L)) (interSub U.val V.val) ∧
        dimOf (abMeet U V).val + dimOf (abJoin U V).val = 3) ∧
    -- (3) Proper-interval non-distributivity (`M_3` diamond) on Brunovsky `(2, 1)` over ANY `Field K`
    (∀ (L : Type) [Field L],
      ∃ W U₁ U₂ U₃ : ABInvSub (brun21A (K := L)) (brun21B (K := L)),
        W ≠ abTop (brun21A (K := L)) (brun21B (K := L)) ∧
        subLE U₁.val W.val ∧ subLE U₂.val W.val ∧ subLE U₃.val W.val ∧
        abMeet U₁ (abJoin U₂ U₃) ≠ abJoin (abMeet U₁ U₂) (abMeet U₁ U₃)) := by
  -- (1a) Uncontrollable `(0_{3×3}, e_2)` over ANY `Field L`
  have h1a : ∀ (L : Type) [Field L],
      ¬ IsControllable (uncontrA (K := L)) (uncontrB (K := L)) ∧
      3 - dimOf (imSub (uncontrB (K := L))) = 2 ∧
      IsModular (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsLowerSemimodular (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsGeometric (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsAtomistic (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsGraded (uncontrA (K := L)) (uncontrB (K := L)) ∧
      IsUpperSemimodular (uncontrA (K := L)) (uncontrB (K := L)) := by
    intro L _
    have hall : ∀ U : Subspace L 3, IsABInv (uncontrA (K := L)) (uncontrB (K := L)) U := fun U x _ => by
      refine ⟨vzero 3, vzero 3, U.zero_mem, (imSub _).zero_mem, ?_⟩
      funext i; dsimp only [matVec, uncontrA, vadd, vzero]
      rw [finSum_congr (fun j => fzero_mul _), finSum_zero, fadd_zero]
    have himB : imSub (uncontrB (K := L)) = lineSub (vbasis ⟨2, by omega⟩) := by
      apply Subspace.ext; intro x; constructor
      · rintro ⟨u, rfl⟩
        refine ⟨u ⟨0, Nat.zero_lt_one⟩, ?_⟩
        funext i; dsimp only [matVec, uncontrB, vsmul, vbasis]
        rw [finSum_succ]; simp only [finSum, fzero_add]
        by_cases hi : i = ⟨2, by omega⟩
        · subst hi; simp only [ite_true, fone_mul, fmul_one]
        · have hne : i.val ≠ 2 := fun h => hi (Fin.ext h)
          simp only [hi, hne, ite_false, fzero_mul, fmul_zero]
      · rintro ⟨a, rfl⟩
        refine ⟨fun _ => a, ?_⟩
        funext i; dsimp only [matVec, uncontrB, vsmul, vbasis]
        rw [finSum_succ]; simp only [finSum, fzero_add]
        by_cases hi : i = ⟨2, by omega⟩
        · subst hi; simp only [ite_true, fone_mul, fmul_one]
        · have hne : i.val ≠ 2 := fun h => hi (Fin.ext h)
          simp only [hi, hne, ite_false, fzero_mul, fmul_zero]
    have hdimB : dimOf (imSub (uncontrB (K := L))) = 1 := by
      rw [himB]
      have hne : (vbasis (K := L) (n := 3) ⟨2, by omega⟩) ≠ vzero 3 := fun h => by
        have := congrFun h ⟨2, by omega⟩; simp [vbasis, vzero] at this; exact fzero_ne_one this.symm
      have h1 := dimOf_add_line (botSub 3) (vbasis (K := L) (n := 3) ⟨2, by omega⟩) hne
      rw [dimOf_bot] at h1
      have heq : addSub (botSub 3) (lineSub (vbasis (K := L) (n := 3) ⟨2, by omega⟩)) =
          lineSub (vbasis (K := L) (n := 3) ⟨2, by omega⟩) := by
        apply Subspace.ext; intro x; constructor
        · rintro ⟨u, y, hu, hy, rfl⟩; rw [show u = vzero 3 from hu, vzero_add]; exact hy
        · intro hx; exact ⟨vzero 3, x, rfl, hx, (vzero_add x).symm⟩
      rw [heq] at h1; exact h1
    have hnotctrl : ¬ IsControllable (uncontrA (K := L)) (uncontrB (K := L)) := by
      intro hctrl
      have htop := hctrl (imSub (uncontrB (K := L))) (fun x _ => by
        have h0 : matVec (uncontrA (K := L)) x = vzero 3 := by
          funext i; dsimp only [matVec, uncontrA, vzero]; rw [finSum_congr (fun _ => fzero_mul _), finSum_zero]
        rw [h0]; exact (imSub _).zero_mem) (fun _ h => h)
      have hd := congrArg dimOf htop; rw [hdimB, dimOf_top] at hd; omega
    rcases all_subspaces_abInv_lattice_props (uncontrA (K := L)) (uncontrB (K := L)) hall
      with ⟨hmod, hlsm, hgeom, hatom, hgr, husm⟩
    exact ⟨hnotctrl, by omega, hmod, hlsm, hgeom, hatom, hgr, husm⟩
  -- (1b) Over `F_2`: `|I| = 16`, `μ = -8`
  have h1b : (finEnumABInv finCardZMod2 (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))).elems.length = 16 ∧
      mobiusABInv finCardZMod2 (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))
        (abBot (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2))))
        (abTop (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2)))) = -8 := by
    have h := zmod2_census_bridge (uncontrA (K := (ZMod 2))) (uncontrB (K := (ZMod 2))) subMasks3 subMasks3_complete subMasks3_sorted
    exact ⟨by rw [h.1]; decide, by rw [h.2.2.2]; decide⟩
  -- Shared helpers for Brunovsky `(2, 1)` over ANY `Field L`
  have hfinSum2 : ∀ {L : Type} [Field L] (f : Fin 2 → L),
      finSum f = fadd (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
    intro L _ f; rw [finSum_succ, finSum_succ]; dsimp only [finSum]; rw [fzero_add]
  have hfinSum3 : ∀ {L : Type} [Field L] (f : Fin 3 → L),
      finSum f = fadd (fadd (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩) := by
    intro L _ f; rw [finSum_succ, finSum_succ, finSum_succ]; dsimp only [finSum]; rw [fzero_add]
  have hbrun_Ax : ∀ {L : Type} [Field L] (x : Vec L 3),
      matVec (brun21A (K := L)) x = vsmul (x ⟨1, by omega⟩) (fun i : Fin 3 => if i.val = 0 then fone else fzero) := by
    intro L _ x; funext i; dsimp only [matVec, brun21A, vsmul]
    rw [hfinSum3]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => simp only [ite_true, show (0 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide,
             and_self, and_false, ite_false, fone_mul, fzero_mul, fzero_add, fadd_zero, fmul_one]
    | 1 => simp only [show (1 : Nat) ≠ 0 by decide, false_and, ite_false, fzero_mul, fadd_zero, fmul_zero]
    | 2 => simp only [show (2 : Nat) ≠ 0 by decide, false_and, ite_false, fzero_mul, fadd_zero, fmul_zero]
    | _ + 3 => omega
  have hbrun_imB : ∀ {L : Type} [Field L] (y : Vec L 3),
      (imSub (brun21B (K := L))).mem y ↔ y ⟨0, by omega⟩ = fzero := by
    intro L _ y; constructor
    · rintro ⟨u, rfl⟩
      dsimp only [matVec, brun21B]; rw [hfinSum2]
      simp only [show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, false_and, or_self,
        ite_false, fzero_mul, fadd_zero]
    · intro hy0
      refine ⟨fun j => if j.val = 0 then y ⟨1, by omega⟩ else y ⟨2, by omega⟩, ?_⟩
      funext i; dsimp only [matVec, brun21B]; rw [hfinSum2]
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => simp only [show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, false_and, or_self,
               ite_false, fzero_mul, fadd_zero]; exact hy0.symm
      | 1 => simp only [show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, and_self, and_false,
               false_and, true_or, or_self, ite_true, ite_false, fone_mul, fzero_mul, fadd_zero]
      | 2 => simp only [show (2 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide,
               and_self, and_false, false_and, or_true, or_self, ite_true, ite_false, fone_mul, fzero_mul, fzero_add]
      | _ + 3 => omega
  -- (2) Sublattice failure & strict Grassmann defect (`3 < 4`) on Brunovsky `(2, 1)` over ANY `Field L`
  have h2 : ∀ (L : Type) [Field L],
      IsControllable (brun21A (K := L)) (brun21B (K := L)) ∧
      ∃ U V : ABInvSub (brun21A (K := L)) (brun21B (K := L)),
        dimOf U.val = 2 ∧ dimOf V.val = 2 ∧
        ¬ IsABInv (brun21A (K := L)) (brun21B (K := L)) (interSub U.val V.val) ∧
        dimOf (abMeet U V).val + dimOf (abJoin U V).val = 3 := by
    intro L _
    let e0 : Vec L 3 := fun i => if i.val = 0 then fone else fzero
    let e1 : Vec L 3 := fun i => if i.val = 1 then fone else fzero
    let e2 : Vec L 3 := fun i => if i.val = 2 then fone else fzero
    have hctrl : IsControllable (brun21A (K := L)) (brun21B (K := L)) := by
      intro W hA hB
      have he1 : W.mem e1 := hB _ ((hbrun_imB _).mpr rfl)
      have he2 : W.mem e2 := hB _ ((hbrun_imB _).mpr rfl)
      have he0 : W.mem e0 := by
        have h1 := hA _ he1
        rw [hbrun_Ax] at h1
        have hsimp : vsmul (e1 ⟨1, by omega⟩) e0 = e0 := by
          funext i; dsimp only [vsmul, e1]; exact fone_mul _
        rw [hsimp] at h1; exact h1
      apply Subspace.ext; intro x; constructor
      · intro _; trivial
      · intro _
        have hx : x = vadd (vsmul (x ⟨0, by omega⟩) e0) (vadd (vsmul (x ⟨1, by omega⟩) e1) (vsmul (x ⟨2, by omega⟩) e2)) := by
          funext i; rcases i with ⟨v, hv⟩
          match v with
          | 0 => change x ⟨0, _⟩ = fadd (fmul (x ⟨0, _⟩) fone) (fadd (fmul _ fzero) (fmul _ fzero)); rw [fmul_one, fmul_zero, fmul_zero, fadd_zero, fadd_zero]
          | 1 => change x ⟨1, _⟩ = fadd (fmul _ fzero) (fadd (fmul (x ⟨1, _⟩) fone) (fmul _ fzero)); rw [fmul_one, fmul_zero, fmul_zero, fadd_zero, fzero_add]
          | 2 => change x ⟨2, _⟩ = fadd (fmul _ fzero) (fadd (fmul _ fzero) (fmul (x ⟨2, _⟩) fone)); rw [fmul_one, fmul_zero, fmul_zero, fzero_add, fzero_add]
          | _ + 3 => omega
        rw [hx]; exact W.add_mem (W.smul_mem _ he0) (W.add_mem (W.smul_mem _ he1) (W.smul_mem _ he2))
    let bU : Fin 2 → Vec L 3 := fun j => if j.val = 0 then e0 else e1
    let bV : Fin 2 → Vec L 3 := fun j => if j.val = 0 then vadd e0 e2 else e1
    have hU_mem : ∀ x : Vec L 3, (spanSub bU).mem x ↔ x ⟨2, by omega⟩ = fzero := by
      intro x; constructor
      · rintro ⟨c, rfl⟩; dsimp only [vsum, vsmul]; rw [hfinSum2]
        change fadd (fmul _ fzero) (fmul _ fzero) = fzero; rw [fmul_zero, fmul_zero, fadd_zero]
      · intro hx2
        refine ⟨fun j => if j.val = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩, ?_⟩
        funext i; dsimp only [vsum, vsmul]; rw [hfinSum2]
        rcases i with ⟨v, hv⟩
        match v with
        | 0 => change fadd (fmul (x ⟨0, _⟩) fone) (fmul _ fzero) = x ⟨0, _⟩; rw [fmul_one, fmul_zero, fadd_zero]
        | 1 => change fadd (fmul _ fzero) (fmul (x ⟨1, _⟩) fone) = x ⟨1, _⟩; rw [fmul_one, fmul_zero, fzero_add]
        | 2 => change fadd (fmul _ fzero) (fmul _ fzero) = x ⟨2, _⟩; rw [fmul_zero, fmul_zero, fadd_zero, hx2]
        | _ + 3 => omega
    have hV_mem : ∀ x : Vec L 3, (spanSub bV).mem x ↔ x ⟨0, by omega⟩ = x ⟨2, by omega⟩ := by
      intro x; constructor
      · rintro ⟨c, rfl⟩; dsimp only [vsum, vsmul]; rw [hfinSum2, hfinSum2]
        change fadd (fmul (c ⟨0, _⟩) (fadd fone fzero)) (fmul _ fzero) = fadd (fmul (c ⟨0, _⟩) (fadd fzero fone)) (fmul _ fzero)
        rw [fadd_zero, fzero_add]
      · intro hx02
        refine ⟨fun j => if j.val = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩, ?_⟩
        funext i; dsimp only [vsum, vsmul]; rw [hfinSum2]
        rcases i with ⟨v, hv⟩
        match v with
        | 0 => change fadd (fmul (x ⟨0, _⟩) (fadd fone fzero)) (fmul _ fzero) = x ⟨0, _⟩; rw [fadd_zero, fmul_one, fmul_zero, fadd_zero]
        | 1 => change fadd (fmul _ (fadd fzero fzero)) (fmul (x ⟨1, _⟩) fone) = x ⟨1, _⟩; rw [fadd_zero, fmul_zero, fmul_one, fzero_add]
        | 2 => change fadd (fmul (x ⟨0, _⟩) (fadd fzero fone)) (fmul _ fzero) = x ⟨2, _⟩; rw [fzero_add, fmul_one, fmul_zero, fadd_zero, hx02]
        | _ + 3 => omega
    have hU_inv : IsABInv (brun21A (K := L)) (brun21B (K := L)) (spanSub bU) := fun x _ => by
      rw [hbrun_Ax]
      refine ⟨vsmul (x ⟨1, by omega⟩) e0, vzero 3,
              (hU_mem _).mpr (show fmul (x ⟨1, by omega⟩) fzero = fzero from fmul_zero _),
              (imSub _).zero_mem, (vadd_zero _).symm⟩
    have hV_inv : IsABInv (brun21A (K := L)) (brun21B (K := L)) (spanSub bV) := fun x _ => by
      rw [hbrun_Ax]
      refine ⟨vsmul (x ⟨1, by omega⟩) (vadd e0 e2), vsmul (fneg (x ⟨1, by omega⟩)) e2,
              (hV_mem _).mpr (show fmul (x ⟨1, by omega⟩) (fadd fone fzero) = fmul (x ⟨1, by omega⟩) (fadd fzero fone) by rw [fadd_zero, fzero_add]),
              (hbrun_imB _).mpr (show fmul (fneg (x ⟨1, by omega⟩)) fzero = fzero from fmul_zero _), ?_⟩
      funext i; rcases i with ⟨v, hv⟩
      match v with
      | 0 => change fmul (x ⟨1, _⟩) fone = fadd (fmul (x ⟨1, _⟩) (fadd fone fzero)) (fmul _ fzero); rw [fadd_zero, fmul_zero, fadd_zero]
      | 1 => change fmul _ fzero = fadd (fmul _ (fadd fzero fzero)) (fmul _ fzero); rw [fadd_zero, fmul_zero, fmul_zero, fadd_zero]
      | 2 => change fmul _ fzero = fadd (fmul (x ⟨1, _⟩) (fadd fzero fone)) (fmul (fneg (x ⟨1, _⟩)) fone); rw [fzero_add, fmul_one, fmul_one, fmul_zero, fadd_neg]
      | _ + 3 => omega
    have hU_dim : dimOf (spanSub bU) = 2 := by
      apply dimOf_eq; refine ⟨bU, ?_, fun _ => Iff.rfl⟩
      intro c hc j
      have h0 := congrFun hc ⟨0, by omega⟩; have h1 := congrFun hc ⟨1, by omega⟩
      dsimp only [vsum, vsmul, vzero] at h0 h1; rw [hfinSum2] at h0 h1
      change fadd (fmul (c ⟨0, _⟩) fone) (fmul _ fzero) = fzero at h0
      change fadd (fmul _ fzero) (fmul (c ⟨1, _⟩) fone) = fzero at h1
      rw [fmul_one, fmul_zero, fadd_zero] at h0
      rw [fmul_one, fmul_zero, fzero_add] at h1
      rcases j with ⟨v, hv⟩; match v with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega
    have hV_dim : dimOf (spanSub bV) = 2 := by
      apply dimOf_eq; refine ⟨bV, ?_, fun _ => Iff.rfl⟩
      intro c hc j
      have h0 := congrFun hc ⟨0, by omega⟩; have h1 := congrFun hc ⟨1, by omega⟩
      dsimp only [vsum, vsmul, vzero] at h0 h1; rw [hfinSum2] at h0 h1
      change fadd (fmul (c ⟨0, _⟩) (fadd fone fzero)) (fmul _ fzero) = fzero at h0
      change fadd (fmul _ (fadd fzero fzero)) (fmul (c ⟨1, _⟩) fone) = fzero at h1
      rw [fadd_zero, fmul_one, fmul_zero, fadd_zero] at h0
      rw [fadd_zero, fmul_zero, fmul_one, fzero_add] at h1
      rcases j with ⟨v, hv⟩; match v with | 0 => exact h0 | 1 => exact h1 | _ + 2 => omega
    let U : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨spanSub bU, hU_inv⟩
    let V : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨spanSub bV, hV_inv⟩
    have hnot_inter : ¬ IsABInv (brun21A (K := L)) (brun21B (K := L)) (interSub U.val V.val) := by
      intro hinv
      have he1_in : (interSub U.val V.val).mem e1 := ⟨(hU_mem e1).mpr rfl, (hV_mem e1).mpr rfl⟩
      rcases hinv e1 he1_in with ⟨w, b', hw, hb', heq⟩
      have h0 := congrFun heq ⟨0, by omega⟩
      rw [hbrun_Ax] at h0
      have hw0 : w ⟨0, by omega⟩ = fzero := ((hV_mem w).mp hw.2).trans ((hU_mem w).mp hw.1)
      have hb0 : b' ⟨0, by omega⟩ = fzero := (hbrun_imB b').mp hb'
      change fmul fone fone = fadd (w ⟨0, by omega⟩) (b' ⟨0, by omega⟩) at h0
      rw [fmul_one, hw0, hb0, fadd_zero] at h0
      exact fzero_ne_one h0.symm
    have hmeet0 : abMeet U V = abBot (brun21A (K := L)) (brun21B (K := L)) := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · intro hx
        have hU' : x ⟨2, by omega⟩ = fzero := (hU_mem x).mp ((abMeet_spec U V).1 x hx)
        have hV' : x ⟨0, by omega⟩ = x ⟨2, by omega⟩ := (hV_mem x).mp ((abMeet_spec U V).2.1 x hx)
        have hx0 : x ⟨0, by omega⟩ = fzero := hV'.trans hU'
        have hx1 : x ⟨1, by omega⟩ = fzero := Classical.byContradiction fun hne => by
          rcases (abMeet U V).property x hx with ⟨w, b', hw, hb', heq⟩
          have h0 := congrFun heq ⟨0, by omega⟩
          rw [hbrun_Ax] at h0
          have hw0 : w ⟨0, by omega⟩ = fzero := ((hV_mem w).mp ((abMeet_spec U V).2.1 w hw)).trans ((hU_mem w).mp ((abMeet_spec U V).1 w hw))
          have hb0 : b' ⟨0, by omega⟩ = fzero := (hbrun_imB b').mp hb'
          change fmul (x ⟨1, by omega⟩) fone = fadd (w ⟨0, by omega⟩) (b' ⟨0, by omega⟩) at h0
          rw [fmul_one, hw0, hb0, fadd_zero] at h0
          exact hne h0
        funext i; rcases i with ⟨v, hv⟩
        match v with
        | 0 => exact hx0
        | 1 => exact hx1
        | 2 => exact hU'
        | _ + 3 => omega
      · intro hx; rw [show x = vzero 3 from hx]; exact (abMeet U V).val.zero_mem
    have hjoin3 : abJoin U V = abTop (brun21A (K := L)) (brun21B (K := L)) := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · intro _; trivial
      · intro _
        have hJ := abJoin_spec U V
        have he0_J : (abJoin U V).val.mem e0 := hJ.1 e0 ((hU_mem e0).mpr rfl)
        have he1_J : (abJoin U V).val.mem e1 := hJ.1 e1 ((hU_mem e1).mpr rfl)
        have he02_J : (abJoin U V).val.mem (vadd e0 e2) := hJ.2.1 _ ((hV_mem _).mpr (by change fadd fone fzero = fadd fzero fone; rw [fadd_zero, fzero_add]))
        have he2_J : (abJoin U V).val.mem e2 := by
          have hsub : e2 = vsub (vadd e0 e2) e0 := by
            funext i; dsimp only [vsub, vadd, vneg]; rw [fadd_comm (e0 i), fadd_assoc, fadd_neg, fadd_zero]
          rw [hsub]; exact (abJoin U V).val.sub_mem he02_J he0_J
        have hx : x = vadd (vsmul (x ⟨0, by omega⟩) e0) (vadd (vsmul (x ⟨1, by omega⟩) e1) (vsmul (x ⟨2, by omega⟩) e2)) := by
          funext i; rcases i with ⟨v, hv⟩
          match v with
          | 0 => change x ⟨0, _⟩ = fadd (fmul (x ⟨0, _⟩) fone) (fadd (fmul _ fzero) (fmul _ fzero)); rw [fmul_one, fmul_zero, fmul_zero, fadd_zero, fadd_zero]
          | 1 => change x ⟨1, _⟩ = fadd (fmul _ fzero) (fadd (fmul (x ⟨1, _⟩) fone) (fmul _ fzero)); rw [fmul_one, fmul_zero, fmul_zero, fadd_zero, fzero_add]
          | 2 => change x ⟨2, _⟩ = fadd (fmul _ fzero) (fadd (fmul _ fzero) (fmul (x ⟨2, _⟩) fone)); rw [fmul_one, fmul_zero, fmul_zero, fzero_add, fzero_add]
          | _ + 3 => omega
        rw [hx]
        exact (abJoin U V).val.add_mem ((abJoin U V).val.smul_mem _ he0_J)
          ((abJoin U V).val.add_mem ((abJoin U V).val.smul_mem _ he1_J) ((abJoin U V).val.smul_mem _ he2_J))
    refine ⟨hctrl, U, V, hU_dim, hV_dim, hnot_inter, ?_⟩
    rw [hmeet0, hjoin3]; dsimp only [abBot, abTop]; rw [dimOf_bot, dimOf_top]
  -- (3) Proper-interval `M_3` diamond on Brunovsky `(2, 1)` over ANY `Field L`
  have h3 : ∀ (L : Type) [Field L],
      ∃ W U₁ U₂ U₃ : ABInvSub (brun21A (K := L)) (brun21B (K := L)),
        W ≠ abTop (brun21A (K := L)) (brun21B (K := L)) ∧
        subLE U₁.val W.val ∧ subLE U₂.val W.val ∧ subLE U₃.val W.val ∧
        abMeet U₁ (abJoin U₂ U₃) ≠ abJoin (abMeet U₁ U₂) (abMeet U₁ U₃) := by
    intro L _
    let e0 : Vec L 3 := fun i => if i.val = 0 then fone else fzero
    let e2 : Vec L 3 := fun i => if i.val = 2 then fone else fzero
    let Wsub : Subspace L 3 :=
      { mem := fun x => x ⟨1, by omega⟩ = fzero
        zero_mem := rfl
        add_mem := fun h1 h2 => by dsimp only [vadd]; rw [h1, h2, fadd_zero]
        smul_mem := fun a _ h => by dsimp only [vsmul]; rw [h, fmul_zero] }
    have hinv_of_le_W : ∀ X : Subspace L 3, subLE X Wsub → IsABInv (brun21A (K := L)) (brun21B (K := L)) X := fun X hXW x hx => by
      rw [hbrun_Ax, hXW x hx]
      refine ⟨vzero 3, vzero 3, X.zero_mem, (imSub _).zero_mem, ?_⟩
      funext i; dsimp only [vsmul, vadd, vzero]; rw [fzero_mul, fadd_zero]
    let W : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨Wsub, hinv_of_le_W Wsub (fun _ h => h)⟩
    have h1W : subLE (lineSub e0) Wsub := by rintro _ ⟨a, rfl⟩; exact fmul_zero a
    have h2W : subLE (lineSub e2) Wsub := by rintro _ ⟨a, rfl⟩; exact fmul_zero a
    have h3W : subLE (lineSub (vadd e0 e2)) Wsub := by rintro _ ⟨a, rfl⟩; change fmul a (fadd fzero fzero) = fzero; rw [fadd_zero, fmul_zero]
    let U₁ : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨lineSub e0, hinv_of_le_W _ h1W⟩
    let U₂ : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨lineSub e2, hinv_of_le_W _ h2W⟩
    let U₃ : ABInvSub (brun21A (K := L)) (brun21B (K := L)) := ⟨lineSub (vadd e0 e2), hinv_of_le_W _ h3W⟩
    have hW_ne : W ≠ abTop (brun21A (K := L)) (brun21B (K := L)) := fun heq => by
      have hmem : Wsub.mem (fun i : Fin 3 => if i.val = 1 then fone else fzero) := by
        have := congrArg (fun X : ABInvSub (brun21A (K := L)) (brun21B (K := L)) => X.val.mem (fun i : Fin 3 => if i.val = 1 then fone else fzero)) heq
        exact this.mpr trivial
      exact fzero_ne_one hmem.symm
    have hJ23 : abJoin U₂ U₃ = W := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · exact (abJoin_spec U₂ U₃).2.2 W h2W h3W x
      · intro hx1
        have he2_J : (abJoin U₂ U₃).val.mem e2 := (abJoin_spec U₂ U₃).1 e2 ⟨fone, by funext i; dsimp only [vsmul]; rw [fone_mul]⟩
        have he02_J : (abJoin U₂ U₃).val.mem (vadd e0 e2) := (abJoin_spec U₂ U₃).2.1 _ ⟨fone, by funext i; dsimp only [vsmul]; rw [fone_mul]⟩
        have he0_J : (abJoin U₂ U₃).val.mem e0 := by
          have hsub : e0 = vsub (vadd e0 e2) e2 := by
            funext i; dsimp only [vsub, vadd, vneg]; rw [fadd_assoc, fadd_neg, fadd_zero]
          rw [hsub]; exact (abJoin U₂ U₃).val.sub_mem he02_J he2_J
        have hx : x = vadd (vsmul (x ⟨0, by omega⟩) e0) (vsmul (x ⟨2, by omega⟩) e2) := by
          funext i; rcases i with ⟨v, hv⟩
          match v with
          | 0 => change x ⟨0, _⟩ = fadd (fmul (x ⟨0, _⟩) fone) (fmul _ fzero); rw [fmul_one, fmul_zero, fadd_zero]
          | 1 => change x ⟨1, _⟩ = fadd (fmul _ fzero) (fmul _ fzero); rw [fmul_zero, fmul_zero, fadd_zero]; exact hx1
          | 2 => change x ⟨2, _⟩ = fadd (fmul _ fzero) (fmul (x ⟨2, _⟩) fone); rw [fmul_one, fmul_zero, fzero_add]
          | _ + 3 => omega
        rw [hx]; exact (abJoin U₂ U₃).val.add_mem ((abJoin U₂ U₃).val.smul_mem _ he0_J) ((abJoin U₂ U₃).val.smul_mem _ he2_J)
    have hM1W : abMeet U₁ W = U₁ := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · exact (abMeet_spec U₁ W).1 x
      · exact (abMeet_spec U₁ W).2.2 U₁ (fun _ h => h) h1W x
    have hM12 : abMeet U₁ U₂ = abBot (brun21A (K := L)) (brun21B (K := L)) := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · intro hx
        rcases (abMeet_spec U₁ U₂).1 x hx with ⟨a, ha⟩
        rcases (abMeet_spec U₁ U₂).2.1 x hx with ⟨b, hb⟩
        have h0 := congrFun (ha.symm.trans hb) ⟨0, by omega⟩
        change fmul a fone = fmul b fzero at h0; rw [fmul_one, fmul_zero] at h0
        rw [ha, h0]; funext i; dsimp only [vsmul, vzero]; exact fzero_mul _
      · intro hx; rw [show x = vzero 3 from hx]; exact (abMeet U₁ U₂).val.zero_mem
    have hM13 : abMeet U₁ U₃ = abBot (brun21A (K := L)) (brun21B (K := L)) := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · intro hx
        rcases (abMeet_spec U₁ U₃).1 x hx with ⟨a, ha⟩
        rcases (abMeet_spec U₁ U₃).2.1 x hx with ⟨b, hb⟩
        have h2 := congrFun (ha.symm.trans hb) ⟨2, by omega⟩
        change fmul a fzero = fmul b (fadd fzero fone) at h2; rw [fzero_add, fmul_one, fmul_zero] at h2
        rw [hb, ← h2]; funext i; dsimp only [vsmul, vzero]; exact fzero_mul _
      · intro hx; rw [show x = vzero 3 from hx]; exact (abMeet U₁ U₃).val.zero_mem
    have hJ00 : abJoin (abBot (brun21A (K := L)) (brun21B (K := L))) (abBot (brun21A (K := L)) (brun21B (K := L))) =
        abBot (brun21A (K := L)) (brun21B (K := L)) := by
      apply Subtype.ext; apply Subspace.ext; intro x; constructor
      · exact (abJoin_spec _ _).2.2 (abBot _ _) (fun _ h => h) (fun _ h => h) x
      · exact (abJoin_spec _ _).1 x
    refine ⟨W, U₁, U₂, U₃, hW_ne, h1W, h2W, h3W, ?_⟩
    rw [hJ23, hM1W, hM12, hM13, hJ00]
    intro heq
    have he0_mem : (abBot (brun21A (K := L)) (brun21B (K := L))).val.mem e0 := by
      rw [← heq]; exact ⟨fone, by funext i; dsimp only [vsmul]; rw [fone_mul]⟩
    exact fzero_ne_one (congrFun he0_mem ⟨0, by omega⟩).symm
  exact ⟨h1a, h1b, h2, h3⟩

end FailureBoundaries

-- ============================================================================
-- SECTION 11: NATIVE MATHLIB4 BRIDGES & MASTER PUBLIC THEOREMS
-- (`Submodule`, `Module.finrank`, `IsModularLattice`, `Polynomial`, `IncidenceAlgebra.mu`)
-- ============================================================================

section MathlibBridges

open Matrix

variable {K : Type} [Field K]

theorem finSum_eq_sum {n : Nat} (f : Fin n → K) :
    finSum f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSum, fzero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [finSum, fadd]
    rw [ih (fun i => f i.castSucc)]
    rfl

theorem matVec_eq_mulVec {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (x : Fin n → K) :
    matVec M x = M *ᵥ x := by
  funext i
  change finSum (fun j => fmul (M i j) (x j)) = ∑ j : Fin n, M i j * x j
  rw [finSum_eq_sum]
  rfl

/-- Convert `Subspace K n` into Mathlib's native `Submodule K (Fin n → K)`. -/
def Subspace.toSubmodule {n : Nat} (U : Subspace K n) : Submodule K (Fin n → K) where
  carrier := { x | U.mem x }
  zero_mem' := U.zero_mem
  add_mem' hx hy := U.add_mem hx hy
  smul_mem' c _ hx := U.smul_mem c hx

/-- Convert Mathlib's `Submodule K (Fin n → K)` into `Subspace K n`. -/
def submoduleToSubspace {n : Nat} (V : Submodule K (Fin n → K)) : Subspace K n where
  mem x := x ∈ V
  zero_mem := V.zero_mem
  add_mem hx hy := V.add_mem hx hy
  smul_mem c _ hx := V.smul_mem c hx

instance instPartialOrderSubspace {n : Nat} : PartialOrder (Subspace K n) where
  le := subLE
  le_refl _ := fun _ h => h
  le_trans _ _ _ h1 h2 := fun x hx => h2 x (h1 x hx)
  le_antisymm _ _ h1 h2 := Subspace.ext fun x => ⟨h1 x, h2 x⟩

/-- Explicit order isomorphism `Subspace K n ≃o Submodule K (Fin n → K)`. -/
def subspaceOrderIsoSubmodule {n : Nat} :
    Subspace K n ≃o Submodule K (Fin n → K) where
  toFun U := U.toSubmodule
  invFun V := submoduleToSubspace V
  left_inv U := by apply Subspace.ext; intro x; rfl
  right_inv V := by ext x; rfl
  map_rel_iff' := by intro U V; rfl

/-- Exact equality between combinatorial `dimOf U` and Mathlib's `Module.finrank K U.toSubmodule`. -/
theorem dimOf_eq_finrank {n : Nat} (U : Subspace K n) :
    dimOf U = Module.finrank K U.toSubmodule := by
  rcases dimOf_spec U with ⟨v, hv_li, hv_sp⟩
  let d := dimOf U
  have hv_mem : ∀ j : Fin d, v j ∈ U.toSubmodule := fun j =>
    (hv_sp (v j)).mpr ⟨vbasis j, by
      funext r
      change finSum (fun t => fmul (if t = j then fone else fzero) (v t r)) = v j r
      have hcongr : ∀ t : Fin d, fmul (if t = j then fone else fzero) (v t r) =
          if t = j then v j r else fzero := fun t => by
        by_cases h : t = j
        · subst h; simp [fmul, fone]
        · simp [h, fmul, fzero]
      rw [finSum_congr hcongr, finSum_single]⟩
  let bvec : Fin d → U.toSubmodule := fun j => ⟨v j, hv_mem j⟩
  have hli : LinearIndependent K bvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_vec : vsum (fun j => vsmul (c j) (v j)) = vzero n := by
      funext r
      have hval := congrArg (fun (w : U.toSubmodule) => (w : Fin n → K) r) hc
      change finSum (fun j => fmul (c j) (v j r)) = fzero
      rw [finSum_eq_sum]
      change (∑ j : Fin d, c j * v j r) = 0
      simpa [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec] using hval
    exact hv_li c hc_vec
  have hsp : ⊤ ≤ Submodule.span K (Set.range bvec) := by
    rintro ⟨x, hx⟩ _
    rcases (hv_sp x).mp hx with ⟨c, rfl⟩
    have heq : (⟨vsum (fun j => vsmul (c j) (v j)), hx⟩ : U.toSubmodule) =
        ∑ j : Fin d, c j • bvec j := by
      apply Subtype.ext; funext r
      change finSum (fun j => fmul (c j) (v j r)) = _
      rw [finSum_eq_sum]
      change (∑ j : Fin d, c j * v j r) = _
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bvec]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let B : Module.Basis (Fin d) K U.toSubmodule := Module.Basis.mk hli hsp
  have hfr := Module.finrank_eq_card_basis B
  rw [Fintype.card_fin] at hfr
  exact hfr.symm

/-- Native Mathlib `(A, B)`-invariance predicate on `Submodule K (Fin n → K)`. -/
def IsABInvSubmodule {n m : Nat} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (V : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ V, ∃ v ∈ V, ∃ u : Fin m → K, A *ᵥ x = v + B *ᵥ u

theorem isABInvSubmodule_iff {n m : Nat} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (U : Subspace K n) :
    IsABInvSubmodule A B U.toSubmodule ↔ IsABInv A B U := by
  constructor
  · intro h x hx
    rcases h x hx with ⟨v, hv, u, heq⟩
    exact ⟨v, matVec B u, hv, ⟨u, rfl⟩, by rw [matVec_eq_mulVec, matVec_eq_mulVec]; exact heq⟩
  · intro h x hx
    rcases h x hx with ⟨v, _, hv, ⟨u, rfl⟩, heq⟩
    exact ⟨v, hv, u, by rw [← matVec_eq_mulVec, ← matVec_eq_mulVec]; exact heq⟩

/-- Native Mathlib subtype of `(A, B)`-invariant submodules of `Fin n → K`. -/
abbrev ABInvSubmodule {n m : Nat} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :=
  { V : Submodule K (Fin n → K) // IsABInvSubmodule A B V }

noncomputable instance instPartialOrderABInvSub {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    PartialOrder (ABInvSub A B) where
  le U V := subLE U.val V.val
  le_refl U := fun _ h => h
  le_trans _ _ _ h1 h2 := fun x hx => h2 x (h1 x hx)
  le_antisymm _ _ h1 h2 := Subtype.ext (Subspace.ext fun x => ⟨h1 x, h2 x⟩)

noncomputable instance instLatticeABInvSub {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Lattice (ABInvSub A B) where
  sup := abJoin
  le_sup_left U V := (abJoin_spec U V).1
  le_sup_right U V := (abJoin_spec U V).2.1
  sup_le U V W h1 h2 := (abJoin_spec U V).2.2 W h1 h2
  inf := abMeet
  inf_le_left U V := (abMeet_spec U V).1
  inf_le_right U V := (abMeet_spec U V).2.1
  le_inf U V W h1 h2 := (abMeet_spec V W).2.2 U h1 h2

noncomputable instance instBoundedOrderABInvSub {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    BoundedOrder (ABInvSub A B) where
  top := abTop A B
  le_top _ _ _ := trivial
  bot := abBot A B
  bot_le U x hx := by rw [show x = vzero n from hx]; exact U.val.zero_mem

/-- Explicit order isomorphism `ABInvSub A B ≃o ABInvSubmodule A B`. -/
def abInvOrderIsoSubmodule {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    ABInvSub A B ≃o ABInvSubmodule A B where
  toFun U := ⟨U.val.toSubmodule, (isABInvSubmodule_iff A B U.val).mpr U.property⟩
  invFun V := ⟨submoduleToSubspace V.val, (isABInvSubmodule_iff A B (submoduleToSubspace V.val)).mp V.property⟩
  left_inv U := by apply Subtype.ext; apply Subspace.ext; intro x; rfl
  right_inv V := by apply Subtype.ext; ext x; rfl
  map_rel_iff' := by intro U V; rfl

noncomputable instance instLatticeABInvSubmodule {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Lattice (ABInvSubmodule A B) where
  sup U V := abInvOrderIsoSubmodule A B (abJoin ((abInvOrderIsoSubmodule A B).symm U)
    ((abInvOrderIsoSubmodule A B).symm V))
  le_sup_left U V := by
    have h : (abInvOrderIsoSubmodule A B).symm U ≤
        abJoin ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm V) :=
      (abJoin_spec _ _).1
    simpa using (abInvOrderIsoSubmodule A B).monotone h
  le_sup_right U V := by
    have h : (abInvOrderIsoSubmodule A B).symm V ≤
        abJoin ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm V) :=
      (abJoin_spec _ _).2.1
    simpa using (abInvOrderIsoSubmodule A B).monotone h
  sup_le U V W h1 h2 := by
    have h := (abJoin_spec ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm V)).2.2
      ((abInvOrderIsoSubmodule A B).symm W) ((abInvOrderIsoSubmodule A B).symm.monotone h1)
      ((abInvOrderIsoSubmodule A B).symm.monotone h2)
    simpa using (abInvOrderIsoSubmodule A B).monotone h
  inf U V := abInvOrderIsoSubmodule A B (abMeet ((abInvOrderIsoSubmodule A B).symm U)
    ((abInvOrderIsoSubmodule A B).symm V))
  inf_le_left U V := by
    have h : abMeet ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm V) ≤
        (abInvOrderIsoSubmodule A B).symm U :=
      (abMeet_spec _ _).1
    simpa using (abInvOrderIsoSubmodule A B).monotone h
  inf_le_right U V := by
    have h : abMeet ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm V) ≤
        (abInvOrderIsoSubmodule A B).symm V :=
      (abMeet_spec _ _).2.1
    simpa using (abInvOrderIsoSubmodule A B).monotone h
  le_inf U V W h1 h2 := by
    have h := (abMeet_spec ((abInvOrderIsoSubmodule A B).symm V) ((abInvOrderIsoSubmodule A B).symm W)).2.2
      ((abInvOrderIsoSubmodule A B).symm U) ((abInvOrderIsoSubmodule A B).symm.monotone h1)
      ((abInvOrderIsoSubmodule A B).symm.monotone h2)
    simpa using (abInvOrderIsoSubmodule A B).monotone h

noncomputable instance instBoundedOrderABInvSubmodule {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    BoundedOrder (ABInvSubmodule A B) where
  top := abInvOrderIsoSubmodule A B (abTop A B)
  le_top V x _ := trivial
  bot := abInvOrderIsoSubmodule A B (abBot A B)
  bot_le V x hx := by
    have hx0 : x = vzero n := hx
    rw [hx0]; exact V.val.zero_mem

theorem abInvOrderIsoSubmodule_map_inf {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (U V : ABInvSub A B) :
    abInvOrderIsoSubmodule A B (U ⊓ V) = abInvOrderIsoSubmodule A B U ⊓ abInvOrderIsoSubmodule A B V :=
  OrderIso.map_inf (abInvOrderIsoSubmodule A B) U V

theorem abInvOrderIsoSubmodule_map_sup {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (U V : ABInvSub A B) :
    abInvOrderIsoSubmodule A B (U ⊔ V) = abInvOrderIsoSubmodule A B U ⊔ abInvOrderIsoSubmodule A B V :=
  OrderIso.map_sup (abInvOrderIsoSubmodule A B) U V

theorem abCover_iff_covBy {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (U V : ABInvSub A B) :
    abCover U V ↔ abInvOrderIsoSubmodule A B U ⋖ abInvOrderIsoSubmodule A B V := by
  let e := abInvOrderIsoSubmodule A B
  constructor
  · rintro ⟨⟨hle, hne⟩, hcov⟩
    have hlt : U < V := lt_of_le_of_ne hle (fun h => hne (congrArg Subtype.val h))
    refine ⟨e.strictMono hlt, fun Z hUZ hZV => ?_⟩
    have h1 : U < e.symm Z := e.lt_iff_lt.mp (by simpa using hUZ)
    have h2 : e.symm Z < V := e.lt_iff_lt.mp (by simpa using hZV)
    rcases hcov (e.symm Z) (le_of_lt h1) (le_of_lt h2) with hEq | hEq
    · exact ne_of_lt h1 hEq.symm
    · exact ne_of_lt h2 hEq
  · rintro ⟨hlt, hcov⟩
    have hlt' : U < V := e.lt_iff_lt.mp hlt
    refine ⟨⟨le_of_lt hlt', fun hEq => ne_of_lt hlt' (Subtype.ext hEq)⟩, fun W hUW hWV => ?_⟩
    by_cases h1 : W = U
    · exact Or.inl h1
    · by_cases h2 : W = V
      · exact Or.inr h2
      · exfalso
        exact hcov (e.strictMono (lt_of_le_of_ne hUW (Ne.symm h1))) (e.strictMono (lt_of_le_of_ne hWV h2))

/-- Bridge between `IsModular A B` and Mathlib's `IsModularLattice (ABInvSubmodule A B)`. -/
theorem isModular_iff_isModularLattice {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    IsModular A B ↔ IsModularLattice (ABInvSubmodule A B) := by
  constructor
  · intro hM
    refine ⟨fun {x} y {z} hxz => ?_⟩
    let cx := (abInvOrderIsoSubmodule A B).symm x
    let cy := (abInvOrderIsoSubmodule A B).symm y
    let cz := (abInvOrderIsoSubmodule A B).symm z
    have hcxz : subLE cx.val cz.val :=
      (abInvOrderIsoSubmodule A B).le_iff_le.mp (by simpa [cx, cz] using hxz)
    have heq : cx ⊔ (cy ⊓ cz) = (cx ⊔ cy) ⊓ cz := hM cx cy cz hcxz
    have hmap := congrArg (abInvOrderIsoSubmodule A B) heq.symm
    rw [abInvOrderIsoSubmodule_map_inf, abInvOrderIsoSubmodule_map_sup,
        abInvOrderIsoSubmodule_map_sup, abInvOrderIsoSubmodule_map_inf] at hmap
    simp only [cx, cy, cz, OrderIso.apply_symm_apply] at hmap
    exact le_of_eq hmap
  · intro hML X Y Z hXZ
    have hle1 := @sup_inf_le_assoc_of_le _ _ hML
      (abInvOrderIsoSubmodule A B X) (abInvOrderIsoSubmodule A B Z)
      (abInvOrderIsoSubmodule A B Y) ((abInvOrderIsoSubmodule A B).monotone hXZ)
    have hle2 : abInvOrderIsoSubmodule A B X ⊔ (abInvOrderIsoSubmodule A B Y ⊓ abInvOrderIsoSubmodule A B Z) ≤
        (abInvOrderIsoSubmodule A B X ⊔ abInvOrderIsoSubmodule A B Y) ⊓ abInvOrderIsoSubmodule A B Z := by
      apply sup_le
      · exact le_inf le_sup_left ((abInvOrderIsoSubmodule A B).monotone hXZ)
      · exact le_inf (inf_le_left.trans le_sup_right) inf_le_right
    have heq : abInvOrderIsoSubmodule A B (X ⊔ (Y ⊓ Z)) = abInvOrderIsoSubmodule A B ((X ⊔ Y) ⊓ Z) := by
      rw [abInvOrderIsoSubmodule_map_sup, abInvOrderIsoSubmodule_map_inf,
          abInvOrderIsoSubmodule_map_inf, abInvOrderIsoSubmodule_map_sup]
      exact le_antisymm hle2 hle1
    exact (abInvOrderIsoSubmodule A B).injective heq

/-- Bridge between Birkhoff `IsUpperSemimodular A B` and Mathlib's `IsWeakUpperModularLattice (ABInvSubmodule A B)`. -/
theorem isUpperSemimodular_iff_isWeakUpperModularLattice {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    IsUpperSemimodular A B ↔ IsWeakUpperModularLattice (ABInvSubmodule A B) := by
  constructor
  · intro hU
    refine ⟨fun {a b} hcova hcovb => ?_⟩
    let ca := (abInvOrderIsoSubmodule A B).symm a
    let cb := (abInvOrderIsoSubmodule A B).symm b
    have hcov1 : abCover (abMeet ca cb) ca := by
      have : abInvOrderIsoSubmodule A B (ca ⊓ cb) ⋖ abInvOrderIsoSubmodule A B ca := by
        rw [abInvOrderIsoSubmodule_map_inf]; simpa [ca, cb] using hcova
      exact (abCover_iff_covBy A B (ca ⊓ cb) ca).mpr this
    have hcov2 : abCover (abMeet ca cb) cb := by
      have : abInvOrderIsoSubmodule A B (ca ⊓ cb) ⋖ abInvOrderIsoSubmodule A B cb := by
        rw [abInvOrderIsoSubmodule_map_inf]; simpa [ca, cb] using hcovb
      exact (abCover_iff_covBy A B (ca ⊓ cb) cb).mpr this
    have hcov3 := (abCover_iff_covBy A B ca (ca ⊔ cb)).mp (hU ca cb hcov1 hcov2).1
    rw [abInvOrderIsoSubmodule_map_sup] at hcov3
    simpa [ca, cb] using hcov3
  · intro hWU X Y hcovX hcovY
    have h1 : abInvOrderIsoSubmodule A B X ⊓ abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B X := by
      rw [← abInvOrderIsoSubmodule_map_inf]; exact (abCover_iff_covBy A B (X ⊓ Y) X).mp hcovX
    have h2 : abInvOrderIsoSubmodule A B X ⊓ abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B Y := by
      rw [← abInvOrderIsoSubmodule_map_inf]; exact (abCover_iff_covBy A B (X ⊓ Y) Y).mp hcovY
    have h3 : abInvOrderIsoSubmodule A B X ⋖ abInvOrderIsoSubmodule A B X ⊔ abInvOrderIsoSubmodule A B Y :=
      @covBy_sup_of_inf_covBy_of_inf_covBy_left _ _ hWU _ _ h1 h2
    have h4 : abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B X ⊔ abInvOrderIsoSubmodule A B Y :=
      @covBy_sup_of_inf_covBy_of_inf_covBy_right _ _ hWU _ _ h1 h2
    rw [← abInvOrderIsoSubmodule_map_sup] at h3 h4
    exact ⟨(abCover_iff_covBy A B X (X ⊔ Y)).mpr h3, (abCover_iff_covBy A B Y (X ⊔ Y)).mpr h4⟩

/-- From `AllCoversDimOne A B` and Grassmann submodularity, `ABInvSubmodule A B` satisfies
    Mathlib's full `IsUpperModularLattice` (`a ⊓ b ⋖ a → b ⋖ a ⊔ b`). -/
theorem allCoversDimOne_imp_isUpperModularLattice {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hcov1 : AllCoversDimOne A B) :
    IsUpperModularLattice (ABInvSubmodule A B) := by
  refine ⟨fun {a b} hcova => ?_⟩
  let ca := (abInvOrderIsoSubmodule A B).symm a
  let cb := (abInvOrderIsoSubmodule A B).symm b
  have hcov_ca : abCover (abMeet ca cb) ca := by
    have : abInvOrderIsoSubmodule A B (ca ⊓ cb) ⋖ abInvOrderIsoSubmodule A B ca := by
      rw [abInvOrderIsoSubmodule_map_inf]; simpa [ca, cb] using hcova
    exact (abCover_iff_covBy A B (ca ⊓ cb) ca).mpr this
  have hda : dimOf ca.val = dimOf (abMeet ca cb).val + 1 := hcov1 _ _ hcov_ca
  have hsub := abInv_dim_submodular ca cb
  have hlt : subLT cb.val (abJoin ca cb).val := by
    refine ⟨(abJoin_spec ca cb).2.1, fun hEq => hcov_ca.1.2 ?_⟩
    have hle : subLE ca.val cb.val := by
      intro x hx; rw [hEq]; exact (abJoin_spec ca cb).1 x hx
    have hmeq : abMeet ca cb = ca :=
      Subtype.ext (Subspace.ext fun x => ⟨(abMeet_spec ca cb).1 x, (abMeet_spec ca cb).2.2 ca (fun _ h => h) hle x⟩)
    exact congrArg Subtype.val hmeq
  have hd_lt : dimOf cb.val < dimOf (abJoin ca cb).val := dimOf_strict_mono hlt
  have hd_eq : dimOf (abJoin ca cb).val = dimOf cb.val + 1 := by omega
  have hcov_b : abCover cb (abJoin ca cb) := by
    refine ⟨hlt, fun W h1 h2 => ?_⟩
    have d1 := dimOf_mono h1
    have d2 := dimOf_mono h2
    by_cases hW : dimOf W.val = dimOf cb.val
    · left; exact Subtype.ext (eq_of_le_of_dim_eq h1 hW.symm).symm
    · right; exact Subtype.ext (eq_of_le_of_dim_eq h2 (by omega))
  have hres := (abCover_iff_covBy A B cb (ca ⊔ cb)).mp hcov_b
  rw [abInvOrderIsoSubmodule_map_sup] at hres
  simpa [ca, cb] using hres

/-- Bridge between Birkhoff `IsLowerSemimodular A B` and Mathlib's `IsWeakLowerModularLattice (ABInvSubmodule A B)`. -/
theorem isLowerSemimodular_iff_isWeakLowerModularLattice {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    IsLowerSemimodular A B ↔ IsWeakLowerModularLattice (ABInvSubmodule A B) := by
  constructor
  · intro hL
    refine ⟨fun {a b} hcova hcovb => ?_⟩
    let ca := (abInvOrderIsoSubmodule A B).symm a
    let cb := (abInvOrderIsoSubmodule A B).symm b
    have hcov1 : abCover ca (abJoin ca cb) := by
      have : abInvOrderIsoSubmodule A B ca ⋖ abInvOrderIsoSubmodule A B (ca ⊔ cb) := by
        rw [abInvOrderIsoSubmodule_map_sup]; simpa [ca, cb] using hcova
      exact (abCover_iff_covBy A B ca (ca ⊔ cb)).mpr this
    have hcov2 : abCover cb (abJoin ca cb) := by
      have : abInvOrderIsoSubmodule A B cb ⋖ abInvOrderIsoSubmodule A B (ca ⊔ cb) := by
        rw [abInvOrderIsoSubmodule_map_sup]; simpa [ca, cb] using hcovb
      exact (abCover_iff_covBy A B cb (ca ⊔ cb)).mpr this
    have hcov3 := (abCover_iff_covBy A B (ca ⊓ cb) ca).mp (hL ca cb hcov1 hcov2).1
    rw [abInvOrderIsoSubmodule_map_inf] at hcov3
    simpa [ca, cb] using hcov3
  · intro hWL X Y hcovX hcovY
    have h1 : abInvOrderIsoSubmodule A B X ⋖ abInvOrderIsoSubmodule A B X ⊔ abInvOrderIsoSubmodule A B Y := by
      rw [← abInvOrderIsoSubmodule_map_sup]; exact (abCover_iff_covBy A B X (X ⊔ Y)).mp hcovX
    have h2 : abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B X ⊔ abInvOrderIsoSubmodule A B Y := by
      rw [← abInvOrderIsoSubmodule_map_sup]; exact (abCover_iff_covBy A B Y (X ⊔ Y)).mp hcovY
    have h3 : abInvOrderIsoSubmodule A B X ⊓ abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B X :=
      @inf_covBy_of_covBy_sup_of_covBy_sup_left _ _ hWL _ _ h1 h2
    have h4 : abInvOrderIsoSubmodule A B X ⊓ abInvOrderIsoSubmodule A B Y ⋖ abInvOrderIsoSubmodule A B Y :=
      @inf_covBy_of_covBy_sup_of_covBy_sup_right _ _ hWL _ _ h1 h2
    rw [← abInvOrderIsoSubmodule_map_inf] at h3 h4
    exact ⟨(abCover_iff_covBy A B (X ⊓ Y) X).mpr h3, (abCover_iff_covBy A B (X ⊓ Y) Y).mpr h4⟩

/-- `Fintype` instance on `ABInvSubmodule A B` over any finite field `[Fintype K]`. -/
noncomputable instance instFintypeABInvSubmodule [Fintype K] {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    Fintype (ABInvSubmodule A B) := by
  classical
  let fc := finCardOfFintype (K := K) (rfl : Fintype.card K = Fintype.card K)
  let en := finEnumABInv fc A B
  refine ⟨en.elems.toFinset.image (abInvOrderIsoSubmodule A B), fun V => ?_⟩
  rw [Finset.mem_image]
  exact ⟨(abInvOrderIsoSubmodule A B).symm V, List.mem_toFinset.mpr (en.complete _),
         (abInvOrderIsoSubmodule A B).apply_symm_apply V⟩

/-- `LocallyFiniteOrder` instance on `ABInvSubmodule A B` over any finite field `[Fintype K]`. -/
noncomputable instance instLocallyFiniteOrderABInvSubmodule [Fintype K] {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    LocallyFiniteOrder (ABInvSubmodule A B) := by
  classical
  exact Fintype.toLocallyFiniteOrder

theorem finEnumABInv_length_eq_fintype_card [Fintype K] {q : Nat} (fc : FinCard K q) {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    (finEnumABInv fc A B).elems.length = Fintype.card (ABInvSubmodule A B) := by
  classical
  let en := finEnumABInv fc A B
  have hcard : (Finset.univ : Finset (ABInvSubmodule A B)).card = en.elems.toFinset.card := by
    apply Finset.card_bij (fun V _ => (abInvOrderIsoSubmodule A B).symm V)
    · intro V _; exact List.mem_toFinset.mpr (en.complete _)
    · intro V₁ _ V₂ _ h; exact (abInvOrderIsoSubmodule A B).symm.injective h
    · intro U _
      exact ⟨abInvOrderIsoSubmodule A B U, Finset.mem_univ _, (abInvOrderIsoSubmodule A B).symm_apply_apply U⟩
  rw [← Finset.card_univ, hcard, List.toFinset_card_of_nodup en.nodup]

theorem listSum_eq_finset_sum_toFinset {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) (f : α → Int) :
    listSum L f = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp [listSum]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1])]
    simp only [listSum, ih hnd.2]

/-- Exact bridge equating combinatorial `mobiusABInv fc A B (abBot A B) W` with Mathlib's
    `IncidenceAlgebra.mu ℤ (⊥ : ABInvSubmodule A B) (abInvOrderIsoSubmodule A B W)`! -/
theorem mobiusABInv_eq_incidence_mu [Fintype K] {q : Nat} (fc : FinCard K q) {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (W : ABInvSub A B) :
    mobiusABInv fc A B (abBot A B) W =
    @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _)
      ⊥ (abInvOrderIsoSubmodule A B W) := by
  classical
  let en := finEnumABInv fc A B
  let e := abInvOrderIsoSubmodule A B
  have h1 : IsLeftMobiusFrom (fun U V : ABInvSub A B => subLE U.val V.val) en.elems (abBot A B)
      (fun Z => mobiusABInv fc A B (abBot A B) Z) :=
    mobiusOfRank_isLeftMobius (fun U V : ABInvSub A B => subLE U.val V.val)
      (fun U => dimOf U.val) en.elems en.nodup (abBot A B) (en.complete _)
      (fun U x hx => by rw [show x = vzero n from hx]; exact U.val.zero_mem)
      (fun _ _ h => h)
      (fun U V hle hne => dimOf_strict_mono ⟨hle, fun h => hne (Subtype.ext h)⟩)
  have h2 : IsLeftMobiusFrom (fun U V : ABInvSub A B => subLE U.val V.val) en.elems (abBot A B)
      (fun Z => @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ (e Z)) := by
    intro Y _
    have hmu := @IncidenceAlgebra.sum_Icc_mu_right ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ (e Y)
    rw [listSum_eq_finset_sum_toFinset (en.nodup.filter _)]
    have hsum_eq : ∑ x ∈ (en.elems.filter (fun z => cdec (subLE z.val Y.val))).toFinset,
        @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ (e x) =
        ∑ z ∈ Finset.Icc (⊥ : ABInvSubmodule A B) (e Y),
        @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ z := by
      apply Finset.sum_bij (fun x _ => e x)
      · intro x hx
        rw [List.mem_toFinset, List.mem_filter, cdec_eq_true] at hx
        exact Finset.mem_Icc.mpr ⟨bot_le, e.monotone hx.2⟩
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro z hz
        have hzy : z ≤ e Y := (Finset.mem_Icc.mp hz).2
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        rw [List.mem_toFinset, List.mem_filter, cdec_eq_true]
        exact ⟨en.complete _, e.le_iff_le.mp (by simpa using hzy)⟩
      · intro _ _; rfl
    rw [hsum_eq, hmu]
    by_cases hYb : Y = abBot A B
    · subst hYb
      have hbot : (⊥ : ABInvSubmodule A B) = e (abBot A B) := rfl
      rw [cdec_true rfl, ite_eq_left hbot]; rfl
    · have hne : (⊥ : ABInvSubmodule A B) ≠ e Y := fun h => hYb (e.injective h.symm)
      rw [cdec_false hYb, ite_eq_right hne]; rfl
  exact leftMobius_unique (fun U V : ABInvSub A B => subLE U.val V.val)
    (fun U => dimOf U.val) en.elems en.nodup (abBot A B)
    (fun _ _ h => h)
    (fun U V hle hne => dimOf_strict_mono ⟨hle, fun h => hne (Subtype.ext h)⟩)
    (fun Z => mobiusABInv fc A B (abBot A B) Z)
    (fun Z => @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ (e Z))
    h1 h2 W (en.complete W)

-- ----------------------------------------------------------------------------
-- Master Mathlib4-Native Theorem Companions (Directly Exposing Mathlib4 APIs)
-- ----------------------------------------------------------------------------

/-- **Mathlib4-Native Master Theorem (`M4`)**:
    The 7-IFF field-dependent three-tier trichotomy stated directly in terms of Mathlib4's
    `ABInvSubmodule A B`, `IsModularLattice`, `IsLowerModularLattice`, `IsUpperModularLattice`,
    `Module.finrank`, `Polynomial K`, `Polynomial.Monic`, and `Irreducible`! -/
theorem mathlib_controlled_invariant_trichotomy {n m : Nat}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (hctrl : IsControllable A B) :
    let mB := Module.finrank K (imSub B).toSubmodule
    let r := n - mB
    (IsModularLattice (ABInvSubmodule A B) ↔ r = 0 ∨ (n = 2 ∧ mB = 1)) ∧
    (IsLowerModularLattice (ABInvSubmodule A B) ↔ r = 0 ∨ (n = 2 ∧ mB = 1)) ∧
    (IsGeometric A B ↔ r ≤ 1) ∧
    (IsAtomistic A B ↔ r ≤ 1) ∧
    (IsGraded A B ↔ IsUpperModularLattice (ABInvSubmodule A B)) ∧
    (IsUpperModularLattice (ABInvSubmodule A B) ↔ AllCoversDimOne A B) ∧
    (AllCoversDimOne A B ↔
      ∀ (p : Polynomial K), p.Monic → Irreducible p → ¬ (2 ≤ p.natDegree ∧ p.natDegree ≤ r)) := by
  intro mB r
  have hmB : mB = dimOf (imSub B) := (dimOf_eq_finrank (imSub B)).symm
  have hr : r = n - dimOf (imSub B) := by rw [← hmB]
  rcases controlled_invariant_lattice_field_dichotomy_and_trichotomy A B hctrl
    with ⟨hmod, hlsm, hgeom, hatom, hgr_usm, husm_cov, hcov_irred⟩
  have hM := isModular_iff_isModularLattice A B
  have hWU := isUpperSemimodular_iff_isWeakUpperModularLattice A B
  have hWL := isLowerSemimodular_iff_isWeakLowerModularLattice A B
  have hU_iff : IsUpperModularLattice (ABInvSubmodule A B) ↔ AllCoversDimOne A B :=
    ⟨fun hUM => husm_cov.mp (hWU.mpr (@IsUpperModularLattice.to_isWeakUpperModularLattice _ _ hUM)),
     fun hcov => allCoversDimOne_imp_isUpperModularLattice A B hcov⟩
  have hL_iff : IsLowerModularLattice (ABInvSubmodule A B) ↔ r = 0 ∨ (n = 2 ∧ mB = 1) := by
    constructor
    · intro hLM
      have hwl : IsWeakLowerModularLattice (ABInvSubmodule A B) :=
        @IsLowerModularLattice.to_isWeakLowerModularLattice _ _ hLM
      rw [hr, hmB]; exact hlsm.mp (hWL.mpr hwl)
    · intro hcond
      have hML : IsModularLattice (ABInvSubmodule A B) :=
        hM.mp (hmod.mpr (by rw [← hr, ← hmB]; exact hcond))
      exact @IsModularLattice.to_isLowerModularLattice _ _ hML
  refine ⟨by rw [← hM, hr, hmB]; exact hmod,
          hL_iff,
          by rw [hr]; exact hgeom,
          by rw [hr]; exact hatom,
          hgr_usm.trans (husm_cov.trans hU_iff.symm),
          hU_iff, ?_⟩
  rw [hcov_irred, hr]
  constructor
  · intro hno p hmon hirr ⟨h2, hr'⟩
    have hex : ∃ q : Poly K, IsMonicIrred q p.natDegree :=
      (exists_isMonicIrred_iff_polynomial p.natDegree).mpr ⟨p, hmon, hirr, rfl⟩
    rcases hex with ⟨q, hq⟩
    exact hno p.natDegree q h2 hr' hq
  · intro hno d q h2 hdr hq
    rcases (exists_isMonicIrred_iff_polynomial d).mp ⟨q, hq⟩ with ⟨p, hmon, hirr, hnd⟩
    exact hno p hmon hirr ⟨hnd.symm ▸ h2, hnd.symm ▸ hdr⟩

/-- **Mathlib4-Native Codimension-1 Punctured Projective Geometry Möbius Law (`M5`)**:
    Over ANY finite field `[Field K] [Fintype K]` (`|K| = q`), for EVERY controllable `(A, B)` of
    codimension `r = 1` (`n ≥ 2`), Mathlib's `IncidenceAlgebra.mu ℤ` at `(⊥, ⊤)` equals
    `(-1)^n * q^(n*(n-1)/2 - 1) * (q - 1)`. -/
theorem mathlib_codim1_punctured_pg_mobius [Fintype K] {q : Nat} (hq : Fintype.card K = q)
    {n m : Nat} (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (hctrl : IsControllable A B) (hr1 : n - Module.finrank K (imSub B).toSubmodule = 1) (hn2 : 2 ≤ n) :
    @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ ⊤ =
      qMobiusPuncturedPG q n := by
  have hr1' : n - dimOf (imSub B) = 1 := by rw [dimOf_eq_finrank]; exact hr1
  let fc := finCardOfFintype hq
  have htop := (codim1_punctured_pg_and_exact_mobius_formula fc A B hctrl hr1' hn2).choose_spec.2.2.2.2
  have hmu := mobiusABInv_eq_incidence_mu fc A B (abTop A B)
  exact hmu.symm.trans htop

/-- **Mathlib4-Native Single-Input Polynomial Divisibility & Universal `q - 1` Möbius Law (`M6`)**:
    For EVERY single-input controllable `(A, B)` (`m = 1, n ≥ 2`) over ANY finite field `[Fintype K]`
    (`|K| = q`), Mathlib's `IncidenceAlgebra.mu ℤ` at `(⊥, ⊤)` equals `q - 1` (independent of `n`),
    and the proper part `ABInvSubmodule A B \ {⊤}` is order-isomorphic to
    `{ p : Polynomial K // p.Monic ∧ p.natDegree < n }` ordered by divisibility! -/
theorem mathlib_single_input_poly_iso_and_mobius [Fintype K] {q : Nat} (hq : Fintype.card K = q)
    {n : Nat} (hn2 : 2 ≤ n) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin 1) K)
    (hctrl : IsControllable A B) :
    (∃ (Φ : { p : Polynomial K // p.Monic ∧ p.natDegree < n } → ABInvSubmodule A B),
      (∀ p, Φ p ≠ ⊤) ∧
      (∀ p, Module.finrank K (Φ p).1 = p.1.natDegree) ∧
      (∀ p₁ p₂, p₁.1 ∣ p₂.1 ↔ Φ p₁ ≤ Φ p₂) ∧
      (∀ W : ABInvSubmodule A B, W ≠ ⊤ → ∃ p, Φ p = W)) ∧
    @IncidenceAlgebra.mu ℤ (ABInvSubmodule A B) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = (q : Int) - 1 := by
  rcases single_input_poly_divisibility_iso_and_mobius_q_minus_1 hn2 A B hctrl
    with ⟨_, ⟨Φ₀, hne₀, hdeg₀, hord₀, hsurj₀⟩, _, hmob₀⟩
  let e := abInvOrderIsoSubmodule A B
  have hpoly_div : ∀ (p₁ p₂ : MonicPolyLt K n),
      polyDiv p₁.1 p₂.1 ↔ toPolynomial p₁.1 ∣ toPolynomial p₂.1 := by
    intro p₁ p₂
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨toPolynomial q, ?_⟩
      rw [← toPolynomial_mul, ← toPolynomial_polyTrim (polyMul p₁.1 q), hq, toPolynomial_polyTrim]
    · rintro ⟨q, hq⟩
      refine ⟨ofPolynomial q, ?_⟩
      have h1 : toPolynomial (polyMul p₁.1 (ofPolynomial q)) = toPolynomial p₂.1 := by
        rw [toPolynomial_mul, toPolynomial_ofPolynomial, ← hq]
      apply polyTrim_eq_of_coeff; intro i
      rw [← toPolynomial_coeff, ← toPolynomial_coeff, h1]
  let toM : { p : Polynomial K // p.Monic ∧ p.natDegree < n } → MonicPolyLt K n := fun p =>
    ⟨ofPolynomial p.1, p.1.natDegree, p.2.2, ofPolynomial_isMonicDeg p.2.1⟩
  refine ⟨⟨fun p => e (Φ₀ (toM p)), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p htop
    exact hne₀ (toM p) (e.injective htop)
  · intro p
    have hd := hdeg₀ (toM p)
    have hfr := dimOf_eq_finrank (Φ₀ (toM p)).val
    have hdeg_toM : monicDeg (toM p) = p.1.natDegree := by
      unfold monicDeg
      have hlen := ofPolynomial_length_of_ne_zero p.2.1.ne_zero
      change (ofPolynomial p.1).length - 1 = p.1.natDegree
      rw [hlen]; omega
    change Module.finrank K (Φ₀ (toM p)).val.toSubmodule = p.1.natDegree
    rw [← hfr, hd, hdeg_toM]
  · intro p₁ p₂
    have h1 := hpoly_div (toM p₁) (toM p₂)
    change polyDiv (ofPolynomial p₁.1) (ofPolynomial p₂.1) ↔
      toPolynomial (ofPolynomial p₁.1) ∣ toPolynomial (ofPolynomial p₂.1) at h1
    rw [toPolynomial_ofPolynomial, toPolynomial_ofPolynomial] at h1
    rw [← h1, hord₀ (toM p₁) (toM p₂)]
    rfl
  · intro W hW
    have hW' : e.symm W ≠ abTop A B := fun h => hW (by rw [← e.apply_symm_apply W, h]; rfl)
    rcases hsurj₀ (e.symm W) hW' with ⟨m₀, hm₀⟩
    have hmon := toPolynomial_natDegree_and_monic m₀.2.choose_spec.2
    let p : { p : Polynomial K // p.Monic ∧ p.natDegree < n } :=
      ⟨toPolynomial m₀.1, hmon.2, by rw [hmon.1]; exact m₀.2.choose_spec.1⟩
    refine ⟨p, ?_⟩
    have hto : toM p = m₀ := by
      apply Subtype.ext
      exact ofPolynomial_toPolynomial_of_monic m₀.2.choose_spec.2
    dsimp only; rw [hto, hm₀, e.apply_symm_apply]
  · let fc := finCardOfFintype hq
    have hmu := mobiusABInv_eq_incidence_mu fc A B (abTop A B)
    exact hmu.symm.trans (hmob₀ q fc)

/-- **Mathlib4-Native `ZMod 2` Brunovsky Census & `(2, 2)` vs `(3, 1)` Separation (`M8` + `M9`)**:
    Bridges all eight certified `ZMod 2` Brunovsky classes directly to Mathlib's
    `Fintype.card (ABInvSubmodule A B)` and `IncidenceAlgebra.mu ℤ ⊥ ⊤`! -/
theorem mathlib_zmod2_brunovsky_census_and_separation :
    (Fintype.card (ABInvSubmodule brunA_111 brunB_111) = 16 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_111 brunB_111) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = -8) ∧
    (Fintype.card (ABInvSubmodule brunA_2 brunB_2) = 4 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_2 brunB_2) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = 1) ∧
    (Fintype.card (ABInvSubmodule brunA_21 brunB_21) = 13 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_21 brunB_21) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = -4 ∧
     ¬ IsModularLattice (ABInvSubmodule brunA_21 brunB_21)) ∧
    (Fintype.card (ABInvSubmodule brunA_3 brunB_3) = 8 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_3 brunB_3) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = 1) ∧
    (Fintype.card (ABInvSubmodule brunA_211 brunB_211) = 56 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_211 brunB_211) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = 32) ∧
    (Fintype.card (ABInvSubmodule brunA_4 brunB_4) = 16 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_4 brunB_4) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = 1) ∧
    (Fintype.card (ABInvSubmodule brunA_22 brunB_22) = 39 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_22 brunB_22) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = 0 ∧
     Fintype.card (ABInvSubmodule brunA_31 brunB_31) = 37 ∧
     @IncidenceAlgebra.mu ℤ (ABInvSubmodule brunA_31 brunB_31) _ _ _ _ (Classical.decEq _) ⊥ ⊤ = -8) := by
  rcases f2_complete_brunovsky_census_and_mobius_invariants
    with ⟨⟨c111, _, _, m111⟩, ⟨c2, _, m2⟩, ⟨c21, _, _, m21, hN5⟩,
          ⟨c3, _, _, _, m3⟩, ⟨c211, _, _, _, m211⟩, ⟨c4, _, _, _, m4⟩⟩
  rcases f2_codim2_partition_separation_22_vs_31
    with ⟨⟨c22, _, _, _, _, m22⟩, ⟨c31, _, _, _, _, m31⟩, _⟩
  refine ⟨⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c111,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m111⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c2,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m2⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c21,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m21,
           fun hML => by
             have hmod := (isModular_iff_isModularLattice brunA_21 brunB_21).mpr hML
             rcases hN5 with ⟨X, Y, Z, hXZ, hne⟩
             exact hne (hmod X Y Z hXZ)⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c3,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m3⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c211,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m211⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c4,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m4⟩,
          ⟨(finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c22,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m22,
           (finEnumABInv_length_eq_fintype_card finCardZMod2 _ _).symm.trans c31,
           (mobiusABInv_eq_incidence_mu finCardZMod2 _ _ _).symm.trans m31⟩⟩

end MathlibBridges

end ControlledInvariantLattice
